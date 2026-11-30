module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup004
private theorem s997x0_1 : Sum (candidate 997) 1 192 (-135) := checked (by decide +kernel)
private theorem s997x1_2 : Sum (candidate 997) 193 192 (-2392) := checked (by decide +kernel)
private theorem s997x2_3 : Sum (candidate 997) 385 192 2779 := checked (by decide +kernel)
private theorem s997x1_3 : Sum (candidate 997) 193 384 387 := join (a:=193) (n:=192) (m:=192) (z:=(-2392)) (w:=2779) s997x1_2 s997x2_3
private theorem s997x0_3 : Sum (candidate 997) 1 576 252 := join (a:=1) (n:=192) (m:=384) (z:=(-135)) (w:=387) s997x0_1 s997x1_3
private theorem s997x3_4 : Sum (candidate 997) 577 192 (-4137) := checked (by decide +kernel)
private theorem s997x4_5 : Sum (candidate 997) 769 192 8961 := checked (by decide +kernel)
private theorem s997x3_5 : Sum (candidate 997) 577 384 4824 := join (a:=577) (n:=192) (m:=192) (z:=(-4137)) (w:=8961) s997x3_4 s997x4_5
private theorem s997x5_6 : Sum (candidate 997) 961 192 (-9182) := checked (by decide +kernel)
private theorem s997x6_7 : Sum (candidate 997) 1153 166 (-11956) := checked (by decide +kernel)
private theorem s997x5_7 : Sum (candidate 997) 961 358 (-21138) := join (a:=961) (n:=192) (m:=166) (z:=(-9182)) (w:=(-11956)) s997x5_6 s997x6_7
private theorem s997x3_7 : Sum (candidate 997) 577 742 (-16314) := join (a:=577) (n:=384) (m:=358) (z:=4824) (w:=(-21138)) s997x3_5 s997x5_7
private theorem s997x0_7 : Sum (candidate 997) 1 1318 (-16062) := join (a:=1) (n:=576) (m:=742) (z:=252) (w:=(-16314)) s997x0_3 s997x3_7
private theorem p997x0_1 : Sum (page 997) 0 32 923958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x1_2 : Sum (page 997) 32 32 (-744502) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x2_3 : Sum (page 997) 64 32 (-951456) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x1_3 : Sum (page 997) 32 64 (-1695958) := join (a:=32) (n:=32) (m:=32) (z:=(-744502)) (w:=(-951456)) p997x1_2 p997x2_3
private theorem p997x0_3 : Sum (page 997) 0 96 (-772000) := join (a:=0) (n:=32) (m:=64) (z:=923958) (w:=(-1695958)) p997x0_1 p997x1_3
private theorem p997x3_4 : Sum (page 997) 96 32 674838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x4_5 : Sum (page 997) 128 32 100251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x5_6 : Sum (page 997) 160 32 32476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x4_6 : Sum (page 997) 128 64 132727 := join (a:=128) (n:=32) (m:=32) (z:=100251) (w:=32476) p997x4_5 p997x5_6
private theorem p997x3_6 : Sum (page 997) 96 96 807565 := join (a:=96) (n:=32) (m:=64) (z:=674838) (w:=132727) p997x3_4 p997x4_6
private theorem p997x0_6 : Sum (page 997) 0 192 35565 := join (a:=0) (n:=96) (m:=96) (z:=(-772000)) (w:=807565) p997x0_3 p997x3_6
private theorem p997x6_7 : Sum (page 997) 192 32 (-439530) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x7_8 : Sum (page 997) 224 32 485156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x8_9 : Sum (page 997) 256 32 393743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x7_9 : Sum (page 997) 224 64 878899 := join (a:=224) (n:=32) (m:=32) (z:=485156) (w:=393743) p997x7_8 p997x8_9
private theorem p997x6_9 : Sum (page 997) 192 96 439369 := join (a:=192) (n:=32) (m:=64) (z:=(-439530)) (w:=878899) p997x6_7 p997x7_9
private theorem p997x9_10 : Sum (page 997) 288 32 (-699045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x10_11 : Sum (page 997) 320 32 (-225449) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x11_12 : Sum (page 997) 352 32 420096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x10_12 : Sum (page 997) 320 64 194647 := join (a:=320) (n:=32) (m:=32) (z:=(-225449)) (w:=420096) p997x10_11 p997x11_12
private theorem p997x9_12 : Sum (page 997) 288 96 (-504398) := join (a:=288) (n:=32) (m:=64) (z:=(-699045)) (w:=194647) p997x9_10 p997x10_12
private theorem p997x6_12 : Sum (page 997) 192 192 (-65029) := join (a:=192) (n:=96) (m:=96) (z:=439369) (w:=(-504398)) p997x6_9 p997x9_12
private theorem p997x0_12 : Sum (page 997) 0 384 (-29464) := join (a:=0) (n:=192) (m:=192) (z:=35565) (w:=(-65029)) p997x0_6 p997x6_12
private theorem p997x12_13 : Sum (page 997) 384 32 321085 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x13_14 : Sum (page 997) 416 32 (-10006) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x14_15 : Sum (page 997) 448 32 (-223334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x13_15 : Sum (page 997) 416 64 (-233340) := join (a:=416) (n:=32) (m:=32) (z:=(-10006)) (w:=(-223334)) p997x13_14 p997x14_15
private theorem p997x12_15 : Sum (page 997) 384 96 87745 := join (a:=384) (n:=32) (m:=64) (z:=321085) (w:=(-233340)) p997x12_13 p997x13_15
private theorem p997x15_16 : Sum (page 997) 480 32 (-284428) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x16_17 : Sum (page 997) 512 32 243171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x17_18 : Sum (page 997) 544 32 (-291524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x16_18 : Sum (page 997) 512 64 (-48353) := join (a:=512) (n:=32) (m:=32) (z:=243171) (w:=(-291524)) p997x16_17 p997x17_18
private theorem p997x15_18 : Sum (page 997) 480 96 (-332781) := join (a:=480) (n:=32) (m:=64) (z:=(-284428)) (w:=(-48353)) p997x15_16 p997x16_18
private theorem p997x12_18 : Sum (page 997) 384 192 (-245036) := join (a:=384) (n:=96) (m:=96) (z:=87745) (w:=(-332781)) p997x12_15 p997x15_18
private theorem p997x18_19 : Sum (page 997) 576 32 (-5723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x19_20 : Sum (page 997) 608 32 487283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x20_21 : Sum (page 997) 640 32 42509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x19_21 : Sum (page 997) 608 64 529792 := join (a:=608) (n:=32) (m:=32) (z:=487283) (w:=42509) p997x19_20 p997x20_21
private theorem p997x18_21 : Sum (page 997) 576 96 524069 := join (a:=576) (n:=32) (m:=64) (z:=(-5723)) (w:=529792) p997x18_19 p997x19_21
private theorem p997x21_22 : Sum (page 997) 672 32 (-60780) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x22_23 : Sum (page 997) 704 32 (-32826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x23_24 : Sum (page 997) 736 7 (-19962) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p997x22_24 : Sum (page 997) 704 39 (-52788) := join (a:=704) (n:=32) (m:=7) (z:=(-32826)) (w:=(-19962)) p997x22_23 p997x23_24
private theorem p997x21_24 : Sum (page 997) 672 71 (-113568) := join (a:=672) (n:=32) (m:=39) (z:=(-60780)) (w:=(-52788)) p997x21_22 p997x22_24
private theorem p997x18_24 : Sum (page 997) 576 167 410501 := join (a:=576) (n:=96) (m:=71) (z:=524069) (w:=(-113568)) p997x18_21 p997x21_24
private theorem p997x12_24 : Sum (page 997) 384 359 165465 := join (a:=384) (n:=192) (m:=167) (z:=(-245036)) (w:=410501) p997x12_18 p997x18_24
private theorem p997x0_24 : Sum (page 997) 0 743 136001 := join (a:=0) (n:=384) (m:=359) (z:=(-29464)) (w:=165465) p997x0_12 p997x12_24
private theorem r997 : Mixed 997 998 := rect_one (certify (K:=1318) (blocks:=743) (s:=(-16062)) (t:=136001) (by decide +kernel) s997x0_7 p997x0_24 (by decide +kernel))
private theorem g997 : Mixed 998 1009 := from_sparse (skip_interval (n:=11) (w:=0x402602018102202038203602) (by decide +kernel))
private theorem s1009x0_1 : Sum (candidate 1009) 1 192 (-1450) := checked (by decide +kernel)
private theorem s1009x1_2 : Sum (candidate 1009) 193 192 (-10) := checked (by decide +kernel)
private theorem s1009x2_3 : Sum (candidate 1009) 385 192 3671 := checked (by decide +kernel)
private theorem s1009x1_3 : Sum (candidate 1009) 193 384 3661 := join (a:=193) (n:=192) (m:=192) (z:=(-10)) (w:=3671) s1009x1_2 s1009x2_3
private theorem s1009x0_3 : Sum (candidate 1009) 1 576 2211 := join (a:=1) (n:=192) (m:=384) (z:=(-1450)) (w:=3661) s1009x0_1 s1009x1_3
private theorem s1009x3_4 : Sum (candidate 1009) 577 192 (-7027) := checked (by decide +kernel)
private theorem s1009x4_5 : Sum (candidate 1009) 769 192 12303 := checked (by decide +kernel)
private theorem s1009x3_5 : Sum (candidate 1009) 577 384 5276 := join (a:=577) (n:=192) (m:=192) (z:=(-7027)) (w:=12303) s1009x3_4 s1009x4_5
private theorem s1009x5_6 : Sum (candidate 1009) 961 192 (-13099) := checked (by decide +kernel)
private theorem s1009x6_7 : Sum (candidate 1009) 1153 159 (-9294) := checked (by decide +kernel)
private theorem s1009x5_7 : Sum (candidate 1009) 961 351 (-22393) := join (a:=961) (n:=192) (m:=159) (z:=(-13099)) (w:=(-9294)) s1009x5_6 s1009x6_7
private theorem s1009x3_7 : Sum (candidate 1009) 577 735 (-17117) := join (a:=577) (n:=384) (m:=351) (z:=5276) (w:=(-22393)) s1009x3_5 s1009x5_7
private theorem s1009x0_7 : Sum (candidate 1009) 1 1311 (-14906) := join (a:=1) (n:=576) (m:=735) (z:=2211) (w:=(-17117)) s1009x0_3 s1009x3_7
private theorem p1009x0_1 : Sum (page 1009) 0 32 913000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x1_2 : Sum (page 1009) 32 32 (-735780) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x2_3 : Sum (page 1009) 64 32 (-940194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x1_3 : Sum (page 1009) 32 64 (-1675974) := join (a:=32) (n:=32) (m:=32) (z:=(-735780)) (w:=(-940194)) p1009x1_2 p1009x2_3
private theorem p1009x0_3 : Sum (page 1009) 0 96 (-762974) := join (a:=0) (n:=32) (m:=64) (z:=913000) (w:=(-1675974)) p1009x0_1 p1009x1_3
private theorem p1009x3_4 : Sum (page 1009) 96 32 666809 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x4_5 : Sum (page 1009) 128 32 99088 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x5_6 : Sum (page 1009) 160 32 32121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x4_6 : Sum (page 1009) 128 64 131209 := join (a:=128) (n:=32) (m:=32) (z:=99088) (w:=32121) p1009x4_5 p1009x5_6
private theorem p1009x3_6 : Sum (page 1009) 96 96 798018 := join (a:=96) (n:=32) (m:=64) (z:=666809) (w:=131209) p1009x3_4 p1009x4_6
private theorem p1009x0_6 : Sum (page 1009) 0 192 35044 := join (a:=0) (n:=96) (m:=96) (z:=(-762974)) (w:=798018) p1009x0_3 p1009x3_6
private theorem p1009x6_7 : Sum (page 1009) 192 32 (-434320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x7_8 : Sum (page 1009) 224 32 479402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x8_9 : Sum (page 1009) 256 32 389096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x7_9 : Sum (page 1009) 224 64 868498 := join (a:=224) (n:=32) (m:=32) (z:=479402) (w:=389096) p1009x7_8 p1009x8_9
private theorem p1009x6_9 : Sum (page 1009) 192 96 434178 := join (a:=192) (n:=32) (m:=64) (z:=(-434320)) (w:=868498) p1009x6_7 p1009x7_9
private theorem p1009x9_10 : Sum (page 1009) 288 32 (-690655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x10_11 : Sum (page 1009) 320 32 (-222820) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x11_12 : Sum (page 1009) 352 32 415140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x10_12 : Sum (page 1009) 320 64 192320 := join (a:=320) (n:=32) (m:=32) (z:=(-222820)) (w:=415140) p1009x10_11 p1009x11_12
private theorem p1009x9_12 : Sum (page 1009) 288 96 (-498335) := join (a:=288) (n:=32) (m:=64) (z:=(-690655)) (w:=192320) p1009x9_10 p1009x10_12
private theorem p1009x6_12 : Sum (page 1009) 192 192 (-64157) := join (a:=192) (n:=96) (m:=96) (z:=434178) (w:=(-498335)) p1009x6_9 p1009x9_12
private theorem p1009x0_12 : Sum (page 1009) 0 384 (-29113) := join (a:=0) (n:=192) (m:=192) (z:=35044) (w:=(-64157)) p1009x0_6 p1009x6_12
private theorem p1009x12_13 : Sum (page 1009) 384 32 317317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x13_14 : Sum (page 1009) 416 32 (-9886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x14_15 : Sum (page 1009) 448 32 (-220689) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x13_15 : Sum (page 1009) 416 64 (-230575) := join (a:=416) (n:=32) (m:=32) (z:=(-9886)) (w:=(-220689)) p1009x13_14 p1009x14_15
private theorem p1009x12_15 : Sum (page 1009) 384 96 86742 := join (a:=384) (n:=32) (m:=64) (z:=317317) (w:=(-230575)) p1009x12_13 p1009x13_15
private theorem p1009x15_16 : Sum (page 1009) 480 32 (-281138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x16_17 : Sum (page 1009) 512 32 240291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x17_18 : Sum (page 1009) 544 32 (-288221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x16_18 : Sum (page 1009) 512 64 (-47930) := join (a:=512) (n:=32) (m:=32) (z:=240291) (w:=(-288221)) p1009x16_17 p1009x17_18
private theorem p1009x15_18 : Sum (page 1009) 480 96 (-329068) := join (a:=480) (n:=32) (m:=64) (z:=(-281138)) (w:=(-47930)) p1009x15_16 p1009x16_18
private theorem p1009x12_18 : Sum (page 1009) 384 192 (-242326) := join (a:=384) (n:=96) (m:=96) (z:=86742) (w:=(-329068)) p1009x12_15 p1009x15_18
private theorem p1009x18_19 : Sum (page 1009) 576 32 (-5736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x19_20 : Sum (page 1009) 608 32 481546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x20_21 : Sum (page 1009) 640 32 42056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x19_21 : Sum (page 1009) 608 64 523602 := join (a:=608) (n:=32) (m:=32) (z:=481546) (w:=42056) p1009x19_20 p1009x20_21
private theorem p1009x18_21 : Sum (page 1009) 576 96 517866 := join (a:=576) (n:=32) (m:=64) (z:=(-5736)) (w:=523602) p1009x18_19 p1009x19_21
private theorem p1009x21_22 : Sum (page 1009) 672 32 (-60082) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x22_23 : Sum (page 1009) 704 32 (-32412) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x23_24 : Sum (page 1009) 736 2 (-40701) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1009x22_24 : Sum (page 1009) 704 34 (-73113) := join (a:=704) (n:=32) (m:=2) (z:=(-32412)) (w:=(-40701)) p1009x22_23 p1009x23_24
private theorem p1009x21_24 : Sum (page 1009) 672 66 (-133195) := join (a:=672) (n:=32) (m:=34) (z:=(-60082)) (w:=(-73113)) p1009x21_22 p1009x22_24
private theorem p1009x18_24 : Sum (page 1009) 576 162 384671 := join (a:=576) (n:=96) (m:=66) (z:=517866) (w:=(-133195)) p1009x18_21 p1009x21_24
private theorem p1009x12_24 : Sum (page 1009) 384 354 142345 := join (a:=384) (n:=192) (m:=162) (z:=(-242326)) (w:=384671) p1009x12_18 p1009x18_24
private theorem p1009x0_24 : Sum (page 1009) 0 738 113232 := join (a:=0) (n:=384) (m:=354) (z:=(-29113)) (w:=142345) p1009x0_12 p1009x12_24
private theorem r1009 : Mixed 1009 1010 := rect_one (certify (K:=1311) (blocks:=738) (s:=(-14906)) (t:=113232) (by decide +kernel) s1009x0_7 p1009x0_24 (by decide +kernel))
private theorem g1009 : Mixed 1010 1013 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s1013x0_1 : Sum (candidate 1013) 1 192 (-1312) := checked (by decide +kernel)
private theorem s1013x1_2 : Sum (candidate 1013) 193 192 147 := checked (by decide +kernel)
private theorem s1013x2_3 : Sum (candidate 1013) 385 192 3516 := checked (by decide +kernel)
private theorem s1013x1_3 : Sum (candidate 1013) 193 384 3663 := join (a:=193) (n:=192) (m:=192) (z:=147) (w:=3516) s1013x1_2 s1013x2_3
private theorem s1013x0_3 : Sum (candidate 1013) 1 576 2351 := join (a:=1) (n:=192) (m:=384) (z:=(-1312)) (w:=3663) s1013x0_1 s1013x1_3
private theorem s1013x3_4 : Sum (candidate 1013) 577 192 (-8069) := checked (by decide +kernel)
private theorem s1013x4_5 : Sum (candidate 1013) 769 192 13098 := checked (by decide +kernel)
private theorem s1013x3_5 : Sum (candidate 1013) 577 384 5029 := join (a:=577) (n:=192) (m:=192) (z:=(-8069)) (w:=13098) s1013x3_4 s1013x4_5
private theorem s1013x5_6 : Sum (candidate 1013) 961 192 (-13858) := checked (by decide +kernel)
private theorem s1013x6_7 : Sum (candidate 1013) 1153 156 (-8452) := checked (by decide +kernel)
private theorem s1013x5_7 : Sum (candidate 1013) 961 348 (-22310) := join (a:=961) (n:=192) (m:=156) (z:=(-13858)) (w:=(-8452)) s1013x5_6 s1013x6_7
private theorem s1013x3_7 : Sum (candidate 1013) 577 732 (-17281) := join (a:=577) (n:=384) (m:=348) (z:=5029) (w:=(-22310)) s1013x3_5 s1013x5_7
private theorem s1013x0_7 : Sum (candidate 1013) 1 1308 (-14930) := join (a:=1) (n:=576) (m:=732) (z:=2351) (w:=(-17281)) s1013x0_3 s1013x3_7
private theorem p1013x0_1 : Sum (page 1013) 0 32 909395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x1_2 : Sum (page 1013) 32 32 (-732956) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x2_3 : Sum (page 1013) 64 32 (-936412) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x1_3 : Sum (page 1013) 32 64 (-1669368) := join (a:=32) (n:=32) (m:=32) (z:=(-732956)) (w:=(-936412)) p1013x1_2 p1013x2_3
private theorem p1013x0_3 : Sum (page 1013) 0 96 (-759973) := join (a:=0) (n:=32) (m:=64) (z:=909395) (w:=(-1669368)) p1013x0_1 p1013x1_3
private theorem p1013x3_4 : Sum (page 1013) 96 32 664156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x4_5 : Sum (page 1013) 128 32 98719 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x5_6 : Sum (page 1013) 160 32 32009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x4_6 : Sum (page 1013) 128 64 130728 := join (a:=128) (n:=32) (m:=32) (z:=98719) (w:=32009) p1013x4_5 p1013x5_6
private theorem p1013x3_6 : Sum (page 1013) 96 96 794884 := join (a:=96) (n:=32) (m:=64) (z:=664156) (w:=130728) p1013x3_4 p1013x4_6
private theorem p1013x0_6 : Sum (page 1013) 0 192 34911 := join (a:=0) (n:=96) (m:=96) (z:=(-759973)) (w:=794884) p1013x0_3 p1013x3_6
private theorem p1013x6_7 : Sum (page 1013) 192 32 (-432572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x7_8 : Sum (page 1013) 224 32 477547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x8_9 : Sum (page 1013) 256 32 387513 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x7_9 : Sum (page 1013) 224 64 865060 := join (a:=224) (n:=32) (m:=32) (z:=477547) (w:=387513) p1013x7_8 p1013x8_9
private theorem p1013x6_9 : Sum (page 1013) 192 96 432488 := join (a:=192) (n:=32) (m:=64) (z:=(-432572)) (w:=865060) p1013x6_7 p1013x7_9
private theorem p1013x9_10 : Sum (page 1013) 288 32 (-687837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x10_11 : Sum (page 1013) 320 32 (-221866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x11_12 : Sum (page 1013) 352 32 413478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x10_12 : Sum (page 1013) 320 64 191612 := join (a:=320) (n:=32) (m:=32) (z:=(-221866)) (w:=413478) p1013x10_11 p1013x11_12
private theorem p1013x9_12 : Sum (page 1013) 288 96 (-496225) := join (a:=288) (n:=32) (m:=64) (z:=(-687837)) (w:=191612) p1013x9_10 p1013x10_12
private theorem p1013x6_12 : Sum (page 1013) 192 192 (-63737) := join (a:=192) (n:=96) (m:=96) (z:=432488) (w:=(-496225)) p1013x6_9 p1013x9_12
private theorem p1013x0_12 : Sum (page 1013) 0 384 (-28826) := join (a:=0) (n:=192) (m:=192) (z:=34911) (w:=(-63737)) p1013x0_6 p1013x6_12
private theorem p1013x12_13 : Sum (page 1013) 384 32 316033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x13_14 : Sum (page 1013) 416 32 (-9807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x14_15 : Sum (page 1013) 448 32 (-219893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x13_15 : Sum (page 1013) 416 64 (-229700) := join (a:=416) (n:=32) (m:=32) (z:=(-9807)) (w:=(-219893)) p1013x13_14 p1013x14_15
private theorem p1013x12_15 : Sum (page 1013) 384 96 86333 := join (a:=384) (n:=32) (m:=64) (z:=316033) (w:=(-229700)) p1013x12_13 p1013x13_15
private theorem p1013x15_16 : Sum (page 1013) 480 32 (-279961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x16_17 : Sum (page 1013) 512 32 239327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x17_18 : Sum (page 1013) 544 32 (-287046) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x16_18 : Sum (page 1013) 512 64 (-47719) := join (a:=512) (n:=32) (m:=32) (z:=239327) (w:=(-287046)) p1013x16_17 p1013x17_18
private theorem p1013x15_18 : Sum (page 1013) 480 96 (-327680) := join (a:=480) (n:=32) (m:=64) (z:=(-279961)) (w:=(-47719)) p1013x15_16 p1013x16_18
private theorem p1013x12_18 : Sum (page 1013) 384 192 (-241347) := join (a:=384) (n:=96) (m:=96) (z:=86333) (w:=(-327680)) p1013x12_15 p1013x15_18
private theorem p1013x18_19 : Sum (page 1013) 576 32 (-5624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x19_20 : Sum (page 1013) 608 32 479586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x20_21 : Sum (page 1013) 640 32 41866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x19_21 : Sum (page 1013) 608 64 521452 := join (a:=608) (n:=32) (m:=32) (z:=479586) (w:=41866) p1013x19_20 p1013x20_21
private theorem p1013x18_21 : Sum (page 1013) 576 96 515828 := join (a:=576) (n:=32) (m:=64) (z:=(-5624)) (w:=521452) p1013x18_19 p1013x19_21
private theorem p1013x21_22 : Sum (page 1013) 672 32 (-59720) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x22_23 : Sum (page 1013) 704 32 (-32325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x23_24 : Sum (page 1013) 736 1 (-26191) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1013x22_24 : Sum (page 1013) 704 33 (-58516) := join (a:=704) (n:=32) (m:=1) (z:=(-32325)) (w:=(-26191)) p1013x22_23 p1013x23_24
private theorem p1013x21_24 : Sum (page 1013) 672 65 (-118236) := join (a:=672) (n:=32) (m:=33) (z:=(-59720)) (w:=(-58516)) p1013x21_22 p1013x22_24
private theorem p1013x18_24 : Sum (page 1013) 576 161 397592 := join (a:=576) (n:=96) (m:=65) (z:=515828) (w:=(-118236)) p1013x18_21 p1013x21_24
private theorem p1013x12_24 : Sum (page 1013) 384 353 156245 := join (a:=384) (n:=192) (m:=161) (z:=(-241347)) (w:=397592) p1013x12_18 p1013x18_24
private theorem p1013x0_24 : Sum (page 1013) 0 737 127419 := join (a:=0) (n:=384) (m:=353) (z:=(-28826)) (w:=156245) p1013x0_12 p1013x12_24
private theorem r1013 : Mixed 1013 1014 := rect_one (certify (K:=1308) (blocks:=737) (s:=(-14930)) (t:=127419) (by decide +kernel) s1013x0_7 p1013x0_24 (by decide +kernel))
private theorem g1013 : Mixed 1014 1019 := from_sparse (skip_interval (n:=5) (w:=0x2048200a02) (by decide +kernel))
private theorem s1019x0_1 : Sum (candidate 1019) 1 192 (-2205) := checked (by decide +kernel)
private theorem s1019x1_2 : Sum (candidate 1019) 193 192 1987 := checked (by decide +kernel)
private theorem s1019x2_3 : Sum (candidate 1019) 385 192 2889 := checked (by decide +kernel)
private theorem s1019x1_3 : Sum (candidate 1019) 193 384 4876 := join (a:=193) (n:=192) (m:=192) (z:=1987) (w:=2889) s1019x1_2 s1019x2_3
private theorem s1019x0_3 : Sum (candidate 1019) 1 576 2671 := join (a:=1) (n:=192) (m:=384) (z:=(-2205)) (w:=4876) s1019x0_1 s1019x1_3
private theorem s1019x3_4 : Sum (candidate 1019) 577 192 (-8727) := checked (by decide +kernel)
private theorem s1019x4_5 : Sum (candidate 1019) 769 192 14116 := checked (by decide +kernel)
private theorem s1019x3_5 : Sum (candidate 1019) 577 384 5389 := join (a:=577) (n:=192) (m:=192) (z:=(-8727)) (w:=14116) s1019x3_4 s1019x4_5
private theorem s1019x5_6 : Sum (candidate 1019) 961 192 (-15023) := checked (by decide +kernel)
private theorem s1019x6_7 : Sum (candidate 1019) 1153 151 (-7350) := checked (by decide +kernel)
private theorem s1019x5_7 : Sum (candidate 1019) 961 343 (-22373) := join (a:=961) (n:=192) (m:=151) (z:=(-15023)) (w:=(-7350)) s1019x5_6 s1019x6_7
private theorem s1019x3_7 : Sum (candidate 1019) 577 727 (-16984) := join (a:=577) (n:=384) (m:=343) (z:=5389) (w:=(-22373)) s1019x3_5 s1019x5_7
private theorem s1019x0_7 : Sum (candidate 1019) 1 1303 (-14313) := join (a:=1) (n:=576) (m:=727) (z:=2671) (w:=(-16984)) s1019x0_3 s1019x3_7
private theorem p1019x0_1 : Sum (page 1019) 0 32 904063 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x1_2 : Sum (page 1019) 32 32 (-728520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x0_2 : Sum (page 1019) 0 64 175543 := join (a:=0) (n:=32) (m:=32) (z:=904063) (w:=(-728520)) p1019x0_1 p1019x1_2
private theorem p1019x2_3 : Sum (page 1019) 64 32 (-930908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x3_4 : Sum (page 1019) 96 32 660234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x4_5 : Sum (page 1019) 128 32 98117 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x3_5 : Sum (page 1019) 96 64 758351 := join (a:=96) (n:=32) (m:=32) (z:=660234) (w:=98117) p1019x3_4 p1019x4_5
private theorem p1019x2_5 : Sum (page 1019) 64 96 (-172557) := join (a:=64) (n:=32) (m:=64) (z:=(-930908)) (w:=758351) p1019x2_3 p1019x3_5
private theorem p1019x0_5 : Sum (page 1019) 0 160 2986 := join (a:=0) (n:=64) (m:=96) (z:=175543) (w:=(-172557)) p1019x0_2 p1019x2_5
private theorem p1019x5_6 : Sum (page 1019) 160 32 31810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x6_7 : Sum (page 1019) 192 32 (-430092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x7_8 : Sum (page 1019) 224 32 474754 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x6_8 : Sum (page 1019) 192 64 44662 := join (a:=192) (n:=32) (m:=32) (z:=(-430092)) (w:=474754) p1019x6_7 p1019x7_8
private theorem p1019x5_8 : Sum (page 1019) 160 96 76472 := join (a:=160) (n:=32) (m:=64) (z:=31810) (w:=44662) p1019x5_6 p1019x6_8
private theorem p1019x8_9 : Sum (page 1019) 256 32 385294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x9_10 : Sum (page 1019) 288 32 (-683902) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x10_11 : Sum (page 1019) 320 32 (-220580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x9_11 : Sum (page 1019) 288 64 (-904482) := join (a:=288) (n:=32) (m:=32) (z:=(-683902)) (w:=(-220580)) p1019x9_10 p1019x10_11
private theorem p1019x8_11 : Sum (page 1019) 256 96 (-519188) := join (a:=256) (n:=32) (m:=64) (z:=385294) (w:=(-904482)) p1019x8_9 p1019x9_11
private theorem p1019x5_11 : Sum (page 1019) 160 192 (-442716) := join (a:=160) (n:=96) (m:=96) (z:=76472) (w:=(-519188)) p1019x5_8 p1019x8_11
private theorem p1019x0_11 : Sum (page 1019) 0 352 (-439730) := join (a:=0) (n:=160) (m:=192) (z:=2986) (w:=(-442716)) p1019x0_5 p1019x5_11
private theorem p1019x11_12 : Sum (page 1019) 352 32 410914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x12_13 : Sum (page 1019) 384 32 314258 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x13_14 : Sum (page 1019) 416 32 (-9718) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x12_14 : Sum (page 1019) 384 64 304540 := join (a:=384) (n:=32) (m:=32) (z:=314258) (w:=(-9718)) p1019x12_13 p1019x13_14
private theorem p1019x11_14 : Sum (page 1019) 352 96 715454 := join (a:=352) (n:=32) (m:=64) (z:=410914) (w:=304540) p1019x11_12 p1019x12_14
private theorem p1019x14_15 : Sum (page 1019) 448 32 (-218622) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x15_16 : Sum (page 1019) 480 32 (-278426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x16_17 : Sum (page 1019) 512 32 237868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x15_17 : Sum (page 1019) 480 64 (-40558) := join (a:=480) (n:=32) (m:=32) (z:=(-278426)) (w:=237868) p1019x15_16 p1019x16_17
private theorem p1019x14_17 : Sum (page 1019) 448 96 (-259180) := join (a:=448) (n:=32) (m:=64) (z:=(-218622)) (w:=(-40558)) p1019x14_15 p1019x15_17
private theorem p1019x11_17 : Sum (page 1019) 352 192 456274 := join (a:=352) (n:=96) (m:=96) (z:=715454) (w:=(-259180)) p1019x11_14 p1019x14_17
private theorem p1019x17_18 : Sum (page 1019) 544 32 (-285267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x18_19 : Sum (page 1019) 576 32 (-5643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x19_20 : Sum (page 1019) 608 32 476722 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x18_20 : Sum (page 1019) 576 64 471079 := join (a:=576) (n:=32) (m:=32) (z:=(-5643)) (w:=476722) p1019x18_19 p1019x19_20
private theorem p1019x17_20 : Sum (page 1019) 544 96 185812 := join (a:=544) (n:=32) (m:=64) (z:=(-285267)) (w:=471079) p1019x17_18 p1019x18_20
private theorem p1019x20_21 : Sum (page 1019) 640 32 41676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x21_22 : Sum (page 1019) 672 32 (-59457) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x22_23 : Sum (page 1019) 704 31 (-24325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1019x21_23 : Sum (page 1019) 672 63 (-83782) := join (a:=672) (n:=32) (m:=31) (z:=(-59457)) (w:=(-24325)) p1019x21_22 p1019x22_23
private theorem p1019x20_23 : Sum (page 1019) 640 95 (-42106) := join (a:=640) (n:=32) (m:=63) (z:=41676) (w:=(-83782)) p1019x20_21 p1019x21_23
private theorem p1019x17_23 : Sum (page 1019) 544 191 143706 := join (a:=544) (n:=96) (m:=95) (z:=185812) (w:=(-42106)) p1019x17_20 p1019x20_23
private theorem p1019x11_23 : Sum (page 1019) 352 383 599980 := join (a:=352) (n:=192) (m:=191) (z:=456274) (w:=143706) p1019x11_17 p1019x17_23
private theorem p1019x0_23 : Sum (page 1019) 0 735 160250 := join (a:=0) (n:=352) (m:=383) (z:=(-439730)) (w:=599980) p1019x0_11 p1019x11_23
private theorem r1019 : Mixed 1019 1020 := rect_one (certify (K:=1303) (blocks:=735) (s:=(-14313)) (t:=160250) (by decide +kernel) s1019x0_7 p1019x0_23 (by decide +kernel))
private theorem g1019 : Mixed 1020 1021 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s1021x0_1 : Sum (candidate 1021) 1 192 (-2011) := checked (by decide +kernel)
private theorem s1021x1_2 : Sum (candidate 1021) 193 192 1848 := checked (by decide +kernel)
private theorem s1021x2_3 : Sum (candidate 1021) 385 192 2756 := checked (by decide +kernel)
private theorem s1021x1_3 : Sum (candidate 1021) 193 384 4604 := join (a:=193) (n:=192) (m:=192) (z:=1848) (w:=2756) s1021x1_2 s1021x2_3
private theorem s1021x0_3 : Sum (candidate 1021) 1 576 2593 := join (a:=1) (n:=192) (m:=384) (z:=(-2011)) (w:=4604) s1021x0_1 s1021x1_3
private theorem s1021x3_4 : Sum (candidate 1021) 577 192 (-9066) := checked (by decide +kernel)
private theorem s1021x4_5 : Sum (candidate 1021) 769 192 14546 := checked (by decide +kernel)
private theorem s1021x3_5 : Sum (candidate 1021) 577 384 5480 := join (a:=577) (n:=192) (m:=192) (z:=(-9066)) (w:=14546) s1021x3_4 s1021x4_5
private theorem s1021x5_6 : Sum (candidate 1021) 961 192 (-15548) := checked (by decide +kernel)
private theorem s1021x6_7 : Sum (candidate 1021) 1153 151 (-6507) := checked (by decide +kernel)
private theorem s1021x5_7 : Sum (candidate 1021) 961 343 (-22055) := join (a:=961) (n:=192) (m:=151) (z:=(-15548)) (w:=(-6507)) s1021x5_6 s1021x6_7
private theorem s1021x3_7 : Sum (candidate 1021) 577 727 (-16575) := join (a:=577) (n:=384) (m:=343) (z:=5480) (w:=(-22055)) s1021x3_5 s1021x5_7
private theorem s1021x0_7 : Sum (candidate 1021) 1 1303 (-13982) := join (a:=1) (n:=576) (m:=727) (z:=2593) (w:=(-16575)) s1021x0_3 s1021x3_7
private theorem p1021x0_1 : Sum (page 1021) 0 32 902266 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x1_2 : Sum (page 1021) 32 32 (-727103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x0_2 : Sum (page 1021) 0 64 175163 := join (a:=0) (n:=32) (m:=32) (z:=902266) (w:=(-727103)) p1021x0_1 p1021x1_2
private theorem p1021x2_3 : Sum (page 1021) 64 32 (-929072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x3_4 : Sum (page 1021) 96 32 658890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x4_5 : Sum (page 1021) 128 32 97944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x3_5 : Sum (page 1021) 96 64 756834 := join (a:=96) (n:=32) (m:=32) (z:=658890) (w:=97944) p1021x3_4 p1021x4_5
private theorem p1021x2_5 : Sum (page 1021) 64 96 (-172238) := join (a:=64) (n:=32) (m:=64) (z:=(-929072)) (w:=756834) p1021x2_3 p1021x3_5
private theorem p1021x0_5 : Sum (page 1021) 0 160 2925 := join (a:=0) (n:=64) (m:=96) (z:=175163) (w:=(-172238)) p1021x0_2 p1021x2_5
private theorem p1021x5_6 : Sum (page 1021) 160 32 31686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x6_7 : Sum (page 1021) 192 32 (-429183) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x7_8 : Sum (page 1021) 224 32 473771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x6_8 : Sum (page 1021) 192 64 44588 := join (a:=192) (n:=32) (m:=32) (z:=(-429183)) (w:=473771) p1021x6_7 p1021x7_8
private theorem p1021x5_8 : Sum (page 1021) 160 96 76274 := join (a:=160) (n:=32) (m:=64) (z:=31686) (w:=44588) p1021x5_6 p1021x6_8
private theorem p1021x8_9 : Sum (page 1021) 256 32 384426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x9_10 : Sum (page 1021) 288 32 (-682580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x10_11 : Sum (page 1021) 320 32 (-220209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x9_11 : Sum (page 1021) 288 64 (-902789) := join (a:=288) (n:=32) (m:=32) (z:=(-682580)) (w:=(-220209)) p1021x9_10 p1021x10_11
private theorem p1021x8_11 : Sum (page 1021) 256 96 (-518363) := join (a:=256) (n:=32) (m:=64) (z:=384426) (w:=(-902789)) p1021x8_9 p1021x9_11
private theorem p1021x5_11 : Sum (page 1021) 160 192 (-442089) := join (a:=160) (n:=96) (m:=96) (z:=76274) (w:=(-518363)) p1021x5_8 p1021x8_11
private theorem p1021x0_11 : Sum (page 1021) 0 352 (-439164) := join (a:=0) (n:=160) (m:=192) (z:=2925) (w:=(-442089)) p1021x0_5 p1021x5_11
private theorem p1021x11_12 : Sum (page 1021) 352 32 410197 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x12_13 : Sum (page 1021) 384 32 313545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x13_14 : Sum (page 1021) 416 32 (-9759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x12_14 : Sum (page 1021) 384 64 303786 := join (a:=384) (n:=32) (m:=32) (z:=313545) (w:=(-9759)) p1021x12_13 p1021x13_14
private theorem p1021x11_14 : Sum (page 1021) 352 96 713983 := join (a:=352) (n:=32) (m:=64) (z:=410197) (w:=303786) p1021x11_12 p1021x12_14
private theorem p1021x14_15 : Sum (page 1021) 448 32 (-218144) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x15_16 : Sum (page 1021) 480 32 (-277753) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x16_17 : Sum (page 1021) 512 32 237446 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x15_17 : Sum (page 1021) 480 64 (-40307) := join (a:=480) (n:=32) (m:=32) (z:=(-277753)) (w:=237446) p1021x15_16 p1021x16_17
private theorem p1021x14_17 : Sum (page 1021) 448 96 (-258451) := join (a:=448) (n:=32) (m:=64) (z:=(-218144)) (w:=(-40307)) p1021x14_15 p1021x15_17
private theorem p1021x11_17 : Sum (page 1021) 352 192 455532 := join (a:=352) (n:=96) (m:=96) (z:=713983) (w:=(-258451)) p1021x11_14 p1021x14_17
private theorem p1021x17_18 : Sum (page 1021) 544 32 (-284779) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x18_19 : Sum (page 1021) 576 32 (-5557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x19_20 : Sum (page 1021) 608 32 475763 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x18_20 : Sum (page 1021) 576 64 470206 := join (a:=576) (n:=32) (m:=32) (z:=(-5557)) (w:=475763) p1021x18_19 p1021x19_20
private theorem p1021x17_20 : Sum (page 1021) 544 96 185427 := join (a:=544) (n:=32) (m:=64) (z:=(-284779)) (w:=470206) p1021x17_18 p1021x18_20
private theorem p1021x20_21 : Sum (page 1021) 640 32 41548 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x21_22 : Sum (page 1021) 672 32 (-59254) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x22_23 : Sum (page 1021) 704 30 (-8534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1021x21_23 : Sum (page 1021) 672 62 (-67788) := join (a:=672) (n:=32) (m:=30) (z:=(-59254)) (w:=(-8534)) p1021x21_22 p1021x22_23
private theorem p1021x20_23 : Sum (page 1021) 640 94 (-26240) := join (a:=640) (n:=32) (m:=62) (z:=41548) (w:=(-67788)) p1021x20_21 p1021x21_23
private theorem p1021x17_23 : Sum (page 1021) 544 190 159187 := join (a:=544) (n:=96) (m:=94) (z:=185427) (w:=(-26240)) p1021x17_20 p1021x20_23
private theorem p1021x11_23 : Sum (page 1021) 352 382 614719 := join (a:=352) (n:=192) (m:=190) (z:=455532) (w:=159187) p1021x11_17 p1021x17_23
private theorem p1021x0_23 : Sum (page 1021) 0 734 175555 := join (a:=0) (n:=352) (m:=382) (z:=(-439164)) (w:=614719) p1021x0_11 p1021x11_23
private theorem r1021 : Mixed 1021 1022 := rect_one (certify (K:=1303) (blocks:=734) (s:=(-13982)) (t:=175555) (by decide +kernel) s1021x0_7 p1021x0_23 (by decide +kernel))
private theorem g1021 : Mixed 1022 1024 := from_sparse (skip_interval (n:=2) (w:=0x602) (by decide +kernel))
private theorem s1024x0_1 : Sum (candidate 1024) 1 192 (-2173) := checked (by decide +kernel)
private theorem s1024x1_2 : Sum (candidate 1024) 193 192 2188 := checked (by decide +kernel)
private theorem s1024x2_3 : Sum (candidate 1024) 385 192 2829 := checked (by decide +kernel)
private theorem s1024x1_3 : Sum (candidate 1024) 193 384 5017 := join (a:=193) (n:=192) (m:=192) (z:=2188) (w:=2829) s1024x1_2 s1024x2_3
private theorem s1024x0_3 : Sum (candidate 1024) 1 576 2844 := join (a:=1) (n:=192) (m:=384) (z:=(-2173)) (w:=5017) s1024x0_1 s1024x1_3
private theorem s1024x3_4 : Sum (candidate 1024) 577 192 (-9609) := checked (by decide +kernel)
private theorem s1024x4_5 : Sum (candidate 1024) 769 192 15223 := checked (by decide +kernel)
private theorem s1024x3_5 : Sum (candidate 1024) 577 384 5614 := join (a:=577) (n:=192) (m:=192) (z:=(-9609)) (w:=15223) s1024x3_4 s1024x4_5
private theorem s1024x5_6 : Sum (candidate 1024) 961 192 (-16424) := checked (by decide +kernel)
private theorem s1024x6_7 : Sum (candidate 1024) 1153 149 (-5841) := checked (by decide +kernel)
private theorem s1024x5_7 : Sum (candidate 1024) 961 341 (-22265) := join (a:=961) (n:=192) (m:=149) (z:=(-16424)) (w:=(-5841)) s1024x5_6 s1024x6_7
private theorem s1024x3_7 : Sum (candidate 1024) 577 725 (-16651) := join (a:=577) (n:=384) (m:=341) (z:=5614) (w:=(-22265)) s1024x3_5 s1024x5_7
private theorem s1024x0_7 : Sum (candidate 1024) 1 1301 (-13807) := join (a:=1) (n:=576) (m:=725) (z:=2844) (w:=(-16651)) s1024x0_3 s1024x3_7
private theorem p1024x0_1 : Sum (page 1024) 0 32 899626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x1_2 : Sum (page 1024) 32 32 (-724980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x0_2 : Sum (page 1024) 0 64 174646 := join (a:=0) (n:=32) (m:=32) (z:=899626) (w:=(-724980)) p1024x0_1 p1024x1_2
private theorem p1024x2_3 : Sum (page 1024) 64 32 (-926347) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x3_4 : Sum (page 1024) 96 32 657040 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x4_5 : Sum (page 1024) 128 32 97580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x3_5 : Sum (page 1024) 96 64 754620 := join (a:=96) (n:=32) (m:=32) (z:=657040) (w:=97580) p1024x3_4 p1024x4_5
private theorem p1024x2_5 : Sum (page 1024) 64 96 (-171727) := join (a:=64) (n:=32) (m:=64) (z:=(-926347)) (w:=754620) p1024x2_3 p1024x3_5
private theorem p1024x0_5 : Sum (page 1024) 0 160 2919 := join (a:=0) (n:=64) (m:=96) (z:=174646) (w:=(-171727)) p1024x0_2 p1024x2_5
private theorem p1024x5_6 : Sum (page 1024) 160 32 31656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x6_7 : Sum (page 1024) 192 32 (-427960) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x7_8 : Sum (page 1024) 224 32 472369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x6_8 : Sum (page 1024) 192 64 44409 := join (a:=192) (n:=32) (m:=32) (z:=(-427960)) (w:=472369) p1024x6_7 p1024x7_8
private theorem p1024x5_8 : Sum (page 1024) 160 96 76065 := join (a:=160) (n:=32) (m:=64) (z:=31656) (w:=44409) p1024x5_6 p1024x6_8
private theorem p1024x8_9 : Sum (page 1024) 256 32 383315 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x9_10 : Sum (page 1024) 288 32 (-680535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x10_11 : Sum (page 1024) 320 32 (-219532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x9_11 : Sum (page 1024) 288 64 (-900067) := join (a:=288) (n:=32) (m:=32) (z:=(-680535)) (w:=(-219532)) p1024x9_10 p1024x10_11
private theorem p1024x8_11 : Sum (page 1024) 256 96 (-516752) := join (a:=256) (n:=32) (m:=64) (z:=383315) (w:=(-900067)) p1024x8_9 p1024x9_11
private theorem p1024x5_11 : Sum (page 1024) 160 192 (-440687) := join (a:=160) (n:=96) (m:=96) (z:=76065) (w:=(-516752)) p1024x5_8 p1024x8_11
private theorem p1024x0_11 : Sum (page 1024) 0 352 (-437768) := join (a:=0) (n:=160) (m:=192) (z:=2919) (w:=(-440687)) p1024x0_5 p1024x5_11
private theorem p1024x11_12 : Sum (page 1024) 352 32 409030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x12_13 : Sum (page 1024) 384 32 312656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x13_14 : Sum (page 1024) 416 32 (-9761) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x12_14 : Sum (page 1024) 384 64 302895 := join (a:=384) (n:=32) (m:=32) (z:=312656) (w:=(-9761)) p1024x12_13 p1024x13_14
private theorem p1024x11_14 : Sum (page 1024) 352 96 711925 := join (a:=352) (n:=32) (m:=64) (z:=409030) (w:=302895) p1024x11_12 p1024x12_14
private theorem p1024x14_15 : Sum (page 1024) 448 32 (-217502) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x15_16 : Sum (page 1024) 480 32 (-276974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x16_17 : Sum (page 1024) 512 32 236747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x15_17 : Sum (page 1024) 480 64 (-40227) := join (a:=480) (n:=32) (m:=32) (z:=(-276974)) (w:=236747) p1024x15_16 p1024x16_17
private theorem p1024x14_17 : Sum (page 1024) 448 96 (-257729) := join (a:=448) (n:=32) (m:=64) (z:=(-217502)) (w:=(-40227)) p1024x14_15 p1024x15_17
private theorem p1024x11_17 : Sum (page 1024) 352 192 454196 := join (a:=352) (n:=96) (m:=96) (z:=711925) (w:=(-257729)) p1024x11_14 p1024x14_17
private theorem p1024x17_18 : Sum (page 1024) 544 32 (-283968) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x18_19 : Sum (page 1024) 576 32 (-5634) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x19_20 : Sum (page 1024) 608 32 474467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x18_20 : Sum (page 1024) 576 64 468833 := join (a:=576) (n:=32) (m:=32) (z:=(-5634)) (w:=474467) p1024x18_19 p1024x19_20
private theorem p1024x17_20 : Sum (page 1024) 544 96 184865 := join (a:=544) (n:=32) (m:=64) (z:=(-283968)) (w:=468833) p1024x17_18 p1024x18_20
private theorem p1024x20_21 : Sum (page 1024) 640 32 41483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x21_22 : Sum (page 1024) 672 32 (-59128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x22_23 : Sum (page 1024) 704 29 44825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1024x21_23 : Sum (page 1024) 672 61 (-14303) := join (a:=672) (n:=32) (m:=29) (z:=(-59128)) (w:=44825) p1024x21_22 p1024x22_23
private theorem p1024x20_23 : Sum (page 1024) 640 93 27180 := join (a:=640) (n:=32) (m:=61) (z:=41483) (w:=(-14303)) p1024x20_21 p1024x21_23
private theorem p1024x17_23 : Sum (page 1024) 544 189 212045 := join (a:=544) (n:=96) (m:=93) (z:=184865) (w:=27180) p1024x17_20 p1024x20_23
private theorem p1024x11_23 : Sum (page 1024) 352 381 666241 := join (a:=352) (n:=192) (m:=189) (z:=454196) (w:=212045) p1024x11_17 p1024x17_23
private theorem p1024x0_23 : Sum (page 1024) 0 733 228473 := join (a:=0) (n:=352) (m:=381) (z:=(-437768)) (w:=666241) p1024x0_11 p1024x11_23
private theorem r1024 : Mixed 1024 1025 := rect_one (certify (K:=1301) (blocks:=733) (s:=(-13807)) (t:=228473) (by decide +kernel) s1024x0_7 p1024x0_23 (by decide +kernel))
private theorem g1024 : Mixed 1025 1031 := from_sparse (skip_interval (n:=6) (w:=0x403020340419) (by decide +kernel))
private theorem s1031x0_1 : Sum (candidate 1031) 1 192 (-3816) := checked (by decide +kernel)
private theorem s1031x1_2 : Sum (candidate 1031) 193 192 4977 := checked (by decide +kernel)
private theorem s1031x2_3 : Sum (candidate 1031) 385 192 2257 := checked (by decide +kernel)
private theorem s1031x1_3 : Sum (candidate 1031) 193 384 7234 := join (a:=193) (n:=192) (m:=192) (z:=4977) (w:=2257) s1031x1_2 s1031x2_3
private theorem s1031x0_3 : Sum (candidate 1031) 1 576 3418 := join (a:=1) (n:=192) (m:=384) (z:=(-3816)) (w:=7234) s1031x0_1 s1031x1_3
private theorem s1031x3_4 : Sum (candidate 1031) 577 192 (-11341) := checked (by decide +kernel)
private theorem s1031x4_5 : Sum (candidate 1031) 769 192 16956 := checked (by decide +kernel)
private theorem s1031x3_5 : Sum (candidate 1031) 577 384 5615 := join (a:=577) (n:=192) (m:=192) (z:=(-11341)) (w:=16956) s1031x3_4 s1031x4_5
private theorem s1031x5_6 : Sum (candidate 1031) 961 192 (-18824) := checked (by decide +kernel)
private theorem s1031x6_7 : Sum (candidate 1031) 1153 145 (-3613) := checked (by decide +kernel)
private theorem s1031x5_7 : Sum (candidate 1031) 961 337 (-22437) := join (a:=961) (n:=192) (m:=145) (z:=(-18824)) (w:=(-3613)) s1031x5_6 s1031x6_7
private theorem s1031x3_7 : Sum (candidate 1031) 577 721 (-16822) := join (a:=577) (n:=384) (m:=337) (z:=5615) (w:=(-22437)) s1031x3_5 s1031x5_7
private theorem s1031x0_7 : Sum (candidate 1031) 1 1297 (-13404) := join (a:=1) (n:=576) (m:=721) (z:=3418) (w:=(-16822)) s1031x0_3 s1031x3_7
private theorem p1031x0_1 : Sum (page 1031) 0 32 893519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x1_2 : Sum (page 1031) 32 32 (-720030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x0_2 : Sum (page 1031) 0 64 173489 := join (a:=0) (n:=32) (m:=32) (z:=893519) (w:=(-720030)) p1031x0_1 p1031x1_2
private theorem p1031x2_3 : Sum (page 1031) 64 32 (-920026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x3_4 : Sum (page 1031) 96 32 652557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x4_5 : Sum (page 1031) 128 32 96998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x3_5 : Sum (page 1031) 96 64 749555 := join (a:=96) (n:=32) (m:=32) (z:=652557) (w:=96998) p1031x3_4 p1031x4_5
private theorem p1031x2_5 : Sum (page 1031) 64 96 (-170471) := join (a:=64) (n:=32) (m:=64) (z:=(-920026)) (w:=749555) p1031x2_3 p1031x3_5
private theorem p1031x0_5 : Sum (page 1031) 0 160 3018 := join (a:=0) (n:=64) (m:=96) (z:=173489) (w:=(-170471)) p1031x0_2 p1031x2_5
private theorem p1031x5_6 : Sum (page 1031) 160 32 31480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x6_7 : Sum (page 1031) 192 32 (-424987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x7_8 : Sum (page 1031) 224 32 469217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x6_8 : Sum (page 1031) 192 64 44230 := join (a:=192) (n:=32) (m:=32) (z:=(-424987)) (w:=469217) p1031x6_7 p1031x7_8
private theorem p1031x5_8 : Sum (page 1031) 160 96 75710 := join (a:=160) (n:=32) (m:=64) (z:=31480) (w:=44230) p1031x5_6 p1031x6_8
private theorem p1031x8_9 : Sum (page 1031) 256 32 380784 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x9_10 : Sum (page 1031) 288 32 (-675872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x10_11 : Sum (page 1031) 320 32 (-217989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x9_11 : Sum (page 1031) 288 64 (-893861) := join (a:=288) (n:=32) (m:=32) (z:=(-675872)) (w:=(-217989)) p1031x9_10 p1031x10_11
private theorem p1031x8_11 : Sum (page 1031) 256 96 (-513077) := join (a:=256) (n:=32) (m:=64) (z:=380784) (w:=(-893861)) p1031x8_9 p1031x9_11
private theorem p1031x5_11 : Sum (page 1031) 160 192 (-437367) := join (a:=160) (n:=96) (m:=96) (z:=75710) (w:=(-513077)) p1031x5_8 p1031x8_11
private theorem p1031x0_11 : Sum (page 1031) 0 352 (-434349) := join (a:=0) (n:=160) (m:=192) (z:=3018) (w:=(-437367)) p1031x0_5 p1031x5_11
private theorem p1031x11_12 : Sum (page 1031) 352 32 406156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x12_13 : Sum (page 1031) 384 32 310587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x13_14 : Sum (page 1031) 416 32 (-9692) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x12_14 : Sum (page 1031) 384 64 300895 := join (a:=384) (n:=32) (m:=32) (z:=310587) (w:=(-9692)) p1031x12_13 p1031x13_14
private theorem p1031x11_14 : Sum (page 1031) 352 96 707051 := join (a:=352) (n:=32) (m:=64) (z:=406156) (w:=300895) p1031x11_12 p1031x12_14
private theorem p1031x14_15 : Sum (page 1031) 448 32 (-216026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x15_16 : Sum (page 1031) 480 32 (-275100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x16_17 : Sum (page 1031) 512 32 235102 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x15_17 : Sum (page 1031) 480 64 (-39998) := join (a:=480) (n:=32) (m:=32) (z:=(-275100)) (w:=235102) p1031x15_16 p1031x16_17
private theorem p1031x14_17 : Sum (page 1031) 448 96 (-256024) := join (a:=448) (n:=32) (m:=64) (z:=(-216026)) (w:=(-39998)) p1031x14_15 p1031x15_17
private theorem p1031x11_17 : Sum (page 1031) 352 192 451027 := join (a:=352) (n:=96) (m:=96) (z:=707051) (w:=(-256024)) p1031x11_14 p1031x14_17
private theorem p1031x17_18 : Sum (page 1031) 544 32 (-281942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x18_19 : Sum (page 1031) 576 32 (-5606) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x19_20 : Sum (page 1031) 608 32 471246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x18_20 : Sum (page 1031) 576 64 465640 := join (a:=576) (n:=32) (m:=32) (z:=(-5606)) (w:=471246) p1031x18_19 p1031x19_20
private theorem p1031x17_20 : Sum (page 1031) 544 96 183698 := join (a:=544) (n:=32) (m:=64) (z:=(-281942)) (w:=465640) p1031x17_18 p1031x18_20
private theorem p1031x20_21 : Sum (page 1031) 640 32 41201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x21_22 : Sum (page 1031) 672 32 (-58835) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x22_23 : Sum (page 1031) 704 26 8352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1031x21_23 : Sum (page 1031) 672 58 (-50483) := join (a:=672) (n:=32) (m:=26) (z:=(-58835)) (w:=8352) p1031x21_22 p1031x22_23
private theorem p1031x20_23 : Sum (page 1031) 640 90 (-9282) := join (a:=640) (n:=32) (m:=58) (z:=41201) (w:=(-50483)) p1031x20_21 p1031x21_23
private theorem p1031x17_23 : Sum (page 1031) 544 186 174416 := join (a:=544) (n:=96) (m:=90) (z:=183698) (w:=(-9282)) p1031x17_20 p1031x20_23
private theorem p1031x11_23 : Sum (page 1031) 352 378 625443 := join (a:=352) (n:=192) (m:=186) (z:=451027) (w:=174416) p1031x11_17 p1031x17_23
private theorem p1031x0_23 : Sum (page 1031) 0 730 191094 := join (a:=0) (n:=352) (m:=378) (z:=(-434349)) (w:=625443) p1031x0_11 p1031x11_23
private theorem r1031 : Mixed 1031 1032 := rect_one (certify (K:=1297) (blocks:=730) (s:=(-13404)) (t:=191094) (by decide +kernel) s1031x0_7 p1031x0_23 (by decide +kernel))
private theorem g1031 : Mixed 1032 1033 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s1033x0_1 : Sum (candidate 1033) 1 192 (-3525) := checked (by decide +kernel)
private theorem s1033x1_2 : Sum (candidate 1033) 193 192 5092 := checked (by decide +kernel)
private theorem s1033x2_3 : Sum (candidate 1033) 385 192 2032 := checked (by decide +kernel)
private theorem s1033x1_3 : Sum (candidate 1033) 193 384 7124 := join (a:=193) (n:=192) (m:=192) (z:=5092) (w:=2032) s1033x1_2 s1033x2_3
private theorem s1033x0_3 : Sum (candidate 1033) 1 576 3599 := join (a:=1) (n:=192) (m:=384) (z:=(-3525)) (w:=7124) s1033x0_1 s1033x1_3
private theorem s1033x3_4 : Sum (candidate 1033) 577 192 (-11755) := checked (by decide +kernel)
private theorem s1033x4_5 : Sum (candidate 1033) 769 192 17556 := checked (by decide +kernel)
private theorem s1033x3_5 : Sum (candidate 1033) 577 384 5801 := join (a:=577) (n:=192) (m:=192) (z:=(-11755)) (w:=17556) s1033x3_4 s1033x4_5
private theorem s1033x5_6 : Sum (candidate 1033) 961 192 (-19430) := checked (by decide +kernel)
private theorem s1033x6_7 : Sum (candidate 1033) 1153 143 (-3002) := checked (by decide +kernel)
private theorem s1033x5_7 : Sum (candidate 1033) 961 335 (-22432) := join (a:=961) (n:=192) (m:=143) (z:=(-19430)) (w:=(-3002)) s1033x5_6 s1033x6_7
private theorem s1033x3_7 : Sum (candidate 1033) 577 719 (-16631) := join (a:=577) (n:=384) (m:=335) (z:=5801) (w:=(-22432)) s1033x3_5 s1033x5_7
private theorem s1033x0_7 : Sum (candidate 1033) 1 1295 (-13032) := join (a:=1) (n:=576) (m:=719) (z:=3599) (w:=(-16631)) s1033x0_3 s1033x3_7
private theorem p1033x0_1 : Sum (page 1033) 0 32 891741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x1_2 : Sum (page 1033) 32 32 (-718645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x0_2 : Sum (page 1033) 0 64 173096 := join (a:=0) (n:=32) (m:=32) (z:=891741) (w:=(-718645)) p1033x0_1 p1033x1_2
private theorem p1033x2_3 : Sum (page 1033) 64 32 (-918236) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x3_4 : Sum (page 1033) 96 32 651297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x4_5 : Sum (page 1033) 128 32 96757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x3_5 : Sum (page 1033) 96 64 748054 := join (a:=96) (n:=32) (m:=32) (z:=651297) (w:=96757) p1033x3_4 p1033x4_5
private theorem p1033x2_5 : Sum (page 1033) 64 96 (-170182) := join (a:=64) (n:=32) (m:=64) (z:=(-918236)) (w:=748054) p1033x2_3 p1033x3_5
private theorem p1033x0_5 : Sum (page 1033) 0 160 2914 := join (a:=0) (n:=64) (m:=96) (z:=173096) (w:=(-170182)) p1033x0_2 p1033x2_5
private theorem p1033x5_6 : Sum (page 1033) 160 32 31325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x6_7 : Sum (page 1033) 192 32 (-424214) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x7_8 : Sum (page 1033) 224 32 468260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x6_8 : Sum (page 1033) 192 64 44046 := join (a:=192) (n:=32) (m:=32) (z:=(-424214)) (w:=468260) p1033x6_7 p1033x7_8
private theorem p1033x5_8 : Sum (page 1033) 160 96 75371 := join (a:=160) (n:=32) (m:=64) (z:=31325) (w:=44046) p1033x5_6 p1033x6_8
private theorem p1033x8_9 : Sum (page 1033) 256 32 380044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x9_10 : Sum (page 1033) 288 32 (-674479) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x10_11 : Sum (page 1033) 320 32 (-217656) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x9_11 : Sum (page 1033) 288 64 (-892135) := join (a:=288) (n:=32) (m:=32) (z:=(-674479)) (w:=(-217656)) p1033x9_10 p1033x10_11
private theorem p1033x8_11 : Sum (page 1033) 256 96 (-512091) := join (a:=256) (n:=32) (m:=64) (z:=380044) (w:=(-892135)) p1033x8_9 p1033x9_11
private theorem p1033x5_11 : Sum (page 1033) 160 192 (-436720) := join (a:=160) (n:=96) (m:=96) (z:=75371) (w:=(-512091)) p1033x5_8 p1033x8_11
private theorem p1033x0_11 : Sum (page 1033) 0 352 (-433806) := join (a:=0) (n:=160) (m:=192) (z:=2914) (w:=(-436720)) p1033x0_5 p1033x5_11
private theorem p1033x11_12 : Sum (page 1033) 352 32 405443 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x12_13 : Sum (page 1033) 384 32 309908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x13_14 : Sum (page 1033) 416 32 (-9589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x12_14 : Sum (page 1033) 384 64 300319 := join (a:=384) (n:=32) (m:=32) (z:=309908) (w:=(-9589)) p1033x12_13 p1033x13_14
private theorem p1033x11_14 : Sum (page 1033) 352 96 705762 := join (a:=352) (n:=32) (m:=64) (z:=405443) (w:=300319) p1033x11_12 p1033x12_14
private theorem p1033x14_15 : Sum (page 1033) 448 32 (-215621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x15_16 : Sum (page 1033) 480 32 (-274550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x16_17 : Sum (page 1033) 512 32 234643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x15_17 : Sum (page 1033) 480 64 (-39907) := join (a:=480) (n:=32) (m:=32) (z:=(-274550)) (w:=234643) p1033x15_16 p1033x16_17
private theorem p1033x14_17 : Sum (page 1033) 448 96 (-255528) := join (a:=448) (n:=32) (m:=64) (z:=(-215621)) (w:=(-39907)) p1033x14_15 p1033x15_17
private theorem p1033x11_17 : Sum (page 1033) 352 192 450234 := join (a:=352) (n:=96) (m:=96) (z:=705762) (w:=(-255528)) p1033x11_14 p1033x14_17
private theorem p1033x17_18 : Sum (page 1033) 544 32 (-281452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x18_19 : Sum (page 1033) 576 32 (-5552) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x19_20 : Sum (page 1033) 608 32 470279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x18_20 : Sum (page 1033) 576 64 464727 := join (a:=576) (n:=32) (m:=32) (z:=(-5552)) (w:=470279) p1033x18_19 p1033x19_20
private theorem p1033x17_20 : Sum (page 1033) 544 96 183275 := join (a:=544) (n:=32) (m:=64) (z:=(-281452)) (w:=464727) p1033x17_18 p1033x18_20
private theorem p1033x20_21 : Sum (page 1033) 640 32 41122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x21_22 : Sum (page 1033) 672 32 (-58646) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x22_23 : Sum (page 1033) 704 26 8269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1033x21_23 : Sum (page 1033) 672 58 (-50377) := join (a:=672) (n:=32) (m:=26) (z:=(-58646)) (w:=8269) p1033x21_22 p1033x22_23
private theorem p1033x20_23 : Sum (page 1033) 640 90 (-9255) := join (a:=640) (n:=32) (m:=58) (z:=41122) (w:=(-50377)) p1033x20_21 p1033x21_23
private theorem p1033x17_23 : Sum (page 1033) 544 186 174020 := join (a:=544) (n:=96) (m:=90) (z:=183275) (w:=(-9255)) p1033x17_20 p1033x20_23
private theorem p1033x11_23 : Sum (page 1033) 352 378 624254 := join (a:=352) (n:=192) (m:=186) (z:=450234) (w:=174020) p1033x11_17 p1033x17_23
private theorem p1033x0_23 : Sum (page 1033) 0 730 190448 := join (a:=0) (n:=352) (m:=378) (z:=(-433806)) (w:=624254) p1033x0_11 p1033x11_23
private theorem r1033 : Mixed 1033 1034 := rect_one (certify (K:=1295) (blocks:=730) (s:=(-13032)) (t:=190448) (by decide +kernel) s1033x0_7 p1033x0_23 (by decide +kernel))
private theorem g1033 : Mixed 1034 1039 := from_sparse (skip_interval (n:=5) (w:=0x2088101202) (by decide +kernel))
private theorem s1039x0_1 : Sum (candidate 1039) 1 192 (-4082) := checked (by decide +kernel)
private theorem s1039x1_2 : Sum (candidate 1039) 193 192 6441 := checked (by decide +kernel)
private theorem s1039x2_3 : Sum (candidate 1039) 385 192 1734 := checked (by decide +kernel)
private theorem s1039x1_3 : Sum (candidate 1039) 193 384 8175 := join (a:=193) (n:=192) (m:=192) (z:=6441) (w:=1734) s1039x1_2 s1039x2_3
private theorem s1039x0_3 : Sum (candidate 1039) 1 576 4093 := join (a:=1) (n:=192) (m:=384) (z:=(-4082)) (w:=8175) s1039x0_1 s1039x1_3
private theorem s1039x3_4 : Sum (candidate 1039) 577 192 (-12039) := checked (by decide +kernel)
private theorem s1039x4_5 : Sum (candidate 1039) 769 192 18618 := checked (by decide +kernel)
private theorem s1039x3_5 : Sum (candidate 1039) 577 384 6579 := join (a:=577) (n:=192) (m:=192) (z:=(-12039)) (w:=18618) s1039x3_4 s1039x4_5
private theorem s1039x5_6 : Sum (candidate 1039) 961 192 (-21535) := checked (by decide +kernel)
private theorem s1039x6_7 : Sum (candidate 1039) 1153 139 (-1685) := checked (by decide +kernel)
private theorem s1039x5_7 : Sum (candidate 1039) 961 331 (-23220) := join (a:=961) (n:=192) (m:=139) (z:=(-21535)) (w:=(-1685)) s1039x5_6 s1039x6_7
private theorem s1039x3_7 : Sum (candidate 1039) 577 715 (-16641) := join (a:=577) (n:=384) (m:=331) (z:=6579) (w:=(-23220)) s1039x3_5 s1039x5_7
private theorem s1039x0_7 : Sum (candidate 1039) 1 1291 (-12548) := join (a:=1) (n:=576) (m:=715) (z:=4093) (w:=(-16641)) s1039x0_3 s1039x3_7
private theorem p1039x0_1 : Sum (page 1039) 0 32 886661 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x1_2 : Sum (page 1039) 32 32 (-714464) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x0_2 : Sum (page 1039) 0 64 172197 := join (a:=0) (n:=32) (m:=32) (z:=886661) (w:=(-714464)) p1039x0_1 p1039x1_2
private theorem p1039x2_3 : Sum (page 1039) 64 32 (-913012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x3_4 : Sum (page 1039) 96 32 647482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x4_5 : Sum (page 1039) 128 32 96265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x3_5 : Sum (page 1039) 96 64 743747 := join (a:=96) (n:=32) (m:=32) (z:=647482) (w:=96265) p1039x3_4 p1039x4_5
private theorem p1039x2_5 : Sum (page 1039) 64 96 (-169265) := join (a:=64) (n:=32) (m:=64) (z:=(-913012)) (w:=743747) p1039x2_3 p1039x3_5
private theorem p1039x0_5 : Sum (page 1039) 0 160 2932 := join (a:=0) (n:=64) (m:=96) (z:=172197) (w:=(-169265)) p1039x0_2 p1039x2_5
private theorem p1039x5_6 : Sum (page 1039) 160 32 31233 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x6_7 : Sum (page 1039) 192 32 (-421722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x7_8 : Sum (page 1039) 224 32 465527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x6_8 : Sum (page 1039) 192 64 43805 := join (a:=192) (n:=32) (m:=32) (z:=(-421722)) (w:=465527) p1039x6_7 p1039x7_8
private theorem p1039x5_8 : Sum (page 1039) 160 96 75038 := join (a:=160) (n:=32) (m:=64) (z:=31233) (w:=43805) p1039x5_6 p1039x6_8
private theorem p1039x8_9 : Sum (page 1039) 256 32 377845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x9_10 : Sum (page 1039) 288 32 (-670693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x10_11 : Sum (page 1039) 320 32 (-216374) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x9_11 : Sum (page 1039) 288 64 (-887067) := join (a:=288) (n:=32) (m:=32) (z:=(-670693)) (w:=(-216374)) p1039x9_10 p1039x10_11
private theorem p1039x8_11 : Sum (page 1039) 256 96 (-509222) := join (a:=256) (n:=32) (m:=64) (z:=377845) (w:=(-887067)) p1039x8_9 p1039x9_11
private theorem p1039x5_11 : Sum (page 1039) 160 192 (-434184) := join (a:=160) (n:=96) (m:=96) (z:=75038) (w:=(-509222)) p1039x5_8 p1039x8_11
private theorem p1039x0_11 : Sum (page 1039) 0 352 (-431252) := join (a:=0) (n:=160) (m:=192) (z:=2932) (w:=(-434184)) p1039x0_5 p1039x5_11
private theorem p1039x11_12 : Sum (page 1039) 352 32 403096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x12_13 : Sum (page 1039) 384 32 308153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x13_14 : Sum (page 1039) 416 32 (-9569) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x12_14 : Sum (page 1039) 384 64 298584 := join (a:=384) (n:=32) (m:=32) (z:=308153) (w:=(-9569)) p1039x12_13 p1039x13_14
private theorem p1039x11_14 : Sum (page 1039) 352 96 701680 := join (a:=352) (n:=32) (m:=64) (z:=403096) (w:=298584) p1039x11_12 p1039x12_14
private theorem p1039x14_15 : Sum (page 1039) 448 32 (-214290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x15_16 : Sum (page 1039) 480 32 (-272993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x16_17 : Sum (page 1039) 512 32 233300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x15_17 : Sum (page 1039) 480 64 (-39693) := join (a:=480) (n:=32) (m:=32) (z:=(-272993)) (w:=233300) p1039x15_16 p1039x16_17
private theorem p1039x14_17 : Sum (page 1039) 448 96 (-253983) := join (a:=448) (n:=32) (m:=64) (z:=(-214290)) (w:=(-39693)) p1039x14_15 p1039x15_17
private theorem p1039x11_17 : Sum (page 1039) 352 192 447697 := join (a:=352) (n:=96) (m:=96) (z:=701680) (w:=(-253983)) p1039x11_14 p1039x14_17
private theorem p1039x17_18 : Sum (page 1039) 544 32 (-279883) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x18_19 : Sum (page 1039) 576 32 (-5561) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x19_20 : Sum (page 1039) 608 32 467583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x18_20 : Sum (page 1039) 576 64 462022 := join (a:=576) (n:=32) (m:=32) (z:=(-5561)) (w:=467583) p1039x18_19 p1039x19_20
private theorem p1039x17_20 : Sum (page 1039) 544 96 182139 := join (a:=544) (n:=32) (m:=64) (z:=(-279883)) (w:=462022) p1039x17_18 p1039x18_20
private theorem p1039x20_21 : Sum (page 1039) 640 32 40843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x21_22 : Sum (page 1039) 672 32 (-58345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x22_23 : Sum (page 1039) 704 24 (-40724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1039x21_23 : Sum (page 1039) 672 56 (-99069) := join (a:=672) (n:=32) (m:=24) (z:=(-58345)) (w:=(-40724)) p1039x21_22 p1039x22_23
private theorem p1039x20_23 : Sum (page 1039) 640 88 (-58226) := join (a:=640) (n:=32) (m:=56) (z:=40843) (w:=(-99069)) p1039x20_21 p1039x21_23
private theorem p1039x17_23 : Sum (page 1039) 544 184 123913 := join (a:=544) (n:=96) (m:=88) (z:=182139) (w:=(-58226)) p1039x17_20 p1039x20_23
private theorem p1039x11_23 : Sum (page 1039) 352 376 571610 := join (a:=352) (n:=192) (m:=184) (z:=447697) (w:=123913) p1039x11_17 p1039x17_23
private theorem p1039x0_23 : Sum (page 1039) 0 728 140358 := join (a:=0) (n:=352) (m:=376) (z:=(-431252)) (w:=571610) p1039x0_11 p1039x11_23
private theorem r1039 : Mixed 1039 1040 := rect_one (certify (K:=1291) (blocks:=728) (s:=(-12548)) (t:=140358) (by decide +kernel) s1039x0_7 p1039x0_23 (by decide +kernel))
private theorem g1039 : Mixed 1040 1049 := from_sparse (skip_interval (n:=9) (w:=0x8018080a04038080610) (by decide +kernel))
private theorem s1049x0_1 : Sum (candidate 1049) 1 192 (-5657) := checked (by decide +kernel)
private theorem s1049x1_2 : Sum (candidate 1049) 193 192 8577 := checked (by decide +kernel)
private theorem s1049x2_3 : Sum (candidate 1049) 385 192 1727 := checked (by decide +kernel)
private theorem s1049x1_3 : Sum (candidate 1049) 193 384 10304 := join (a:=193) (n:=192) (m:=192) (z:=8577) (w:=1727) s1049x1_2 s1049x2_3
private theorem s1049x0_3 : Sum (candidate 1049) 1 576 4647 := join (a:=1) (n:=192) (m:=384) (z:=(-5657)) (w:=10304) s1049x0_1 s1049x1_3
private theorem s1049x3_4 : Sum (candidate 1049) 577 192 (-12902) := checked (by decide +kernel)
private theorem s1049x4_5 : Sum (candidate 1049) 769 192 20808 := checked (by decide +kernel)
private theorem s1049x3_5 : Sum (candidate 1049) 577 384 7906 := join (a:=577) (n:=192) (m:=192) (z:=(-12902)) (w:=20808) s1049x3_4 s1049x4_5
private theorem s1049x5_6 : Sum (candidate 1049) 961 192 (-25529) := checked (by decide +kernel)
private theorem s1049x6_7 : Sum (candidate 1049) 1153 133 608 := checked (by decide +kernel)
private theorem s1049x5_7 : Sum (candidate 1049) 961 325 (-24921) := join (a:=961) (n:=192) (m:=133) (z:=(-25529)) (w:=608) s1049x5_6 s1049x6_7
private theorem s1049x3_7 : Sum (candidate 1049) 577 709 (-17015) := join (a:=577) (n:=384) (m:=325) (z:=7906) (w:=(-24921)) s1049x3_5 s1049x5_7
private theorem s1049x0_7 : Sum (candidate 1049) 1 1285 (-12368) := join (a:=1) (n:=576) (m:=709) (z:=4647) (w:=(-17015)) s1049x0_3 s1049x3_7
private theorem p1049x0_1 : Sum (page 1049) 0 32 878226 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x1_2 : Sum (page 1049) 32 32 (-707653) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x0_2 : Sum (page 1049) 0 64 170573 := join (a:=0) (n:=32) (m:=32) (z:=878226) (w:=(-707653)) p1049x0_1 p1049x1_2
private theorem p1049x2_3 : Sum (page 1049) 64 32 (-904233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x3_4 : Sum (page 1049) 96 32 641321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x4_5 : Sum (page 1049) 128 32 95287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x3_5 : Sum (page 1049) 96 64 736608 := join (a:=96) (n:=32) (m:=32) (z:=641321) (w:=95287) p1049x3_4 p1049x4_5
private theorem p1049x2_5 : Sum (page 1049) 64 96 (-167625) := join (a:=64) (n:=32) (m:=64) (z:=(-904233)) (w:=736608) p1049x2_3 p1049x3_5
private theorem p1049x0_5 : Sum (page 1049) 0 160 2948 := join (a:=0) (n:=64) (m:=96) (z:=170573) (w:=(-167625)) p1049x0_2 p1049x2_5
private theorem p1049x5_6 : Sum (page 1049) 160 32 30817 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x6_7 : Sum (page 1049) 192 32 (-417707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x7_8 : Sum (page 1049) 224 32 461214 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x6_8 : Sum (page 1049) 192 64 43507 := join (a:=192) (n:=32) (m:=32) (z:=(-417707)) (w:=461214) p1049x6_7 p1049x7_8
private theorem p1049x5_8 : Sum (page 1049) 160 96 74324 := join (a:=160) (n:=32) (m:=64) (z:=30817) (w:=43507) p1049x5_6 p1049x6_8
private theorem p1049x8_9 : Sum (page 1049) 256 32 374215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x9_10 : Sum (page 1049) 288 32 (-664315) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x10_11 : Sum (page 1049) 320 32 (-214264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x9_11 : Sum (page 1049) 288 64 (-878579) := join (a:=288) (n:=32) (m:=32) (z:=(-664315)) (w:=(-214264)) p1049x9_10 p1049x10_11
private theorem p1049x8_11 : Sum (page 1049) 256 96 (-504364) := join (a:=256) (n:=32) (m:=64) (z:=374215) (w:=(-878579)) p1049x8_9 p1049x9_11
private theorem p1049x5_11 : Sum (page 1049) 160 192 (-430040) := join (a:=160) (n:=96) (m:=96) (z:=74324) (w:=(-504364)) p1049x5_8 p1049x8_11
private theorem p1049x0_11 : Sum (page 1049) 0 352 (-427092) := join (a:=0) (n:=160) (m:=192) (z:=2948) (w:=(-430040)) p1049x0_5 p1049x5_11
private theorem p1049x11_12 : Sum (page 1049) 352 32 399311 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x12_13 : Sum (page 1049) 384 32 305173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x13_14 : Sum (page 1049) 416 32 (-9484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x12_14 : Sum (page 1049) 384 64 295689 := join (a:=384) (n:=32) (m:=32) (z:=305173) (w:=(-9484)) p1049x12_13 p1049x13_14
private theorem p1049x11_14 : Sum (page 1049) 352 96 695000 := join (a:=352) (n:=32) (m:=64) (z:=399311) (w:=295689) p1049x11_12 p1049x12_14
private theorem p1049x14_15 : Sum (page 1049) 448 32 (-212279) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x15_16 : Sum (page 1049) 480 32 (-270356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x16_17 : Sum (page 1049) 512 32 231118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x15_17 : Sum (page 1049) 480 64 (-39238) := join (a:=480) (n:=32) (m:=32) (z:=(-270356)) (w:=231118) p1049x15_16 p1049x16_17
private theorem p1049x14_17 : Sum (page 1049) 448 96 (-251517) := join (a:=448) (n:=32) (m:=64) (z:=(-212279)) (w:=(-39238)) p1049x14_15 p1049x15_17
private theorem p1049x11_17 : Sum (page 1049) 352 192 443483 := join (a:=352) (n:=96) (m:=96) (z:=695000) (w:=(-251517)) p1049x11_14 p1049x14_17
private theorem p1049x17_18 : Sum (page 1049) 544 32 (-277155) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x18_19 : Sum (page 1049) 576 32 (-5454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x19_20 : Sum (page 1049) 608 32 463038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x18_20 : Sum (page 1049) 576 64 457584 := join (a:=576) (n:=32) (m:=32) (z:=(-5454)) (w:=463038) p1049x18_19 p1049x19_20
private theorem p1049x17_20 : Sum (page 1049) 544 96 180429 := join (a:=544) (n:=32) (m:=64) (z:=(-277155)) (w:=457584) p1049x17_18 p1049x18_20
private theorem p1049x20_21 : Sum (page 1049) 640 32 40481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x21_22 : Sum (page 1049) 672 32 (-57812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x22_23 : Sum (page 1049) 704 20 (-111865) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1049x21_23 : Sum (page 1049) 672 52 (-169677) := join (a:=672) (n:=32) (m:=20) (z:=(-57812)) (w:=(-111865)) p1049x21_22 p1049x22_23
private theorem p1049x20_23 : Sum (page 1049) 640 84 (-129196) := join (a:=640) (n:=32) (m:=52) (z:=40481) (w:=(-169677)) p1049x20_21 p1049x21_23
private theorem p1049x17_23 : Sum (page 1049) 544 180 51233 := join (a:=544) (n:=96) (m:=84) (z:=180429) (w:=(-129196)) p1049x17_20 p1049x20_23
private theorem p1049x11_23 : Sum (page 1049) 352 372 494716 := join (a:=352) (n:=192) (m:=180) (z:=443483) (w:=51233) p1049x11_17 p1049x17_23
private theorem p1049x0_23 : Sum (page 1049) 0 724 67624 := join (a:=0) (n:=352) (m:=372) (z:=(-427092)) (w:=494716) p1049x0_11 p1049x11_23
private theorem r1049 : Mixed 1049 1050 := rect_one (certify (K:=1285) (blocks:=724) (s:=(-12368)) (t:=67624) (by decide +kernel) s1049x0_7 p1049x0_23 (by decide +kernel))
private theorem g1049 : Mixed 1050 1051 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s1051x0_1 : Sum (candidate 1051) 1 192 (-6036) := checked (by decide +kernel)
private theorem s1051x1_2 : Sum (candidate 1051) 193 192 9570 := checked (by decide +kernel)
private theorem s1051x2_3 : Sum (candidate 1051) 385 192 1942 := checked (by decide +kernel)
private theorem s1051x1_3 : Sum (candidate 1051) 193 384 11512 := join (a:=193) (n:=192) (m:=192) (z:=9570) (w:=1942) s1051x1_2 s1051x2_3
private theorem s1051x0_3 : Sum (candidate 1051) 1 576 5476 := join (a:=1) (n:=192) (m:=384) (z:=(-6036)) (w:=11512) s1051x0_1 s1051x1_3
private theorem s1051x3_4 : Sum (candidate 1051) 577 192 (-13008) := checked (by decide +kernel)
private theorem s1051x4_5 : Sum (candidate 1051) 769 192 20800 := checked (by decide +kernel)
private theorem s1051x3_5 : Sum (candidate 1051) 577 384 7792 := join (a:=577) (n:=192) (m:=192) (z:=(-13008)) (w:=20800) s1051x3_4 s1051x4_5
private theorem s1051x5_6 : Sum (candidate 1051) 961 192 (-26495) := checked (by decide +kernel)
private theorem s1051x6_7 : Sum (candidate 1051) 1153 133 1221 := checked (by decide +kernel)
private theorem s1051x5_7 : Sum (candidate 1051) 961 325 (-25274) := join (a:=961) (n:=192) (m:=133) (z:=(-26495)) (w:=1221) s1051x5_6 s1051x6_7
private theorem s1051x3_7 : Sum (candidate 1051) 577 709 (-17482) := join (a:=577) (n:=384) (m:=325) (z:=7792) (w:=(-25274)) s1051x3_5 s1051x5_7
private theorem s1051x0_7 : Sum (candidate 1051) 1 1285 (-12006) := join (a:=1) (n:=576) (m:=709) (z:=5476) (w:=(-17482)) s1051x0_3 s1051x3_7
private theorem p1051x0_1 : Sum (page 1051) 0 32 876483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x1_2 : Sum (page 1051) 32 32 (-706340) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x0_2 : Sum (page 1051) 0 64 170143 := join (a:=0) (n:=32) (m:=32) (z:=876483) (w:=(-706340)) p1051x0_1 p1051x1_2
private theorem p1051x2_3 : Sum (page 1051) 64 32 (-902393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x3_4 : Sum (page 1051) 96 32 640142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x4_5 : Sum (page 1051) 128 32 95109 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x3_5 : Sum (page 1051) 96 64 735251 := join (a:=96) (n:=32) (m:=32) (z:=640142) (w:=95109) p1051x3_4 p1051x4_5
private theorem p1051x2_5 : Sum (page 1051) 64 96 (-167142) := join (a:=64) (n:=32) (m:=64) (z:=(-902393)) (w:=735251) p1051x2_3 p1051x3_5
private theorem p1051x0_5 : Sum (page 1051) 0 160 3001 := join (a:=0) (n:=64) (m:=96) (z:=170143) (w:=(-167142)) p1051x0_2 p1051x2_5
private theorem p1051x5_6 : Sum (page 1051) 160 32 30783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x6_7 : Sum (page 1051) 192 32 (-416894) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x7_8 : Sum (page 1051) 224 32 460212 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x6_8 : Sum (page 1051) 192 64 43318 := join (a:=192) (n:=32) (m:=32) (z:=(-416894)) (w:=460212) p1051x6_7 p1051x7_8
private theorem p1051x5_8 : Sum (page 1051) 160 96 74101 := join (a:=160) (n:=32) (m:=64) (z:=30783) (w:=43318) p1051x5_6 p1051x6_8
private theorem p1051x8_9 : Sum (page 1051) 256 32 373535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x9_10 : Sum (page 1051) 288 32 (-663030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x10_11 : Sum (page 1051) 320 32 (-213858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x9_11 : Sum (page 1051) 288 64 (-876888) := join (a:=288) (n:=32) (m:=32) (z:=(-663030)) (w:=(-213858)) p1051x9_10 p1051x10_11
private theorem p1051x8_11 : Sum (page 1051) 256 96 (-503353) := join (a:=256) (n:=32) (m:=64) (z:=373535) (w:=(-876888)) p1051x8_9 p1051x9_11
private theorem p1051x5_11 : Sum (page 1051) 160 192 (-429252) := join (a:=160) (n:=96) (m:=96) (z:=74101) (w:=(-503353)) p1051x5_8 p1051x8_11
private theorem p1051x0_11 : Sum (page 1051) 0 352 (-426251) := join (a:=0) (n:=160) (m:=192) (z:=3001) (w:=(-429252)) p1051x0_5 p1051x5_11
private theorem p1051x11_12 : Sum (page 1051) 352 32 398493 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x12_13 : Sum (page 1051) 384 32 304664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x13_14 : Sum (page 1051) 416 32 (-9463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x12_14 : Sum (page 1051) 384 64 295201 := join (a:=384) (n:=32) (m:=32) (z:=304664) (w:=(-9463)) p1051x12_13 p1051x13_14
private theorem p1051x11_14 : Sum (page 1051) 352 96 693694 := join (a:=352) (n:=32) (m:=64) (z:=398493) (w:=295201) p1051x11_12 p1051x12_14
private theorem p1051x14_15 : Sum (page 1051) 448 32 (-211880) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x15_16 : Sum (page 1051) 480 32 (-269924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x16_17 : Sum (page 1051) 512 32 230598 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x15_17 : Sum (page 1051) 480 64 (-39326) := join (a:=480) (n:=32) (m:=32) (z:=(-269924)) (w:=230598) p1051x15_16 p1051x16_17
private theorem p1051x14_17 : Sum (page 1051) 448 96 (-251206) := join (a:=448) (n:=32) (m:=64) (z:=(-211880)) (w:=(-39326)) p1051x14_15 p1051x15_17
private theorem p1051x11_17 : Sum (page 1051) 352 192 442488 := join (a:=352) (n:=96) (m:=96) (z:=693694) (w:=(-251206)) p1051x11_14 p1051x14_17
private theorem p1051x17_18 : Sum (page 1051) 544 32 (-276665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x18_19 : Sum (page 1051) 576 32 (-5463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x19_20 : Sum (page 1051) 608 32 462165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x18_20 : Sum (page 1051) 576 64 456702 := join (a:=576) (n:=32) (m:=32) (z:=(-5463)) (w:=462165) p1051x18_19 p1051x19_20
private theorem p1051x17_20 : Sum (page 1051) 544 96 180037 := join (a:=544) (n:=32) (m:=64) (z:=(-276665)) (w:=456702) p1051x17_18 p1051x18_20
private theorem p1051x20_21 : Sum (page 1051) 640 32 40324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x21_22 : Sum (page 1051) 672 32 (-57639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x22_23 : Sum (page 1051) 704 19 (-106557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1051x21_23 : Sum (page 1051) 672 51 (-164196) := join (a:=672) (n:=32) (m:=19) (z:=(-57639)) (w:=(-106557)) p1051x21_22 p1051x22_23
private theorem p1051x20_23 : Sum (page 1051) 640 83 (-123872) := join (a:=640) (n:=32) (m:=51) (z:=40324) (w:=(-164196)) p1051x20_21 p1051x21_23
private theorem p1051x17_23 : Sum (page 1051) 544 179 56165 := join (a:=544) (n:=96) (m:=83) (z:=180037) (w:=(-123872)) p1051x17_20 p1051x20_23
private theorem p1051x11_23 : Sum (page 1051) 352 371 498653 := join (a:=352) (n:=192) (m:=179) (z:=442488) (w:=56165) p1051x11_17 p1051x17_23
private theorem p1051x0_23 : Sum (page 1051) 0 723 72402 := join (a:=0) (n:=352) (m:=371) (z:=(-426251)) (w:=498653) p1051x0_11 p1051x11_23
private theorem r1051 : Mixed 1051 1052 := rect_one (certify (K:=1285) (blocks:=723) (s:=(-12006)) (t:=72402) (by decide +kernel) s1051x0_7 p1051x0_23 (by decide +kernel))
private theorem g1051 : Mixed 1052 1061 := from_sparse (skip_interval (n:=9) (w:=0x4018080e20028081a04) (by decide +kernel))
private theorem s1061x0_1 : Sum (candidate 1061) 1 192 (-5954) := checked (by decide +kernel)
private theorem s1061x1_2 : Sum (candidate 1061) 193 192 10636 := checked (by decide +kernel)
private theorem s1061x2_3 : Sum (candidate 1061) 385 192 1074 := checked (by decide +kernel)
private theorem s1061x1_3 : Sum (candidate 1061) 193 384 11710 := join (a:=193) (n:=192) (m:=192) (z:=10636) (w:=1074) s1061x1_2 s1061x2_3
private theorem s1061x0_3 : Sum (candidate 1061) 1 576 5756 := join (a:=1) (n:=192) (m:=384) (z:=(-5954)) (w:=11710) s1061x0_1 s1061x1_3
private theorem s1061x3_4 : Sum (candidate 1061) 577 192 (-13885) := checked (by decide +kernel)
private theorem s1061x4_5 : Sum (candidate 1061) 769 192 22476 := checked (by decide +kernel)
private theorem s1061x3_5 : Sum (candidate 1061) 577 384 8591 := join (a:=577) (n:=192) (m:=192) (z:=(-13885)) (w:=22476) s1061x3_4 s1061x4_5
private theorem s1061x5_6 : Sum (candidate 1061) 961 192 (-29228) := checked (by decide +kernel)
private theorem s1061x6_7 : Sum (candidate 1061) 1153 126 3132 := checked (by decide +kernel)
private theorem s1061x5_7 : Sum (candidate 1061) 961 318 (-26096) := join (a:=961) (n:=192) (m:=126) (z:=(-29228)) (w:=3132) s1061x5_6 s1061x6_7
private theorem s1061x3_7 : Sum (candidate 1061) 577 702 (-17505) := join (a:=577) (n:=384) (m:=318) (z:=8591) (w:=(-26096)) s1061x3_5 s1061x5_7
private theorem s1061x0_7 : Sum (candidate 1061) 1 1278 (-11749) := join (a:=1) (n:=576) (m:=702) (z:=5756) (w:=(-17505)) s1061x0_3 s1061x3_7
private theorem p1061x0_1 : Sum (page 1061) 0 32 868249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x1_2 : Sum (page 1061) 32 32 (-699671) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x0_2 : Sum (page 1061) 0 64 168578 := join (a:=0) (n:=32) (m:=32) (z:=868249) (w:=(-699671)) p1061x0_1 p1061x1_2
private theorem p1061x2_3 : Sum (page 1061) 64 32 (-894027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x3_4 : Sum (page 1061) 96 32 634118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x4_5 : Sum (page 1061) 128 32 94224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x3_5 : Sum (page 1061) 96 64 728342 := join (a:=96) (n:=32) (m:=32) (z:=634118) (w:=94224) p1061x3_4 p1061x4_5
private theorem p1061x2_5 : Sum (page 1061) 64 96 (-165685) := join (a:=64) (n:=32) (m:=64) (z:=(-894027)) (w:=728342) p1061x2_3 p1061x3_5
private theorem p1061x0_5 : Sum (page 1061) 0 160 2893 := join (a:=0) (n:=64) (m:=96) (z:=168578) (w:=(-165685)) p1061x0_2 p1061x2_5
private theorem p1061x5_6 : Sum (page 1061) 160 32 30475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x6_7 : Sum (page 1061) 192 32 (-413081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x7_8 : Sum (page 1061) 224 32 455873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x6_8 : Sum (page 1061) 192 64 42792 := join (a:=192) (n:=32) (m:=32) (z:=(-413081)) (w:=455873) p1061x6_7 p1061x7_8
private theorem p1061x5_8 : Sum (page 1061) 160 96 73267 := join (a:=160) (n:=32) (m:=64) (z:=30475) (w:=42792) p1061x5_6 p1061x6_8
private theorem p1061x8_9 : Sum (page 1061) 256 32 369975 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x9_10 : Sum (page 1061) 288 32 (-656831) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x10_11 : Sum (page 1061) 320 32 (-211830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x9_11 : Sum (page 1061) 288 64 (-868661) := join (a:=288) (n:=32) (m:=32) (z:=(-656831)) (w:=(-211830)) p1061x9_10 p1061x10_11
private theorem p1061x8_11 : Sum (page 1061) 256 96 (-498686) := join (a:=256) (n:=32) (m:=64) (z:=369975) (w:=(-868661)) p1061x8_9 p1061x9_11
private theorem p1061x5_11 : Sum (page 1061) 160 192 (-425419) := join (a:=160) (n:=96) (m:=96) (z:=73267) (w:=(-498686)) p1061x5_8 p1061x8_11
private theorem p1061x0_11 : Sum (page 1061) 0 352 (-422526) := join (a:=0) (n:=160) (m:=192) (z:=2893) (w:=(-425419)) p1061x0_5 p1061x5_11
private theorem p1061x11_12 : Sum (page 1061) 352 32 394672 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x12_13 : Sum (page 1061) 384 32 301819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x13_14 : Sum (page 1061) 416 32 (-9348) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x12_14 : Sum (page 1061) 384 64 292471 := join (a:=384) (n:=32) (m:=32) (z:=301819) (w:=(-9348)) p1061x12_13 p1061x13_14
private theorem p1061x11_14 : Sum (page 1061) 352 96 687143 := join (a:=352) (n:=32) (m:=64) (z:=394672) (w:=292471) p1061x11_12 p1061x12_14
private theorem p1061x14_15 : Sum (page 1061) 448 32 (-209860) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x15_16 : Sum (page 1061) 480 32 (-267270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x16_17 : Sum (page 1061) 512 32 228494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x15_17 : Sum (page 1061) 480 64 (-38776) := join (a:=480) (n:=32) (m:=32) (z:=(-267270)) (w:=228494) p1061x15_16 p1061x16_17
private theorem p1061x14_17 : Sum (page 1061) 448 96 (-248636) := join (a:=448) (n:=32) (m:=64) (z:=(-209860)) (w:=(-38776)) p1061x14_15 p1061x15_17
private theorem p1061x11_17 : Sum (page 1061) 352 192 438507 := join (a:=352) (n:=96) (m:=96) (z:=687143) (w:=(-248636)) p1061x11_14 p1061x14_17
private theorem p1061x17_18 : Sum (page 1061) 544 32 (-274062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x18_19 : Sum (page 1061) 576 32 (-5375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x19_20 : Sum (page 1061) 608 32 457881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x18_20 : Sum (page 1061) 576 64 452506 := join (a:=576) (n:=32) (m:=32) (z:=(-5375)) (w:=457881) p1061x18_19 p1061x19_20
private theorem p1061x17_20 : Sum (page 1061) 544 96 178444 := join (a:=544) (n:=32) (m:=64) (z:=(-274062)) (w:=452506) p1061x17_18 p1061x18_20
private theorem p1061x20_21 : Sum (page 1061) 640 32 40019 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x21_22 : Sum (page 1061) 672 32 (-57118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x22_23 : Sum (page 1061) 704 16 (-54390) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1061x21_23 : Sum (page 1061) 672 48 (-111508) := join (a:=672) (n:=32) (m:=16) (z:=(-57118)) (w:=(-54390)) p1061x21_22 p1061x22_23
private theorem p1061x20_23 : Sum (page 1061) 640 80 (-71489) := join (a:=640) (n:=32) (m:=48) (z:=40019) (w:=(-111508)) p1061x20_21 p1061x21_23
private theorem p1061x17_23 : Sum (page 1061) 544 176 106955 := join (a:=544) (n:=96) (m:=80) (z:=178444) (w:=(-71489)) p1061x17_20 p1061x20_23
private theorem p1061x11_23 : Sum (page 1061) 352 368 545462 := join (a:=352) (n:=192) (m:=176) (z:=438507) (w:=106955) p1061x11_17 p1061x17_23
private theorem p1061x0_23 : Sum (page 1061) 0 720 122936 := join (a:=0) (n:=352) (m:=368) (z:=(-422526)) (w:=545462) p1061x0_11 p1061x11_23
private theorem r1061 : Mixed 1061 1062 := rect_one (certify (K:=1278) (blocks:=720) (s:=(-11749)) (t:=122936) (by decide +kernel) s1061x0_7 p1061x0_23 (by decide +kernel))
private theorem g1061 : Mixed 1062 1063 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s1063x0_1 : Sum (candidate 1063) 1 192 (-6771) := checked (by decide +kernel)
private theorem s1063x1_2 : Sum (candidate 1063) 193 192 11659 := checked (by decide +kernel)
private theorem s1063x2_3 : Sum (candidate 1063) 385 192 1131 := checked (by decide +kernel)
private theorem s1063x1_3 : Sum (candidate 1063) 193 384 12790 := join (a:=193) (n:=192) (m:=192) (z:=11659) (w:=1131) s1063x1_2 s1063x2_3
private theorem s1063x0_3 : Sum (candidate 1063) 1 576 6019 := join (a:=1) (n:=192) (m:=384) (z:=(-6771)) (w:=12790) s1063x0_1 s1063x1_3
private theorem s1063x3_4 : Sum (candidate 1063) 577 192 (-14006) := checked (by decide +kernel)
private theorem s1063x4_5 : Sum (candidate 1063) 769 192 22657 := checked (by decide +kernel)
private theorem s1063x3_5 : Sum (candidate 1063) 577 384 8651 := join (a:=577) (n:=192) (m:=192) (z:=(-14006)) (w:=22657) s1063x3_4 s1063x4_5
private theorem s1063x5_6 : Sum (candidate 1063) 961 192 (-29618) := checked (by decide +kernel)
private theorem s1063x6_7 : Sum (candidate 1063) 1153 125 3333 := checked (by decide +kernel)
private theorem s1063x5_7 : Sum (candidate 1063) 961 317 (-26285) := join (a:=961) (n:=192) (m:=125) (z:=(-29618)) (w:=3333) s1063x5_6 s1063x6_7
private theorem s1063x3_7 : Sum (candidate 1063) 577 701 (-17634) := join (a:=577) (n:=384) (m:=317) (z:=8651) (w:=(-26285)) s1063x3_5 s1063x5_7
private theorem s1063x0_7 : Sum (candidate 1063) 1 1277 (-11615) := join (a:=1) (n:=576) (m:=701) (z:=6019) (w:=(-17634)) s1063x0_3 s1063x3_7
private theorem p1063x0_1 : Sum (page 1063) 0 32 866607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x1_2 : Sum (page 1063) 32 32 (-698370) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x0_2 : Sum (page 1063) 0 64 168237 := join (a:=0) (n:=32) (m:=32) (z:=866607) (w:=(-698370)) p1063x0_1 p1063x1_2
private theorem p1063x2_3 : Sum (page 1063) 64 32 (-892360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x3_4 : Sum (page 1063) 96 32 632958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x4_5 : Sum (page 1063) 128 32 94039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x3_5 : Sum (page 1063) 96 64 726997 := join (a:=96) (n:=32) (m:=32) (z:=632958) (w:=94039) p1063x3_4 p1063x4_5
private theorem p1063x2_5 : Sum (page 1063) 64 96 (-165363) := join (a:=64) (n:=32) (m:=64) (z:=(-892360)) (w:=726997) p1063x2_3 p1063x3_5
private theorem p1063x0_5 : Sum (page 1063) 0 160 2874 := join (a:=0) (n:=64) (m:=96) (z:=168237) (w:=(-165363)) p1063x0_2 p1063x2_5
private theorem p1063x5_6 : Sum (page 1063) 160 32 30505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x6_7 : Sum (page 1063) 192 32 (-412223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x7_8 : Sum (page 1063) 224 32 455006 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x6_8 : Sum (page 1063) 192 64 42783 := join (a:=192) (n:=32) (m:=32) (z:=(-412223)) (w:=455006) p1063x6_7 p1063x7_8
private theorem p1063x5_8 : Sum (page 1063) 160 96 73288 := join (a:=160) (n:=32) (m:=64) (z:=30505) (w:=42783) p1063x5_6 p1063x6_8
private theorem p1063x8_9 : Sum (page 1063) 256 32 369235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x9_10 : Sum (page 1063) 288 32 (-655463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x10_11 : Sum (page 1063) 320 32 (-211481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x9_11 : Sum (page 1063) 288 64 (-866944) := join (a:=288) (n:=32) (m:=32) (z:=(-655463)) (w:=(-211481)) p1063x9_10 p1063x10_11
private theorem p1063x8_11 : Sum (page 1063) 256 96 (-497709) := join (a:=256) (n:=32) (m:=64) (z:=369235) (w:=(-866944)) p1063x8_9 p1063x9_11
private theorem p1063x5_11 : Sum (page 1063) 160 192 (-424421) := join (a:=160) (n:=96) (m:=96) (z:=73288) (w:=(-497709)) p1063x5_8 p1063x8_11
private theorem p1063x0_11 : Sum (page 1063) 0 352 (-421547) := join (a:=0) (n:=160) (m:=192) (z:=2874) (w:=(-424421)) p1063x0_5 p1063x5_11
private theorem p1063x11_12 : Sum (page 1063) 352 32 393967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x12_13 : Sum (page 1063) 384 32 301198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x13_14 : Sum (page 1063) 416 32 (-9402) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x12_14 : Sum (page 1063) 384 64 291796 := join (a:=384) (n:=32) (m:=32) (z:=301198) (w:=(-9402)) p1063x12_13 p1063x13_14
private theorem p1063x11_14 : Sum (page 1063) 352 96 685763 := join (a:=352) (n:=32) (m:=64) (z:=393967) (w:=291796) p1063x11_12 p1063x12_14
private theorem p1063x14_15 : Sum (page 1063) 448 32 (-209486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x15_16 : Sum (page 1063) 480 32 (-266820) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x16_17 : Sum (page 1063) 512 32 228083 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x15_17 : Sum (page 1063) 480 64 (-38737) := join (a:=480) (n:=32) (m:=32) (z:=(-266820)) (w:=228083) p1063x15_16 p1063x16_17
private theorem p1063x14_17 : Sum (page 1063) 448 96 (-248223) := join (a:=448) (n:=32) (m:=64) (z:=(-209486)) (w:=(-38737)) p1063x14_15 p1063x15_17
private theorem p1063x11_17 : Sum (page 1063) 352 192 437540 := join (a:=352) (n:=96) (m:=96) (z:=685763) (w:=(-248223)) p1063x11_14 p1063x14_17
private theorem p1063x17_18 : Sum (page 1063) 544 32 (-273545) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x18_19 : Sum (page 1063) 576 32 (-5401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x19_20 : Sum (page 1063) 608 32 457017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x18_20 : Sum (page 1063) 576 64 451616 := join (a:=576) (n:=32) (m:=32) (z:=(-5401)) (w:=457017) p1063x18_19 p1063x19_20
private theorem p1063x17_20 : Sum (page 1063) 544 96 178071 := join (a:=544) (n:=32) (m:=64) (z:=(-273545)) (w:=451616) p1063x17_18 p1063x18_20
private theorem p1063x20_21 : Sum (page 1063) 640 32 39925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x21_22 : Sum (page 1063) 672 32 (-56993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x22_23 : Sum (page 1063) 704 15 (-96422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1063x21_23 : Sum (page 1063) 672 47 (-153415) := join (a:=672) (n:=32) (m:=15) (z:=(-56993)) (w:=(-96422)) p1063x21_22 p1063x22_23
private theorem p1063x20_23 : Sum (page 1063) 640 79 (-113490) := join (a:=640) (n:=32) (m:=47) (z:=39925) (w:=(-153415)) p1063x20_21 p1063x21_23
private theorem p1063x17_23 : Sum (page 1063) 544 175 64581 := join (a:=544) (n:=96) (m:=79) (z:=178071) (w:=(-113490)) p1063x17_20 p1063x20_23
private theorem p1063x11_23 : Sum (page 1063) 352 367 502121 := join (a:=352) (n:=192) (m:=175) (z:=437540) (w:=64581) p1063x11_17 p1063x17_23
private theorem p1063x0_23 : Sum (page 1063) 0 719 80574 := join (a:=0) (n:=352) (m:=367) (z:=(-421547)) (w:=502121) p1063x0_11 p1063x11_23
private theorem r1063 : Mixed 1063 1064 := rect_one (certify (K:=1277) (blocks:=719) (s:=(-11615)) (t:=80574) (by decide +kernel) s1063x0_7 p1063x0_23 (by decide +kernel))
private theorem g1063 : Mixed 1064 1069 := from_sparse (skip_interval (n:=5) (w:=0x4058080608) (by decide +kernel))
private theorem s1069x0_1 : Sum (candidate 1069) 1 192 (-6685) := checked (by decide +kernel)
private theorem s1069x1_2 : Sum (candidate 1069) 193 192 12989 := checked (by decide +kernel)
private theorem s1069x2_3 : Sum (candidate 1069) 385 192 716 := checked (by decide +kernel)
private theorem s1069x1_3 : Sum (candidate 1069) 193 384 13705 := join (a:=193) (n:=192) (m:=192) (z:=12989) (w:=716) s1069x1_2 s1069x2_3
private theorem s1069x0_3 : Sum (candidate 1069) 1 576 7020 := join (a:=1) (n:=192) (m:=384) (z:=(-6685)) (w:=13705) s1069x0_1 s1069x1_3
private theorem s1069x3_4 : Sum (candidate 1069) 577 192 (-15187) := checked (by decide +kernel)
private theorem s1069x4_5 : Sum (candidate 1069) 769 192 23247 := checked (by decide +kernel)
private theorem s1069x3_5 : Sum (candidate 1069) 577 384 8060 := join (a:=577) (n:=192) (m:=192) (z:=(-15187)) (w:=23247) s1069x3_4 s1069x4_5
private theorem s1069x5_6 : Sum (candidate 1069) 961 192 (-30478) := checked (by decide +kernel)
private theorem s1069x6_7 : Sum (candidate 1069) 1153 122 4059 := checked (by decide +kernel)
private theorem s1069x5_7 : Sum (candidate 1069) 961 314 (-26419) := join (a:=961) (n:=192) (m:=122) (z:=(-30478)) (w:=4059) s1069x5_6 s1069x6_7
private theorem s1069x3_7 : Sum (candidate 1069) 577 698 (-18359) := join (a:=577) (n:=384) (m:=314) (z:=8060) (w:=(-26419)) s1069x3_5 s1069x5_7
private theorem s1069x0_7 : Sum (candidate 1069) 1 1274 (-11339) := join (a:=1) (n:=576) (m:=698) (z:=7020) (w:=(-18359)) s1069x0_3 s1069x3_7
private theorem p1069x0_1 : Sum (page 1069) 0 32 861720 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x1_2 : Sum (page 1069) 32 32 (-694428) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x0_2 : Sum (page 1069) 0 64 167292 := join (a:=0) (n:=32) (m:=32) (z:=861720) (w:=(-694428)) p1069x0_1 p1069x1_2
private theorem p1069x2_3 : Sum (page 1069) 64 32 (-887316) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x3_4 : Sum (page 1069) 96 32 629409 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x4_5 : Sum (page 1069) 128 32 93462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x3_5 : Sum (page 1069) 96 64 722871 := join (a:=96) (n:=32) (m:=32) (z:=629409) (w:=93462) p1069x3_4 p1069x4_5
private theorem p1069x2_5 : Sum (page 1069) 64 96 (-164445) := join (a:=64) (n:=32) (m:=64) (z:=(-887316)) (w:=722871) p1069x2_3 p1069x3_5
private theorem p1069x0_5 : Sum (page 1069) 0 160 2847 := join (a:=0) (n:=64) (m:=96) (z:=167292) (w:=(-164445)) p1069x0_2 p1069x2_5
private theorem p1069x5_6 : Sum (page 1069) 160 32 30347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x6_7 : Sum (page 1069) 192 32 (-409889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x7_8 : Sum (page 1069) 224 32 452464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x6_8 : Sum (page 1069) 192 64 42575 := join (a:=192) (n:=32) (m:=32) (z:=(-409889)) (w:=452464) p1069x6_7 p1069x7_8
private theorem p1069x5_8 : Sum (page 1069) 160 96 72922 := join (a:=160) (n:=32) (m:=64) (z:=30347) (w:=42575) p1069x5_6 p1069x6_8
private theorem p1069x8_9 : Sum (page 1069) 256 32 367228 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x9_10 : Sum (page 1069) 288 32 (-651870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x10_11 : Sum (page 1069) 320 32 (-210242) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x9_11 : Sum (page 1069) 288 64 (-862112) := join (a:=288) (n:=32) (m:=32) (z:=(-651870)) (w:=(-210242)) p1069x9_10 p1069x10_11
private theorem p1069x8_11 : Sum (page 1069) 256 96 (-494884) := join (a:=256) (n:=32) (m:=64) (z:=367228) (w:=(-862112)) p1069x8_9 p1069x9_11
private theorem p1069x5_11 : Sum (page 1069) 160 192 (-421962) := join (a:=160) (n:=96) (m:=96) (z:=72922) (w:=(-494884)) p1069x5_8 p1069x8_11
private theorem p1069x0_11 : Sum (page 1069) 0 352 (-419115) := join (a:=0) (n:=160) (m:=192) (z:=2847) (w:=(-421962)) p1069x0_5 p1069x5_11
private theorem p1069x11_12 : Sum (page 1069) 352 32 391823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x12_13 : Sum (page 1069) 384 32 299502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x13_14 : Sum (page 1069) 416 32 (-9323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x12_14 : Sum (page 1069) 384 64 290179 := join (a:=384) (n:=32) (m:=32) (z:=299502) (w:=(-9323)) p1069x12_13 p1069x13_14
private theorem p1069x11_14 : Sum (page 1069) 352 96 682002 := join (a:=352) (n:=32) (m:=64) (z:=391823) (w:=290179) p1069x11_12 p1069x12_14
private theorem p1069x14_15 : Sum (page 1069) 448 32 (-208351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x15_16 : Sum (page 1069) 480 32 (-265378) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x16_17 : Sum (page 1069) 512 32 226757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x15_17 : Sum (page 1069) 480 64 (-38621) := join (a:=480) (n:=32) (m:=32) (z:=(-265378)) (w:=226757) p1069x15_16 p1069x16_17
private theorem p1069x14_17 : Sum (page 1069) 448 96 (-246972) := join (a:=448) (n:=32) (m:=64) (z:=(-208351)) (w:=(-38621)) p1069x14_15 p1069x15_17
private theorem p1069x11_17 : Sum (page 1069) 352 192 435030 := join (a:=352) (n:=96) (m:=96) (z:=682002) (w:=(-246972)) p1069x11_14 p1069x14_17
private theorem p1069x17_18 : Sum (page 1069) 544 32 (-271990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x18_19 : Sum (page 1069) 576 32 (-5299) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x19_20 : Sum (page 1069) 608 32 454406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x18_20 : Sum (page 1069) 576 64 449107 := join (a:=576) (n:=32) (m:=32) (z:=(-5299)) (w:=454406) p1069x18_19 p1069x19_20
private theorem p1069x17_20 : Sum (page 1069) 544 96 177117 := join (a:=544) (n:=32) (m:=64) (z:=(-271990)) (w:=449107) p1069x17_18 p1069x18_20
private theorem p1069x20_21 : Sum (page 1069) 640 32 39716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x21_22 : Sum (page 1069) 672 32 (-56662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x22_23 : Sum (page 1069) 704 13 (-84484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1069x21_23 : Sum (page 1069) 672 45 (-141146) := join (a:=672) (n:=32) (m:=13) (z:=(-56662)) (w:=(-84484)) p1069x21_22 p1069x22_23
private theorem p1069x20_23 : Sum (page 1069) 640 77 (-101430) := join (a:=640) (n:=32) (m:=45) (z:=39716) (w:=(-141146)) p1069x20_21 p1069x21_23
private theorem p1069x17_23 : Sum (page 1069) 544 173 75687 := join (a:=544) (n:=96) (m:=77) (z:=177117) (w:=(-101430)) p1069x17_20 p1069x20_23
private theorem p1069x11_23 : Sum (page 1069) 352 365 510717 := join (a:=352) (n:=192) (m:=173) (z:=435030) (w:=75687) p1069x11_17 p1069x17_23
private theorem p1069x0_23 : Sum (page 1069) 0 717 91602 := join (a:=0) (n:=352) (m:=365) (z:=(-419115)) (w:=510717) p1069x0_11 p1069x11_23
private theorem r1069 : Mixed 1069 1070 := rect_one (certify (K:=1274) (blocks:=717) (s:=(-11339)) (t:=91602) (by decide +kernel) s1069x0_7 p1069x0_23 (by decide +kernel))
private theorem g1069 : Mixed 1070 1087 := from_sparse (skip_interval (n:=17) (w:=0x20281006020b8201a020181032020e8401202) (by decide +kernel))
private theorem s1087x0_1 : Sum (candidate 1087) 1 192 (-7861) := checked (by decide +kernel)
private theorem s1087x1_2 : Sum (candidate 1087) 193 192 15147 := checked (by decide +kernel)
private theorem s1087x2_3 : Sum (candidate 1087) 385 192 757 := checked (by decide +kernel)
private theorem s1087x1_3 : Sum (candidate 1087) 193 384 15904 := join (a:=193) (n:=192) (m:=192) (z:=15147) (w:=757) s1087x1_2 s1087x2_3
private theorem s1087x0_3 : Sum (candidate 1087) 1 576 8043 := join (a:=1) (n:=192) (m:=384) (z:=(-7861)) (w:=15904) s1087x0_1 s1087x1_3
private theorem s1087x3_4 : Sum (candidate 1087) 577 192 (-17385) := checked (by decide +kernel)
private theorem s1087x4_5 : Sum (candidate 1087) 769 192 24326 := checked (by decide +kernel)
private theorem s1087x3_5 : Sum (candidate 1087) 577 384 6941 := join (a:=577) (n:=192) (m:=192) (z:=(-17385)) (w:=24326) s1087x3_4 s1087x4_5
private theorem s1087x5_6 : Sum (candidate 1087) 961 192 (-30949) := checked (by decide +kernel)
private theorem s1087x6_7 : Sum (candidate 1087) 1153 111 5393 := checked (by decide +kernel)
private theorem s1087x5_7 : Sum (candidate 1087) 961 303 (-25556) := join (a:=961) (n:=192) (m:=111) (z:=(-30949)) (w:=5393) s1087x5_6 s1087x6_7
private theorem s1087x3_7 : Sum (candidate 1087) 577 687 (-18615) := join (a:=577) (n:=384) (m:=303) (z:=6941) (w:=(-25556)) s1087x3_5 s1087x5_7
private theorem s1087x0_7 : Sum (candidate 1087) 1 1263 (-10572) := join (a:=1) (n:=576) (m:=687) (z:=8043) (w:=(-18615)) s1087x0_3 s1087x3_7
private theorem p1087x0_1 : Sum (page 1087) 0 32 847452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x1_2 : Sum (page 1087) 32 32 (-682873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x0_2 : Sum (page 1087) 0 64 164579 := join (a:=0) (n:=32) (m:=32) (z:=847452) (w:=(-682873)) p1087x0_1 p1087x1_2
private theorem p1087x2_3 : Sum (page 1087) 64 32 (-872628) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x3_4 : Sum (page 1087) 96 32 618866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x4_5 : Sum (page 1087) 128 32 92014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x3_5 : Sum (page 1087) 96 64 710880 := join (a:=96) (n:=32) (m:=32) (z:=618866) (w:=92014) p1087x3_4 p1087x4_5
private theorem p1087x2_5 : Sum (page 1087) 64 96 (-161748) := join (a:=64) (n:=32) (m:=64) (z:=(-872628)) (w:=710880) p1087x2_3 p1087x3_5
private theorem p1087x0_5 : Sum (page 1087) 0 160 2831 := join (a:=0) (n:=64) (m:=96) (z:=164579) (w:=(-161748)) p1087x0_2 p1087x2_5
private theorem p1087x5_6 : Sum (page 1087) 160 32 29884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x6_7 : Sum (page 1087) 192 32 (-403088) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x7_8 : Sum (page 1087) 224 32 445028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x6_8 : Sum (page 1087) 192 64 41940 := join (a:=192) (n:=32) (m:=32) (z:=(-403088)) (w:=445028) p1087x6_7 p1087x7_8
private theorem p1087x5_8 : Sum (page 1087) 160 96 71824 := join (a:=160) (n:=32) (m:=64) (z:=29884) (w:=41940) p1087x5_6 p1087x6_8
private theorem p1087x8_9 : Sum (page 1087) 256 32 361088 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x9_10 : Sum (page 1087) 288 32 (-641090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x10_11 : Sum (page 1087) 320 32 (-206848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x9_11 : Sum (page 1087) 288 64 (-847938) := join (a:=288) (n:=32) (m:=32) (z:=(-641090)) (w:=(-206848)) p1087x9_10 p1087x10_11
private theorem p1087x8_11 : Sum (page 1087) 256 96 (-486850) := join (a:=256) (n:=32) (m:=64) (z:=361088) (w:=(-847938)) p1087x8_9 p1087x9_11
private theorem p1087x5_11 : Sum (page 1087) 160 192 (-415026) := join (a:=160) (n:=96) (m:=96) (z:=71824) (w:=(-486850)) p1087x5_8 p1087x8_11
private theorem p1087x0_11 : Sum (page 1087) 0 352 (-412195) := join (a:=0) (n:=160) (m:=192) (z:=2831) (w:=(-415026)) p1087x0_5 p1087x5_11
private theorem p1087x11_12 : Sum (page 1087) 352 32 385296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x12_13 : Sum (page 1087) 384 32 294489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x13_14 : Sum (page 1087) 416 32 (-9164) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x12_14 : Sum (page 1087) 384 64 285325 := join (a:=384) (n:=32) (m:=32) (z:=294489) (w:=(-9164)) p1087x12_13 p1087x13_14
private theorem p1087x11_14 : Sum (page 1087) 352 96 670621 := join (a:=352) (n:=32) (m:=64) (z:=385296) (w:=285325) p1087x11_12 p1087x12_14
private theorem p1087x14_15 : Sum (page 1087) 448 32 (-204886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x15_16 : Sum (page 1087) 480 32 (-260943) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x16_17 : Sum (page 1087) 512 32 223023 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x15_17 : Sum (page 1087) 480 64 (-37920) := join (a:=480) (n:=32) (m:=32) (z:=(-260943)) (w:=223023) p1087x15_16 p1087x16_17
private theorem p1087x14_17 : Sum (page 1087) 448 96 (-242806) := join (a:=448) (n:=32) (m:=64) (z:=(-204886)) (w:=(-37920)) p1087x14_15 p1087x15_17
private theorem p1087x11_17 : Sum (page 1087) 352 192 427815 := join (a:=352) (n:=96) (m:=96) (z:=670621) (w:=(-242806)) p1087x11_14 p1087x14_17
private theorem p1087x17_18 : Sum (page 1087) 544 32 (-267495) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x18_19 : Sum (page 1087) 576 32 (-5281) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x19_20 : Sum (page 1087) 608 32 446917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x18_20 : Sum (page 1087) 576 64 441636 := join (a:=576) (n:=32) (m:=32) (z:=(-5281)) (w:=446917) p1087x18_19 p1087x19_20
private theorem p1087x17_20 : Sum (page 1087) 544 96 174141 := join (a:=544) (n:=32) (m:=64) (z:=(-267495)) (w:=441636) p1087x17_18 p1087x18_20
private theorem p1087x20_21 : Sum (page 1087) 640 32 39009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x21_22 : Sum (page 1087) 672 32 (-55740) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x22_23 : Sum (page 1087) 704 7 (-92992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1087x21_23 : Sum (page 1087) 672 39 (-148732) := join (a:=672) (n:=32) (m:=7) (z:=(-55740)) (w:=(-92992)) p1087x21_22 p1087x22_23
private theorem p1087x20_23 : Sum (page 1087) 640 71 (-109723) := join (a:=640) (n:=32) (m:=39) (z:=39009) (w:=(-148732)) p1087x20_21 p1087x21_23
private theorem p1087x17_23 : Sum (page 1087) 544 167 64418 := join (a:=544) (n:=96) (m:=71) (z:=174141) (w:=(-109723)) p1087x17_20 p1087x20_23
private theorem p1087x11_23 : Sum (page 1087) 352 359 492233 := join (a:=352) (n:=192) (m:=167) (z:=427815) (w:=64418) p1087x11_17 p1087x17_23
private theorem p1087x0_23 : Sum (page 1087) 0 711 80038 := join (a:=0) (n:=352) (m:=359) (z:=(-412195)) (w:=492233) p1087x0_11 p1087x11_23
private theorem r1087 : Mixed 1087 1088 := rect_one (certify (K:=1263) (blocks:=711) (s:=(-10572)) (t:=80038) (by decide +kernel) s1087x0_7 p1087x0_23 (by decide +kernel))
private theorem g1087 : Mixed 1088 1091 := from_sparse (skip_interval (n:=3) (w:=0x81211) (by decide +kernel))
private theorem s1091x0_1 : Sum (candidate 1091) 1 192 (-7919) := checked (by decide +kernel)
private theorem s1091x1_2 : Sum (candidate 1091) 193 192 15434 := checked (by decide +kernel)
private theorem s1091x2_3 : Sum (candidate 1091) 385 192 838 := checked (by decide +kernel)
private theorem s1091x1_3 : Sum (candidate 1091) 193 384 16272 := join (a:=193) (n:=192) (m:=192) (z:=15434) (w:=838) s1091x1_2 s1091x2_3
private theorem s1091x0_3 : Sum (candidate 1091) 1 576 8353 := join (a:=1) (n:=192) (m:=384) (z:=(-7919)) (w:=16272) s1091x0_1 s1091x1_3
private theorem s1091x3_4 : Sum (candidate 1091) 577 192 (-17973) := checked (by decide +kernel)
private theorem s1091x4_5 : Sum (candidate 1091) 769 192 24319 := checked (by decide +kernel)
private theorem s1091x3_5 : Sum (candidate 1091) 577 384 6346 := join (a:=577) (n:=192) (m:=192) (z:=(-17973)) (w:=24319) s1091x3_4 s1091x4_5
private theorem s1091x5_6 : Sum (candidate 1091) 961 192 (-30806) := checked (by decide +kernel)
private theorem s1091x6_7 : Sum (candidate 1091) 1153 108 5697 := checked (by decide +kernel)
private theorem s1091x5_7 : Sum (candidate 1091) 961 300 (-25109) := join (a:=961) (n:=192) (m:=108) (z:=(-30806)) (w:=5697) s1091x5_6 s1091x6_7
private theorem s1091x3_7 : Sum (candidate 1091) 577 684 (-18763) := join (a:=577) (n:=384) (m:=300) (z:=6346) (w:=(-25109)) s1091x3_5 s1091x5_7
private theorem s1091x0_7 : Sum (candidate 1091) 1 1260 (-10410) := join (a:=1) (n:=576) (m:=684) (z:=8353) (w:=(-18763)) s1091x0_3 s1091x3_7
private theorem p1091x0_1 : Sum (page 1091) 0 32 844368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x1_2 : Sum (page 1091) 32 32 (-680387) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x0_2 : Sum (page 1091) 0 64 163981 := join (a:=0) (n:=32) (m:=32) (z:=844368) (w:=(-680387)) p1091x0_1 p1091x1_2
private theorem p1091x2_3 : Sum (page 1091) 64 32 (-869442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x3_4 : Sum (page 1091) 96 32 616610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x4_5 : Sum (page 1091) 128 32 91647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x3_5 : Sum (page 1091) 96 64 708257 := join (a:=96) (n:=32) (m:=32) (z:=616610) (w:=91647) p1091x3_4 p1091x4_5
private theorem p1091x2_5 : Sum (page 1091) 64 96 (-161185) := join (a:=64) (n:=32) (m:=64) (z:=(-869442)) (w:=708257) p1091x2_3 p1091x3_5
private theorem p1091x0_5 : Sum (page 1091) 0 160 2796 := join (a:=0) (n:=64) (m:=96) (z:=163981) (w:=(-161185)) p1091x0_2 p1091x2_5
private theorem p1091x5_6 : Sum (page 1091) 160 32 29719 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x6_7 : Sum (page 1091) 192 32 (-401625) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x7_8 : Sum (page 1091) 224 32 443340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x6_8 : Sum (page 1091) 192 64 41715 := join (a:=192) (n:=32) (m:=32) (z:=(-401625)) (w:=443340) p1091x6_7 p1091x7_8
private theorem p1091x5_8 : Sum (page 1091) 160 96 71434 := join (a:=160) (n:=32) (m:=64) (z:=29719) (w:=41715) p1091x5_6 p1091x6_8
private theorem p1091x8_9 : Sum (page 1091) 256 32 359723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x9_10 : Sum (page 1091) 288 32 (-638736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x10_11 : Sum (page 1091) 320 32 (-206031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x9_11 : Sum (page 1091) 288 64 (-844767) := join (a:=288) (n:=32) (m:=32) (z:=(-638736)) (w:=(-206031)) p1091x9_10 p1091x10_11
private theorem p1091x8_11 : Sum (page 1091) 256 96 (-485044) := join (a:=256) (n:=32) (m:=64) (z:=359723) (w:=(-844767)) p1091x8_9 p1091x9_11
private theorem p1091x5_11 : Sum (page 1091) 160 192 (-413610) := join (a:=160) (n:=96) (m:=96) (z:=71434) (w:=(-485044)) p1091x5_8 p1091x8_11
private theorem p1091x0_11 : Sum (page 1091) 0 352 (-410814) := join (a:=0) (n:=160) (m:=192) (z:=2796) (w:=(-413610)) p1091x0_5 p1091x5_11
private theorem p1091x11_12 : Sum (page 1091) 352 32 383902 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x12_13 : Sum (page 1091) 384 32 293438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x13_14 : Sum (page 1091) 416 32 (-9074) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x12_14 : Sum (page 1091) 384 64 284364 := join (a:=384) (n:=32) (m:=32) (z:=293438) (w:=(-9074)) p1091x12_13 p1091x13_14
private theorem p1091x11_14 : Sum (page 1091) 352 96 668266 := join (a:=352) (n:=32) (m:=64) (z:=383902) (w:=284364) p1091x11_12 p1091x12_14
private theorem p1091x14_15 : Sum (page 1091) 448 32 (-204146) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x15_16 : Sum (page 1091) 480 32 (-259986) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x16_17 : Sum (page 1091) 512 32 222139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x15_17 : Sum (page 1091) 480 64 (-37847) := join (a:=480) (n:=32) (m:=32) (z:=(-259986)) (w:=222139) p1091x15_16 p1091x16_17
private theorem p1091x14_17 : Sum (page 1091) 448 96 (-241993) := join (a:=448) (n:=32) (m:=64) (z:=(-204146)) (w:=(-37847)) p1091x14_15 p1091x15_17
private theorem p1091x11_17 : Sum (page 1091) 352 192 426273 := join (a:=352) (n:=96) (m:=96) (z:=668266) (w:=(-241993)) p1091x11_14 p1091x14_17
private theorem p1091x17_18 : Sum (page 1091) 544 32 (-266453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x18_19 : Sum (page 1091) 576 32 (-5287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x19_20 : Sum (page 1091) 608 32 445290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x18_20 : Sum (page 1091) 576 64 440003 := join (a:=576) (n:=32) (m:=32) (z:=(-5287)) (w:=445290) p1091x18_19 p1091x19_20
private theorem p1091x17_20 : Sum (page 1091) 544 96 173550 := join (a:=544) (n:=32) (m:=64) (z:=(-266453)) (w:=440003) p1091x17_18 p1091x18_20
private theorem p1091x20_21 : Sum (page 1091) 640 32 38890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x21_22 : Sum (page 1091) 672 32 (-55559) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x22_23 : Sum (page 1091) 704 6 (-127909) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1091x21_23 : Sum (page 1091) 672 38 (-183468) := join (a:=672) (n:=32) (m:=6) (z:=(-55559)) (w:=(-127909)) p1091x21_22 p1091x22_23
private theorem p1091x20_23 : Sum (page 1091) 640 70 (-144578) := join (a:=640) (n:=32) (m:=38) (z:=38890) (w:=(-183468)) p1091x20_21 p1091x21_23
private theorem p1091x17_23 : Sum (page 1091) 544 166 28972 := join (a:=544) (n:=96) (m:=70) (z:=173550) (w:=(-144578)) p1091x17_20 p1091x20_23
private theorem p1091x11_23 : Sum (page 1091) 352 358 455245 := join (a:=352) (n:=192) (m:=166) (z:=426273) (w:=28972) p1091x11_17 p1091x17_23
private theorem p1091x0_23 : Sum (page 1091) 0 710 44431 := join (a:=0) (n:=352) (m:=358) (z:=(-410814)) (w:=455245) p1091x0_11 p1091x11_23
private theorem r1091 : Mixed 1091 1092 := rect_one (certify (K:=1260) (blocks:=710) (s:=(-10410)) (t:=44431) (by decide +kernel) s1091x0_7 p1091x0_23 (by decide +kernel))
private theorem g1091 : Mixed 1092 1093 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s1093x0_1 : Sum (candidate 1093) 1 192 (-7070) := checked (by decide +kernel)
private theorem s1093x1_2 : Sum (candidate 1093) 193 192 15695 := checked (by decide +kernel)
private theorem s1093x2_3 : Sum (candidate 1093) 385 192 35 := checked (by decide +kernel)
private theorem s1093x1_3 : Sum (candidate 1093) 193 384 15730 := join (a:=193) (n:=192) (m:=192) (z:=15695) (w:=35) s1093x1_2 s1093x2_3
private theorem s1093x0_3 : Sum (candidate 1093) 1 576 8660 := join (a:=1) (n:=192) (m:=384) (z:=(-7070)) (w:=15730) s1093x0_1 s1093x1_3
private theorem s1093x3_4 : Sum (candidate 1093) 577 192 (-18512) := checked (by decide +kernel)
private theorem s1093x4_5 : Sum (candidate 1093) 769 192 24123 := checked (by decide +kernel)
private theorem s1093x3_5 : Sum (candidate 1093) 577 384 5611 := join (a:=577) (n:=192) (m:=192) (z:=(-18512)) (w:=24123) s1093x3_4 s1093x4_5
private theorem s1093x5_6 : Sum (candidate 1093) 961 192 (-30538) := checked (by decide +kernel)
private theorem s1093x6_7 : Sum (candidate 1093) 1153 108 5846 := checked (by decide +kernel)
private theorem s1093x5_7 : Sum (candidate 1093) 961 300 (-24692) := join (a:=961) (n:=192) (m:=108) (z:=(-30538)) (w:=5846) s1093x5_6 s1093x6_7
private theorem s1093x3_7 : Sum (candidate 1093) 577 684 (-19081) := join (a:=577) (n:=384) (m:=300) (z:=5611) (w:=(-24692)) s1093x3_5 s1093x5_7
private theorem s1093x0_7 : Sum (candidate 1093) 1 1260 (-10421) := join (a:=1) (n:=576) (m:=684) (z:=8660) (w:=(-19081)) s1093x0_3 s1093x3_7
private theorem p1093x0_1 : Sum (page 1093) 0 32 842820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x1_2 : Sum (page 1093) 32 32 (-679142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x0_2 : Sum (page 1093) 0 64 163678 := join (a:=0) (n:=32) (m:=32) (z:=842820) (w:=(-679142)) p1093x0_1 p1093x1_2
private theorem p1093x2_3 : Sum (page 1093) 64 32 (-867917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x3_4 : Sum (page 1093) 96 32 615462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x4_5 : Sum (page 1093) 128 32 91486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x3_5 : Sum (page 1093) 96 64 706948 := join (a:=96) (n:=32) (m:=32) (z:=615462) (w:=91486) p1093x3_4 p1093x4_5
private theorem p1093x2_5 : Sum (page 1093) 64 96 (-160969) := join (a:=64) (n:=32) (m:=64) (z:=(-867917)) (w:=706948) p1093x2_3 p1093x3_5
private theorem p1093x0_5 : Sum (page 1093) 0 160 2709 := join (a:=0) (n:=64) (m:=96) (z:=163678) (w:=(-160969)) p1093x0_2 p1093x2_5
private theorem p1093x5_6 : Sum (page 1093) 160 32 29679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x6_7 : Sum (page 1093) 192 32 (-400936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x7_8 : Sum (page 1093) 224 32 442488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x6_8 : Sum (page 1093) 192 64 41552 := join (a:=192) (n:=32) (m:=32) (z:=(-400936)) (w:=442488) p1093x6_7 p1093x7_8
private theorem p1093x5_8 : Sum (page 1093) 160 96 71231 := join (a:=160) (n:=32) (m:=64) (z:=29679) (w:=41552) p1093x5_6 p1093x6_8
private theorem p1093x8_9 : Sum (page 1093) 256 32 359141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x9_10 : Sum (page 1093) 288 32 (-637596) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x10_11 : Sum (page 1093) 320 32 (-205647) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x9_11 : Sum (page 1093) 288 64 (-843243) := join (a:=288) (n:=32) (m:=32) (z:=(-637596)) (w:=(-205647)) p1093x9_10 p1093x10_11
private theorem p1093x8_11 : Sum (page 1093) 256 96 (-484102) := join (a:=256) (n:=32) (m:=64) (z:=359141) (w:=(-843243)) p1093x8_9 p1093x9_11
private theorem p1093x5_11 : Sum (page 1093) 160 192 (-412871) := join (a:=160) (n:=96) (m:=96) (z:=71231) (w:=(-484102)) p1093x5_8 p1093x8_11
private theorem p1093x0_11 : Sum (page 1093) 0 352 (-410162) := join (a:=0) (n:=160) (m:=192) (z:=2709) (w:=(-412871)) p1093x0_5 p1093x5_11
private theorem p1093x11_12 : Sum (page 1093) 352 32 383220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x12_13 : Sum (page 1093) 384 32 292967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x13_14 : Sum (page 1093) 416 32 (-9157) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x12_14 : Sum (page 1093) 384 64 283810 := join (a:=384) (n:=32) (m:=32) (z:=292967) (w:=(-9157)) p1093x12_13 p1093x13_14
private theorem p1093x11_14 : Sum (page 1093) 352 96 667030 := join (a:=352) (n:=32) (m:=64) (z:=383220) (w:=283810) p1093x11_12 p1093x12_14
private theorem p1093x14_15 : Sum (page 1093) 448 32 (-203688) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x15_16 : Sum (page 1093) 480 32 (-259558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x16_17 : Sum (page 1093) 512 32 221762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x15_17 : Sum (page 1093) 480 64 (-37796) := join (a:=480) (n:=32) (m:=32) (z:=(-259558)) (w:=221762) p1093x15_16 p1093x16_17
private theorem p1093x14_17 : Sum (page 1093) 448 96 (-241484) := join (a:=448) (n:=32) (m:=64) (z:=(-203688)) (w:=(-37796)) p1093x14_15 p1093x15_17
private theorem p1093x11_17 : Sum (page 1093) 352 192 425546 := join (a:=352) (n:=96) (m:=96) (z:=667030) (w:=(-241484)) p1093x11_14 p1093x14_17
private theorem p1093x17_18 : Sum (page 1093) 544 32 (-265976) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x18_19 : Sum (page 1093) 576 32 (-5238) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x19_20 : Sum (page 1093) 608 32 444540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x18_20 : Sum (page 1093) 576 64 439302 := join (a:=576) (n:=32) (m:=32) (z:=(-5238)) (w:=444540) p1093x18_19 p1093x19_20
private theorem p1093x17_20 : Sum (page 1093) 544 96 173326 := join (a:=544) (n:=32) (m:=64) (z:=(-265976)) (w:=439302) p1093x17_18 p1093x18_20
private theorem p1093x20_21 : Sum (page 1093) 640 32 38834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x21_22 : Sum (page 1093) 672 32 (-55399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x22_23 : Sum (page 1093) 704 5 (-101243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1093x21_23 : Sum (page 1093) 672 37 (-156642) := join (a:=672) (n:=32) (m:=5) (z:=(-55399)) (w:=(-101243)) p1093x21_22 p1093x22_23
private theorem p1093x20_23 : Sum (page 1093) 640 69 (-117808) := join (a:=640) (n:=32) (m:=37) (z:=38834) (w:=(-156642)) p1093x20_21 p1093x21_23
private theorem p1093x17_23 : Sum (page 1093) 544 165 55518 := join (a:=544) (n:=96) (m:=69) (z:=173326) (w:=(-117808)) p1093x17_20 p1093x20_23
private theorem p1093x11_23 : Sum (page 1093) 352 357 481064 := join (a:=352) (n:=192) (m:=165) (z:=425546) (w:=55518) p1093x11_17 p1093x17_23
private theorem p1093x0_23 : Sum (page 1093) 0 709 70902 := join (a:=0) (n:=352) (m:=357) (z:=(-410162)) (w:=481064) p1093x0_11 p1093x11_23
private theorem r1093 : Mixed 1093 1094 := rect_one (certify (K:=1260) (blocks:=709) (s:=(-10421)) (t:=70902) (by decide +kernel) s1093x0_7 p1093x0_23 (by decide +kernel))
private theorem g1093 : Mixed 1094 1097 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s1097x0_1 : Sum (candidate 1097) 1 192 (-6820) := checked (by decide +kernel)
private theorem s1097x1_2 : Sum (candidate 1097) 193 192 15502 := checked (by decide +kernel)
private theorem s1097x2_3 : Sum (candidate 1097) 385 192 (-162) := checked (by decide +kernel)
private theorem s1097x1_3 : Sum (candidate 1097) 193 384 15340 := join (a:=193) (n:=192) (m:=192) (z:=15502) (w:=(-162)) s1097x1_2 s1097x2_3
private theorem s1097x0_3 : Sum (candidate 1097) 1 576 8520 := join (a:=1) (n:=192) (m:=384) (z:=(-6820)) (w:=15340) s1097x0_1 s1097x1_3
private theorem s1097x3_4 : Sum (candidate 1097) 577 192 (-19012) := checked (by decide +kernel)
private theorem s1097x4_5 : Sum (candidate 1097) 769 192 24219 := checked (by decide +kernel)
private theorem s1097x3_5 : Sum (candidate 1097) 577 384 5207 := join (a:=577) (n:=192) (m:=192) (z:=(-19012)) (w:=24219) s1097x3_4 s1097x4_5
private theorem s1097x5_6 : Sum (candidate 1097) 961 192 (-30068) := checked (by decide +kernel)
private theorem s1097x6_7 : Sum (candidate 1097) 1153 105 5885 := checked (by decide +kernel)
private theorem s1097x5_7 : Sum (candidate 1097) 961 297 (-24183) := join (a:=961) (n:=192) (m:=105) (z:=(-30068)) (w:=5885) s1097x5_6 s1097x6_7
private theorem s1097x3_7 : Sum (candidate 1097) 577 681 (-18976) := join (a:=577) (n:=384) (m:=297) (z:=5207) (w:=(-24183)) s1097x3_5 s1097x5_7
private theorem s1097x0_7 : Sum (candidate 1097) 1 1257 (-10456) := join (a:=1) (n:=576) (m:=681) (z:=8520) (w:=(-18976)) s1097x0_3 s1097x3_7
private theorem p1097x0_1 : Sum (page 1097) 0 32 839804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x1_2 : Sum (page 1097) 32 32 (-676665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x0_2 : Sum (page 1097) 0 64 163139 := join (a:=0) (n:=32) (m:=32) (z:=839804) (w:=(-676665)) p1097x0_1 p1097x1_2
private theorem p1097x2_3 : Sum (page 1097) 64 32 (-864751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x3_4 : Sum (page 1097) 96 32 613239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x4_5 : Sum (page 1097) 128 32 91133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x3_5 : Sum (page 1097) 96 64 704372 := join (a:=96) (n:=32) (m:=32) (z:=613239) (w:=91133) p1097x3_4 p1097x4_5
private theorem p1097x2_5 : Sum (page 1097) 64 96 (-160379) := join (a:=64) (n:=32) (m:=64) (z:=(-864751)) (w:=704372) p1097x2_3 p1097x3_5
private theorem p1097x0_5 : Sum (page 1097) 0 160 2760 := join (a:=0) (n:=64) (m:=96) (z:=163139) (w:=(-160379)) p1097x0_2 p1097x2_5
private theorem p1097x5_6 : Sum (page 1097) 160 32 29542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x6_7 : Sum (page 1097) 192 32 (-399487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x7_8 : Sum (page 1097) 224 32 440905 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x6_8 : Sum (page 1097) 192 64 41418 := join (a:=192) (n:=32) (m:=32) (z:=(-399487)) (w:=440905) p1097x6_7 p1097x7_8
private theorem p1097x5_8 : Sum (page 1097) 160 96 70960 := join (a:=160) (n:=32) (m:=64) (z:=29542) (w:=41418) p1097x5_6 p1097x6_8
private theorem p1097x8_9 : Sum (page 1097) 256 32 357853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x9_10 : Sum (page 1097) 288 32 (-635190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x10_11 : Sum (page 1097) 320 32 (-204954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x9_11 : Sum (page 1097) 288 64 (-840144) := join (a:=288) (n:=32) (m:=32) (z:=(-635190)) (w:=(-204954)) p1097x9_10 p1097x10_11
private theorem p1097x8_11 : Sum (page 1097) 256 96 (-482291) := join (a:=256) (n:=32) (m:=64) (z:=357853) (w:=(-840144)) p1097x8_9 p1097x9_11
private theorem p1097x5_11 : Sum (page 1097) 160 192 (-411331) := join (a:=160) (n:=96) (m:=96) (z:=70960) (w:=(-482291)) p1097x5_8 p1097x8_11
private theorem p1097x0_11 : Sum (page 1097) 0 352 (-408571) := join (a:=0) (n:=160) (m:=192) (z:=2760) (w:=(-411331)) p1097x0_5 p1097x5_11
private theorem p1097x11_12 : Sum (page 1097) 352 32 381805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x12_13 : Sum (page 1097) 384 32 291869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x13_14 : Sum (page 1097) 416 32 (-9083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x12_14 : Sum (page 1097) 384 64 282786 := join (a:=384) (n:=32) (m:=32) (z:=291869) (w:=(-9083)) p1097x12_13 p1097x13_14
private theorem p1097x11_14 : Sum (page 1097) 352 96 664591 := join (a:=352) (n:=32) (m:=64) (z:=381805) (w:=282786) p1097x11_12 p1097x12_14
private theorem p1097x14_15 : Sum (page 1097) 448 32 (-202967) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x15_16 : Sum (page 1097) 480 32 (-258476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x16_17 : Sum (page 1097) 512 32 221043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x15_17 : Sum (page 1097) 480 64 (-37433) := join (a:=480) (n:=32) (m:=32) (z:=(-258476)) (w:=221043) p1097x15_16 p1097x16_17
private theorem p1097x14_17 : Sum (page 1097) 448 96 (-240400) := join (a:=448) (n:=32) (m:=64) (z:=(-202967)) (w:=(-37433)) p1097x14_15 p1097x15_17
private theorem p1097x11_17 : Sum (page 1097) 352 192 424191 := join (a:=352) (n:=96) (m:=96) (z:=664591) (w:=(-240400)) p1097x11_14 p1097x14_17
private theorem p1097x17_18 : Sum (page 1097) 544 32 (-265032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x18_19 : Sum (page 1097) 576 32 (-5252) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x19_20 : Sum (page 1097) 608 32 442906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x18_20 : Sum (page 1097) 576 64 437654 := join (a:=576) (n:=32) (m:=32) (z:=(-5252)) (w:=442906) p1097x18_19 p1097x19_20
private theorem p1097x17_20 : Sum (page 1097) 544 96 172622 := join (a:=544) (n:=32) (m:=64) (z:=(-265032)) (w:=437654) p1097x17_18 p1097x18_20
private theorem p1097x20_21 : Sum (page 1097) 640 32 38702 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x21_22 : Sum (page 1097) 672 32 (-55258) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x22_23 : Sum (page 1097) 704 4 (-73239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1097x21_23 : Sum (page 1097) 672 36 (-128497) := join (a:=672) (n:=32) (m:=4) (z:=(-55258)) (w:=(-73239)) p1097x21_22 p1097x22_23
private theorem p1097x20_23 : Sum (page 1097) 640 68 (-89795) := join (a:=640) (n:=32) (m:=36) (z:=38702) (w:=(-128497)) p1097x20_21 p1097x21_23
private theorem p1097x17_23 : Sum (page 1097) 544 164 82827 := join (a:=544) (n:=96) (m:=68) (z:=172622) (w:=(-89795)) p1097x17_20 p1097x20_23
private theorem p1097x11_23 : Sum (page 1097) 352 356 507018 := join (a:=352) (n:=192) (m:=164) (z:=424191) (w:=82827) p1097x11_17 p1097x17_23
private theorem p1097x0_23 : Sum (page 1097) 0 708 98447 := join (a:=0) (n:=352) (m:=356) (z:=(-408571)) (w:=507018) p1097x0_11 p1097x11_23
private theorem r1097 : Mixed 1097 1098 := rect_one (certify (K:=1257) (blocks:=708) (s:=(-10456)) (t:=98447) (by decide +kernel) s1097x0_7 p1097x0_23 (by decide +kernel))
private theorem g1097 : Mixed 1098 1103 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s1103x0_1 : Sum (candidate 1103) 1 192 (-7329) := checked (by decide +kernel)
private theorem s1103x1_2 : Sum (candidate 1103) 193 192 16659 := checked (by decide +kernel)
private theorem s1103x2_3 : Sum (candidate 1103) 385 192 (-460) := checked (by decide +kernel)
private theorem s1103x1_3 : Sum (candidate 1103) 193 384 16199 := join (a:=193) (n:=192) (m:=192) (z:=16659) (w:=(-460)) s1103x1_2 s1103x2_3
private theorem s1103x0_3 : Sum (candidate 1103) 1 576 8870 := join (a:=1) (n:=192) (m:=384) (z:=(-7329)) (w:=16199) s1103x0_1 s1103x1_3
private theorem s1103x3_4 : Sum (candidate 1103) 577 192 (-19574) := checked (by decide +kernel)
private theorem s1103x4_5 : Sum (candidate 1103) 769 192 23447 := checked (by decide +kernel)
private theorem s1103x3_5 : Sum (candidate 1103) 577 384 3873 := join (a:=577) (n:=192) (m:=192) (z:=(-19574)) (w:=23447) s1103x3_4 s1103x4_5
private theorem s1103x5_6 : Sum (candidate 1103) 961 192 (-28654) := checked (by decide +kernel)
private theorem s1103x6_7 : Sum (candidate 1103) 1153 102 6024 := checked (by decide +kernel)
private theorem s1103x5_7 : Sum (candidate 1103) 961 294 (-22630) := join (a:=961) (n:=192) (m:=102) (z:=(-28654)) (w:=6024) s1103x5_6 s1103x6_7
private theorem s1103x3_7 : Sum (candidate 1103) 577 678 (-18757) := join (a:=577) (n:=384) (m:=294) (z:=3873) (w:=(-22630)) s1103x3_5 s1103x5_7
private theorem s1103x0_7 : Sum (candidate 1103) 1 1254 (-9887) := join (a:=1) (n:=576) (m:=678) (z:=8870) (w:=(-18757)) s1103x0_3 s1103x3_7
private theorem p1103x0_1 : Sum (page 1103) 0 32 835167 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x1_2 : Sum (page 1103) 32 32 (-673045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x0_2 : Sum (page 1103) 0 64 162122 := join (a:=0) (n:=32) (m:=32) (z:=835167) (w:=(-673045)) p1103x0_1 p1103x1_2
private theorem p1103x2_3 : Sum (page 1103) 64 32 (-859937) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x3_4 : Sum (page 1103) 96 32 609932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x4_5 : Sum (page 1103) 128 32 90625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x3_5 : Sum (page 1103) 96 64 700557 := join (a:=96) (n:=32) (m:=32) (z:=609932) (w:=90625) p1103x3_4 p1103x4_5
private theorem p1103x2_5 : Sum (page 1103) 64 96 (-159380) := join (a:=64) (n:=32) (m:=64) (z:=(-859937)) (w:=700557) p1103x2_3 p1103x3_5
private theorem p1103x0_5 : Sum (page 1103) 0 160 2742 := join (a:=0) (n:=64) (m:=96) (z:=162122) (w:=(-159380)) p1103x0_2 p1103x2_5
private theorem p1103x5_6 : Sum (page 1103) 160 32 29453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x6_7 : Sum (page 1103) 192 32 (-397274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x7_8 : Sum (page 1103) 224 32 438547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x6_8 : Sum (page 1103) 192 64 41273 := join (a:=192) (n:=32) (m:=32) (z:=(-397274)) (w:=438547) p1103x6_7 p1103x7_8
private theorem p1103x5_8 : Sum (page 1103) 160 96 70726 := join (a:=160) (n:=32) (m:=64) (z:=29453) (w:=41273) p1103x5_6 p1103x6_8
private theorem p1103x8_9 : Sum (page 1103) 256 32 355878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x9_10 : Sum (page 1103) 288 32 (-631816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x10_11 : Sum (page 1103) 320 32 (-203829) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x9_11 : Sum (page 1103) 288 64 (-835645) := join (a:=288) (n:=32) (m:=32) (z:=(-631816)) (w:=(-203829)) p1103x9_10 p1103x10_11
private theorem p1103x8_11 : Sum (page 1103) 256 96 (-479767) := join (a:=256) (n:=32) (m:=64) (z:=355878) (w:=(-835645)) p1103x8_9 p1103x9_11
private theorem p1103x5_11 : Sum (page 1103) 160 192 (-409041) := join (a:=160) (n:=96) (m:=96) (z:=70726) (w:=(-479767)) p1103x5_8 p1103x8_11
private theorem p1103x0_11 : Sum (page 1103) 0 352 (-406299) := join (a:=0) (n:=160) (m:=192) (z:=2742) (w:=(-409041)) p1103x0_5 p1103x5_11
private theorem p1103x11_12 : Sum (page 1103) 352 32 379726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x12_13 : Sum (page 1103) 384 32 290279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x13_14 : Sum (page 1103) 416 32 (-9013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x12_14 : Sum (page 1103) 384 64 281266 := join (a:=384) (n:=32) (m:=32) (z:=290279) (w:=(-9013)) p1103x12_13 p1103x13_14
private theorem p1103x11_14 : Sum (page 1103) 352 96 660992 := join (a:=352) (n:=32) (m:=64) (z:=379726) (w:=281266) p1103x11_12 p1103x12_14
private theorem p1103x14_15 : Sum (page 1103) 448 32 (-201940) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x15_16 : Sum (page 1103) 480 32 (-257140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x16_17 : Sum (page 1103) 512 32 219762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x15_17 : Sum (page 1103) 480 64 (-37378) := join (a:=480) (n:=32) (m:=32) (z:=(-257140)) (w:=219762) p1103x15_16 p1103x16_17
private theorem p1103x14_17 : Sum (page 1103) 448 96 (-239318) := join (a:=448) (n:=32) (m:=64) (z:=(-201940)) (w:=(-37378)) p1103x14_15 p1103x15_17
private theorem p1103x11_17 : Sum (page 1103) 352 192 421674 := join (a:=352) (n:=96) (m:=96) (z:=660992) (w:=(-239318)) p1103x11_14 p1103x14_17
private theorem p1103x17_18 : Sum (page 1103) 544 32 (-263604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x18_19 : Sum (page 1103) 576 32 (-5177) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x19_20 : Sum (page 1103) 608 32 440402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x18_20 : Sum (page 1103) 576 64 435225 := join (a:=576) (n:=32) (m:=32) (z:=(-5177)) (w:=440402) p1103x18_19 p1103x19_20
private theorem p1103x17_20 : Sum (page 1103) 544 96 171621 := join (a:=544) (n:=32) (m:=64) (z:=(-263604)) (w:=435225) p1103x17_18 p1103x18_20
private theorem p1103x20_21 : Sum (page 1103) 640 32 38473 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x21_22 : Sum (page 1103) 672 32 (-54902) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x22_23 : Sum (page 1103) 704 2 (-41549) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1103x21_23 : Sum (page 1103) 672 34 (-96451) := join (a:=672) (n:=32) (m:=2) (z:=(-54902)) (w:=(-41549)) p1103x21_22 p1103x22_23
private theorem p1103x20_23 : Sum (page 1103) 640 66 (-57978) := join (a:=640) (n:=32) (m:=34) (z:=38473) (w:=(-96451)) p1103x20_21 p1103x21_23
private theorem p1103x17_23 : Sum (page 1103) 544 162 113643 := join (a:=544) (n:=96) (m:=66) (z:=171621) (w:=(-57978)) p1103x17_20 p1103x20_23
private theorem p1103x11_23 : Sum (page 1103) 352 354 535317 := join (a:=352) (n:=192) (m:=162) (z:=421674) (w:=113643) p1103x11_17 p1103x17_23
private theorem p1103x0_23 : Sum (page 1103) 0 706 129018 := join (a:=0) (n:=352) (m:=354) (z:=(-406299)) (w:=535317) p1103x0_11 p1103x11_23
private theorem r1103 : Mixed 1103 1104 := rect_one (certify (K:=1254) (blocks:=706) (s:=(-9887)) (t:=129018) (by decide +kernel) s1103x0_7 p1103x0_23 (by decide +kernel))
private theorem g1103 : Mixed 1104 1109 := from_sparse (skip_interval (n:=5) (w:=0x40d8080a10) (by decide +kernel))
private theorem s1109x0_1 : Sum (candidate 1109) 1 192 (-7018) := checked (by decide +kernel)
private theorem s1109x1_2 : Sum (candidate 1109) 193 192 16308 := checked (by decide +kernel)
private theorem s1109x2_3 : Sum (candidate 1109) 385 192 (-733) := checked (by decide +kernel)
private theorem s1109x1_3 : Sum (candidate 1109) 193 384 15575 := join (a:=193) (n:=192) (m:=192) (z:=16308) (w:=(-733)) s1109x1_2 s1109x2_3
private theorem s1109x0_3 : Sum (candidate 1109) 1 576 8557 := join (a:=1) (n:=192) (m:=384) (z:=(-7018)) (w:=15575) s1109x0_1 s1109x1_3
private theorem s1109x3_4 : Sum (candidate 1109) 577 192 (-19272) := checked (by decide +kernel)
private theorem s1109x4_5 : Sum (candidate 1109) 769 192 22086 := checked (by decide +kernel)
private theorem s1109x3_5 : Sum (candidate 1109) 577 384 2814 := join (a:=577) (n:=192) (m:=192) (z:=(-19272)) (w:=22086) s1109x3_4 s1109x4_5
private theorem s1109x5_6 : Sum (candidate 1109) 961 192 (-27367) := checked (by decide +kernel)
private theorem s1109x6_7 : Sum (candidate 1109) 1153 98 6258 := checked (by decide +kernel)
private theorem s1109x5_7 : Sum (candidate 1109) 961 290 (-21109) := join (a:=961) (n:=192) (m:=98) (z:=(-27367)) (w:=6258) s1109x5_6 s1109x6_7
private theorem s1109x3_7 : Sum (candidate 1109) 577 674 (-18295) := join (a:=577) (n:=384) (m:=290) (z:=2814) (w:=(-21109)) s1109x3_5 s1109x5_7
private theorem s1109x0_7 : Sum (candidate 1109) 1 1250 (-9738) := join (a:=1) (n:=576) (m:=674) (z:=8557) (w:=(-18295)) s1109x0_3 s1109x3_7
private theorem p1109x0_1 : Sum (page 1109) 0 32 830717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x1_2 : Sum (page 1109) 32 32 (-669399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x0_2 : Sum (page 1109) 0 64 161318 := join (a:=0) (n:=32) (m:=32) (z:=830717) (w:=(-669399)) p1109x0_1 p1109x1_2
private theorem p1109x2_3 : Sum (page 1109) 64 32 (-855395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x3_4 : Sum (page 1109) 96 32 606656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x4_5 : Sum (page 1109) 128 32 90161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x3_5 : Sum (page 1109) 96 64 696817 := join (a:=96) (n:=32) (m:=32) (z:=606656) (w:=90161) p1109x3_4 p1109x4_5
private theorem p1109x2_5 : Sum (page 1109) 64 96 (-158578) := join (a:=64) (n:=32) (m:=64) (z:=(-855395)) (w:=696817) p1109x2_3 p1109x3_5
private theorem p1109x0_5 : Sum (page 1109) 0 160 2740 := join (a:=0) (n:=64) (m:=96) (z:=161318) (w:=(-158578)) p1109x0_2 p1109x2_5
private theorem p1109x5_6 : Sum (page 1109) 160 32 29238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x6_7 : Sum (page 1109) 192 32 (-395140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x7_8 : Sum (page 1109) 224 32 436191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x6_8 : Sum (page 1109) 192 64 41051 := join (a:=192) (n:=32) (m:=32) (z:=(-395140)) (w:=436191) p1109x6_7 p1109x7_8
private theorem p1109x5_8 : Sum (page 1109) 160 96 70289 := join (a:=160) (n:=32) (m:=64) (z:=29238) (w:=41051) p1109x5_6 p1109x6_8
private theorem p1109x8_9 : Sum (page 1109) 256 32 353952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x9_10 : Sum (page 1109) 288 32 (-628368) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x10_11 : Sum (page 1109) 320 32 (-202670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x9_11 : Sum (page 1109) 288 64 (-831038) := join (a:=288) (n:=32) (m:=32) (z:=(-628368)) (w:=(-202670)) p1109x9_10 p1109x10_11
private theorem p1109x8_11 : Sum (page 1109) 256 96 (-477086) := join (a:=256) (n:=32) (m:=64) (z:=353952) (w:=(-831038)) p1109x8_9 p1109x9_11
private theorem p1109x5_11 : Sum (page 1109) 160 192 (-406797) := join (a:=160) (n:=96) (m:=96) (z:=70289) (w:=(-477086)) p1109x5_8 p1109x8_11
private theorem p1109x0_11 : Sum (page 1109) 0 352 (-404057) := join (a:=0) (n:=160) (m:=192) (z:=2740) (w:=(-406797)) p1109x0_5 p1109x5_11
private theorem p1109x11_12 : Sum (page 1109) 352 32 377637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x12_13 : Sum (page 1109) 384 32 288680 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x11_13 : Sum (page 1109) 352 64 666317 := join (a:=352) (n:=32) (m:=32) (z:=377637) (w:=288680) p1109x11_12 p1109x12_13
private theorem p1109x13_14 : Sum (page 1109) 416 32 (-8958) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x14_15 : Sum (page 1109) 448 32 (-200750) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x15_16 : Sum (page 1109) 480 32 (-255799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x14_16 : Sum (page 1109) 448 64 (-456549) := join (a:=448) (n:=32) (m:=32) (z:=(-200750)) (w:=(-255799)) p1109x14_15 p1109x15_16
private theorem p1109x13_16 : Sum (page 1109) 416 96 (-465507) := join (a:=416) (n:=32) (m:=64) (z:=(-8958)) (w:=(-456549)) p1109x13_14 p1109x14_16
private theorem p1109x11_16 : Sum (page 1109) 352 160 200810 := join (a:=352) (n:=64) (m:=96) (z:=666317) (w:=(-465507)) p1109x11_13 p1109x13_16
private theorem p1109x16_17 : Sum (page 1109) 512 32 218579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x17_18 : Sum (page 1109) 544 32 (-262120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x18_19 : Sum (page 1109) 576 32 (-5225) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x17_19 : Sum (page 1109) 544 64 (-267345) := join (a:=544) (n:=32) (m:=32) (z:=(-262120)) (w:=(-5225)) p1109x17_18 p1109x18_19
private theorem p1109x16_19 : Sum (page 1109) 512 96 (-48766) := join (a:=512) (n:=32) (m:=64) (z:=218579) (w:=(-267345)) p1109x16_17 p1109x17_19
private theorem p1109x19_20 : Sum (page 1109) 608 32 438097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x20_21 : Sum (page 1109) 640 32 38288 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x21_22 : Sum (page 1109) 672 32 (-54633) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1109x20_22 : Sum (page 1109) 640 64 (-16345) := join (a:=640) (n:=32) (m:=32) (z:=38288) (w:=(-54633)) p1109x20_21 p1109x21_22
private theorem p1109x19_22 : Sum (page 1109) 608 96 421752 := join (a:=608) (n:=32) (m:=64) (z:=438097) (w:=(-16345)) p1109x19_20 p1109x20_22
private theorem p1109x16_22 : Sum (page 1109) 512 192 372986 := join (a:=512) (n:=96) (m:=96) (z:=(-48766)) (w:=421752) p1109x16_19 p1109x19_22
private theorem p1109x11_22 : Sum (page 1109) 352 352 573796 := join (a:=352) (n:=160) (m:=192) (z:=200810) (w:=372986) p1109x11_16 p1109x16_22
private theorem p1109x0_22 : Sum (page 1109) 0 704 169739 := join (a:=0) (n:=352) (m:=352) (z:=(-404057)) (w:=573796) p1109x0_11 p1109x11_22
private theorem r1109 : Mixed 1109 1110 := rect_one (certify (K:=1250) (blocks:=704) (s:=(-9738)) (t:=169739) (by decide +kernel) s1109x0_7 p1109x0_22 (by decide +kernel))
private theorem g1109 : Mixed 1110 1117 := from_sparse (skip_interval (n:=7) (w:=0x100a02018201602) (by decide +kernel))
private theorem s1117x0_1 : Sum (candidate 1117) 1 192 (-7479) := checked (by decide +kernel)
private theorem s1117x1_2 : Sum (candidate 1117) 193 192 16647 := checked (by decide +kernel)
private theorem s1117x2_3 : Sum (candidate 1117) 385 192 (-591) := checked (by decide +kernel)
private theorem s1117x1_3 : Sum (candidate 1117) 193 384 16056 := join (a:=193) (n:=192) (m:=192) (z:=16647) (w:=(-591)) s1117x1_2 s1117x2_3
private theorem s1117x0_3 : Sum (candidate 1117) 1 576 8577 := join (a:=1) (n:=192) (m:=384) (z:=(-7479)) (w:=16056) s1117x0_1 s1117x1_3
private theorem s1117x3_4 : Sum (candidate 1117) 577 192 (-19631) := checked (by decide +kernel)
private theorem s1117x4_5 : Sum (candidate 1117) 769 192 20515 := checked (by decide +kernel)
private theorem s1117x3_5 : Sum (candidate 1117) 577 384 884 := join (a:=577) (n:=192) (m:=192) (z:=(-19631)) (w:=20515) s1117x3_4 s1117x4_5
private theorem s1117x5_6 : Sum (candidate 1117) 961 192 (-25371) := checked (by decide +kernel)
private theorem s1117x6_7 : Sum (candidate 1117) 1153 93 6707 := checked (by decide +kernel)
private theorem s1117x5_7 : Sum (candidate 1117) 961 285 (-18664) := join (a:=961) (n:=192) (m:=93) (z:=(-25371)) (w:=6707) s1117x5_6 s1117x6_7
private theorem s1117x3_7 : Sum (candidate 1117) 577 669 (-17780) := join (a:=577) (n:=384) (m:=285) (z:=884) (w:=(-18664)) s1117x3_5 s1117x5_7
private theorem s1117x0_7 : Sum (candidate 1117) 1 1245 (-9203) := join (a:=1) (n:=576) (m:=669) (z:=8577) (w:=(-17780)) s1117x0_3 s1117x3_7
private theorem p1117x0_1 : Sum (page 1117) 0 32 824733 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x1_2 : Sum (page 1117) 32 32 (-664560) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x0_2 : Sum (page 1117) 0 64 160173 := join (a:=0) (n:=32) (m:=32) (z:=824733) (w:=(-664560)) p1117x0_1 p1117x1_2
private theorem p1117x2_3 : Sum (page 1117) 64 32 (-849198) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x3_4 : Sum (page 1117) 96 32 602333 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x4_5 : Sum (page 1117) 128 32 89395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x3_5 : Sum (page 1117) 96 64 691728 := join (a:=96) (n:=32) (m:=32) (z:=602333) (w:=89395) p1117x3_4 p1117x4_5
private theorem p1117x2_5 : Sum (page 1117) 64 96 (-157470) := join (a:=64) (n:=32) (m:=64) (z:=(-849198)) (w:=691728) p1117x2_3 p1117x3_5
private theorem p1117x0_5 : Sum (page 1117) 0 160 2703 := join (a:=0) (n:=64) (m:=96) (z:=160173) (w:=(-157470)) p1117x0_2 p1117x2_5
private theorem p1117x5_6 : Sum (page 1117) 160 32 29063 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x6_7 : Sum (page 1117) 192 32 (-392373) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x7_8 : Sum (page 1117) 224 32 433026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x6_8 : Sum (page 1117) 192 64 40653 := join (a:=192) (n:=32) (m:=32) (z:=(-392373)) (w:=433026) p1117x6_7 p1117x7_8
private theorem p1117x5_8 : Sum (page 1117) 160 96 69716 := join (a:=160) (n:=32) (m:=64) (z:=29063) (w:=40653) p1117x5_6 p1117x6_8
private theorem p1117x8_9 : Sum (page 1117) 256 32 351455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x9_10 : Sum (page 1117) 288 32 (-623810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x10_11 : Sum (page 1117) 320 32 (-201200) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x9_11 : Sum (page 1117) 288 64 (-825010) := join (a:=288) (n:=32) (m:=32) (z:=(-623810)) (w:=(-201200)) p1117x9_10 p1117x10_11
private theorem p1117x8_11 : Sum (page 1117) 256 96 (-473555) := join (a:=256) (n:=32) (m:=64) (z:=351455) (w:=(-825010)) p1117x8_9 p1117x9_11
private theorem p1117x5_11 : Sum (page 1117) 160 192 (-403839) := join (a:=160) (n:=96) (m:=96) (z:=69716) (w:=(-473555)) p1117x5_8 p1117x8_11
private theorem p1117x0_11 : Sum (page 1117) 0 352 (-401136) := join (a:=0) (n:=160) (m:=192) (z:=2703) (w:=(-403839)) p1117x0_5 p1117x5_11
private theorem p1117x11_12 : Sum (page 1117) 352 32 374943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x12_13 : Sum (page 1117) 384 32 286669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x11_13 : Sum (page 1117) 352 64 661612 := join (a:=352) (n:=32) (m:=32) (z:=374943) (w:=286669) p1117x11_12 p1117x12_13
private theorem p1117x13_14 : Sum (page 1117) 416 32 (-8822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x14_15 : Sum (page 1117) 448 32 (-199306) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x15_16 : Sum (page 1117) 480 32 (-253910) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x14_16 : Sum (page 1117) 448 64 (-453216) := join (a:=448) (n:=32) (m:=32) (z:=(-199306)) (w:=(-253910)) p1117x14_15 p1117x15_16
private theorem p1117x13_16 : Sum (page 1117) 416 96 (-462038) := join (a:=416) (n:=32) (m:=64) (z:=(-8822)) (w:=(-453216)) p1117x13_14 p1117x14_16
private theorem p1117x11_16 : Sum (page 1117) 352 160 199574 := join (a:=352) (n:=64) (m:=96) (z:=661612) (w:=(-462038)) p1117x11_13 p1117x13_16
private theorem p1117x16_17 : Sum (page 1117) 512 32 216943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x17_18 : Sum (page 1117) 544 32 (-260324) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x18_19 : Sum (page 1117) 576 32 (-5151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x17_19 : Sum (page 1117) 544 64 (-265475) := join (a:=544) (n:=32) (m:=32) (z:=(-260324)) (w:=(-5151)) p1117x17_18 p1117x18_19
private theorem p1117x16_19 : Sum (page 1117) 512 96 (-48532) := join (a:=512) (n:=32) (m:=64) (z:=216943) (w:=(-265475)) p1117x16_17 p1117x17_19
private theorem p1117x19_20 : Sum (page 1117) 608 32 434930 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x20_21 : Sum (page 1117) 640 32 38015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x21_22 : Sum (page 1117) 672 30 4228 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1117x20_22 : Sum (page 1117) 640 62 42243 := join (a:=640) (n:=32) (m:=30) (z:=38015) (w:=4228) p1117x20_21 p1117x21_22
private theorem p1117x19_22 : Sum (page 1117) 608 94 477173 := join (a:=608) (n:=32) (m:=62) (z:=434930) (w:=42243) p1117x19_20 p1117x20_22
private theorem p1117x16_22 : Sum (page 1117) 512 190 428641 := join (a:=512) (n:=96) (m:=94) (z:=(-48532)) (w:=477173) p1117x16_19 p1117x19_22
private theorem p1117x11_22 : Sum (page 1117) 352 350 628215 := join (a:=352) (n:=160) (m:=190) (z:=199574) (w:=428641) p1117x11_16 p1117x16_22
private theorem p1117x0_22 : Sum (page 1117) 0 702 227079 := join (a:=0) (n:=352) (m:=350) (z:=(-401136)) (w:=628215) p1117x0_11 p1117x11_22
private theorem r1117 : Mixed 1117 1118 := rect_one (certify (K:=1245) (blocks:=702) (s:=(-9203)) (t:=227079) (by decide +kernel) s1117x0_7 p1117x0_22 (by decide +kernel))
private theorem g1117 : Mixed 1118 1123 := from_sparse (skip_interval (n:=5) (w:=0x2098800602) (by decide +kernel))
private theorem s1123x0_1 : Sum (candidate 1123) 1 192 (-7337) := checked (by decide +kernel)
private theorem s1123x1_2 : Sum (candidate 1123) 193 192 16177 := checked (by decide +kernel)
private theorem s1123x2_3 : Sum (candidate 1123) 385 192 (-1075) := checked (by decide +kernel)
private theorem s1123x1_3 : Sum (candidate 1123) 193 384 15102 := join (a:=193) (n:=192) (m:=192) (z:=16177) (w:=(-1075)) s1123x1_2 s1123x2_3
private theorem s1123x0_3 : Sum (candidate 1123) 1 576 7765 := join (a:=1) (n:=192) (m:=384) (z:=(-7337)) (w:=15102) s1123x0_1 s1123x1_3
private theorem s1123x3_4 : Sum (candidate 1123) 577 192 (-18617) := checked (by decide +kernel)
private theorem s1123x4_5 : Sum (candidate 1123) 769 192 19123 := checked (by decide +kernel)
private theorem s1123x3_5 : Sum (candidate 1123) 577 384 506 := join (a:=577) (n:=192) (m:=192) (z:=(-18617)) (w:=19123) s1123x3_4 s1123x4_5
private theorem s1123x5_6 : Sum (candidate 1123) 961 192 (-23574) := checked (by decide +kernel)
private theorem s1123x6_7 : Sum (candidate 1123) 1153 90 6963 := checked (by decide +kernel)
private theorem s1123x5_7 : Sum (candidate 1123) 961 282 (-16611) := join (a:=961) (n:=192) (m:=90) (z:=(-23574)) (w:=6963) s1123x5_6 s1123x6_7
private theorem s1123x3_7 : Sum (candidate 1123) 577 666 (-16105) := join (a:=577) (n:=384) (m:=282) (z:=506) (w:=(-16611)) s1123x3_5 s1123x5_7
private theorem s1123x0_7 : Sum (candidate 1123) 1 1242 (-8340) := join (a:=1) (n:=576) (m:=666) (z:=7765) (w:=(-16105)) s1123x0_3 s1123x3_7
private theorem p1123x0_1 : Sum (page 1123) 0 32 820267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x1_2 : Sum (page 1123) 32 32 (-660993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x0_2 : Sum (page 1123) 0 64 159274 := join (a:=0) (n:=32) (m:=32) (z:=820267) (w:=(-660993)) p1123x0_1 p1123x1_2
private theorem p1123x2_3 : Sum (page 1123) 64 32 (-844648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x3_4 : Sum (page 1123) 96 32 599061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x4_5 : Sum (page 1123) 128 32 89043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x3_5 : Sum (page 1123) 96 64 688104 := join (a:=96) (n:=32) (m:=32) (z:=599061) (w:=89043) p1123x3_4 p1123x4_5
private theorem p1123x2_5 : Sum (page 1123) 64 96 (-156544) := join (a:=64) (n:=32) (m:=64) (z:=(-844648)) (w:=688104) p1123x2_3 p1123x3_5
private theorem p1123x0_5 : Sum (page 1123) 0 160 2730 := join (a:=0) (n:=64) (m:=96) (z:=159274) (w:=(-156544)) p1123x0_2 p1123x2_5
private theorem p1123x5_6 : Sum (page 1123) 160 32 28863 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x6_7 : Sum (page 1123) 192 32 (-390233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x7_8 : Sum (page 1123) 224 32 430743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x6_8 : Sum (page 1123) 192 64 40510 := join (a:=192) (n:=32) (m:=32) (z:=(-390233)) (w:=430743) p1123x6_7 p1123x7_8
private theorem p1123x5_8 : Sum (page 1123) 160 96 69373 := join (a:=160) (n:=32) (m:=64) (z:=28863) (w:=40510) p1123x5_6 p1123x6_8
private theorem p1123x8_9 : Sum (page 1123) 256 32 349439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x9_10 : Sum (page 1123) 288 32 (-620553) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x10_11 : Sum (page 1123) 320 32 (-200246) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x9_11 : Sum (page 1123) 288 64 (-820799) := join (a:=288) (n:=32) (m:=32) (z:=(-620553)) (w:=(-200246)) p1123x9_10 p1123x10_11
private theorem p1123x8_11 : Sum (page 1123) 256 96 (-471360) := join (a:=256) (n:=32) (m:=64) (z:=349439) (w:=(-820799)) p1123x8_9 p1123x9_11
private theorem p1123x5_11 : Sum (page 1123) 160 192 (-401987) := join (a:=160) (n:=96) (m:=96) (z:=69373) (w:=(-471360)) p1123x5_8 p1123x8_11
private theorem p1123x0_11 : Sum (page 1123) 0 352 (-399257) := join (a:=0) (n:=160) (m:=192) (z:=2730) (w:=(-401987)) p1123x0_5 p1123x5_11
private theorem p1123x11_12 : Sum (page 1123) 352 32 372863 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x12_13 : Sum (page 1123) 384 32 285141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x11_13 : Sum (page 1123) 352 64 658004 := join (a:=352) (n:=32) (m:=32) (z:=372863) (w:=285141) p1123x11_12 p1123x12_13
private theorem p1123x13_14 : Sum (page 1123) 416 32 (-8868) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x14_15 : Sum (page 1123) 448 32 (-198267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x15_16 : Sum (page 1123) 480 32 (-252606) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x14_16 : Sum (page 1123) 448 64 (-450873) := join (a:=448) (n:=32) (m:=32) (z:=(-198267)) (w:=(-252606)) p1123x14_15 p1123x15_16
private theorem p1123x13_16 : Sum (page 1123) 416 96 (-459741) := join (a:=416) (n:=32) (m:=64) (z:=(-8868)) (w:=(-450873)) p1123x13_14 p1123x14_16
private theorem p1123x11_16 : Sum (page 1123) 352 160 198263 := join (a:=352) (n:=64) (m:=96) (z:=658004) (w:=(-459741)) p1123x11_13 p1123x13_16
private theorem p1123x16_17 : Sum (page 1123) 512 32 215857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x17_18 : Sum (page 1123) 544 32 (-258824) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x18_19 : Sum (page 1123) 576 32 (-5077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x17_19 : Sum (page 1123) 544 64 (-263901) := join (a:=544) (n:=32) (m:=32) (z:=(-258824)) (w:=(-5077)) p1123x17_18 p1123x18_19
private theorem p1123x16_19 : Sum (page 1123) 512 96 (-48044) := join (a:=512) (n:=32) (m:=64) (z:=215857) (w:=(-263901)) p1123x16_17 p1123x17_19
private theorem p1123x19_20 : Sum (page 1123) 608 32 432596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x20_21 : Sum (page 1123) 640 32 37826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x21_22 : Sum (page 1123) 672 28 (-65245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1123x20_22 : Sum (page 1123) 640 60 (-27419) := join (a:=640) (n:=32) (m:=28) (z:=37826) (w:=(-65245)) p1123x20_21 p1123x21_22
private theorem p1123x19_22 : Sum (page 1123) 608 92 405177 := join (a:=608) (n:=32) (m:=60) (z:=432596) (w:=(-27419)) p1123x19_20 p1123x20_22
private theorem p1123x16_22 : Sum (page 1123) 512 188 357133 := join (a:=512) (n:=96) (m:=92) (z:=(-48044)) (w:=405177) p1123x16_19 p1123x19_22
private theorem p1123x11_22 : Sum (page 1123) 352 348 555396 := join (a:=352) (n:=160) (m:=188) (z:=198263) (w:=357133) p1123x11_16 p1123x16_22
private theorem p1123x0_22 : Sum (page 1123) 0 700 156139 := join (a:=0) (n:=352) (m:=348) (z:=(-399257)) (w:=555396) p1123x0_11 p1123x11_22
private theorem r1123 : Mixed 1123 1124 := rect_one (certify (K:=1242) (blocks:=700) (s:=(-8340)) (t:=156139) (by decide +kernel) s1123x0_7 p1123x0_22 (by decide +kernel))
private theorem g1123 : Mixed 1124 1129 := from_sparse (skip_interval (n:=5) (w:=0x80b8081204) (by decide +kernel))
private theorem s1129x0_1 : Sum (candidate 1129) 1 192 (-5764) := checked (by decide +kernel)
private theorem s1129x1_2 : Sum (candidate 1129) 193 192 14629 := checked (by decide +kernel)
private theorem s1129x2_3 : Sum (candidate 1129) 385 192 (-1244) := checked (by decide +kernel)
private theorem s1129x1_3 : Sum (candidate 1129) 193 384 13385 := join (a:=193) (n:=192) (m:=192) (z:=14629) (w:=(-1244)) s1129x1_2 s1129x2_3
private theorem s1129x0_3 : Sum (candidate 1129) 1 576 7621 := join (a:=1) (n:=192) (m:=384) (z:=(-5764)) (w:=13385) s1129x0_1 s1129x1_3
private theorem s1129x3_4 : Sum (candidate 1129) 577 192 (-18018) := checked (by decide +kernel)
private theorem s1129x4_5 : Sum (candidate 1129) 769 192 17023 := checked (by decide +kernel)
private theorem s1129x3_5 : Sum (candidate 1129) 577 384 (-995) := join (a:=577) (n:=192) (m:=192) (z:=(-18018)) (w:=17023) s1129x3_4 s1129x4_5
private theorem s1129x5_6 : Sum (candidate 1129) 961 192 (-21571) := checked (by decide +kernel)
private theorem s1129x6_7 : Sum (candidate 1129) 1153 87 6996 := checked (by decide +kernel)
private theorem s1129x5_7 : Sum (candidate 1129) 961 279 (-14575) := join (a:=961) (n:=192) (m:=87) (z:=(-21571)) (w:=6996) s1129x5_6 s1129x6_7
private theorem s1129x3_7 : Sum (candidate 1129) 577 663 (-15570) := join (a:=577) (n:=384) (m:=279) (z:=(-995)) (w:=(-14575)) s1129x3_5 s1129x5_7
private theorem s1129x0_7 : Sum (candidate 1129) 1 1239 (-7949) := join (a:=1) (n:=576) (m:=663) (z:=7621) (w:=(-15570)) s1129x0_3 s1129x3_7
private theorem p1129x0_1 : Sum (page 1129) 0 32 815960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x1_2 : Sum (page 1129) 32 32 (-657537) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x0_2 : Sum (page 1129) 0 64 158423 := join (a:=0) (n:=32) (m:=32) (z:=815960) (w:=(-657537)) p1129x0_1 p1129x1_2
private theorem p1129x2_3 : Sum (page 1129) 64 32 (-840106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x3_4 : Sum (page 1129) 96 32 595884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x4_5 : Sum (page 1129) 128 32 88483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x3_5 : Sum (page 1129) 96 64 684367 := join (a:=96) (n:=32) (m:=32) (z:=595884) (w:=88483) p1129x3_4 p1129x4_5
private theorem p1129x2_5 : Sum (page 1129) 64 96 (-155739) := join (a:=64) (n:=32) (m:=64) (z:=(-840106)) (w:=684367) p1129x2_3 p1129x3_5
private theorem p1129x0_5 : Sum (page 1129) 0 160 2684 := join (a:=0) (n:=64) (m:=96) (z:=158423) (w:=(-155739)) p1129x0_2 p1129x2_5
private theorem p1129x5_6 : Sum (page 1129) 160 32 28695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x6_7 : Sum (page 1129) 192 32 (-388193) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x7_8 : Sum (page 1129) 224 32 428450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x6_8 : Sum (page 1129) 192 64 40257 := join (a:=192) (n:=32) (m:=32) (z:=(-388193)) (w:=428450) p1129x6_7 p1129x7_8
private theorem p1129x5_8 : Sum (page 1129) 160 96 68952 := join (a:=160) (n:=32) (m:=64) (z:=28695) (w:=40257) p1129x5_6 p1129x6_8
private theorem p1129x8_9 : Sum (page 1129) 256 32 347683 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x9_10 : Sum (page 1129) 288 32 (-617265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x10_11 : Sum (page 1129) 320 32 (-199111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x9_11 : Sum (page 1129) 288 64 (-816376) := join (a:=288) (n:=32) (m:=32) (z:=(-617265)) (w:=(-199111)) p1129x9_10 p1129x10_11
private theorem p1129x8_11 : Sum (page 1129) 256 96 (-468693) := join (a:=256) (n:=32) (m:=64) (z:=347683) (w:=(-816376)) p1129x8_9 p1129x9_11
private theorem p1129x5_11 : Sum (page 1129) 160 192 (-399741) := join (a:=160) (n:=96) (m:=96) (z:=68952) (w:=(-468693)) p1129x5_8 p1129x8_11
private theorem p1129x0_11 : Sum (page 1129) 0 352 (-397057) := join (a:=0) (n:=160) (m:=192) (z:=2684) (w:=(-399741)) p1129x0_5 p1129x5_11
private theorem p1129x11_12 : Sum (page 1129) 352 32 370941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x12_13 : Sum (page 1129) 384 32 283634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x11_13 : Sum (page 1129) 352 64 654575 := join (a:=352) (n:=32) (m:=32) (z:=370941) (w:=283634) p1129x11_12 p1129x12_13
private theorem p1129x13_14 : Sum (page 1129) 416 32 (-8842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x14_15 : Sum (page 1129) 448 32 (-197194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x15_16 : Sum (page 1129) 480 32 (-251270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x14_16 : Sum (page 1129) 448 64 (-448464) := join (a:=448) (n:=32) (m:=32) (z:=(-197194)) (w:=(-251270)) p1129x14_15 p1129x15_16
private theorem p1129x13_16 : Sum (page 1129) 416 96 (-457306) := join (a:=416) (n:=32) (m:=64) (z:=(-8842)) (w:=(-448464)) p1129x13_14 p1129x14_16
private theorem p1129x11_16 : Sum (page 1129) 352 160 197269 := join (a:=352) (n:=64) (m:=96) (z:=654575) (w:=(-457306)) p1129x11_13 p1129x13_16
private theorem p1129x16_17 : Sum (page 1129) 512 32 214708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x17_18 : Sum (page 1129) 544 32 (-257485) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x18_19 : Sum (page 1129) 576 32 (-5015) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x17_19 : Sum (page 1129) 544 64 (-262500) := join (a:=544) (n:=32) (m:=32) (z:=(-257485)) (w:=(-5015)) p1129x17_18 p1129x18_19
private theorem p1129x16_19 : Sum (page 1129) 512 96 (-47792) := join (a:=512) (n:=32) (m:=64) (z:=214708) (w:=(-262500)) p1129x16_17 p1129x17_19
private theorem p1129x19_20 : Sum (page 1129) 608 32 430296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x20_21 : Sum (page 1129) 640 32 37602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x21_22 : Sum (page 1129) 672 26 (-66166) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1129x20_22 : Sum (page 1129) 640 58 (-28564) := join (a:=640) (n:=32) (m:=26) (z:=37602) (w:=(-66166)) p1129x20_21 p1129x21_22
private theorem p1129x19_22 : Sum (page 1129) 608 90 401732 := join (a:=608) (n:=32) (m:=58) (z:=430296) (w:=(-28564)) p1129x19_20 p1129x20_22
private theorem p1129x16_22 : Sum (page 1129) 512 186 353940 := join (a:=512) (n:=96) (m:=90) (z:=(-47792)) (w:=401732) p1129x16_19 p1129x19_22
private theorem p1129x11_22 : Sum (page 1129) 352 346 551209 := join (a:=352) (n:=160) (m:=186) (z:=197269) (w:=353940) p1129x11_16 p1129x16_22
private theorem p1129x0_22 : Sum (page 1129) 0 698 154152 := join (a:=0) (n:=352) (m:=346) (z:=(-397057)) (w:=551209) p1129x0_11 p1129x11_22
private theorem r1129 : Mixed 1129 1130 := rect_one (certify (K:=1239) (blocks:=698) (s:=(-7949)) (t:=154152) (by decide +kernel) s1129x0_7 p1129x0_22 (by decide +kernel))
private theorem g1129 : Mixed 1130 1151 := from_sparse (skip_interval (n:=21) (w:=0x2018103e02028201202038102202018400a02058100602) (by decide +kernel))
private theorem s1151x0_1 : Sum (candidate 1151) 1 192 (-4607) := checked (by decide +kernel)
private theorem s1151x1_2 : Sum (candidate 1151) 193 192 11392 := checked (by decide +kernel)
private theorem s1151x2_3 : Sum (candidate 1151) 385 192 (-2336) := checked (by decide +kernel)
private theorem s1151x1_3 : Sum (candidate 1151) 193 384 9056 := join (a:=193) (n:=192) (m:=192) (z:=11392) (w:=(-2336)) s1151x1_2 s1151x2_3
private theorem s1151x0_3 : Sum (candidate 1151) 1 576 4449 := join (a:=1) (n:=192) (m:=384) (z:=(-4607)) (w:=9056) s1151x0_1 s1151x1_3
private theorem s1151x3_4 : Sum (candidate 1151) 577 192 (-14461) := checked (by decide +kernel)
private theorem s1151x4_5 : Sum (candidate 1151) 769 192 12574 := checked (by decide +kernel)
private theorem s1151x3_5 : Sum (candidate 1151) 577 384 (-1887) := join (a:=577) (n:=192) (m:=192) (z:=(-14461)) (w:=12574) s1151x3_4 s1151x4_5
private theorem s1151x5_6 : Sum (candidate 1151) 961 192 (-15523) := checked (by decide +kernel)
private theorem s1151x6_7 : Sum (candidate 1151) 1153 75 6746 := checked (by decide +kernel)
private theorem s1151x5_7 : Sum (candidate 1151) 961 267 (-8777) := join (a:=961) (n:=192) (m:=75) (z:=(-15523)) (w:=6746) s1151x5_6 s1151x6_7
private theorem s1151x3_7 : Sum (candidate 1151) 577 651 (-10664) := join (a:=577) (n:=384) (m:=267) (z:=(-1887)) (w:=(-8777)) s1151x3_5 s1151x5_7
private theorem s1151x0_7 : Sum (candidate 1151) 1 1227 (-6215) := join (a:=1) (n:=576) (m:=651) (z:=4449) (w:=(-10664)) s1151x0_3 s1151x3_7
private theorem p1151x0_1 : Sum (page 1151) 0 32 800372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x1_2 : Sum (page 1151) 32 32 (-644946) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x0_2 : Sum (page 1151) 0 64 155426 := join (a:=0) (n:=32) (m:=32) (z:=800372) (w:=(-644946)) p1151x0_1 p1151x1_2
private theorem p1151x2_3 : Sum (page 1151) 64 32 (-824174) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x3_4 : Sum (page 1151) 96 32 584531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x4_5 : Sum (page 1151) 128 32 86891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x3_5 : Sum (page 1151) 96 64 671422 := join (a:=96) (n:=32) (m:=32) (z:=584531) (w:=86891) p1151x3_4 p1151x4_5
private theorem p1151x2_5 : Sum (page 1151) 64 96 (-152752) := join (a:=64) (n:=32) (m:=64) (z:=(-824174)) (w:=671422) p1151x2_3 p1151x3_5
private theorem p1151x0_5 : Sum (page 1151) 0 160 2674 := join (a:=0) (n:=64) (m:=96) (z:=155426) (w:=(-152752)) p1151x0_2 p1151x2_5
private theorem p1151x5_6 : Sum (page 1151) 160 32 28194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x6_7 : Sum (page 1151) 192 32 (-380714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x7_8 : Sum (page 1151) 224 32 420141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x6_8 : Sum (page 1151) 192 64 39427 := join (a:=192) (n:=32) (m:=32) (z:=(-380714)) (w:=420141) p1151x6_7 p1151x7_8
private theorem p1151x5_8 : Sum (page 1151) 160 96 67621 := join (a:=160) (n:=32) (m:=64) (z:=28194) (w:=39427) p1151x5_6 p1151x6_8
private theorem p1151x8_9 : Sum (page 1151) 256 32 341119 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x9_10 : Sum (page 1151) 288 32 (-605408) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x10_11 : Sum (page 1151) 320 32 (-195306) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x9_11 : Sum (page 1151) 288 64 (-800714) := join (a:=288) (n:=32) (m:=32) (z:=(-605408)) (w:=(-195306)) p1151x9_10 p1151x10_11
private theorem p1151x8_11 : Sum (page 1151) 256 96 (-459595) := join (a:=256) (n:=32) (m:=64) (z:=341119) (w:=(-800714)) p1151x8_9 p1151x9_11
private theorem p1151x5_11 : Sum (page 1151) 160 192 (-391974) := join (a:=160) (n:=96) (m:=96) (z:=67621) (w:=(-459595)) p1151x5_8 p1151x8_11
private theorem p1151x0_11 : Sum (page 1151) 0 352 (-389300) := join (a:=0) (n:=160) (m:=192) (z:=2674) (w:=(-391974)) p1151x0_5 p1151x5_11
private theorem p1151x11_12 : Sum (page 1151) 352 32 363853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x12_13 : Sum (page 1151) 384 32 278151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x11_13 : Sum (page 1151) 352 64 642004 := join (a:=352) (n:=32) (m:=32) (z:=363853) (w:=278151) p1151x11_12 p1151x12_13
private theorem p1151x13_14 : Sum (page 1151) 416 32 (-8744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x14_15 : Sum (page 1151) 448 32 (-193390) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x15_16 : Sum (page 1151) 480 32 (-246369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x14_16 : Sum (page 1151) 448 64 (-439759) := join (a:=448) (n:=32) (m:=32) (z:=(-193390)) (w:=(-246369)) p1151x14_15 p1151x15_16
private theorem p1151x13_16 : Sum (page 1151) 416 96 (-448503) := join (a:=416) (n:=32) (m:=64) (z:=(-8744)) (w:=(-439759)) p1151x13_14 p1151x14_16
private theorem p1151x11_16 : Sum (page 1151) 352 160 193501 := join (a:=352) (n:=64) (m:=96) (z:=642004) (w:=(-448503)) p1151x11_13 p1151x13_16
private theorem p1151x16_17 : Sum (page 1151) 512 32 210550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x17_18 : Sum (page 1151) 544 32 (-252599) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x18_19 : Sum (page 1151) 576 32 (-4932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x17_19 : Sum (page 1151) 544 64 (-257531) := join (a:=544) (n:=32) (m:=32) (z:=(-252599)) (w:=(-4932)) p1151x17_18 p1151x18_19
private theorem p1151x16_19 : Sum (page 1151) 512 96 (-46981) := join (a:=512) (n:=32) (m:=64) (z:=210550) (w:=(-257531)) p1151x16_17 p1151x17_19
private theorem p1151x19_20 : Sum (page 1151) 608 32 422035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x20_21 : Sum (page 1151) 640 32 36806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x21_22 : Sum (page 1151) 672 19 (-27022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1151x20_22 : Sum (page 1151) 640 51 9784 := join (a:=640) (n:=32) (m:=19) (z:=36806) (w:=(-27022)) p1151x20_21 p1151x21_22
private theorem p1151x19_22 : Sum (page 1151) 608 83 431819 := join (a:=608) (n:=32) (m:=51) (z:=422035) (w:=9784) p1151x19_20 p1151x20_22
private theorem p1151x16_22 : Sum (page 1151) 512 179 384838 := join (a:=512) (n:=96) (m:=83) (z:=(-46981)) (w:=431819) p1151x16_19 p1151x19_22
private theorem p1151x11_22 : Sum (page 1151) 352 339 578339 := join (a:=352) (n:=160) (m:=179) (z:=193501) (w:=384838) p1151x11_16 p1151x16_22
private theorem p1151x0_22 : Sum (page 1151) 0 691 189039 := join (a:=0) (n:=352) (m:=339) (z:=(-389300)) (w:=578339) p1151x0_11 p1151x11_22
private theorem r1151 : Mixed 1151 1152 := rect_one (certify (K:=1227) (blocks:=691) (s:=(-6215)) (t:=189039) (by decide +kernel) s1151x0_7 p1151x0_22 (by decide +kernel))
private theorem g1151 : Mixed 1152 1153 := from_sparse (skip_interval (n:=1) (w:=0x9) (by decide +kernel))
private theorem s1153x0_1 : Sum (candidate 1153) 1 192 (-4774) := checked (by decide +kernel)
private theorem s1153x1_2 : Sum (candidate 1153) 193 192 11248 := checked (by decide +kernel)
private theorem s1153x2_3 : Sum (candidate 1153) 385 192 (-2593) := checked (by decide +kernel)
private theorem s1153x1_3 : Sum (candidate 1153) 193 384 8655 := join (a:=193) (n:=192) (m:=192) (z:=11248) (w:=(-2593)) s1153x1_2 s1153x2_3
private theorem s1153x0_3 : Sum (candidate 1153) 1 576 3881 := join (a:=1) (n:=192) (m:=384) (z:=(-4774)) (w:=8655) s1153x0_1 s1153x1_3
private theorem s1153x3_4 : Sum (candidate 1153) 577 192 (-13961) := checked (by decide +kernel)
private theorem s1153x4_5 : Sum (candidate 1153) 769 192 12304 := checked (by decide +kernel)
private theorem s1153x3_5 : Sum (candidate 1153) 577 384 (-1657) := join (a:=577) (n:=192) (m:=192) (z:=(-13961)) (w:=12304) s1153x3_4 s1153x4_5
private theorem s1153x5_6 : Sum (candidate 1153) 961 192 (-15031) := checked (by decide +kernel)
private theorem s1153x6_7 : Sum (candidate 1153) 1153 73 6592 := checked (by decide +kernel)
private theorem s1153x5_7 : Sum (candidate 1153) 961 265 (-8439) := join (a:=961) (n:=192) (m:=73) (z:=(-15031)) (w:=6592) s1153x5_6 s1153x6_7
private theorem s1153x3_7 : Sum (candidate 1153) 577 649 (-10096) := join (a:=577) (n:=384) (m:=265) (z:=(-1657)) (w:=(-8439)) s1153x3_5 s1153x5_7
private theorem s1153x0_7 : Sum (candidate 1153) 1 1225 (-6215) := join (a:=1) (n:=576) (m:=649) (z:=3881) (w:=(-10096)) s1153x0_3 s1153x3_7
private theorem p1153x0_1 : Sum (page 1153) 0 32 798953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x1_2 : Sum (page 1153) 32 32 (-643863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x0_2 : Sum (page 1153) 0 64 155090 := join (a:=0) (n:=32) (m:=32) (z:=798953) (w:=(-643863)) p1153x0_1 p1153x1_2
private theorem p1153x2_3 : Sum (page 1153) 64 32 (-822705) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x3_4 : Sum (page 1153) 96 32 583539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x4_5 : Sum (page 1153) 128 32 86734 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x3_5 : Sum (page 1153) 96 64 670273 := join (a:=96) (n:=32) (m:=32) (z:=583539) (w:=86734) p1153x3_4 p1153x4_5
private theorem p1153x2_5 : Sum (page 1153) 64 96 (-152432) := join (a:=64) (n:=32) (m:=64) (z:=(-822705)) (w:=670273) p1153x2_3 p1153x3_5
private theorem p1153x0_5 : Sum (page 1153) 0 160 2658 := join (a:=0) (n:=64) (m:=96) (z:=155090) (w:=(-152432)) p1153x0_2 p1153x2_5
private theorem p1153x5_6 : Sum (page 1153) 160 32 28115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x6_7 : Sum (page 1153) 192 32 (-380022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x7_8 : Sum (page 1153) 224 32 419459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x6_8 : Sum (page 1153) 192 64 39437 := join (a:=192) (n:=32) (m:=32) (z:=(-380022)) (w:=419459) p1153x6_7 p1153x7_8
private theorem p1153x5_8 : Sum (page 1153) 160 96 67552 := join (a:=160) (n:=32) (m:=64) (z:=28115) (w:=39437) p1153x5_6 p1153x6_8
private theorem p1153x8_9 : Sum (page 1153) 256 32 340478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x9_10 : Sum (page 1153) 288 32 (-604355) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x10_11 : Sum (page 1153) 320 32 (-194991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x9_11 : Sum (page 1153) 288 64 (-799346) := join (a:=288) (n:=32) (m:=32) (z:=(-604355)) (w:=(-194991)) p1153x9_10 p1153x10_11
private theorem p1153x8_11 : Sum (page 1153) 256 96 (-458868) := join (a:=256) (n:=32) (m:=64) (z:=340478) (w:=(-799346)) p1153x8_9 p1153x9_11
private theorem p1153x5_11 : Sum (page 1153) 160 192 (-391316) := join (a:=160) (n:=96) (m:=96) (z:=67552) (w:=(-458868)) p1153x5_8 p1153x8_11
private theorem p1153x0_11 : Sum (page 1153) 0 352 (-388658) := join (a:=0) (n:=160) (m:=192) (z:=2658) (w:=(-391316)) p1153x0_5 p1153x5_11
private theorem p1153x11_12 : Sum (page 1153) 352 32 363173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x12_13 : Sum (page 1153) 384 32 277724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x11_13 : Sum (page 1153) 352 64 640897 := join (a:=352) (n:=32) (m:=32) (z:=363173) (w:=277724) p1153x11_12 p1153x12_13
private theorem p1153x13_14 : Sum (page 1153) 416 32 (-8557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x14_15 : Sum (page 1153) 448 32 (-193079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x15_16 : Sum (page 1153) 480 32 (-245973) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x14_16 : Sum (page 1153) 448 64 (-439052) := join (a:=448) (n:=32) (m:=32) (z:=(-193079)) (w:=(-245973)) p1153x14_15 p1153x15_16
private theorem p1153x13_16 : Sum (page 1153) 416 96 (-447609) := join (a:=416) (n:=32) (m:=64) (z:=(-8557)) (w:=(-439052)) p1153x13_14 p1153x14_16
private theorem p1153x11_16 : Sum (page 1153) 352 160 193288 := join (a:=352) (n:=64) (m:=96) (z:=640897) (w:=(-447609)) p1153x11_13 p1153x13_16
private theorem p1153x16_17 : Sum (page 1153) 512 32 210239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x17_18 : Sum (page 1153) 544 32 (-252148) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x18_19 : Sum (page 1153) 576 32 (-5035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x17_19 : Sum (page 1153) 544 64 (-257183) := join (a:=544) (n:=32) (m:=32) (z:=(-252148)) (w:=(-5035)) p1153x17_18 p1153x18_19
private theorem p1153x16_19 : Sum (page 1153) 512 96 (-46944) := join (a:=512) (n:=32) (m:=64) (z:=210239) (w:=(-257183)) p1153x16_17 p1153x17_19
private theorem p1153x19_20 : Sum (page 1153) 608 32 421314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x20_21 : Sum (page 1153) 640 32 36730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x21_22 : Sum (page 1153) 672 19 (-26989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1153x20_22 : Sum (page 1153) 640 51 9741 := join (a:=640) (n:=32) (m:=19) (z:=36730) (w:=(-26989)) p1153x20_21 p1153x21_22
private theorem p1153x19_22 : Sum (page 1153) 608 83 431055 := join (a:=608) (n:=32) (m:=51) (z:=421314) (w:=9741) p1153x19_20 p1153x20_22
private theorem p1153x16_22 : Sum (page 1153) 512 179 384111 := join (a:=512) (n:=96) (m:=83) (z:=(-46944)) (w:=431055) p1153x16_19 p1153x19_22
private theorem p1153x11_22 : Sum (page 1153) 352 339 577399 := join (a:=352) (n:=160) (m:=179) (z:=193288) (w:=384111) p1153x11_16 p1153x16_22
private theorem p1153x0_22 : Sum (page 1153) 0 691 188741 := join (a:=0) (n:=352) (m:=339) (z:=(-388658)) (w:=577399) p1153x0_11 p1153x11_22
private theorem r1153 : Mixed 1153 1154 := rect_one (certify (K:=1225) (blocks:=691) (s:=(-6215)) (t:=188741) (by decide +kernel) s1153x0_7 p1153x0_22 (by decide +kernel))
private theorem g1153 : Mixed 1154 1163 := from_sparse (skip_interval (n:=9) (w:=0x20d8202602068100602) (by decide +kernel))
private theorem s1163x0_1 : Sum (candidate 1163) 1 192 (-3872) := checked (by decide +kernel)
private theorem s1163x1_2 : Sum (candidate 1163) 193 192 10329 := checked (by decide +kernel)
private theorem s1163x2_3 : Sum (candidate 1163) 385 192 (-4015) := checked (by decide +kernel)
private theorem s1163x1_3 : Sum (candidate 1163) 193 384 6314 := join (a:=193) (n:=192) (m:=192) (z:=10329) (w:=(-4015)) s1163x1_2 s1163x2_3
private theorem s1163x0_3 : Sum (candidate 1163) 1 576 2442 := join (a:=1) (n:=192) (m:=384) (z:=(-3872)) (w:=6314) s1163x0_1 s1163x1_3
private theorem s1163x3_4 : Sum (candidate 1163) 577 192 (-12002) := checked (by decide +kernel)
private theorem s1163x4_5 : Sum (candidate 1163) 769 192 9935 := checked (by decide +kernel)
private theorem s1163x3_5 : Sum (candidate 1163) 577 384 (-2067) := join (a:=577) (n:=192) (m:=192) (z:=(-12002)) (w:=9935) s1163x3_4 s1163x4_5
private theorem s1163x5_6 : Sum (candidate 1163) 961 192 (-11634) := checked (by decide +kernel)
private theorem s1163x6_7 : Sum (candidate 1163) 1153 68 6110 := checked (by decide +kernel)
private theorem s1163x5_7 : Sum (candidate 1163) 961 260 (-5524) := join (a:=961) (n:=192) (m:=68) (z:=(-11634)) (w:=6110) s1163x5_6 s1163x6_7
private theorem s1163x3_7 : Sum (candidate 1163) 577 644 (-7591) := join (a:=577) (n:=384) (m:=260) (z:=(-2067)) (w:=(-5524)) s1163x3_5 s1163x5_7
private theorem s1163x0_7 : Sum (candidate 1163) 1 1220 (-5149) := join (a:=1) (n:=576) (m:=644) (z:=2442) (w:=(-7591)) s1163x0_3 s1163x3_7
private theorem p1163x0_1 : Sum (page 1163) 0 32 792120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x1_2 : Sum (page 1163) 32 32 (-638283) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x0_2 : Sum (page 1163) 0 64 153837 := join (a:=0) (n:=32) (m:=32) (z:=792120) (w:=(-638283)) p1163x0_1 p1163x1_2
private theorem p1163x2_3 : Sum (page 1163) 64 32 (-815687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x3_4 : Sum (page 1163) 96 32 578438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x4_5 : Sum (page 1163) 128 32 85978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x3_5 : Sum (page 1163) 96 64 664416 := join (a:=96) (n:=32) (m:=32) (z:=578438) (w:=85978) p1163x3_4 p1163x4_5
private theorem p1163x2_5 : Sum (page 1163) 64 96 (-151271) := join (a:=64) (n:=32) (m:=64) (z:=(-815687)) (w:=664416) p1163x2_3 p1163x3_5
private theorem p1163x0_5 : Sum (page 1163) 0 160 2566 := join (a:=0) (n:=64) (m:=96) (z:=153837) (w:=(-151271)) p1163x0_2 p1163x2_5
private theorem p1163x5_6 : Sum (page 1163) 160 32 27812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x6_7 : Sum (page 1163) 192 32 (-376749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x7_8 : Sum (page 1163) 224 32 415848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x6_8 : Sum (page 1163) 192 64 39099 := join (a:=192) (n:=32) (m:=32) (z:=(-376749)) (w:=415848) p1163x6_7 p1163x7_8
private theorem p1163x5_8 : Sum (page 1163) 160 96 66911 := join (a:=160) (n:=32) (m:=64) (z:=27812) (w:=39099) p1163x5_6 p1163x6_8
private theorem p1163x8_9 : Sum (page 1163) 256 32 337557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x9_10 : Sum (page 1163) 288 32 (-599263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x10_11 : Sum (page 1163) 320 32 (-193257) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x9_11 : Sum (page 1163) 288 64 (-792520) := join (a:=288) (n:=32) (m:=32) (z:=(-599263)) (w:=(-193257)) p1163x9_10 p1163x10_11
private theorem p1163x8_11 : Sum (page 1163) 256 96 (-454963) := join (a:=256) (n:=32) (m:=64) (z:=337557) (w:=(-792520)) p1163x8_9 p1163x9_11
private theorem p1163x5_11 : Sum (page 1163) 160 192 (-388052) := join (a:=160) (n:=96) (m:=96) (z:=66911) (w:=(-454963)) p1163x5_8 p1163x8_11
private theorem p1163x0_11 : Sum (page 1163) 0 352 (-385486) := join (a:=0) (n:=160) (m:=192) (z:=2566) (w:=(-388052)) p1163x0_5 p1163x5_11
private theorem p1163x11_12 : Sum (page 1163) 352 32 360092 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x12_13 : Sum (page 1163) 384 32 275302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x11_13 : Sum (page 1163) 352 64 635394 := join (a:=352) (n:=32) (m:=32) (z:=360092) (w:=275302) p1163x11_12 p1163x12_13
private theorem p1163x13_14 : Sum (page 1163) 416 32 (-8565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x14_15 : Sum (page 1163) 448 32 (-191423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x15_16 : Sum (page 1163) 480 32 (-243820) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x14_16 : Sum (page 1163) 448 64 (-435243) := join (a:=448) (n:=32) (m:=32) (z:=(-191423)) (w:=(-243820)) p1163x14_15 p1163x15_16
private theorem p1163x13_16 : Sum (page 1163) 416 96 (-443808) := join (a:=416) (n:=32) (m:=64) (z:=(-8565)) (w:=(-435243)) p1163x13_14 p1163x14_16
private theorem p1163x11_16 : Sum (page 1163) 352 160 191586 := join (a:=352) (n:=64) (m:=96) (z:=635394) (w:=(-443808)) p1163x11_13 p1163x13_16
private theorem p1163x16_17 : Sum (page 1163) 512 32 208418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x17_18 : Sum (page 1163) 544 32 (-249989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x18_19 : Sum (page 1163) 576 32 (-4880) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x17_19 : Sum (page 1163) 544 64 (-254869) := join (a:=544) (n:=32) (m:=32) (z:=(-249989)) (w:=(-4880)) p1163x17_18 p1163x18_19
private theorem p1163x16_19 : Sum (page 1163) 512 96 (-46451) := join (a:=512) (n:=32) (m:=64) (z:=208418) (w:=(-254869)) p1163x16_17 p1163x17_19
private theorem p1163x19_20 : Sum (page 1163) 608 32 417651 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x20_21 : Sum (page 1163) 640 32 36485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x21_22 : Sum (page 1163) 672 16 20725 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1163x20_22 : Sum (page 1163) 640 48 57210 := join (a:=640) (n:=32) (m:=16) (z:=36485) (w:=20725) p1163x20_21 p1163x21_22
private theorem p1163x19_22 : Sum (page 1163) 608 80 474861 := join (a:=608) (n:=32) (m:=48) (z:=417651) (w:=57210) p1163x19_20 p1163x20_22
private theorem p1163x16_22 : Sum (page 1163) 512 176 428410 := join (a:=512) (n:=96) (m:=80) (z:=(-46451)) (w:=474861) p1163x16_19 p1163x19_22
private theorem p1163x11_22 : Sum (page 1163) 352 336 619996 := join (a:=352) (n:=160) (m:=176) (z:=191586) (w:=428410) p1163x11_16 p1163x16_22
private theorem p1163x0_22 : Sum (page 1163) 0 688 234510 := join (a:=0) (n:=352) (m:=336) (z:=(-385486)) (w:=619996) p1163x0_11 p1163x11_22
private theorem r1163 : Mixed 1163 1164 := rect_one (certify (K:=1220) (blocks:=688) (s:=(-5149)) (t:=234510) (by decide +kernel) s1163x0_7 p1163x0_22 (by decide +kernel))
private theorem g1163 : Mixed 1164 1171 := from_sparse (skip_interval (n:=7) (w:=0x80e10018080a04) (by decide +kernel))
private theorem s1171x0_1 : Sum (candidate 1171) 1 192 (-4438) := checked (by decide +kernel)
private theorem s1171x1_2 : Sum (candidate 1171) 193 192 10495 := checked (by decide +kernel)
private theorem s1171x2_3 : Sum (candidate 1171) 385 192 (-3758) := checked (by decide +kernel)
private theorem s1171x1_3 : Sum (candidate 1171) 193 384 6737 := join (a:=193) (n:=192) (m:=192) (z:=10495) (w:=(-3758)) s1171x1_2 s1171x2_3
private theorem s1171x0_3 : Sum (candidate 1171) 1 576 2299 := join (a:=1) (n:=192) (m:=384) (z:=(-4438)) (w:=6737) s1171x0_1 s1171x1_3
private theorem s1171x3_4 : Sum (candidate 1171) 577 192 (-11458) := checked (by decide +kernel)
private theorem s1171x4_5 : Sum (candidate 1171) 769 192 8497 := checked (by decide +kernel)
private theorem s1171x3_5 : Sum (candidate 1171) 577 384 (-2961) := join (a:=577) (n:=192) (m:=192) (z:=(-11458)) (w:=8497) s1171x3_4 s1171x4_5
private theorem s1171x5_6 : Sum (candidate 1171) 961 192 (-10219) := checked (by decide +kernel)
private theorem s1171x6_7 : Sum (candidate 1171) 1153 65 6854 := checked (by decide +kernel)
private theorem s1171x5_7 : Sum (candidate 1171) 961 257 (-3365) := join (a:=961) (n:=192) (m:=65) (z:=(-10219)) (w:=6854) s1171x5_6 s1171x6_7
private theorem s1171x3_7 : Sum (candidate 1171) 577 641 (-6326) := join (a:=577) (n:=384) (m:=257) (z:=(-2961)) (w:=(-3365)) s1171x3_5 s1171x5_7
private theorem s1171x0_7 : Sum (candidate 1171) 1 1217 (-4027) := join (a:=1) (n:=576) (m:=641) (z:=2299) (w:=(-6326)) s1171x0_3 s1171x3_7
private theorem p1171x0_1 : Sum (page 1171) 0 32 786684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x1_2 : Sum (page 1171) 32 32 (-633980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x0_2 : Sum (page 1171) 0 64 152704 := join (a:=0) (n:=32) (m:=32) (z:=786684) (w:=(-633980)) p1171x0_1 p1171x1_2
private theorem p1171x2_3 : Sum (page 1171) 64 32 (-810015) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x3_4 : Sum (page 1171) 96 32 574520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x4_5 : Sum (page 1171) 128 32 85370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x3_5 : Sum (page 1171) 96 64 659890 := join (a:=96) (n:=32) (m:=32) (z:=574520) (w:=85370) p1171x3_4 p1171x4_5
private theorem p1171x2_5 : Sum (page 1171) 64 96 (-150125) := join (a:=64) (n:=32) (m:=64) (z:=(-810015)) (w:=659890) p1171x2_3 p1171x3_5
private theorem p1171x0_5 : Sum (page 1171) 0 160 2579 := join (a:=0) (n:=64) (m:=96) (z:=152704) (w:=(-150125)) p1171x0_2 p1171x2_5
private theorem p1171x5_6 : Sum (page 1171) 160 32 27634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x6_7 : Sum (page 1171) 192 32 (-374240) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x7_8 : Sum (page 1171) 224 32 413105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x6_8 : Sum (page 1171) 192 64 38865 := join (a:=192) (n:=32) (m:=32) (z:=(-374240)) (w:=413105) p1171x6_7 p1171x7_8
private theorem p1171x5_8 : Sum (page 1171) 160 96 66499 := join (a:=160) (n:=32) (m:=64) (z:=27634) (w:=38865) p1171x5_6 p1171x6_8
private theorem p1171x8_9 : Sum (page 1171) 256 32 335220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x9_10 : Sum (page 1171) 288 32 (-595020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x10_11 : Sum (page 1171) 320 32 (-191912) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x9_11 : Sum (page 1171) 288 64 (-786932) := join (a:=288) (n:=32) (m:=32) (z:=(-595020)) (w:=(-191912)) p1171x9_10 p1171x10_11
private theorem p1171x8_11 : Sum (page 1171) 256 96 (-451712) := join (a:=256) (n:=32) (m:=64) (z:=335220) (w:=(-786932)) p1171x8_9 p1171x9_11
private theorem p1171x5_11 : Sum (page 1171) 160 192 (-385213) := join (a:=160) (n:=96) (m:=96) (z:=66499) (w:=(-451712)) p1171x5_8 p1171x8_11
private theorem p1171x0_11 : Sum (page 1171) 0 352 (-382634) := join (a:=0) (n:=160) (m:=192) (z:=2579) (w:=(-385213)) p1171x0_5 p1171x5_11
private theorem p1171x11_12 : Sum (page 1171) 352 32 357636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x12_13 : Sum (page 1171) 384 32 273383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x11_13 : Sum (page 1171) 352 64 631019 := join (a:=352) (n:=32) (m:=32) (z:=357636) (w:=273383) p1171x11_12 p1171x12_13
private theorem p1171x13_14 : Sum (page 1171) 416 32 (-8524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x14_15 : Sum (page 1171) 448 32 (-190113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x15_16 : Sum (page 1171) 480 32 (-242237) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x14_16 : Sum (page 1171) 448 64 (-432350) := join (a:=448) (n:=32) (m:=32) (z:=(-190113)) (w:=(-242237)) p1171x14_15 p1171x15_16
private theorem p1171x13_16 : Sum (page 1171) 416 96 (-440874) := join (a:=416) (n:=32) (m:=64) (z:=(-8524)) (w:=(-432350)) p1171x13_14 p1171x14_16
private theorem p1171x11_16 : Sum (page 1171) 352 160 190145 := join (a:=352) (n:=64) (m:=96) (z:=631019) (w:=(-440874)) p1171x11_13 p1171x13_16
private theorem p1171x16_17 : Sum (page 1171) 512 32 206994 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x17_18 : Sum (page 1171) 544 32 (-248195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x18_19 : Sum (page 1171) 576 32 (-4919) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x17_19 : Sum (page 1171) 544 64 (-253114) := join (a:=544) (n:=32) (m:=32) (z:=(-248195)) (w:=(-4919)) p1171x17_18 p1171x18_19
private theorem p1171x16_19 : Sum (page 1171) 512 96 (-46120) := join (a:=512) (n:=32) (m:=64) (z:=206994) (w:=(-253114)) p1171x16_17 p1171x17_19
private theorem p1171x19_20 : Sum (page 1171) 608 32 414782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x20_21 : Sum (page 1171) 640 32 36212 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x21_22 : Sum (page 1171) 672 13 63034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1171x20_22 : Sum (page 1171) 640 45 99246 := join (a:=640) (n:=32) (m:=13) (z:=36212) (w:=63034) p1171x20_21 p1171x21_22
private theorem p1171x19_22 : Sum (page 1171) 608 77 514028 := join (a:=608) (n:=32) (m:=45) (z:=414782) (w:=99246) p1171x19_20 p1171x20_22
private theorem p1171x16_22 : Sum (page 1171) 512 173 467908 := join (a:=512) (n:=96) (m:=77) (z:=(-46120)) (w:=514028) p1171x16_19 p1171x19_22
private theorem p1171x11_22 : Sum (page 1171) 352 333 658053 := join (a:=352) (n:=160) (m:=173) (z:=190145) (w:=467908) p1171x11_16 p1171x16_22
private theorem p1171x0_22 : Sum (page 1171) 0 685 275419 := join (a:=0) (n:=352) (m:=333) (z:=(-382634)) (w:=658053) p1171x0_11 p1171x11_22
private theorem r1171 : Mixed 1171 1172 := rect_one (certify (K:=1217) (blocks:=685) (s:=(-4027)) (t:=275419) (by decide +kernel) s1171x0_7 p1171x0_22 (by decide +kernel))
private theorem g1171 : Mixed 1172 1181 := from_sparse (skip_interval (n:=9) (w:=0x40480816080c8080604) (by decide +kernel))
private theorem s1181x0_1 : Sum (candidate 1181) 1 192 (-3182) := checked (by decide +kernel)
private theorem s1181x1_2 : Sum (candidate 1181) 193 192 8635 := checked (by decide +kernel)
private theorem s1181x2_3 : Sum (candidate 1181) 385 192 (-3948) := checked (by decide +kernel)
private theorem s1181x1_3 : Sum (candidate 1181) 193 384 4687 := join (a:=193) (n:=192) (m:=192) (z:=8635) (w:=(-3948)) s1181x1_2 s1181x2_3
private theorem s1181x0_3 : Sum (candidate 1181) 1 576 1505 := join (a:=1) (n:=192) (m:=384) (z:=(-3182)) (w:=4687) s1181x0_1 s1181x1_3
private theorem s1181x3_4 : Sum (candidate 1181) 577 192 (-10071) := checked (by decide +kernel)
private theorem s1181x4_5 : Sum (candidate 1181) 769 192 6564 := checked (by decide +kernel)
private theorem s1181x3_5 : Sum (candidate 1181) 577 384 (-3507) := join (a:=577) (n:=192) (m:=192) (z:=(-10071)) (w:=6564) s1181x3_4 s1181x4_5
private theorem s1181x5_6 : Sum (candidate 1181) 961 192 (-8384) := checked (by decide +kernel)
private theorem s1181x6_7 : Sum (candidate 1181) 1153 60 7452 := checked (by decide +kernel)
private theorem s1181x5_7 : Sum (candidate 1181) 961 252 (-932) := join (a:=961) (n:=192) (m:=60) (z:=(-8384)) (w:=7452) s1181x5_6 s1181x6_7
private theorem s1181x3_7 : Sum (candidate 1181) 577 636 (-4439) := join (a:=577) (n:=384) (m:=252) (z:=(-3507)) (w:=(-932)) s1181x3_5 s1181x5_7
private theorem s1181x0_7 : Sum (candidate 1181) 1 1212 (-2934) := join (a:=1) (n:=576) (m:=636) (z:=1505) (w:=(-4439)) s1181x0_3 s1181x3_7
private theorem p1181x0_1 : Sum (page 1181) 0 32 780012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x1_2 : Sum (page 1181) 32 32 (-628579) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x0_2 : Sum (page 1181) 0 64 151433 := join (a:=0) (n:=32) (m:=32) (z:=780012) (w:=(-628579)) p1181x0_1 p1181x1_2
private theorem p1181x2_3 : Sum (page 1181) 64 32 (-803144) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x3_4 : Sum (page 1181) 96 32 569684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x4_5 : Sum (page 1181) 128 32 84686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x3_5 : Sum (page 1181) 96 64 654370 := join (a:=96) (n:=32) (m:=32) (z:=569684) (w:=84686) p1181x3_4 p1181x4_5
private theorem p1181x2_5 : Sum (page 1181) 64 96 (-148774) := join (a:=64) (n:=32) (m:=64) (z:=(-803144)) (w:=654370) p1181x2_3 p1181x3_5
private theorem p1181x0_5 : Sum (page 1181) 0 160 2659 := join (a:=0) (n:=64) (m:=96) (z:=151433) (w:=(-148774)) p1181x0_2 p1181x2_5
private theorem p1181x5_6 : Sum (page 1181) 160 32 27464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x6_7 : Sum (page 1181) 192 32 (-371002) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x7_8 : Sum (page 1181) 224 32 409520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x6_8 : Sum (page 1181) 192 64 38518 := join (a:=192) (n:=32) (m:=32) (z:=(-371002)) (w:=409520) p1181x6_7 p1181x7_8
private theorem p1181x5_8 : Sum (page 1181) 160 96 65982 := join (a:=160) (n:=32) (m:=64) (z:=27464) (w:=38518) p1181x5_6 p1181x6_8
private theorem p1181x8_9 : Sum (page 1181) 256 32 332402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x9_10 : Sum (page 1181) 288 32 (-590032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x10_11 : Sum (page 1181) 320 32 (-190358) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x9_11 : Sum (page 1181) 288 64 (-780390) := join (a:=288) (n:=32) (m:=32) (z:=(-590032)) (w:=(-190358)) p1181x9_10 p1181x10_11
private theorem p1181x8_11 : Sum (page 1181) 256 96 (-447988) := join (a:=256) (n:=32) (m:=64) (z:=332402) (w:=(-780390)) p1181x8_9 p1181x9_11
private theorem p1181x5_11 : Sum (page 1181) 160 192 (-382006) := join (a:=160) (n:=96) (m:=96) (z:=65982) (w:=(-447988)) p1181x5_8 p1181x8_11
private theorem p1181x0_11 : Sum (page 1181) 0 352 (-379347) := join (a:=0) (n:=160) (m:=192) (z:=2659) (w:=(-382006)) p1181x0_5 p1181x5_11
private theorem p1181x11_12 : Sum (page 1181) 352 32 354580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x12_13 : Sum (page 1181) 384 32 271077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x11_13 : Sum (page 1181) 352 64 625657 := join (a:=352) (n:=32) (m:=32) (z:=354580) (w:=271077) p1181x11_12 p1181x12_13
private theorem p1181x13_14 : Sum (page 1181) 416 32 (-8422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x14_15 : Sum (page 1181) 448 32 (-188480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x15_16 : Sum (page 1181) 480 32 (-240146) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x14_16 : Sum (page 1181) 448 64 (-428626) := join (a:=448) (n:=32) (m:=32) (z:=(-188480)) (w:=(-240146)) p1181x14_15 p1181x15_16
private theorem p1181x13_16 : Sum (page 1181) 416 96 (-437048) := join (a:=416) (n:=32) (m:=64) (z:=(-8422)) (w:=(-428626)) p1181x13_14 p1181x14_16
private theorem p1181x11_16 : Sum (page 1181) 352 160 188609 := join (a:=352) (n:=64) (m:=96) (z:=625657) (w:=(-437048)) p1181x11_13 p1181x13_16
private theorem p1181x16_17 : Sum (page 1181) 512 32 205225 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x17_18 : Sum (page 1181) 544 32 (-246184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x18_19 : Sum (page 1181) 576 32 (-4830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x17_19 : Sum (page 1181) 544 64 (-251014) := join (a:=544) (n:=32) (m:=32) (z:=(-246184)) (w:=(-4830)) p1181x17_18 p1181x18_19
private theorem p1181x16_19 : Sum (page 1181) 512 96 (-45789) := join (a:=512) (n:=32) (m:=64) (z:=205225) (w:=(-251014)) p1181x16_17 p1181x17_19
private theorem p1181x19_20 : Sum (page 1181) 608 32 411325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x20_21 : Sum (page 1181) 640 32 35844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x21_22 : Sum (page 1181) 672 10 39541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1181x20_22 : Sum (page 1181) 640 42 75385 := join (a:=640) (n:=32) (m:=10) (z:=35844) (w:=39541) p1181x20_21 p1181x21_22
private theorem p1181x19_22 : Sum (page 1181) 608 74 486710 := join (a:=608) (n:=32) (m:=42) (z:=411325) (w:=75385) p1181x19_20 p1181x20_22
private theorem p1181x16_22 : Sum (page 1181) 512 170 440921 := join (a:=512) (n:=96) (m:=74) (z:=(-45789)) (w:=486710) p1181x16_19 p1181x19_22
private theorem p1181x11_22 : Sum (page 1181) 352 330 629530 := join (a:=352) (n:=160) (m:=170) (z:=188609) (w:=440921) p1181x11_16 p1181x16_22
private theorem p1181x0_22 : Sum (page 1181) 0 682 250183 := join (a:=0) (n:=352) (m:=330) (z:=(-379347)) (w:=629530) p1181x0_11 p1181x11_22
private theorem r1181 : Mixed 1181 1182 := rect_one (certify (K:=1212) (blocks:=682) (s:=(-2934)) (t:=250183) (by decide +kernel) s1181x0_7 p1181x0_22 (by decide +kernel))
private theorem g1181 : Mixed 1182 1187 := from_sparse (skip_interval (n:=5) (w:=0x2018800e02) (by decide +kernel))
private theorem s1187x0_1 : Sum (candidate 1187) 1 192 (-1801) := checked (by decide +kernel)
private theorem s1187x1_2 : Sum (candidate 1187) 193 192 6602 := checked (by decide +kernel)
private theorem s1187x2_3 : Sum (candidate 1187) 385 192 (-3393) := checked (by decide +kernel)
private theorem s1187x1_3 : Sum (candidate 1187) 193 384 3209 := join (a:=193) (n:=192) (m:=192) (z:=6602) (w:=(-3393)) s1187x1_2 s1187x2_3
private theorem s1187x0_3 : Sum (candidate 1187) 1 576 1408 := join (a:=1) (n:=192) (m:=384) (z:=(-1801)) (w:=3209) s1187x0_1 s1187x1_3
private theorem s1187x3_4 : Sum (candidate 1187) 577 192 (-8995) := checked (by decide +kernel)
private theorem s1187x4_5 : Sum (candidate 1187) 769 192 4931 := checked (by decide +kernel)
private theorem s1187x3_5 : Sum (candidate 1187) 577 384 (-4064) := join (a:=577) (n:=192) (m:=192) (z:=(-8995)) (w:=4931) s1187x3_4 s1187x4_5
private theorem s1187x5_6 : Sum (candidate 1187) 961 192 (-7319) := checked (by decide +kernel)
private theorem s1187x6_7 : Sum (candidate 1187) 1153 56 7497 := checked (by decide +kernel)
private theorem s1187x5_7 : Sum (candidate 1187) 961 248 178 := join (a:=961) (n:=192) (m:=56) (z:=(-7319)) (w:=7497) s1187x5_6 s1187x6_7
private theorem s1187x3_7 : Sum (candidate 1187) 577 632 (-3886) := join (a:=577) (n:=384) (m:=248) (z:=(-4064)) (w:=178) s1187x3_5 s1187x5_7
private theorem s1187x0_7 : Sum (candidate 1187) 1 1208 (-2478) := join (a:=1) (n:=576) (m:=632) (z:=1408) (w:=(-3886)) s1187x0_3 s1187x3_7
private theorem p1187x0_1 : Sum (page 1187) 0 32 776098 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x1_2 : Sum (page 1187) 32 32 (-625372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x0_2 : Sum (page 1187) 0 64 150726 := join (a:=0) (n:=32) (m:=32) (z:=776098) (w:=(-625372)) p1187x0_1 p1187x1_2
private theorem p1187x2_3 : Sum (page 1187) 64 32 (-799116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x3_4 : Sum (page 1187) 96 32 566816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x4_5 : Sum (page 1187) 128 32 84218 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x3_5 : Sum (page 1187) 96 64 651034 := join (a:=96) (n:=32) (m:=32) (z:=566816) (w:=84218) p1187x3_4 p1187x4_5
private theorem p1187x2_5 : Sum (page 1187) 64 96 (-148082) := join (a:=64) (n:=32) (m:=64) (z:=(-799116)) (w:=651034) p1187x2_3 p1187x3_5
private theorem p1187x0_5 : Sum (page 1187) 0 160 2644 := join (a:=0) (n:=64) (m:=96) (z:=150726) (w:=(-148082)) p1187x0_2 p1187x2_5
private theorem p1187x5_6 : Sum (page 1187) 160 32 27342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x6_7 : Sum (page 1187) 192 32 (-369190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x7_8 : Sum (page 1187) 224 32 407434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x6_8 : Sum (page 1187) 192 64 38244 := join (a:=192) (n:=32) (m:=32) (z:=(-369190)) (w:=407434) p1187x6_7 p1187x7_8
private theorem p1187x5_8 : Sum (page 1187) 160 96 65586 := join (a:=160) (n:=32) (m:=64) (z:=27342) (w:=38244) p1187x5_6 p1187x6_8
private theorem p1187x8_9 : Sum (page 1187) 256 32 330658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x9_10 : Sum (page 1187) 288 32 (-587020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x10_11 : Sum (page 1187) 320 32 (-189387) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x9_11 : Sum (page 1187) 288 64 (-776407) := join (a:=288) (n:=32) (m:=32) (z:=(-587020)) (w:=(-189387)) p1187x9_10 p1187x10_11
private theorem p1187x8_11 : Sum (page 1187) 256 96 (-445749) := join (a:=256) (n:=32) (m:=64) (z:=330658) (w:=(-776407)) p1187x8_9 p1187x9_11
private theorem p1187x5_11 : Sum (page 1187) 160 192 (-380163) := join (a:=160) (n:=96) (m:=96) (z:=65586) (w:=(-445749)) p1187x5_8 p1187x8_11
private theorem p1187x0_11 : Sum (page 1187) 0 352 (-377519) := join (a:=0) (n:=160) (m:=192) (z:=2644) (w:=(-380163)) p1187x0_5 p1187x5_11
private theorem p1187x11_12 : Sum (page 1187) 352 32 352763 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x12_13 : Sum (page 1187) 384 32 269778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x11_13 : Sum (page 1187) 352 64 622541 := join (a:=352) (n:=32) (m:=32) (z:=352763) (w:=269778) p1187x11_12 p1187x12_13
private theorem p1187x13_14 : Sum (page 1187) 416 32 (-8332) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x14_15 : Sum (page 1187) 448 32 (-187541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x15_16 : Sum (page 1187) 480 32 (-238990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x14_16 : Sum (page 1187) 448 64 (-426531) := join (a:=448) (n:=32) (m:=32) (z:=(-187541)) (w:=(-238990)) p1187x14_15 p1187x15_16
private theorem p1187x13_16 : Sum (page 1187) 416 96 (-434863) := join (a:=416) (n:=32) (m:=64) (z:=(-8332)) (w:=(-426531)) p1187x13_14 p1187x14_16
private theorem p1187x11_16 : Sum (page 1187) 352 160 187678 := join (a:=352) (n:=64) (m:=96) (z:=622541) (w:=(-434863)) p1187x11_13 p1187x13_16
private theorem p1187x16_17 : Sum (page 1187) 512 32 204149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x17_18 : Sum (page 1187) 544 32 (-244950) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x18_19 : Sum (page 1187) 576 32 (-4813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x17_19 : Sum (page 1187) 544 64 (-249763) := join (a:=544) (n:=32) (m:=32) (z:=(-244950)) (w:=(-4813)) p1187x17_18 p1187x18_19
private theorem p1187x16_19 : Sum (page 1187) 512 96 (-45614) := join (a:=512) (n:=32) (m:=64) (z:=204149) (w:=(-249763)) p1187x16_17 p1187x17_19
private theorem p1187x19_20 : Sum (page 1187) 608 32 409263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x20_21 : Sum (page 1187) 640 32 35758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x21_22 : Sum (page 1187) 672 9 64713 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1187x20_22 : Sum (page 1187) 640 41 100471 := join (a:=640) (n:=32) (m:=9) (z:=35758) (w:=64713) p1187x20_21 p1187x21_22
private theorem p1187x19_22 : Sum (page 1187) 608 73 509734 := join (a:=608) (n:=32) (m:=41) (z:=409263) (w:=100471) p1187x19_20 p1187x20_22
private theorem p1187x16_22 : Sum (page 1187) 512 169 464120 := join (a:=512) (n:=96) (m:=73) (z:=(-45614)) (w:=509734) p1187x16_19 p1187x19_22
private theorem p1187x11_22 : Sum (page 1187) 352 329 651798 := join (a:=352) (n:=160) (m:=169) (z:=187678) (w:=464120) p1187x11_16 p1187x16_22
private theorem p1187x0_22 : Sum (page 1187) 0 681 274279 := join (a:=0) (n:=352) (m:=329) (z:=(-377519)) (w:=651798) p1187x0_11 p1187x11_22
private theorem r1187 : Mixed 1187 1188 := rect_one (certify (K:=1208) (blocks:=681) (s:=(-2478)) (t:=274279) (by decide +kernel) s1187x0_7 p1187x0_22 (by decide +kernel))
private theorem g1187 : Mixed 1188 1193 := from_sparse (skip_interval (n:=5) (w:=0x8018083a04) (by decide +kernel))
private theorem s1193x0_1 : Sum (candidate 1193) 1 192 (-2282) := checked (by decide +kernel)
private theorem s1193x1_2 : Sum (candidate 1193) 193 192 6463 := checked (by decide +kernel)
private theorem s1193x2_3 : Sum (candidate 1193) 385 192 (-3053) := checked (by decide +kernel)
private theorem s1193x1_3 : Sum (candidate 1193) 193 384 3410 := join (a:=193) (n:=192) (m:=192) (z:=6463) (w:=(-3053)) s1193x1_2 s1193x2_3
private theorem s1193x0_3 : Sum (candidate 1193) 1 576 1128 := join (a:=1) (n:=192) (m:=384) (z:=(-2282)) (w:=3410) s1193x0_1 s1193x1_3
private theorem s1193x3_4 : Sum (candidate 1193) 577 192 (-7943) := checked (by decide +kernel)
private theorem s1193x4_5 : Sum (candidate 1193) 769 192 3605 := checked (by decide +kernel)
private theorem s1193x3_5 : Sum (candidate 1193) 577 384 (-4338) := join (a:=577) (n:=192) (m:=192) (z:=(-7943)) (w:=3605) s1193x3_4 s1193x4_5
private theorem s1193x5_6 : Sum (candidate 1193) 961 192 (-6394) := checked (by decide +kernel)
private theorem s1193x6_7 : Sum (candidate 1193) 1153 53 7836 := checked (by decide +kernel)
private theorem s1193x5_7 : Sum (candidate 1193) 961 245 1442 := join (a:=961) (n:=192) (m:=53) (z:=(-6394)) (w:=7836) s1193x5_6 s1193x6_7
private theorem s1193x3_7 : Sum (candidate 1193) 577 629 (-2896) := join (a:=577) (n:=384) (m:=245) (z:=(-4338)) (w:=1442) s1193x3_5 s1193x5_7
private theorem s1193x0_7 : Sum (candidate 1193) 1 1205 (-1768) := join (a:=1) (n:=576) (m:=629) (z:=1128) (w:=(-2896)) s1193x0_3 s1193x3_7
private theorem p1193x0_1 : Sum (page 1193) 0 32 772121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x1_2 : Sum (page 1193) 32 32 (-622241) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x0_2 : Sum (page 1193) 0 64 149880 := join (a:=0) (n:=32) (m:=32) (z:=772121) (w:=(-622241)) p1193x0_1 p1193x1_2
private theorem p1193x2_3 : Sum (page 1193) 64 32 (-795116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x3_4 : Sum (page 1193) 96 32 563984 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x4_5 : Sum (page 1193) 128 32 83838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x3_5 : Sum (page 1193) 96 64 647822 := join (a:=96) (n:=32) (m:=32) (z:=563984) (w:=83838) p1193x3_4 p1193x4_5
private theorem p1193x2_5 : Sum (page 1193) 64 96 (-147294) := join (a:=64) (n:=32) (m:=64) (z:=(-795116)) (w:=647822) p1193x2_3 p1193x3_5
private theorem p1193x0_5 : Sum (page 1193) 0 160 2586 := join (a:=0) (n:=64) (m:=96) (z:=149880) (w:=(-147294)) p1193x0_2 p1193x2_5
private theorem p1193x5_6 : Sum (page 1193) 160 32 27105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x6_7 : Sum (page 1193) 192 32 (-367243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x7_8 : Sum (page 1193) 224 32 405472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x6_8 : Sum (page 1193) 192 64 38229 := join (a:=192) (n:=32) (m:=32) (z:=(-367243)) (w:=405472) p1193x6_7 p1193x7_8
private theorem p1193x5_8 : Sum (page 1193) 160 96 65334 := join (a:=160) (n:=32) (m:=64) (z:=27105) (w:=38229) p1193x5_6 p1193x6_8
private theorem p1193x8_9 : Sum (page 1193) 256 32 329004 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x9_10 : Sum (page 1193) 288 32 (-584137) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x10_11 : Sum (page 1193) 320 32 (-188377) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x9_11 : Sum (page 1193) 288 64 (-772514) := join (a:=288) (n:=32) (m:=32) (z:=(-584137)) (w:=(-188377)) p1193x9_10 p1193x10_11
private theorem p1193x8_11 : Sum (page 1193) 256 96 (-443510) := join (a:=256) (n:=32) (m:=64) (z:=329004) (w:=(-772514)) p1193x8_9 p1193x9_11
private theorem p1193x5_11 : Sum (page 1193) 160 192 (-378176) := join (a:=160) (n:=96) (m:=96) (z:=65334) (w:=(-443510)) p1193x5_8 p1193x8_11
private theorem p1193x0_11 : Sum (page 1193) 0 352 (-375590) := join (a:=0) (n:=160) (m:=192) (z:=2586) (w:=(-378176)) p1193x0_5 p1193x5_11
private theorem p1193x11_12 : Sum (page 1193) 352 32 351085 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x12_13 : Sum (page 1193) 384 32 268328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x11_13 : Sum (page 1193) 352 64 619413 := join (a:=352) (n:=32) (m:=32) (z:=351085) (w:=268328) p1193x11_12 p1193x12_13
private theorem p1193x13_14 : Sum (page 1193) 416 32 (-8401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x14_15 : Sum (page 1193) 448 32 (-186626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x15_16 : Sum (page 1193) 480 32 (-237701) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x14_16 : Sum (page 1193) 448 64 (-424327) := join (a:=448) (n:=32) (m:=32) (z:=(-186626)) (w:=(-237701)) p1193x14_15 p1193x15_16
private theorem p1193x13_16 : Sum (page 1193) 416 96 (-432728) := join (a:=416) (n:=32) (m:=64) (z:=(-8401)) (w:=(-424327)) p1193x13_14 p1193x14_16
private theorem p1193x11_16 : Sum (page 1193) 352 160 186685 := join (a:=352) (n:=64) (m:=96) (z:=619413) (w:=(-432728)) p1193x11_13 p1193x13_16
private theorem p1193x16_17 : Sum (page 1193) 512 32 203145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x17_18 : Sum (page 1193) 544 32 (-243646) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x18_19 : Sum (page 1193) 576 32 (-4838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x17_19 : Sum (page 1193) 544 64 (-248484) := join (a:=544) (n:=32) (m:=32) (z:=(-243646)) (w:=(-4838)) p1193x17_18 p1193x18_19
private theorem p1193x16_19 : Sum (page 1193) 512 96 (-45339) := join (a:=512) (n:=32) (m:=64) (z:=203145) (w:=(-248484)) p1193x16_17 p1193x17_19
private theorem p1193x19_20 : Sum (page 1193) 608 32 407156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x20_21 : Sum (page 1193) 640 32 35571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x21_22 : Sum (page 1193) 672 7 45131 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1193x20_22 : Sum (page 1193) 640 39 80702 := join (a:=640) (n:=32) (m:=7) (z:=35571) (w:=45131) p1193x20_21 p1193x21_22
private theorem p1193x19_22 : Sum (page 1193) 608 71 487858 := join (a:=608) (n:=32) (m:=39) (z:=407156) (w:=80702) p1193x19_20 p1193x20_22
private theorem p1193x16_22 : Sum (page 1193) 512 167 442519 := join (a:=512) (n:=96) (m:=71) (z:=(-45339)) (w:=487858) p1193x16_19 p1193x19_22
private theorem p1193x11_22 : Sum (page 1193) 352 327 629204 := join (a:=352) (n:=160) (m:=167) (z:=186685) (w:=442519) p1193x11_16 p1193x16_22
private theorem p1193x0_22 : Sum (page 1193) 0 679 253614 := join (a:=0) (n:=352) (m:=327) (z:=(-375590)) (w:=629204) p1193x0_11 p1193x11_22
private theorem r1193 : Mixed 1193 1194 := rect_one (certify (K:=1205) (blocks:=679) (s:=(-1768)) (t:=253614) (by decide +kernel) s1193x0_7 p1193x0_22 (by decide +kernel))
private theorem g1193 : Mixed 1194 1201 := from_sparse (skip_interval (n:=7) (w:=0x401602048100a02) (by decide +kernel))
private theorem s1201x0_1 : Sum (candidate 1201) 1 192 (-1050) := checked (by decide +kernel)
private theorem s1201x1_2 : Sum (candidate 1201) 193 192 4218 := checked (by decide +kernel)
private theorem s1201x2_3 : Sum (candidate 1201) 385 192 (-2071) := checked (by decide +kernel)
private theorem s1201x1_3 : Sum (candidate 1201) 193 384 2147 := join (a:=193) (n:=192) (m:=192) (z:=4218) (w:=(-2071)) s1201x1_2 s1201x2_3
private theorem s1201x0_3 : Sum (candidate 1201) 1 576 1097 := join (a:=1) (n:=192) (m:=384) (z:=(-1050)) (w:=2147) s1201x0_1 s1201x1_3
private theorem s1201x3_4 : Sum (candidate 1201) 577 192 (-6488) := checked (by decide +kernel)
private theorem s1201x4_5 : Sum (candidate 1201) 769 192 1442 := checked (by decide +kernel)
private theorem s1201x3_5 : Sum (candidate 1201) 577 384 (-5046) := join (a:=577) (n:=192) (m:=192) (z:=(-6488)) (w:=1442) s1201x3_4 s1201x4_5
private theorem s1201x5_6 : Sum (candidate 1201) 961 192 (-5320) := checked (by decide +kernel)
private theorem s1201x6_7 : Sum (candidate 1201) 1153 49 8286 := checked (by decide +kernel)
private theorem s1201x5_7 : Sum (candidate 1201) 961 241 2966 := join (a:=961) (n:=192) (m:=49) (z:=(-5320)) (w:=8286) s1201x5_6 s1201x6_7
private theorem s1201x3_7 : Sum (candidate 1201) 577 625 (-2080) := join (a:=577) (n:=384) (m:=241) (z:=(-5046)) (w:=2966) s1201x3_5 s1201x5_7
private theorem s1201x0_7 : Sum (candidate 1201) 1 1201 (-983) := join (a:=1) (n:=576) (m:=625) (z:=1097) (w:=(-2080)) s1201x0_3 s1201x3_7
private theorem p1201x0_1 : Sum (page 1201) 0 32 767016 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x1_2 : Sum (page 1201) 32 32 (-618114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x0_2 : Sum (page 1201) 0 64 148902 := join (a:=0) (n:=32) (m:=32) (z:=767016) (w:=(-618114)) p1201x0_1 p1201x1_2
private theorem p1201x2_3 : Sum (page 1201) 64 32 (-789748) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x3_4 : Sum (page 1201) 96 32 560228 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x4_5 : Sum (page 1201) 128 32 83262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x3_5 : Sum (page 1201) 96 64 643490 := join (a:=96) (n:=32) (m:=32) (z:=560228) (w:=83262) p1201x3_4 p1201x4_5
private theorem p1201x2_5 : Sum (page 1201) 64 96 (-146258) := join (a:=64) (n:=32) (m:=64) (z:=(-789748)) (w:=643490) p1201x2_3 p1201x3_5
private theorem p1201x0_5 : Sum (page 1201) 0 160 2644 := join (a:=0) (n:=64) (m:=96) (z:=148902) (w:=(-146258)) p1201x0_2 p1201x2_5
private theorem p1201x5_6 : Sum (page 1201) 160 32 27063 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x6_7 : Sum (page 1201) 192 32 (-364873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x7_8 : Sum (page 1201) 224 32 402653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x6_8 : Sum (page 1201) 192 64 37780 := join (a:=192) (n:=32) (m:=32) (z:=(-364873)) (w:=402653) p1201x6_7 p1201x7_8
private theorem p1201x5_8 : Sum (page 1201) 160 96 64843 := join (a:=160) (n:=32) (m:=64) (z:=27063) (w:=37780) p1201x5_6 p1201x6_8
private theorem p1201x8_9 : Sum (page 1201) 256 32 326801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x9_10 : Sum (page 1201) 288 32 (-580227) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x10_11 : Sum (page 1201) 320 32 (-187180) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x9_11 : Sum (page 1201) 288 64 (-767407) := join (a:=288) (n:=32) (m:=32) (z:=(-580227)) (w:=(-187180)) p1201x9_10 p1201x10_11
private theorem p1201x8_11 : Sum (page 1201) 256 96 (-440606) := join (a:=256) (n:=32) (m:=64) (z:=326801) (w:=(-767407)) p1201x8_9 p1201x9_11
private theorem p1201x5_11 : Sum (page 1201) 160 192 (-375763) := join (a:=160) (n:=96) (m:=96) (z:=64843) (w:=(-440606)) p1201x5_8 p1201x8_11
private theorem p1201x0_11 : Sum (page 1201) 0 352 (-373119) := join (a:=0) (n:=160) (m:=192) (z:=2644) (w:=(-375763)) p1201x0_5 p1201x5_11
private theorem p1201x11_12 : Sum (page 1201) 352 32 348605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x12_13 : Sum (page 1201) 384 32 266561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x11_13 : Sum (page 1201) 352 64 615166 := join (a:=352) (n:=32) (m:=32) (z:=348605) (w:=266561) p1201x11_12 p1201x12_13
private theorem p1201x13_14 : Sum (page 1201) 416 32 (-8210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x14_15 : Sum (page 1201) 448 32 (-185369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x15_16 : Sum (page 1201) 480 32 (-236131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x14_16 : Sum (page 1201) 448 64 (-421500) := join (a:=448) (n:=32) (m:=32) (z:=(-185369)) (w:=(-236131)) p1201x14_15 p1201x15_16
private theorem p1201x13_16 : Sum (page 1201) 416 96 (-429710) := join (a:=416) (n:=32) (m:=64) (z:=(-8210)) (w:=(-421500)) p1201x13_14 p1201x14_16
private theorem p1201x11_16 : Sum (page 1201) 352 160 185456 := join (a:=352) (n:=64) (m:=96) (z:=615166) (w:=(-429710)) p1201x11_13 p1201x13_16
private theorem p1201x16_17 : Sum (page 1201) 512 32 201782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x17_18 : Sum (page 1201) 544 32 (-242018) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x18_19 : Sum (page 1201) 576 32 (-4710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x17_19 : Sum (page 1201) 544 64 (-246728) := join (a:=544) (n:=32) (m:=32) (z:=(-242018)) (w:=(-4710)) p1201x17_18 p1201x18_19
private theorem p1201x16_19 : Sum (page 1201) 512 96 (-44946) := join (a:=512) (n:=32) (m:=64) (z:=201782) (w:=(-246728)) p1201x16_17 p1201x17_19
private theorem p1201x19_20 : Sum (page 1201) 608 32 404471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x20_21 : Sum (page 1201) 640 32 35405 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x21_22 : Sum (page 1201) 672 5 107178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1201x20_22 : Sum (page 1201) 640 37 142583 := join (a:=640) (n:=32) (m:=5) (z:=35405) (w:=107178) p1201x20_21 p1201x21_22
private theorem p1201x19_22 : Sum (page 1201) 608 69 547054 := join (a:=608) (n:=32) (m:=37) (z:=404471) (w:=142583) p1201x19_20 p1201x20_22
private theorem p1201x16_22 : Sum (page 1201) 512 165 502108 := join (a:=512) (n:=96) (m:=69) (z:=(-44946)) (w:=547054) p1201x16_19 p1201x19_22
private theorem p1201x11_22 : Sum (page 1201) 352 325 687564 := join (a:=352) (n:=160) (m:=165) (z:=185456) (w:=502108) p1201x11_16 p1201x16_22
private theorem p1201x0_22 : Sum (page 1201) 0 677 314445 := join (a:=0) (n:=352) (m:=325) (z:=(-373119)) (w:=687564) p1201x0_11 p1201x11_22
private theorem r1201 : Mixed 1201 1202 := rect_one (certify (K:=1201) (blocks:=677) (s:=(-983)) (t:=314445) (by decide +kernel) s1201x0_7 p1201x0_22 (by decide +kernel))
private theorem g1201 : Mixed 1202 1213 := from_sparse (skip_interval (n:=11) (w:=0x100e02018202202028100602) (by decide +kernel))
private theorem s1213x0_1 : Sum (candidate 1213) 1 192 (-90) := checked (by decide +kernel)
private theorem s1213x1_2 : Sum (candidate 1213) 193 192 1793 := checked (by decide +kernel)
private theorem s1213x2_3 : Sum (candidate 1213) 385 192 (-895) := checked (by decide +kernel)
private theorem s1213x1_3 : Sum (candidate 1213) 193 384 898 := join (a:=193) (n:=192) (m:=192) (z:=1793) (w:=(-895)) s1213x1_2 s1213x2_3
private theorem s1213x0_3 : Sum (candidate 1213) 1 576 808 := join (a:=1) (n:=192) (m:=384) (z:=(-90)) (w:=898) s1213x0_1 s1213x1_3
private theorem s1213x3_4 : Sum (candidate 1213) 577 192 (-3693) := checked (by decide +kernel)
private theorem s1213x4_5 : Sum (candidate 1213) 769 192 (-2214) := checked (by decide +kernel)
private theorem s1213x3_5 : Sum (candidate 1213) 577 384 (-5907) := join (a:=577) (n:=192) (m:=192) (z:=(-3693)) (w:=(-2214)) s1213x3_4 s1213x4_5
private theorem s1213x5_6 : Sum (candidate 1213) 961 192 (-2439) := checked (by decide +kernel)
private theorem s1213x6_7 : Sum (candidate 1213) 1153 44 8183 := checked (by decide +kernel)
private theorem s1213x5_7 : Sum (candidate 1213) 961 236 5744 := join (a:=961) (n:=192) (m:=44) (z:=(-2439)) (w:=8183) s1213x5_6 s1213x6_7
private theorem s1213x3_7 : Sum (candidate 1213) 577 620 (-163) := join (a:=577) (n:=384) (m:=236) (z:=(-5907)) (w:=5744) s1213x3_5 s1213x5_7
private theorem s1213x0_7 : Sum (candidate 1213) 1 1196 645 := join (a:=1) (n:=576) (m:=620) (z:=808) (w:=(-163)) s1213x0_3 s1213x3_7
private theorem p1213x0_1 : Sum (page 1213) 0 32 759445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x1_2 : Sum (page 1213) 32 32 (-611920) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x0_2 : Sum (page 1213) 0 64 147525 := join (a:=0) (n:=32) (m:=32) (z:=759445) (w:=(-611920)) p1213x0_1 p1213x1_2
private theorem p1213x2_3 : Sum (page 1213) 64 32 (-781946) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x3_4 : Sum (page 1213) 96 32 554675 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x4_5 : Sum (page 1213) 128 32 82374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x3_5 : Sum (page 1213) 96 64 637049 := join (a:=96) (n:=32) (m:=32) (z:=554675) (w:=82374) p1213x3_4 p1213x4_5
private theorem p1213x2_5 : Sum (page 1213) 64 96 (-144897) := join (a:=64) (n:=32) (m:=64) (z:=(-781946)) (w:=637049) p1213x2_3 p1213x3_5
private theorem p1213x0_5 : Sum (page 1213) 0 160 2628 := join (a:=0) (n:=64) (m:=96) (z:=147525) (w:=(-144897)) p1213x0_2 p1213x2_5
private theorem p1213x5_6 : Sum (page 1213) 160 32 26732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x6_7 : Sum (page 1213) 192 32 (-361254) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x7_8 : Sum (page 1213) 224 32 398744 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x6_8 : Sum (page 1213) 192 64 37490 := join (a:=192) (n:=32) (m:=32) (z:=(-361254)) (w:=398744) p1213x6_7 p1213x7_8
private theorem p1213x5_8 : Sum (page 1213) 160 96 64222 := join (a:=160) (n:=32) (m:=64) (z:=26732) (w:=37490) p1213x5_6 p1213x6_8
private theorem p1213x8_9 : Sum (page 1213) 256 32 323685 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x9_10 : Sum (page 1213) 288 32 (-574399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x10_11 : Sum (page 1213) 320 32 (-185253) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x9_11 : Sum (page 1213) 288 64 (-759652) := join (a:=288) (n:=32) (m:=32) (z:=(-574399)) (w:=(-185253)) p1213x9_10 p1213x10_11
private theorem p1213x8_11 : Sum (page 1213) 256 96 (-435967) := join (a:=256) (n:=32) (m:=64) (z:=323685) (w:=(-759652)) p1213x8_9 p1213x9_11
private theorem p1213x5_11 : Sum (page 1213) 160 192 (-371745) := join (a:=160) (n:=96) (m:=96) (z:=64222) (w:=(-435967)) p1213x5_8 p1213x8_11
private theorem p1213x0_11 : Sum (page 1213) 0 352 (-369117) := join (a:=0) (n:=160) (m:=192) (z:=2628) (w:=(-371745)) p1213x0_5 p1213x5_11
private theorem p1213x11_12 : Sum (page 1213) 352 32 345255 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x12_13 : Sum (page 1213) 384 32 263922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x11_13 : Sum (page 1213) 352 64 609177 := join (a:=352) (n:=32) (m:=32) (z:=345255) (w:=263922) p1213x11_12 p1213x12_13
private theorem p1213x13_14 : Sum (page 1213) 416 32 (-8229) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x14_15 : Sum (page 1213) 448 32 (-183531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x15_16 : Sum (page 1213) 480 32 (-233837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x14_16 : Sum (page 1213) 448 64 (-417368) := join (a:=448) (n:=32) (m:=32) (z:=(-183531)) (w:=(-233837)) p1213x14_15 p1213x15_16
private theorem p1213x13_16 : Sum (page 1213) 416 96 (-425597) := join (a:=416) (n:=32) (m:=64) (z:=(-8229)) (w:=(-417368)) p1213x13_14 p1213x14_16
private theorem p1213x11_16 : Sum (page 1213) 352 160 183580 := join (a:=352) (n:=64) (m:=96) (z:=609177) (w:=(-425597)) p1213x11_13 p1213x13_16
private theorem p1213x16_17 : Sum (page 1213) 512 32 199768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x17_18 : Sum (page 1213) 544 32 (-239730) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x18_19 : Sum (page 1213) 576 32 (-4805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x17_19 : Sum (page 1213) 544 64 (-244535) := join (a:=544) (n:=32) (m:=32) (z:=(-239730)) (w:=(-4805)) p1213x17_18 p1213x18_19
private theorem p1213x16_19 : Sum (page 1213) 512 96 (-44767) := join (a:=512) (n:=32) (m:=64) (z:=199768) (w:=(-244535)) p1213x16_17 p1213x17_19
private theorem p1213x19_20 : Sum (page 1213) 608 32 400416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x20_21 : Sum (page 1213) 640 32 34943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x21_22 : Sum (page 1213) 672 1 9581 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1213x20_22 : Sum (page 1213) 640 33 44524 := join (a:=640) (n:=32) (m:=1) (z:=34943) (w:=9581) p1213x20_21 p1213x21_22
private theorem p1213x19_22 : Sum (page 1213) 608 65 444940 := join (a:=608) (n:=32) (m:=33) (z:=400416) (w:=44524) p1213x19_20 p1213x20_22
private theorem p1213x16_22 : Sum (page 1213) 512 161 400173 := join (a:=512) (n:=96) (m:=65) (z:=(-44767)) (w:=444940) p1213x16_19 p1213x19_22
private theorem p1213x11_22 : Sum (page 1213) 352 321 583753 := join (a:=352) (n:=160) (m:=161) (z:=183580) (w:=400173) p1213x11_16 p1213x16_22
private theorem p1213x0_22 : Sum (page 1213) 0 673 214636 := join (a:=0) (n:=352) (m:=321) (z:=(-369117)) (w:=583753) p1213x0_11 p1213x11_22
private theorem r1213 : Mixed 1213 1214 := rect_one (certify (K:=1196) (blocks:=673) (s:=645) (t:=214636) (by decide +kernel) s1213x0_7 p1213x0_22 (by decide +kernel))
private theorem g1213 : Mixed 1214 1217 := from_sparse (skip_interval (n:=3) (w:=0x4c0a02) (by decide +kernel))
private theorem s1217x0_1 : Sum (candidate 1217) 1 192 (-452) := checked (by decide +kernel)
private theorem s1217x1_2 : Sum (candidate 1217) 193 192 1183 := checked (by decide +kernel)
private theorem s1217x2_3 : Sum (candidate 1217) 385 192 (-308) := checked (by decide +kernel)
private theorem s1217x1_3 : Sum (candidate 1217) 193 384 875 := join (a:=193) (n:=192) (m:=192) (z:=1183) (w:=(-308)) s1217x1_2 s1217x2_3
private theorem s1217x0_3 : Sum (candidate 1217) 1 576 423 := join (a:=1) (n:=192) (m:=384) (z:=(-452)) (w:=875) s1217x0_1 s1217x1_3
private theorem s1217x3_4 : Sum (candidate 1217) 577 192 (-2858) := checked (by decide +kernel)
private theorem s1217x4_5 : Sum (candidate 1217) 769 192 (-3089) := checked (by decide +kernel)
private theorem s1217x3_5 : Sum (candidate 1217) 577 384 (-5947) := join (a:=577) (n:=192) (m:=192) (z:=(-2858)) (w:=(-3089)) s1217x3_4 s1217x4_5
private theorem s1217x5_6 : Sum (candidate 1217) 961 192 (-1743) := checked (by decide +kernel)
private theorem s1217x6_7 : Sum (candidate 1217) 1153 42 8167 := checked (by decide +kernel)
private theorem s1217x5_7 : Sum (candidate 1217) 961 234 6424 := join (a:=961) (n:=192) (m:=42) (z:=(-1743)) (w:=8167) s1217x5_6 s1217x6_7
private theorem s1217x3_7 : Sum (candidate 1217) 577 618 477 := join (a:=577) (n:=384) (m:=234) (z:=(-5947)) (w:=6424) s1217x3_5 s1217x5_7
private theorem s1217x0_7 : Sum (candidate 1217) 1 1194 900 := join (a:=1) (n:=576) (m:=618) (z:=423) (w:=477) s1217x0_3 s1217x3_7
private theorem p1217x0_1 : Sum (page 1217) 0 32 756978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x1_2 : Sum (page 1217) 32 32 (-609969) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x0_2 : Sum (page 1217) 0 64 147009 := join (a:=0) (n:=32) (m:=32) (z:=756978) (w:=(-609969)) p1217x0_1 p1217x1_2
private theorem p1217x2_3 : Sum (page 1217) 64 32 (-779392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x3_4 : Sum (page 1217) 96 32 552864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x4_5 : Sum (page 1217) 128 32 82175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x3_5 : Sum (page 1217) 96 64 635039 := join (a:=96) (n:=32) (m:=32) (z:=552864) (w:=82175) p1217x3_4 p1217x4_5
private theorem p1217x2_5 : Sum (page 1217) 64 96 (-144353) := join (a:=64) (n:=32) (m:=64) (z:=(-779392)) (w:=635039) p1217x2_3 p1217x3_5
private theorem p1217x0_5 : Sum (page 1217) 0 160 2656 := join (a:=0) (n:=64) (m:=96) (z:=147009) (w:=(-144353)) p1217x0_2 p1217x2_5
private theorem p1217x5_6 : Sum (page 1217) 160 32 26639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x6_7 : Sum (page 1217) 192 32 (-360106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x5_7 : Sum (page 1217) 160 64 (-333467) := join (a:=160) (n:=32) (m:=32) (z:=26639) (w:=(-360106)) p1217x5_6 p1217x6_7
private theorem p1217x7_8 : Sum (page 1217) 224 32 397376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x8_9 : Sum (page 1217) 256 32 322556 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x9_10 : Sum (page 1217) 288 32 (-572652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x8_10 : Sum (page 1217) 256 64 (-250096) := join (a:=256) (n:=32) (m:=32) (z:=322556) (w:=(-572652)) p1217x8_9 p1217x9_10
private theorem p1217x7_10 : Sum (page 1217) 224 96 147280 := join (a:=224) (n:=32) (m:=64) (z:=397376) (w:=(-250096)) p1217x7_8 p1217x8_10
private theorem p1217x5_10 : Sum (page 1217) 160 160 (-186187) := join (a:=160) (n:=64) (m:=96) (z:=(-333467)) (w:=147280) p1217x5_7 p1217x7_10
private theorem p1217x0_10 : Sum (page 1217) 0 320 (-183531) := join (a:=0) (n:=160) (m:=160) (z:=2656) (w:=(-186187)) p1217x0_5 p1217x5_10
private theorem p1217x10_11 : Sum (page 1217) 320 32 (-184705) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x11_12 : Sum (page 1217) 352 32 344115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x10_12 : Sum (page 1217) 320 64 159410 := join (a:=320) (n:=32) (m:=32) (z:=(-184705)) (w:=344115) p1217x10_11 p1217x11_12
private theorem p1217x12_13 : Sum (page 1217) 384 32 263089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x13_14 : Sum (page 1217) 416 32 (-8204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x14_15 : Sum (page 1217) 448 32 (-182934) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x13_15 : Sum (page 1217) 416 64 (-191138) := join (a:=416) (n:=32) (m:=32) (z:=(-8204)) (w:=(-182934)) p1217x13_14 p1217x14_15
private theorem p1217x12_15 : Sum (page 1217) 384 96 71951 := join (a:=384) (n:=32) (m:=64) (z:=263089) (w:=(-191138)) p1217x12_13 p1217x13_15
private theorem p1217x10_15 : Sum (page 1217) 320 160 231361 := join (a:=320) (n:=64) (m:=96) (z:=159410) (w:=71951) p1217x10_12 p1217x12_15
private theorem p1217x15_16 : Sum (page 1217) 480 32 (-233097) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x16_17 : Sum (page 1217) 512 32 199187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x17_18 : Sum (page 1217) 544 32 (-238847) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x16_18 : Sum (page 1217) 512 64 (-39660) := join (a:=512) (n:=32) (m:=32) (z:=199187) (w:=(-238847)) p1217x16_17 p1217x17_18
private theorem p1217x15_18 : Sum (page 1217) 480 96 (-272757) := join (a:=480) (n:=32) (m:=64) (z:=(-233097)) (w:=(-39660)) p1217x15_16 p1217x16_18
private theorem p1217x18_19 : Sum (page 1217) 576 32 (-4675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x19_20 : Sum (page 1217) 608 32 399203 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x20_21 : Sum (page 1217) 640 32 34868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1217x19_21 : Sum (page 1217) 608 64 434071 := join (a:=608) (n:=32) (m:=32) (z:=399203) (w:=34868) p1217x19_20 p1217x20_21
private theorem p1217x18_21 : Sum (page 1217) 576 96 429396 := join (a:=576) (n:=32) (m:=64) (z:=(-4675)) (w:=434071) p1217x18_19 p1217x19_21
private theorem p1217x15_21 : Sum (page 1217) 480 192 156639 := join (a:=480) (n:=96) (m:=96) (z:=(-272757)) (w:=429396) p1217x15_18 p1217x18_21
private theorem p1217x10_21 : Sum (page 1217) 320 352 388000 := join (a:=320) (n:=160) (m:=192) (z:=231361) (w:=156639) p1217x10_15 p1217x15_21
private theorem p1217x0_21 : Sum (page 1217) 0 672 204469 := join (a:=0) (n:=320) (m:=352) (z:=(-183531)) (w:=388000) p1217x0_10 p1217x10_21
private theorem r1217 : Mixed 1217 1218 := rect_one (certify (K:=1194) (blocks:=672) (s:=900) (t:=204469) (by decide +kernel) s1217x0_7 p1217x0_21 (by decide +kernel))
private theorem g1217 : Mixed 1218 1223 := from_sparse (skip_interval (n:=5) (w:=0x2018102e02) (by decide +kernel))
private theorem s1223x0_1 : Sum (candidate 1223) 1 192 (-76) := checked (by decide +kernel)
private theorem s1223x1_2 : Sum (candidate 1223) 193 192 353 := checked (by decide +kernel)
private theorem s1223x2_3 : Sum (candidate 1223) 385 192 650 := checked (by decide +kernel)
private theorem s1223x1_3 : Sum (candidate 1223) 193 384 1003 := join (a:=193) (n:=192) (m:=192) (z:=353) (w:=650) s1223x1_2 s1223x2_3
private theorem s1223x0_3 : Sum (candidate 1223) 1 576 927 := join (a:=1) (n:=192) (m:=384) (z:=(-76)) (w:=1003) s1223x0_1 s1223x1_3
private theorem s1223x3_4 : Sum (candidate 1223) 577 192 (-1511) := checked (by decide +kernel)
private theorem s1223x4_5 : Sum (candidate 1223) 769 192 (-5443) := checked (by decide +kernel)
private theorem s1223x3_5 : Sum (candidate 1223) 577 384 (-6954) := join (a:=577) (n:=192) (m:=192) (z:=(-1511)) (w:=(-5443)) s1223x3_4 s1223x4_5
private theorem s1223x5_6 : Sum (candidate 1223) 961 192 (-238) := checked (by decide +kernel)
private theorem s1223x6_7 : Sum (candidate 1223) 1153 38 7652 := checked (by decide +kernel)
private theorem s1223x5_7 : Sum (candidate 1223) 961 230 7414 := join (a:=961) (n:=192) (m:=38) (z:=(-238)) (w:=7652) s1223x5_6 s1223x6_7
private theorem s1223x3_7 : Sum (candidate 1223) 577 614 460 := join (a:=577) (n:=384) (m:=230) (z:=(-6954)) (w:=7414) s1223x3_5 s1223x5_7
private theorem s1223x0_7 : Sum (candidate 1223) 1 1190 1387 := join (a:=1) (n:=576) (m:=614) (z:=927) (w:=460) s1223x0_3 s1223x3_7
private theorem p1223x0_1 : Sum (page 1223) 0 32 753263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x1_2 : Sum (page 1223) 32 32 (-606993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x0_2 : Sum (page 1223) 0 64 146270 := join (a:=0) (n:=32) (m:=32) (z:=753263) (w:=(-606993)) p1223x0_1 p1223x1_2
private theorem p1223x2_3 : Sum (page 1223) 64 32 (-775624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x3_4 : Sum (page 1223) 96 32 550127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x4_5 : Sum (page 1223) 128 32 81737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x3_5 : Sum (page 1223) 96 64 631864 := join (a:=96) (n:=32) (m:=32) (z:=550127) (w:=81737) p1223x3_4 p1223x4_5
private theorem p1223x2_5 : Sum (page 1223) 64 96 (-143760) := join (a:=64) (n:=32) (m:=64) (z:=(-775624)) (w:=631864) p1223x2_3 p1223x3_5
private theorem p1223x0_5 : Sum (page 1223) 0 160 2510 := join (a:=0) (n:=64) (m:=96) (z:=146270) (w:=(-143760)) p1223x0_2 p1223x2_5
private theorem p1223x5_6 : Sum (page 1223) 160 32 26443 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x6_7 : Sum (page 1223) 192 32 (-358266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x5_7 : Sum (page 1223) 160 64 (-331823) := join (a:=160) (n:=32) (m:=32) (z:=26443) (w:=(-358266)) p1223x5_6 p1223x6_7
private theorem p1223x7_8 : Sum (page 1223) 224 32 395504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x8_9 : Sum (page 1223) 256 32 320901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x9_10 : Sum (page 1223) 288 32 (-569789) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x8_10 : Sum (page 1223) 256 64 (-248888) := join (a:=256) (n:=32) (m:=32) (z:=320901) (w:=(-569789)) p1223x8_9 p1223x9_10
private theorem p1223x7_10 : Sum (page 1223) 224 96 146616 := join (a:=224) (n:=32) (m:=64) (z:=395504) (w:=(-248888)) p1223x7_8 p1223x8_10
private theorem p1223x5_10 : Sum (page 1223) 160 160 (-185207) := join (a:=160) (n:=64) (m:=96) (z:=(-331823)) (w:=146616) p1223x5_7 p1223x7_10
private theorem p1223x0_10 : Sum (page 1223) 0 320 (-182697) := join (a:=0) (n:=160) (m:=160) (z:=2510) (w:=(-185207)) p1223x0_5 p1223x5_10
private theorem p1223x10_11 : Sum (page 1223) 320 32 (-183836) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x11_12 : Sum (page 1223) 352 32 342417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x10_12 : Sum (page 1223) 320 64 158581 := join (a:=320) (n:=32) (m:=32) (z:=(-183836)) (w:=342417) p1223x10_11 p1223x11_12
private theorem p1223x12_13 : Sum (page 1223) 384 32 261835 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x13_14 : Sum (page 1223) 416 32 (-8073) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x14_15 : Sum (page 1223) 448 32 (-182088) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x13_15 : Sum (page 1223) 416 64 (-190161) := join (a:=416) (n:=32) (m:=32) (z:=(-8073)) (w:=(-182088)) p1223x13_14 p1223x14_15
private theorem p1223x12_15 : Sum (page 1223) 384 96 71674 := join (a:=384) (n:=32) (m:=64) (z:=261835) (w:=(-190161)) p1223x12_13 p1223x13_15
private theorem p1223x10_15 : Sum (page 1223) 320 160 230255 := join (a:=320) (n:=64) (m:=96) (z:=158581) (w:=71674) p1223x10_12 p1223x12_15
private theorem p1223x15_16 : Sum (page 1223) 480 32 (-231952) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x16_17 : Sum (page 1223) 512 32 198213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x17_18 : Sum (page 1223) 544 32 (-237697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x16_18 : Sum (page 1223) 512 64 (-39484) := join (a:=512) (n:=32) (m:=32) (z:=198213) (w:=(-237697)) p1223x16_17 p1223x17_18
private theorem p1223x15_18 : Sum (page 1223) 480 96 (-271436) := join (a:=480) (n:=32) (m:=64) (z:=(-231952)) (w:=(-39484)) p1223x15_16 p1223x16_18
private theorem p1223x18_19 : Sum (page 1223) 576 32 (-4748) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x19_20 : Sum (page 1223) 608 32 397239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x20_21 : Sum (page 1223) 640 31 46581 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1223x19_21 : Sum (page 1223) 608 63 443820 := join (a:=608) (n:=32) (m:=31) (z:=397239) (w:=46581) p1223x19_20 p1223x20_21
private theorem p1223x18_21 : Sum (page 1223) 576 95 439072 := join (a:=576) (n:=32) (m:=63) (z:=(-4748)) (w:=443820) p1223x18_19 p1223x19_21
private theorem p1223x15_21 : Sum (page 1223) 480 191 167636 := join (a:=480) (n:=96) (m:=95) (z:=(-271436)) (w:=439072) p1223x15_18 p1223x18_21
private theorem p1223x10_21 : Sum (page 1223) 320 351 397891 := join (a:=320) (n:=160) (m:=191) (z:=230255) (w:=167636) p1223x10_15 p1223x15_21
private theorem p1223x0_21 : Sum (page 1223) 0 671 215194 := join (a:=0) (n:=320) (m:=351) (z:=(-182697)) (w:=397891) p1223x0_10 p1223x10_21
private theorem r1223 : Mixed 1223 1224 := rect_one (certify (K:=1190) (blocks:=671) (s:=1387) (t:=215194) (by decide +kernel) s1223x0_7 p1223x0_21 (by decide +kernel))
private theorem g1223 : Mixed 1224 1229 := from_sparse (skip_interval (n:=5) (w:=0x4018083208) (by decide +kernel))
private theorem s1229x0_1 : Sum (candidate 1229) 1 192 (-47) := checked (by decide +kernel)
private theorem s1229x1_2 : Sum (candidate 1229) 193 192 (-461) := checked (by decide +kernel)
private theorem s1229x2_3 : Sum (candidate 1229) 385 192 1064 := checked (by decide +kernel)
private theorem s1229x1_3 : Sum (candidate 1229) 193 384 603 := join (a:=193) (n:=192) (m:=192) (z:=(-461)) (w:=1064) s1229x1_2 s1229x2_3
private theorem s1229x0_3 : Sum (candidate 1229) 1 576 556 := join (a:=1) (n:=192) (m:=384) (z:=(-47)) (w:=603) s1229x0_1 s1229x1_3
private theorem s1229x3_4 : Sum (candidate 1229) 577 192 157 := checked (by decide +kernel)
private theorem s1229x4_5 : Sum (candidate 1229) 769 192 (-7473) := checked (by decide +kernel)
private theorem s1229x3_5 : Sum (candidate 1229) 577 384 (-7316) := join (a:=577) (n:=192) (m:=192) (z:=157) (w:=(-7473)) s1229x3_4 s1229x4_5
private theorem s1229x5_6 : Sum (candidate 1229) 961 192 1250 := checked (by decide +kernel)
private theorem s1229x6_7 : Sum (candidate 1229) 1153 35 7198 := checked (by decide +kernel)
private theorem s1229x5_7 : Sum (candidate 1229) 961 227 8448 := join (a:=961) (n:=192) (m:=35) (z:=1250) (w:=7198) s1229x5_6 s1229x6_7
private theorem s1229x3_7 : Sum (candidate 1229) 577 611 1132 := join (a:=577) (n:=384) (m:=227) (z:=(-7316)) (w:=8448) s1229x3_5 s1229x5_7
private theorem s1229x0_7 : Sum (candidate 1229) 1 1187 1688 := join (a:=1) (n:=576) (m:=611) (z:=556) (w:=1132) s1229x0_3 s1229x3_7
private theorem p1229x0_1 : Sum (page 1229) 0 32 749564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x1_2 : Sum (page 1229) 32 32 (-604017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x0_2 : Sum (page 1229) 0 64 145547 := join (a:=0) (n:=32) (m:=32) (z:=749564) (w:=(-604017)) p1229x0_1 p1229x1_2
private theorem p1229x2_3 : Sum (page 1229) 64 32 (-771778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x3_4 : Sum (page 1229) 96 32 547341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x4_5 : Sum (page 1229) 128 32 81277 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x3_5 : Sum (page 1229) 96 64 628618 := join (a:=96) (n:=32) (m:=32) (z:=547341) (w:=81277) p1229x3_4 p1229x4_5
private theorem p1229x2_5 : Sum (page 1229) 64 96 (-143160) := join (a:=64) (n:=32) (m:=64) (z:=(-771778)) (w:=628618) p1229x2_3 p1229x3_5
private theorem p1229x0_5 : Sum (page 1229) 0 160 2387 := join (a:=0) (n:=64) (m:=96) (z:=145547) (w:=(-143160)) p1229x0_2 p1229x2_5
private theorem p1229x5_6 : Sum (page 1229) 160 32 26383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x6_7 : Sum (page 1229) 192 32 (-356550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x5_7 : Sum (page 1229) 160 64 (-330167) := join (a:=160) (n:=32) (m:=32) (z:=26383) (w:=(-356550)) p1229x5_6 p1229x6_7
private theorem p1229x7_8 : Sum (page 1229) 224 32 393558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x8_9 : Sum (page 1229) 256 32 319393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x9_10 : Sum (page 1229) 288 32 (-566952) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x8_10 : Sum (page 1229) 256 64 (-247559) := join (a:=256) (n:=32) (m:=32) (z:=319393) (w:=(-566952)) p1229x8_9 p1229x9_10
private theorem p1229x7_10 : Sum (page 1229) 224 96 145999 := join (a:=224) (n:=32) (m:=64) (z:=393558) (w:=(-247559)) p1229x7_8 p1229x8_10
private theorem p1229x5_10 : Sum (page 1229) 160 160 (-184168) := join (a:=160) (n:=64) (m:=96) (z:=(-330167)) (w:=145999) p1229x5_7 p1229x7_10
private theorem p1229x0_10 : Sum (page 1229) 0 320 (-181781) := join (a:=0) (n:=160) (m:=160) (z:=2387) (w:=(-184168)) p1229x0_5 p1229x5_10
private theorem p1229x10_11 : Sum (page 1229) 320 32 (-182932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x11_12 : Sum (page 1229) 352 32 340774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x10_12 : Sum (page 1229) 320 64 157842 := join (a:=320) (n:=32) (m:=32) (z:=(-182932)) (w:=340774) p1229x10_11 p1229x11_12
private theorem p1229x12_13 : Sum (page 1229) 384 32 260605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x13_14 : Sum (page 1229) 416 32 (-8102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x14_15 : Sum (page 1229) 448 32 (-181152) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x13_15 : Sum (page 1229) 416 64 (-189254) := join (a:=416) (n:=32) (m:=32) (z:=(-8102)) (w:=(-181152)) p1229x13_14 p1229x14_15
private theorem p1229x12_15 : Sum (page 1229) 384 96 71351 := join (a:=384) (n:=32) (m:=64) (z:=260605) (w:=(-189254)) p1229x12_13 p1229x13_15
private theorem p1229x10_15 : Sum (page 1229) 320 160 229193 := join (a:=320) (n:=64) (m:=96) (z:=157842) (w:=71351) p1229x10_12 p1229x12_15
private theorem p1229x15_16 : Sum (page 1229) 480 32 (-230850) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x16_17 : Sum (page 1229) 512 32 197211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x17_18 : Sum (page 1229) 544 32 (-236490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x16_18 : Sum (page 1229) 512 64 (-39279) := join (a:=512) (n:=32) (m:=32) (z:=197211) (w:=(-236490)) p1229x16_17 p1229x17_18
private theorem p1229x15_18 : Sum (page 1229) 480 96 (-270129) := join (a:=480) (n:=32) (m:=64) (z:=(-230850)) (w:=(-39279)) p1229x15_16 p1229x16_18
private theorem p1229x18_19 : Sum (page 1229) 576 32 (-4614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x19_20 : Sum (page 1229) 608 32 395284 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x20_21 : Sum (page 1229) 640 29 48768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1229x19_21 : Sum (page 1229) 608 61 444052 := join (a:=608) (n:=32) (m:=29) (z:=395284) (w:=48768) p1229x19_20 p1229x20_21
private theorem p1229x18_21 : Sum (page 1229) 576 93 439438 := join (a:=576) (n:=32) (m:=61) (z:=(-4614)) (w:=444052) p1229x18_19 p1229x19_21
private theorem p1229x15_21 : Sum (page 1229) 480 189 169309 := join (a:=480) (n:=96) (m:=93) (z:=(-270129)) (w:=439438) p1229x15_18 p1229x18_21
private theorem p1229x10_21 : Sum (page 1229) 320 349 398502 := join (a:=320) (n:=160) (m:=189) (z:=229193) (w:=169309) p1229x10_15 p1229x15_21
private theorem p1229x0_21 : Sum (page 1229) 0 669 216721 := join (a:=0) (n:=320) (m:=349) (z:=(-181781)) (w:=398502) p1229x0_10 p1229x10_21
private theorem r1229 : Mixed 1229 1230 := rect_one (certify (K:=1187) (blocks:=669) (s:=1688) (t:=216721) (by decide +kernel) s1229x0_7 p1229x0_21 (by decide +kernel))
private theorem g1229 : Mixed 1230 1231 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s1231x0_1 : Sum (candidate 1231) 1 192 189 := checked (by decide +kernel)
private theorem s1231x1_2 : Sum (candidate 1231) 193 192 (-1010) := checked (by decide +kernel)
private theorem s1231x2_3 : Sum (candidate 1231) 385 192 1225 := checked (by decide +kernel)
private theorem s1231x1_3 : Sum (candidate 1231) 193 384 215 := join (a:=193) (n:=192) (m:=192) (z:=(-1010)) (w:=1225) s1231x1_2 s1231x2_3
private theorem s1231x0_3 : Sum (candidate 1231) 1 576 404 := join (a:=1) (n:=192) (m:=384) (z:=189) (w:=215) s1231x0_1 s1231x1_3
private theorem s1231x3_4 : Sum (candidate 1231) 577 192 675 := checked (by decide +kernel)
private theorem s1231x4_5 : Sum (candidate 1231) 769 192 (-8239) := checked (by decide +kernel)
private theorem s1231x3_5 : Sum (candidate 1231) 577 384 (-7564) := join (a:=577) (n:=192) (m:=192) (z:=675) (w:=(-8239)) s1231x3_4 s1231x4_5
private theorem s1231x5_6 : Sum (candidate 1231) 961 192 2107 := checked (by decide +kernel)
private theorem s1231x6_7 : Sum (candidate 1231) 1153 35 7230 := checked (by decide +kernel)
private theorem s1231x5_7 : Sum (candidate 1231) 961 227 9337 := join (a:=961) (n:=192) (m:=35) (z:=2107) (w:=7230) s1231x5_6 s1231x6_7
private theorem s1231x3_7 : Sum (candidate 1231) 577 611 1773 := join (a:=577) (n:=384) (m:=227) (z:=(-7564)) (w:=9337) s1231x3_5 s1231x5_7
private theorem s1231x0_7 : Sum (candidate 1231) 1 1187 2177 := join (a:=1) (n:=576) (m:=611) (z:=404) (w:=1773) s1231x0_3 s1231x3_7
private theorem p1231x0_1 : Sum (page 1231) 0 32 748319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x1_2 : Sum (page 1231) 32 32 (-603071) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x0_2 : Sum (page 1231) 0 64 145248 := join (a:=0) (n:=32) (m:=32) (z:=748319) (w:=(-603071)) p1231x0_1 p1231x1_2
private theorem p1231x2_3 : Sum (page 1231) 64 32 (-770516) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x3_4 : Sum (page 1231) 96 32 546496 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x4_5 : Sum (page 1231) 128 32 81240 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x3_5 : Sum (page 1231) 96 64 627736 := join (a:=96) (n:=32) (m:=32) (z:=546496) (w:=81240) p1231x3_4 p1231x4_5
private theorem p1231x2_5 : Sum (page 1231) 64 96 (-142780) := join (a:=64) (n:=32) (m:=64) (z:=(-770516)) (w:=627736) p1231x2_3 p1231x3_5
private theorem p1231x0_5 : Sum (page 1231) 0 160 2468 := join (a:=0) (n:=64) (m:=96) (z:=145248) (w:=(-142780)) p1231x0_2 p1231x2_5
private theorem p1231x5_6 : Sum (page 1231) 160 32 26291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x6_7 : Sum (page 1231) 192 32 (-355962) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x5_7 : Sum (page 1231) 160 64 (-329671) := join (a:=160) (n:=32) (m:=32) (z:=26291) (w:=(-355962)) p1231x5_6 p1231x6_7
private theorem p1231x7_8 : Sum (page 1231) 224 32 392955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x8_9 : Sum (page 1231) 256 32 318899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x9_10 : Sum (page 1231) 288 32 (-566148) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x8_10 : Sum (page 1231) 256 64 (-247249) := join (a:=256) (n:=32) (m:=32) (z:=318899) (w:=(-566148)) p1231x8_9 p1231x9_10
private theorem p1231x7_10 : Sum (page 1231) 224 96 145706 := join (a:=224) (n:=32) (m:=64) (z:=392955) (w:=(-247249)) p1231x7_8 p1231x8_10
private theorem p1231x5_10 : Sum (page 1231) 160 160 (-183965) := join (a:=160) (n:=64) (m:=96) (z:=(-329671)) (w:=145706) p1231x5_7 p1231x7_10
private theorem p1231x0_10 : Sum (page 1231) 0 320 (-181497) := join (a:=0) (n:=160) (m:=160) (z:=2468) (w:=(-183965)) p1231x0_5 p1231x5_10
private theorem p1231x10_11 : Sum (page 1231) 320 32 (-182624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x11_12 : Sum (page 1231) 352 32 340217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x10_12 : Sum (page 1231) 320 64 157593 := join (a:=320) (n:=32) (m:=32) (z:=(-182624)) (w:=340217) p1231x10_11 p1231x11_12
private theorem p1231x12_13 : Sum (page 1231) 384 32 260015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x13_14 : Sum (page 1231) 416 32 (-8090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x14_15 : Sum (page 1231) 448 32 (-180814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x13_15 : Sum (page 1231) 416 64 (-188904) := join (a:=416) (n:=32) (m:=32) (z:=(-8090)) (w:=(-180814)) p1231x13_14 p1231x14_15
private theorem p1231x12_15 : Sum (page 1231) 384 96 71111 := join (a:=384) (n:=32) (m:=64) (z:=260015) (w:=(-188904)) p1231x12_13 p1231x13_15
private theorem p1231x10_15 : Sum (page 1231) 320 160 228704 := join (a:=320) (n:=64) (m:=96) (z:=157593) (w:=71111) p1231x10_12 p1231x12_15
private theorem p1231x15_16 : Sum (page 1231) 480 32 (-230437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x16_17 : Sum (page 1231) 512 32 196927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x17_18 : Sum (page 1231) 544 32 (-236108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x16_18 : Sum (page 1231) 512 64 (-39181) := join (a:=512) (n:=32) (m:=32) (z:=196927) (w:=(-236108)) p1231x16_17 p1231x17_18
private theorem p1231x15_18 : Sum (page 1231) 480 96 (-269618) := join (a:=480) (n:=32) (m:=64) (z:=(-230437)) (w:=(-39181)) p1231x15_16 p1231x16_18
private theorem p1231x18_19 : Sum (page 1231) 576 32 (-4677) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x19_20 : Sum (page 1231) 608 32 394647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x20_21 : Sum (page 1231) 640 28 32055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1231x19_21 : Sum (page 1231) 608 60 426702 := join (a:=608) (n:=32) (m:=28) (z:=394647) (w:=32055) p1231x19_20 p1231x20_21
private theorem p1231x18_21 : Sum (page 1231) 576 92 422025 := join (a:=576) (n:=32) (m:=60) (z:=(-4677)) (w:=426702) p1231x18_19 p1231x19_21
private theorem p1231x15_21 : Sum (page 1231) 480 188 152407 := join (a:=480) (n:=96) (m:=92) (z:=(-269618)) (w:=422025) p1231x15_18 p1231x18_21
private theorem p1231x10_21 : Sum (page 1231) 320 348 381111 := join (a:=320) (n:=160) (m:=188) (z:=228704) (w:=152407) p1231x10_15 p1231x15_21
private theorem p1231x0_21 : Sum (page 1231) 0 668 199614 := join (a:=0) (n:=320) (m:=348) (z:=(-181497)) (w:=381111) p1231x0_10 p1231x10_21
private theorem r1231 : Mixed 1231 1232 := rect_one (certify (K:=1187) (blocks:=668) (s:=2177) (t:=199614) (by decide +kernel) s1231x0_7 p1231x0_21 (by decide +kernel))
private theorem g1231 : Mixed 1232 1237 := from_sparse (skip_interval (n:=5) (w:=0x4028081210) (by decide +kernel))
private theorem s1237x0_1 : Sum (candidate 1237) 1 192 467 := checked (by decide +kernel)
private theorem s1237x1_2 : Sum (candidate 1237) 193 192 (-2181) := checked (by decide +kernel)
private theorem s1237x2_3 : Sum (candidate 1237) 385 192 1648 := checked (by decide +kernel)
private theorem s1237x1_3 : Sum (candidate 1237) 193 384 (-533) := join (a:=193) (n:=192) (m:=192) (z:=(-2181)) (w:=1648) s1237x1_2 s1237x2_3
private theorem s1237x0_3 : Sum (candidate 1237) 1 576 (-66) := join (a:=1) (n:=192) (m:=384) (z:=467) (w:=(-533)) s1237x0_1 s1237x1_3
private theorem s1237x3_4 : Sum (candidate 1237) 577 192 2610 := checked (by decide +kernel)
private theorem s1237x4_5 : Sum (candidate 1237) 769 192 (-10438) := checked (by decide +kernel)
private theorem s1237x3_5 : Sum (candidate 1237) 577 384 (-7828) := join (a:=577) (n:=192) (m:=192) (z:=2610) (w:=(-10438)) s1237x3_4 s1237x4_5
private theorem s1237x5_6 : Sum (candidate 1237) 961 192 4150 := checked (by decide +kernel)
private theorem s1237x6_7 : Sum (candidate 1237) 1153 31 6334 := checked (by decide +kernel)
private theorem s1237x5_7 : Sum (candidate 1237) 961 223 10484 := join (a:=961) (n:=192) (m:=31) (z:=4150) (w:=6334) s1237x5_6 s1237x6_7
private theorem s1237x3_7 : Sum (candidate 1237) 577 607 2656 := join (a:=577) (n:=384) (m:=223) (z:=(-7828)) (w:=10484) s1237x3_5 s1237x5_7
private theorem s1237x0_7 : Sum (candidate 1237) 1 1183 2590 := join (a:=1) (n:=576) (m:=607) (z:=(-66)) (w:=2656) s1237x0_3 s1237x3_7
private theorem p1237x0_1 : Sum (page 1237) 0 32 744741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x1_2 : Sum (page 1237) 32 32 (-600091) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x0_2 : Sum (page 1237) 0 64 144650 := join (a:=0) (n:=32) (m:=32) (z:=744741) (w:=(-600091)) p1237x0_1 p1237x1_2
private theorem p1237x2_3 : Sum (page 1237) 64 32 (-766838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x3_4 : Sum (page 1237) 96 32 543812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x4_5 : Sum (page 1237) 128 32 80847 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x3_5 : Sum (page 1237) 96 64 624659 := join (a:=96) (n:=32) (m:=32) (z:=543812) (w:=80847) p1237x3_4 p1237x4_5
private theorem p1237x2_5 : Sum (page 1237) 64 96 (-142179) := join (a:=64) (n:=32) (m:=64) (z:=(-766838)) (w:=624659) p1237x2_3 p1237x3_5
private theorem p1237x0_5 : Sum (page 1237) 0 160 2471 := join (a:=0) (n:=64) (m:=96) (z:=144650) (w:=(-142179)) p1237x0_2 p1237x2_5
private theorem p1237x5_6 : Sum (page 1237) 160 32 26246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x6_7 : Sum (page 1237) 192 32 (-354243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x5_7 : Sum (page 1237) 160 64 (-327997) := join (a:=160) (n:=32) (m:=32) (z:=26246) (w:=(-354243)) p1237x5_6 p1237x6_7
private theorem p1237x7_8 : Sum (page 1237) 224 32 391015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x8_9 : Sum (page 1237) 256 32 317323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x9_10 : Sum (page 1237) 288 32 (-563300) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x8_10 : Sum (page 1237) 256 64 (-245977) := join (a:=256) (n:=32) (m:=32) (z:=317323) (w:=(-563300)) p1237x8_9 p1237x9_10
private theorem p1237x7_10 : Sum (page 1237) 224 96 145038 := join (a:=224) (n:=32) (m:=64) (z:=391015) (w:=(-245977)) p1237x7_8 p1237x8_10
private theorem p1237x5_10 : Sum (page 1237) 160 160 (-182959) := join (a:=160) (n:=64) (m:=96) (z:=(-327997)) (w:=145038) p1237x5_7 p1237x7_10
private theorem p1237x0_10 : Sum (page 1237) 0 320 (-180488) := join (a:=0) (n:=160) (m:=160) (z:=2471) (w:=(-182959)) p1237x0_5 p1237x5_10
private theorem p1237x10_11 : Sum (page 1237) 320 32 (-181734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x11_12 : Sum (page 1237) 352 32 338577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x10_12 : Sum (page 1237) 320 64 156843 := join (a:=320) (n:=32) (m:=32) (z:=(-181734)) (w:=338577) p1237x10_11 p1237x11_12
private theorem p1237x12_13 : Sum (page 1237) 384 32 258757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x13_14 : Sum (page 1237) 416 32 (-8061) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x14_15 : Sum (page 1237) 448 32 (-179987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x13_15 : Sum (page 1237) 416 64 (-188048) := join (a:=416) (n:=32) (m:=32) (z:=(-8061)) (w:=(-179987)) p1237x13_14 p1237x14_15
private theorem p1237x12_15 : Sum (page 1237) 384 96 70709 := join (a:=384) (n:=32) (m:=64) (z:=258757) (w:=(-188048)) p1237x12_13 p1237x13_15
private theorem p1237x10_15 : Sum (page 1237) 320 160 227552 := join (a:=320) (n:=64) (m:=96) (z:=156843) (w:=70709) p1237x10_12 p1237x12_15
private theorem p1237x15_16 : Sum (page 1237) 480 32 (-229328) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x16_17 : Sum (page 1237) 512 32 195941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x17_18 : Sum (page 1237) 544 32 (-234967) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x16_18 : Sum (page 1237) 512 64 (-39026) := join (a:=512) (n:=32) (m:=32) (z:=195941) (w:=(-234967)) p1237x16_17 p1237x17_18
private theorem p1237x15_18 : Sum (page 1237) 480 96 (-268354) := join (a:=480) (n:=32) (m:=64) (z:=(-229328)) (w:=(-39026)) p1237x15_16 p1237x16_18
private theorem p1237x18_19 : Sum (page 1237) 576 32 (-4637) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x19_20 : Sum (page 1237) 608 32 392656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x20_21 : Sum (page 1237) 640 27 37707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1237x19_21 : Sum (page 1237) 608 59 430363 := join (a:=608) (n:=32) (m:=27) (z:=392656) (w:=37707) p1237x19_20 p1237x20_21
private theorem p1237x18_21 : Sum (page 1237) 576 91 425726 := join (a:=576) (n:=32) (m:=59) (z:=(-4637)) (w:=430363) p1237x18_19 p1237x19_21
private theorem p1237x15_21 : Sum (page 1237) 480 187 157372 := join (a:=480) (n:=96) (m:=91) (z:=(-268354)) (w:=425726) p1237x15_18 p1237x18_21
private theorem p1237x10_21 : Sum (page 1237) 320 347 384924 := join (a:=320) (n:=160) (m:=187) (z:=227552) (w:=157372) p1237x10_15 p1237x15_21
private theorem p1237x0_21 : Sum (page 1237) 0 667 204436 := join (a:=0) (n:=320) (m:=347) (z:=(-180488)) (w:=384924) p1237x0_10 p1237x10_21
private theorem r1237 : Mixed 1237 1238 := rect_one (certify (K:=1183) (blocks:=667) (s:=2590) (t:=204436) (by decide +kernel) s1237x0_7 p1237x0_21 (by decide +kernel))
private theorem g1237 : Mixed 1238 1249 := from_sparse (skip_interval (n:=11) (w:=0x803a02018101602088200602) (by decide +kernel))
private theorem s1249x0_1 : Sum (candidate 1249) 1 192 952 := checked (by decide +kernel)
private theorem s1249x1_2 : Sum (candidate 1249) 193 192 (-3769) := checked (by decide +kernel)
private theorem s1249x2_3 : Sum (candidate 1249) 385 192 2308 := checked (by decide +kernel)
private theorem s1249x1_3 : Sum (candidate 1249) 193 384 (-1461) := join (a:=193) (n:=192) (m:=192) (z:=(-3769)) (w:=2308) s1249x1_2 s1249x2_3
private theorem s1249x0_3 : Sum (candidate 1249) 1 576 (-509) := join (a:=1) (n:=192) (m:=384) (z:=952) (w:=(-1461)) s1249x0_1 s1249x1_3
private theorem s1249x3_4 : Sum (candidate 1249) 577 192 5031 := checked (by decide +kernel)
private theorem s1249x4_5 : Sum (candidate 1249) 769 192 (-13892) := checked (by decide +kernel)
private theorem s1249x3_5 : Sum (candidate 1249) 577 384 (-8861) := join (a:=577) (n:=192) (m:=192) (z:=5031) (w:=(-13892)) s1249x3_4 s1249x4_5
private theorem s1249x5_6 : Sum (candidate 1249) 961 192 7976 := checked (by decide +kernel)
private theorem s1249x6_7 : Sum (candidate 1249) 1153 25 4736 := checked (by decide +kernel)
private theorem s1249x5_7 : Sum (candidate 1249) 961 217 12712 := join (a:=961) (n:=192) (m:=25) (z:=7976) (w:=4736) s1249x5_6 s1249x6_7
private theorem s1249x3_7 : Sum (candidate 1249) 577 601 3851 := join (a:=577) (n:=384) (m:=217) (z:=(-8861)) (w:=12712) s1249x3_5 s1249x5_7
private theorem s1249x0_7 : Sum (candidate 1249) 1 1177 3342 := join (a:=1) (n:=576) (m:=601) (z:=(-509)) (w:=3851) s1249x0_3 s1249x3_7
private theorem p1249x0_1 : Sum (page 1249) 0 32 737577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x1_2 : Sum (page 1249) 32 32 (-594283) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x0_2 : Sum (page 1249) 0 64 143294 := join (a:=0) (n:=32) (m:=32) (z:=737577) (w:=(-594283)) p1249x0_1 p1249x1_2
private theorem p1249x2_3 : Sum (page 1249) 64 32 (-759439) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x3_4 : Sum (page 1249) 96 32 538638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x4_5 : Sum (page 1249) 128 32 80020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x3_5 : Sum (page 1249) 96 64 618658 := join (a:=96) (n:=32) (m:=32) (z:=538638) (w:=80020) p1249x3_4 p1249x4_5
private theorem p1249x2_5 : Sum (page 1249) 64 96 (-140781) := join (a:=64) (n:=32) (m:=64) (z:=(-759439)) (w:=618658) p1249x2_3 p1249x3_5
private theorem p1249x0_5 : Sum (page 1249) 0 160 2513 := join (a:=0) (n:=64) (m:=96) (z:=143294) (w:=(-140781)) p1249x0_2 p1249x2_5
private theorem p1249x5_6 : Sum (page 1249) 160 32 25899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x6_7 : Sum (page 1249) 192 32 (-350871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x5_7 : Sum (page 1249) 160 64 (-324972) := join (a:=160) (n:=32) (m:=32) (z:=25899) (w:=(-350871)) p1249x5_6 p1249x6_7
private theorem p1249x7_8 : Sum (page 1249) 224 32 387310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x8_9 : Sum (page 1249) 256 32 314193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x9_10 : Sum (page 1249) 288 32 (-557926) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x8_10 : Sum (page 1249) 256 64 (-243733) := join (a:=256) (n:=32) (m:=32) (z:=314193) (w:=(-557926)) p1249x8_9 p1249x9_10
private theorem p1249x7_10 : Sum (page 1249) 224 96 143577 := join (a:=224) (n:=32) (m:=64) (z:=387310) (w:=(-243733)) p1249x7_8 p1249x8_10
private theorem p1249x5_10 : Sum (page 1249) 160 160 (-181395) := join (a:=160) (n:=64) (m:=96) (z:=(-324972)) (w:=143577) p1249x5_7 p1249x7_10
private theorem p1249x0_10 : Sum (page 1249) 0 320 (-178882) := join (a:=0) (n:=160) (m:=160) (z:=2513) (w:=(-181395)) p1249x0_5 p1249x5_10
private theorem p1249x10_11 : Sum (page 1249) 320 32 (-180007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x11_12 : Sum (page 1249) 352 32 335368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x10_12 : Sum (page 1249) 320 64 155361 := join (a:=320) (n:=32) (m:=32) (z:=(-180007)) (w:=335368) p1249x10_11 p1249x11_12
private theorem p1249x12_13 : Sum (page 1249) 384 32 256343 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x13_14 : Sum (page 1249) 416 32 (-7998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x14_15 : Sum (page 1249) 448 32 (-178280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x13_15 : Sum (page 1249) 416 64 (-186278) := join (a:=416) (n:=32) (m:=32) (z:=(-7998)) (w:=(-178280)) p1249x13_14 p1249x14_15
private theorem p1249x12_15 : Sum (page 1249) 384 96 70065 := join (a:=384) (n:=32) (m:=64) (z:=256343) (w:=(-186278)) p1249x12_13 p1249x13_15
private theorem p1249x10_15 : Sum (page 1249) 320 160 225426 := join (a:=320) (n:=64) (m:=96) (z:=155361) (w:=70065) p1249x10_12 p1249x12_15
private theorem p1249x15_16 : Sum (page 1249) 480 32 (-227170) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x16_17 : Sum (page 1249) 512 32 194097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x17_18 : Sum (page 1249) 544 32 (-232728) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x16_18 : Sum (page 1249) 512 64 (-38631) := join (a:=512) (n:=32) (m:=32) (z:=194097) (w:=(-232728)) p1249x16_17 p1249x17_18
private theorem p1249x15_18 : Sum (page 1249) 480 96 (-265801) := join (a:=480) (n:=32) (m:=64) (z:=(-227170)) (w:=(-38631)) p1249x15_16 p1249x16_18
private theorem p1249x18_19 : Sum (page 1249) 576 32 (-4540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x19_20 : Sum (page 1249) 608 32 388878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x20_21 : Sum (page 1249) 640 24 19898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1249x19_21 : Sum (page 1249) 608 56 408776 := join (a:=608) (n:=32) (m:=24) (z:=388878) (w:=19898) p1249x19_20 p1249x20_21
private theorem p1249x18_21 : Sum (page 1249) 576 88 404236 := join (a:=576) (n:=32) (m:=56) (z:=(-4540)) (w:=408776) p1249x18_19 p1249x19_21
private theorem p1249x15_21 : Sum (page 1249) 480 184 138435 := join (a:=480) (n:=96) (m:=88) (z:=(-265801)) (w:=404236) p1249x15_18 p1249x18_21
private theorem p1249x10_21 : Sum (page 1249) 320 344 363861 := join (a:=320) (n:=160) (m:=184) (z:=225426) (w:=138435) p1249x10_15 p1249x15_21
private theorem p1249x0_21 : Sum (page 1249) 0 664 184979 := join (a:=0) (n:=320) (m:=344) (z:=(-178882)) (w:=363861) p1249x0_10 p1249x10_21
private theorem r1249 : Mixed 1249 1250 := rect_one (certify (K:=1177) (blocks:=664) (s:=3342) (t:=184979) (by decide +kernel) s1249x0_7 p1249x0_21 (by decide +kernel))
private theorem g1249 : Mixed 1250 1259 := from_sparse (skip_interval (n:=9) (w:=0x2018200a02038101202) (by decide +kernel))
private theorem s1259x0_1 : Sum (candidate 1259) 1 192 650 := checked (by decide +kernel)
private theorem s1259x1_2 : Sum (candidate 1259) 193 192 (-4829) := checked (by decide +kernel)
private theorem s1259x2_3 : Sum (candidate 1259) 385 192 2772 := checked (by decide +kernel)
private theorem s1259x1_3 : Sum (candidate 1259) 193 384 (-2057) := join (a:=193) (n:=192) (m:=192) (z:=(-4829)) (w:=2772) s1259x1_2 s1259x2_3
private theorem s1259x0_3 : Sum (candidate 1259) 1 576 (-1407) := join (a:=1) (n:=192) (m:=384) (z:=650) (w:=(-2057)) s1259x0_1 s1259x1_3
private theorem s1259x3_4 : Sum (candidate 1259) 577 192 7108 := checked (by decide +kernel)
private theorem s1259x4_5 : Sum (candidate 1259) 769 192 (-16485) := checked (by decide +kernel)
private theorem s1259x3_5 : Sum (candidate 1259) 577 384 (-9377) := join (a:=577) (n:=192) (m:=192) (z:=7108) (w:=(-16485)) s1259x3_4 s1259x4_5
private theorem s1259x5_6 : Sum (candidate 1259) 961 192 11365 := checked (by decide +kernel)
private theorem s1259x6_7 : Sum (candidate 1259) 1153 21 3820 := checked (by decide +kernel)
private theorem s1259x5_7 : Sum (candidate 1259) 961 213 15185 := join (a:=961) (n:=192) (m:=21) (z:=11365) (w:=3820) s1259x5_6 s1259x6_7
private theorem s1259x3_7 : Sum (candidate 1259) 577 597 5808 := join (a:=577) (n:=384) (m:=213) (z:=(-9377)) (w:=15185) s1259x3_5 s1259x5_7
private theorem s1259x0_7 : Sum (candidate 1259) 1 1173 4401 := join (a:=1) (n:=576) (m:=597) (z:=(-1407)) (w:=5808) s1259x0_3 s1259x3_7
private theorem p1259x0_1 : Sum (page 1259) 0 32 731718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x1_2 : Sum (page 1259) 32 32 (-589639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x0_2 : Sum (page 1259) 0 64 142079 := join (a:=0) (n:=32) (m:=32) (z:=731718) (w:=(-589639)) p1259x0_1 p1259x1_2
private theorem p1259x2_3 : Sum (page 1259) 64 32 (-753468) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x3_4 : Sum (page 1259) 96 32 534318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x4_5 : Sum (page 1259) 128 32 79419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x3_5 : Sum (page 1259) 96 64 613737 := join (a:=96) (n:=32) (m:=32) (z:=534318) (w:=79419) p1259x3_4 p1259x4_5
private theorem p1259x2_5 : Sum (page 1259) 64 96 (-139731) := join (a:=64) (n:=32) (m:=64) (z:=(-753468)) (w:=613737) p1259x2_3 p1259x3_5
private theorem p1259x0_5 : Sum (page 1259) 0 160 2348 := join (a:=0) (n:=64) (m:=96) (z:=142079) (w:=(-139731)) p1259x0_2 p1259x2_5
private theorem p1259x5_6 : Sum (page 1259) 160 32 25810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x6_7 : Sum (page 1259) 192 32 (-348021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x5_7 : Sum (page 1259) 160 64 (-322211) := join (a:=160) (n:=32) (m:=32) (z:=25810) (w:=(-348021)) p1259x5_6 p1259x6_7
private theorem p1259x7_8 : Sum (page 1259) 224 32 384121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x8_9 : Sum (page 1259) 256 32 311821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x9_10 : Sum (page 1259) 288 32 (-553510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x8_10 : Sum (page 1259) 256 64 (-241689) := join (a:=256) (n:=32) (m:=32) (z:=311821) (w:=(-553510)) p1259x8_9 p1259x9_10
private theorem p1259x7_10 : Sum (page 1259) 224 96 142432 := join (a:=224) (n:=32) (m:=64) (z:=384121) (w:=(-241689)) p1259x7_8 p1259x8_10
private theorem p1259x5_10 : Sum (page 1259) 160 160 (-179779) := join (a:=160) (n:=64) (m:=96) (z:=(-322211)) (w:=142432) p1259x5_7 p1259x7_10
private theorem p1259x0_10 : Sum (page 1259) 0 320 (-177431) := join (a:=0) (n:=160) (m:=160) (z:=2348) (w:=(-179779)) p1259x0_5 p1259x5_10
private theorem p1259x10_11 : Sum (page 1259) 320 32 (-178539) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x11_12 : Sum (page 1259) 352 32 332592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x10_12 : Sum (page 1259) 320 64 154053 := join (a:=320) (n:=32) (m:=32) (z:=(-178539)) (w:=332592) p1259x10_11 p1259x11_12
private theorem p1259x12_13 : Sum (page 1259) 384 32 254339 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x13_14 : Sum (page 1259) 416 32 (-7896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x14_15 : Sum (page 1259) 448 32 (-176879) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x13_15 : Sum (page 1259) 416 64 (-184775) := join (a:=416) (n:=32) (m:=32) (z:=(-7896)) (w:=(-176879)) p1259x13_14 p1259x14_15
private theorem p1259x12_15 : Sum (page 1259) 384 96 69564 := join (a:=384) (n:=32) (m:=64) (z:=254339) (w:=(-184775)) p1259x12_13 p1259x13_15
private theorem p1259x10_15 : Sum (page 1259) 320 160 223617 := join (a:=320) (n:=64) (m:=96) (z:=154053) (w:=69564) p1259x10_12 p1259x12_15
private theorem p1259x15_16 : Sum (page 1259) 480 32 (-225186) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x16_17 : Sum (page 1259) 512 32 192527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x17_18 : Sum (page 1259) 544 32 (-230922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x16_18 : Sum (page 1259) 512 64 (-38395) := join (a:=512) (n:=32) (m:=32) (z:=192527) (w:=(-230922)) p1259x16_17 p1259x17_18
private theorem p1259x15_18 : Sum (page 1259) 480 96 (-263581) := join (a:=480) (n:=32) (m:=64) (z:=(-225186)) (w:=(-38395)) p1259x15_16 p1259x16_18
private theorem p1259x18_19 : Sum (page 1259) 576 32 (-4521) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x19_20 : Sum (page 1259) 608 32 385837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x20_21 : Sum (page 1259) 640 21 101469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1259x19_21 : Sum (page 1259) 608 53 487306 := join (a:=608) (n:=32) (m:=21) (z:=385837) (w:=101469) p1259x19_20 p1259x20_21
private theorem p1259x18_21 : Sum (page 1259) 576 85 482785 := join (a:=576) (n:=32) (m:=53) (z:=(-4521)) (w:=487306) p1259x18_19 p1259x19_21
private theorem p1259x15_21 : Sum (page 1259) 480 181 219204 := join (a:=480) (n:=96) (m:=85) (z:=(-263581)) (w:=482785) p1259x15_18 p1259x18_21
private theorem p1259x10_21 : Sum (page 1259) 320 341 442821 := join (a:=320) (n:=160) (m:=181) (z:=223617) (w:=219204) p1259x10_15 p1259x15_21
private theorem p1259x0_21 : Sum (page 1259) 0 661 265390 := join (a:=0) (n:=320) (m:=341) (z:=(-177431)) (w:=442821) p1259x0_10 p1259x10_21
private theorem r1259 : Mixed 1259 1260 := rect_one (certify (K:=1173) (blocks:=661) (s:=4401) (t:=265390) (by decide +kernel) s1259x0_7 p1259x0_21 (by decide +kernel))
private theorem g1259 : Mixed 1260 1277 := from_sparse (skip_interval (n:=17) (w:=0x40180826080f8083604038080a10018081a04) (by decide +kernel))
private theorem s1277x0_1 : Sum (candidate 1277) 1 192 889 := checked (by decide +kernel)
private theorem s1277x1_2 : Sum (candidate 1277) 193 192 (-6618) := checked (by decide +kernel)
private theorem s1277x2_3 : Sum (candidate 1277) 385 192 4121 := checked (by decide +kernel)
private theorem s1277x1_3 : Sum (candidate 1277) 193 384 (-2497) := join (a:=193) (n:=192) (m:=192) (z:=(-6618)) (w:=4121) s1277x1_2 s1277x2_3
private theorem s1277x0_3 : Sum (candidate 1277) 1 576 (-1608) := join (a:=1) (n:=192) (m:=384) (z:=889) (w:=(-2497)) s1277x0_1 s1277x1_3
private theorem s1277x3_4 : Sum (candidate 1277) 577 192 7974 := checked (by decide +kernel)
private theorem s1277x4_5 : Sum (candidate 1277) 769 192 (-18878) := checked (by decide +kernel)
private theorem s1277x3_5 : Sum (candidate 1277) 577 384 (-10904) := join (a:=577) (n:=192) (m:=192) (z:=7974) (w:=(-18878)) s1277x3_4 s1277x4_5
private theorem s1277x5_6 : Sum (candidate 1277) 961 192 15921 := checked (by decide +kernel)
private theorem s1277x6_7 : Sum (candidate 1277) 1153 13 2789 := checked (by decide +kernel)
private theorem s1277x5_7 : Sum (candidate 1277) 961 205 18710 := join (a:=961) (n:=192) (m:=13) (z:=15921) (w:=2789) s1277x5_6 s1277x6_7
private theorem s1277x3_7 : Sum (candidate 1277) 577 589 7806 := join (a:=577) (n:=384) (m:=205) (z:=(-10904)) (w:=18710) s1277x3_5 s1277x5_7
private theorem s1277x0_7 : Sum (candidate 1277) 1 1165 6198 := join (a:=1) (n:=576) (m:=589) (z:=(-1608)) (w:=7806) s1277x0_3 s1277x3_7
private theorem p1277x0_1 : Sum (page 1277) 0 32 721387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x1_2 : Sum (page 1277) 32 32 (-581363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x0_2 : Sum (page 1277) 0 64 140024 := join (a:=0) (n:=32) (m:=32) (z:=721387) (w:=(-581363)) p1277x0_1 p1277x1_2
private theorem p1277x2_3 : Sum (page 1277) 64 32 (-742771) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x3_4 : Sum (page 1277) 96 32 526880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x4_5 : Sum (page 1277) 128 32 78301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x3_5 : Sum (page 1277) 96 64 605181 := join (a:=96) (n:=32) (m:=32) (z:=526880) (w:=78301) p1277x3_4 p1277x4_5
private theorem p1277x2_5 : Sum (page 1277) 64 96 (-137590) := join (a:=64) (n:=32) (m:=64) (z:=(-742771)) (w:=605181) p1277x2_3 p1277x3_5
private theorem p1277x0_5 : Sum (page 1277) 0 160 2434 := join (a:=0) (n:=64) (m:=96) (z:=140024) (w:=(-137590)) p1277x0_2 p1277x2_5
private theorem p1277x5_6 : Sum (page 1277) 160 32 25342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x6_7 : Sum (page 1277) 192 32 (-343159) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x5_7 : Sum (page 1277) 160 64 (-317817) := join (a:=160) (n:=32) (m:=32) (z:=25342) (w:=(-343159)) p1277x5_6 p1277x6_7
private theorem p1277x7_8 : Sum (page 1277) 224 32 378721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x8_9 : Sum (page 1277) 256 32 307436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x9_10 : Sum (page 1277) 288 32 (-545700) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x8_10 : Sum (page 1277) 256 64 (-238264) := join (a:=256) (n:=32) (m:=32) (z:=307436) (w:=(-545700)) p1277x8_9 p1277x9_10
private theorem p1277x7_10 : Sum (page 1277) 224 96 140457 := join (a:=224) (n:=32) (m:=64) (z:=378721) (w:=(-238264)) p1277x7_8 p1277x8_10
private theorem p1277x5_10 : Sum (page 1277) 160 160 (-177360) := join (a:=160) (n:=64) (m:=96) (z:=(-317817)) (w:=140457) p1277x5_7 p1277x7_10
private theorem p1277x0_10 : Sum (page 1277) 0 320 (-174926) := join (a:=0) (n:=160) (m:=160) (z:=2434) (w:=(-177360)) p1277x0_5 p1277x5_10
private theorem p1277x10_11 : Sum (page 1277) 320 32 (-175972) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x11_12 : Sum (page 1277) 352 32 327943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x10_12 : Sum (page 1277) 320 64 151971 := join (a:=320) (n:=32) (m:=32) (z:=(-175972)) (w:=327943) p1277x10_11 p1277x11_12
private theorem p1277x12_13 : Sum (page 1277) 384 32 250714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x13_14 : Sum (page 1277) 416 32 (-7818) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x14_15 : Sum (page 1277) 448 32 (-174334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x13_15 : Sum (page 1277) 416 64 (-182152) := join (a:=416) (n:=32) (m:=32) (z:=(-7818)) (w:=(-174334)) p1277x13_14 p1277x14_15
private theorem p1277x12_15 : Sum (page 1277) 384 96 68562 := join (a:=384) (n:=32) (m:=64) (z:=250714) (w:=(-182152)) p1277x12_13 p1277x13_15
private theorem p1277x10_15 : Sum (page 1277) 320 160 220533 := join (a:=320) (n:=64) (m:=96) (z:=151971) (w:=68562) p1277x10_12 p1277x12_15
private theorem p1277x15_16 : Sum (page 1277) 480 32 (-222090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x16_17 : Sum (page 1277) 512 32 189839 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x17_18 : Sum (page 1277) 544 32 (-227648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x16_18 : Sum (page 1277) 512 64 (-37809) := join (a:=512) (n:=32) (m:=32) (z:=189839) (w:=(-227648)) p1277x16_17 p1277x17_18
private theorem p1277x15_18 : Sum (page 1277) 480 96 (-259899) := join (a:=480) (n:=32) (m:=64) (z:=(-222090)) (w:=(-37809)) p1277x15_16 p1277x16_18
private theorem p1277x18_19 : Sum (page 1277) 576 32 (-4542) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x19_20 : Sum (page 1277) 608 32 380361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x20_21 : Sum (page 1277) 640 16 116536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1277x19_21 : Sum (page 1277) 608 48 496897 := join (a:=608) (n:=32) (m:=16) (z:=380361) (w:=116536) p1277x19_20 p1277x20_21
private theorem p1277x18_21 : Sum (page 1277) 576 80 492355 := join (a:=576) (n:=32) (m:=48) (z:=(-4542)) (w:=496897) p1277x18_19 p1277x19_21
private theorem p1277x15_21 : Sum (page 1277) 480 176 232456 := join (a:=480) (n:=96) (m:=80) (z:=(-259899)) (w:=492355) p1277x15_18 p1277x18_21
private theorem p1277x10_21 : Sum (page 1277) 320 336 452989 := join (a:=320) (n:=160) (m:=176) (z:=220533) (w:=232456) p1277x10_15 p1277x15_21
private theorem p1277x0_21 : Sum (page 1277) 0 656 278063 := join (a:=0) (n:=320) (m:=336) (z:=(-174926)) (w:=452989) p1277x0_10 p1277x10_21
private theorem r1277 : Mixed 1277 1278 := rect_one (certify (K:=1165) (blocks:=656) (s:=6198) (t:=278063) (by decide +kernel) s1277x0_7 p1277x0_21 (by decide +kernel))
private theorem g1277 : Mixed 1278 1279 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s1279x0_1 : Sum (candidate 1279) 1 192 1762 := checked (by decide +kernel)
private theorem s1279x1_2 : Sum (candidate 1279) 193 192 (-7403) := checked (by decide +kernel)
private theorem s1279x2_3 : Sum (candidate 1279) 385 192 4353 := checked (by decide +kernel)
private theorem s1279x1_3 : Sum (candidate 1279) 193 384 (-3050) := join (a:=193) (n:=192) (m:=192) (z:=(-7403)) (w:=4353) s1279x1_2 s1279x2_3
private theorem s1279x0_3 : Sum (candidate 1279) 1 576 (-1288) := join (a:=1) (n:=192) (m:=384) (z:=1762) (w:=(-3050)) s1279x0_1 s1279x1_3
private theorem s1279x3_4 : Sum (candidate 1279) 577 192 8104 := checked (by decide +kernel)
private theorem s1279x4_5 : Sum (candidate 1279) 769 192 (-19276) := checked (by decide +kernel)
private theorem s1279x3_5 : Sum (candidate 1279) 577 384 (-11172) := join (a:=577) (n:=192) (m:=192) (z:=8104) (w:=(-19276)) s1279x3_4 s1279x4_5
private theorem s1279x5_6 : Sum (candidate 1279) 961 192 16397 := checked (by decide +kernel)
private theorem s1279x6_7 : Sum (candidate 1279) 1153 11 2364 := checked (by decide +kernel)
private theorem s1279x5_7 : Sum (candidate 1279) 961 203 18761 := join (a:=961) (n:=192) (m:=11) (z:=16397) (w:=2364) s1279x5_6 s1279x6_7
private theorem s1279x3_7 : Sum (candidate 1279) 577 587 7589 := join (a:=577) (n:=384) (m:=203) (z:=(-11172)) (w:=18761) s1279x3_5 s1279x5_7
private theorem s1279x0_7 : Sum (candidate 1279) 1 1163 6301 := join (a:=1) (n:=576) (m:=587) (z:=(-1288)) (w:=7589) s1279x0_3 s1279x3_7
private theorem p1279x0_1 : Sum (page 1279) 0 32 720310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x1_2 : Sum (page 1279) 32 32 (-580432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x0_2 : Sum (page 1279) 0 64 139878 := join (a:=0) (n:=32) (m:=32) (z:=720310) (w:=(-580432)) p1279x0_1 p1279x1_2
private theorem p1279x2_3 : Sum (page 1279) 64 32 (-741725) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x3_4 : Sum (page 1279) 96 32 526028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x4_5 : Sum (page 1279) 128 32 78165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x3_5 : Sum (page 1279) 96 64 604193 := join (a:=96) (n:=32) (m:=32) (z:=526028) (w:=78165) p1279x3_4 p1279x4_5
private theorem p1279x2_5 : Sum (page 1279) 64 96 (-137532) := join (a:=64) (n:=32) (m:=64) (z:=(-741725)) (w:=604193) p1279x2_3 p1279x3_5
private theorem p1279x0_5 : Sum (page 1279) 0 160 2346 := join (a:=0) (n:=64) (m:=96) (z:=139878) (w:=(-137532)) p1279x0_2 p1279x2_5
private theorem p1279x5_6 : Sum (page 1279) 160 32 25382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x6_7 : Sum (page 1279) 192 32 (-342612) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x5_7 : Sum (page 1279) 160 64 (-317230) := join (a:=160) (n:=32) (m:=32) (z:=25382) (w:=(-342612)) p1279x5_6 p1279x6_7
private theorem p1279x7_8 : Sum (page 1279) 224 32 378156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x8_9 : Sum (page 1279) 256 32 306884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x9_10 : Sum (page 1279) 288 32 (-544855) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x8_10 : Sum (page 1279) 256 64 (-237971) := join (a:=256) (n:=32) (m:=32) (z:=306884) (w:=(-544855)) p1279x8_9 p1279x9_10
private theorem p1279x7_10 : Sum (page 1279) 224 96 140185 := join (a:=224) (n:=32) (m:=64) (z:=378156) (w:=(-237971)) p1279x7_8 p1279x8_10
private theorem p1279x5_10 : Sum (page 1279) 160 160 (-177045) := join (a:=160) (n:=64) (m:=96) (z:=(-317230)) (w:=140185) p1279x5_7 p1279x7_10
private theorem p1279x0_10 : Sum (page 1279) 0 320 (-174699) := join (a:=0) (n:=160) (m:=160) (z:=2346) (w:=(-177045)) p1279x0_5 p1279x5_10
private theorem p1279x10_11 : Sum (page 1279) 320 32 (-175797) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x11_12 : Sum (page 1279) 352 32 327382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x10_12 : Sum (page 1279) 320 64 151585 := join (a:=320) (n:=32) (m:=32) (z:=(-175797)) (w:=327382) p1279x10_11 p1279x11_12
private theorem p1279x12_13 : Sum (page 1279) 384 32 250296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x13_14 : Sum (page 1279) 416 32 (-7773) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x14_15 : Sum (page 1279) 448 32 (-174093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x13_15 : Sum (page 1279) 416 64 (-181866) := join (a:=416) (n:=32) (m:=32) (z:=(-7773)) (w:=(-174093)) p1279x13_14 p1279x14_15
private theorem p1279x12_15 : Sum (page 1279) 384 96 68430 := join (a:=384) (n:=32) (m:=64) (z:=250296) (w:=(-181866)) p1279x12_13 p1279x13_15
private theorem p1279x10_15 : Sum (page 1279) 320 160 220015 := join (a:=320) (n:=64) (m:=96) (z:=151585) (w:=68430) p1279x10_12 p1279x12_15
private theorem p1279x15_16 : Sum (page 1279) 480 32 (-221692) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x16_17 : Sum (page 1279) 512 32 189529 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x17_18 : Sum (page 1279) 544 32 (-227284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x16_18 : Sum (page 1279) 512 64 (-37755) := join (a:=512) (n:=32) (m:=32) (z:=189529) (w:=(-227284)) p1279x16_17 p1279x17_18
private theorem p1279x15_18 : Sum (page 1279) 480 96 (-259447) := join (a:=480) (n:=32) (m:=64) (z:=(-221692)) (w:=(-37755)) p1279x15_16 p1279x16_18
private theorem p1279x18_19 : Sum (page 1279) 576 32 (-4516) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x19_20 : Sum (page 1279) 608 32 379743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x20_21 : Sum (page 1279) 640 16 116376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1279x19_21 : Sum (page 1279) 608 48 496119 := join (a:=608) (n:=32) (m:=16) (z:=379743) (w:=116376) p1279x19_20 p1279x20_21
private theorem p1279x18_21 : Sum (page 1279) 576 80 491603 := join (a:=576) (n:=32) (m:=48) (z:=(-4516)) (w:=496119) p1279x18_19 p1279x19_21
private theorem p1279x15_21 : Sum (page 1279) 480 176 232156 := join (a:=480) (n:=96) (m:=80) (z:=(-259447)) (w:=491603) p1279x15_18 p1279x18_21
private theorem p1279x10_21 : Sum (page 1279) 320 336 452171 := join (a:=320) (n:=160) (m:=176) (z:=220015) (w:=232156) p1279x10_15 p1279x15_21
private theorem p1279x0_21 : Sum (page 1279) 0 656 277472 := join (a:=0) (n:=320) (m:=336) (z:=(-174699)) (w:=452171) p1279x0_10 p1279x10_21
private theorem r1279 : Mixed 1279 1280 := rect_one (certify (K:=1163) (blocks:=656) (s:=6301) (t:=277472) (by decide +kernel) s1279x0_7 p1279x0_21 (by decide +kernel))
private theorem g1279 : Mixed 1280 1283 := from_sparse (skip_interval (n:=3) (w:=0x80605) (by decide +kernel))
private theorem s1283x0_1 : Sum (candidate 1283) 1 192 1680 := checked (by decide +kernel)
private theorem s1283x1_2 : Sum (candidate 1283) 193 192 (-7746) := checked (by decide +kernel)
private theorem s1283x2_3 : Sum (candidate 1283) 385 192 4874 := checked (by decide +kernel)
private theorem s1283x1_3 : Sum (candidate 1283) 193 384 (-2872) := join (a:=193) (n:=192) (m:=192) (z:=(-7746)) (w:=4874) s1283x1_2 s1283x2_3
private theorem s1283x0_3 : Sum (candidate 1283) 1 576 (-1192) := join (a:=1) (n:=192) (m:=384) (z:=1680) (w:=(-2872)) s1283x0_1 s1283x1_3
private theorem s1283x3_4 : Sum (candidate 1283) 577 192 8265 := checked (by decide +kernel)
private theorem s1283x4_5 : Sum (candidate 1283) 769 192 (-19858) := checked (by decide +kernel)
private theorem s1283x3_5 : Sum (candidate 1283) 577 384 (-11593) := join (a:=577) (n:=192) (m:=192) (z:=8265) (w:=(-19858)) s1283x3_4 s1283x4_5
private theorem s1283x5_6 : Sum (candidate 1283) 961 192 17403 := checked (by decide +kernel)
private theorem s1283x6_7 : Sum (candidate 1283) 1153 10 2120 := checked (by decide +kernel)
private theorem s1283x5_7 : Sum (candidate 1283) 961 202 19523 := join (a:=961) (n:=192) (m:=10) (z:=17403) (w:=2120) s1283x5_6 s1283x6_7
private theorem s1283x3_7 : Sum (candidate 1283) 577 586 7930 := join (a:=577) (n:=384) (m:=202) (z:=(-11593)) (w:=19523) s1283x3_5 s1283x5_7
private theorem s1283x0_7 : Sum (candidate 1283) 1 1162 6738 := join (a:=1) (n:=576) (m:=586) (z:=(-1192)) (w:=7930) s1283x0_3 s1283x3_7
private theorem p1283x0_1 : Sum (page 1283) 0 32 718064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x1_2 : Sum (page 1283) 32 32 (-578560) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x0_2 : Sum (page 1283) 0 64 139504 := join (a:=0) (n:=32) (m:=32) (z:=718064) (w:=(-578560)) p1283x0_1 p1283x1_2
private theorem p1283x2_3 : Sum (page 1283) 64 32 (-739353) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x3_4 : Sum (page 1283) 96 32 524395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x4_5 : Sum (page 1283) 128 32 77879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x3_5 : Sum (page 1283) 96 64 602274 := join (a:=96) (n:=32) (m:=32) (z:=524395) (w:=77879) p1283x3_4 p1283x4_5
private theorem p1283x2_5 : Sum (page 1283) 64 96 (-137079) := join (a:=64) (n:=32) (m:=64) (z:=(-739353)) (w:=602274) p1283x2_3 p1283x3_5
private theorem p1283x0_5 : Sum (page 1283) 0 160 2425 := join (a:=0) (n:=64) (m:=96) (z:=139504) (w:=(-137079)) p1283x0_2 p1283x2_5
private theorem p1283x5_6 : Sum (page 1283) 160 32 25305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x6_7 : Sum (page 1283) 192 32 (-341534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x5_7 : Sum (page 1283) 160 64 (-316229) := join (a:=160) (n:=32) (m:=32) (z:=25305) (w:=(-341534)) p1283x5_6 p1283x6_7
private theorem p1283x7_8 : Sum (page 1283) 224 32 376974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x8_9 : Sum (page 1283) 256 32 305906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x9_10 : Sum (page 1283) 288 32 (-543108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x8_10 : Sum (page 1283) 256 64 (-237202) := join (a:=256) (n:=32) (m:=32) (z:=305906) (w:=(-543108)) p1283x8_9 p1283x9_10
private theorem p1283x7_10 : Sum (page 1283) 224 96 139772 := join (a:=224) (n:=32) (m:=64) (z:=376974) (w:=(-237202)) p1283x7_8 p1283x8_10
private theorem p1283x5_10 : Sum (page 1283) 160 160 (-176457) := join (a:=160) (n:=64) (m:=96) (z:=(-316229)) (w:=139772) p1283x5_7 p1283x7_10
private theorem p1283x0_10 : Sum (page 1283) 0 320 (-174032) := join (a:=0) (n:=160) (m:=160) (z:=2425) (w:=(-176457)) p1283x0_5 p1283x5_10
private theorem p1283x10_11 : Sum (page 1283) 320 32 (-175218) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x11_12 : Sum (page 1283) 352 32 326401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x10_12 : Sum (page 1283) 320 64 151183 := join (a:=320) (n:=32) (m:=32) (z:=(-175218)) (w:=326401) p1283x10_11 p1283x11_12
private theorem p1283x12_13 : Sum (page 1283) 384 32 249548 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x13_14 : Sum (page 1283) 416 32 (-7778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x14_15 : Sum (page 1283) 448 32 (-173601) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x13_15 : Sum (page 1283) 416 64 (-181379) := join (a:=416) (n:=32) (m:=32) (z:=(-7778)) (w:=(-173601)) p1283x13_14 p1283x14_15
private theorem p1283x12_15 : Sum (page 1283) 384 96 68169 := join (a:=384) (n:=32) (m:=64) (z:=249548) (w:=(-181379)) p1283x12_13 p1283x13_15
private theorem p1283x10_15 : Sum (page 1283) 320 160 219352 := join (a:=320) (n:=64) (m:=96) (z:=151183) (w:=68169) p1283x10_12 p1283x12_15
private theorem p1283x15_16 : Sum (page 1283) 480 32 (-221038) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x16_17 : Sum (page 1283) 512 32 188965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x17_18 : Sum (page 1283) 544 32 (-226635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x16_18 : Sum (page 1283) 512 64 (-37670) := join (a:=512) (n:=32) (m:=32) (z:=188965) (w:=(-226635)) p1283x16_17 p1283x17_18
private theorem p1283x15_18 : Sum (page 1283) 480 96 (-258708) := join (a:=480) (n:=32) (m:=64) (z:=(-221038)) (w:=(-37670)) p1283x15_16 p1283x16_18
private theorem p1283x18_19 : Sum (page 1283) 576 32 (-4525) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x19_20 : Sum (page 1283) 608 32 378619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x20_21 : Sum (page 1283) 640 15 83549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1283x19_21 : Sum (page 1283) 608 47 462168 := join (a:=608) (n:=32) (m:=15) (z:=378619) (w:=83549) p1283x19_20 p1283x20_21
private theorem p1283x18_21 : Sum (page 1283) 576 79 457643 := join (a:=576) (n:=32) (m:=47) (z:=(-4525)) (w:=462168) p1283x18_19 p1283x19_21
private theorem p1283x15_21 : Sum (page 1283) 480 175 198935 := join (a:=480) (n:=96) (m:=79) (z:=(-258708)) (w:=457643) p1283x15_18 p1283x18_21
private theorem p1283x10_21 : Sum (page 1283) 320 335 418287 := join (a:=320) (n:=160) (m:=175) (z:=219352) (w:=198935) p1283x10_15 p1283x15_21
private theorem p1283x0_21 : Sum (page 1283) 0 655 244255 := join (a:=0) (n:=320) (m:=335) (z:=(-174032)) (w:=418287) p1283x0_10 p1283x10_21
private theorem r1283 : Mixed 1283 1284 := rect_one (certify (K:=1162) (blocks:=655) (s:=6738) (t:=244255) (by decide +kernel) s1283x0_7 p1283x0_21 (by decide +kernel))
private theorem g1283 : Mixed 1284 1289 := from_sparse (skip_interval (n:=5) (w:=0x8048080a04) (by decide +kernel))
private theorem s1289x0_1 : Sum (candidate 1289) 1 192 1862 := checked (by decide +kernel)
private theorem s1289x1_2 : Sum (candidate 1289) 193 192 (-8185) := checked (by decide +kernel)
private theorem s1289x2_3 : Sum (candidate 1289) 385 192 4928 := checked (by decide +kernel)
private theorem s1289x1_3 : Sum (candidate 1289) 193 384 (-3257) := join (a:=193) (n:=192) (m:=192) (z:=(-8185)) (w:=4928) s1289x1_2 s1289x2_3
private theorem s1289x0_3 : Sum (candidate 1289) 1 576 (-1395) := join (a:=1) (n:=192) (m:=384) (z:=1862) (w:=(-3257)) s1289x0_1 s1289x1_3
private theorem s1289x3_4 : Sum (candidate 1289) 577 192 9012 := checked (by decide +kernel)
private theorem s1289x4_5 : Sum (candidate 1289) 769 192 (-20606) := checked (by decide +kernel)
private theorem s1289x3_5 : Sum (candidate 1289) 577 384 (-11594) := join (a:=577) (n:=192) (m:=192) (z:=9012) (w:=(-20606)) s1289x3_4 s1289x4_5
private theorem s1289x5_6 : Sum (candidate 1289) 961 192 18555 := checked (by decide +kernel)
private theorem s1289x6_7 : Sum (candidate 1289) 1153 8 1789 := checked (by decide +kernel)
private theorem s1289x5_7 : Sum (candidate 1289) 961 200 20344 := join (a:=961) (n:=192) (m:=8) (z:=18555) (w:=1789) s1289x5_6 s1289x6_7
private theorem s1289x3_7 : Sum (candidate 1289) 577 584 8750 := join (a:=577) (n:=384) (m:=200) (z:=(-11594)) (w:=20344) s1289x3_5 s1289x5_7
private theorem s1289x0_7 : Sum (candidate 1289) 1 1160 7355 := join (a:=1) (n:=576) (m:=584) (z:=(-1395)) (w:=8750) s1289x0_3 s1289x3_7
private theorem p1289x0_1 : Sum (page 1289) 0 32 714649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x1_2 : Sum (page 1289) 32 32 (-575877) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x0_2 : Sum (page 1289) 0 64 138772 := join (a:=0) (n:=32) (m:=32) (z:=714649) (w:=(-575877)) p1289x0_1 p1289x1_2
private theorem p1289x2_3 : Sum (page 1289) 64 32 (-735902) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x3_4 : Sum (page 1289) 96 32 521958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x4_5 : Sum (page 1289) 128 32 77578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x3_5 : Sum (page 1289) 96 64 599536 := join (a:=96) (n:=32) (m:=32) (z:=521958) (w:=77578) p1289x3_4 p1289x4_5
private theorem p1289x2_5 : Sum (page 1289) 64 96 (-136366) := join (a:=64) (n:=32) (m:=64) (z:=(-735902)) (w:=599536) p1289x2_3 p1289x3_5
private theorem p1289x0_5 : Sum (page 1289) 0 160 2406 := join (a:=0) (n:=64) (m:=96) (z:=138772) (w:=(-136366)) p1289x0_2 p1289x2_5
private theorem p1289x5_6 : Sum (page 1289) 160 32 25042 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x6_7 : Sum (page 1289) 192 32 (-339964) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x5_7 : Sum (page 1289) 160 64 (-314922) := join (a:=160) (n:=32) (m:=32) (z:=25042) (w:=(-339964)) p1289x5_6 p1289x6_7
private theorem p1289x7_8 : Sum (page 1289) 224 32 375227 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x8_9 : Sum (page 1289) 256 32 304572 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x9_10 : Sum (page 1289) 288 32 (-540626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x8_10 : Sum (page 1289) 256 64 (-236054) := join (a:=256) (n:=32) (m:=32) (z:=304572) (w:=(-540626)) p1289x8_9 p1289x9_10
private theorem p1289x7_10 : Sum (page 1289) 224 96 139173 := join (a:=224) (n:=32) (m:=64) (z:=375227) (w:=(-236054)) p1289x7_8 p1289x8_10
private theorem p1289x5_10 : Sum (page 1289) 160 160 (-175749) := join (a:=160) (n:=64) (m:=96) (z:=(-314922)) (w:=139173) p1289x5_7 p1289x7_10
private theorem p1289x0_10 : Sum (page 1289) 0 320 (-173343) := join (a:=0) (n:=160) (m:=160) (z:=2406) (w:=(-175749)) p1289x0_5 p1289x5_10
private theorem p1289x10_11 : Sum (page 1289) 320 32 (-174296) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x11_12 : Sum (page 1289) 352 32 324939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x10_12 : Sum (page 1289) 320 64 150643 := join (a:=320) (n:=32) (m:=32) (z:=(-174296)) (w:=324939) p1289x10_11 p1289x11_12
private theorem p1289x12_13 : Sum (page 1289) 384 32 248332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x13_14 : Sum (page 1289) 416 32 (-7715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x14_15 : Sum (page 1289) 448 32 (-172708) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x13_15 : Sum (page 1289) 416 64 (-180423) := join (a:=416) (n:=32) (m:=32) (z:=(-7715)) (w:=(-172708)) p1289x13_14 p1289x14_15
private theorem p1289x12_15 : Sum (page 1289) 384 96 67909 := join (a:=384) (n:=32) (m:=64) (z:=248332) (w:=(-180423)) p1289x12_13 p1289x13_15
private theorem p1289x10_15 : Sum (page 1289) 320 160 218552 := join (a:=320) (n:=64) (m:=96) (z:=150643) (w:=67909) p1289x10_12 p1289x12_15
private theorem p1289x15_16 : Sum (page 1289) 480 32 (-220005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x16_17 : Sum (page 1289) 512 32 188014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x17_18 : Sum (page 1289) 544 32 (-225486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x16_18 : Sum (page 1289) 512 64 (-37472) := join (a:=512) (n:=32) (m:=32) (z:=188014) (w:=(-225486)) p1289x16_17 p1289x17_18
private theorem p1289x15_18 : Sum (page 1289) 480 96 (-257477) := join (a:=480) (n:=32) (m:=64) (z:=(-220005)) (w:=(-37472)) p1289x15_16 p1289x16_18
private theorem p1289x18_19 : Sum (page 1289) 576 32 (-4467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x19_20 : Sum (page 1289) 608 32 376873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x20_21 : Sum (page 1289) 640 13 103948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1289x19_21 : Sum (page 1289) 608 45 480821 := join (a:=608) (n:=32) (m:=13) (z:=376873) (w:=103948) p1289x19_20 p1289x20_21
private theorem p1289x18_21 : Sum (page 1289) 576 77 476354 := join (a:=576) (n:=32) (m:=45) (z:=(-4467)) (w:=480821) p1289x18_19 p1289x19_21
private theorem p1289x15_21 : Sum (page 1289) 480 173 218877 := join (a:=480) (n:=96) (m:=77) (z:=(-257477)) (w:=476354) p1289x15_18 p1289x18_21
private theorem p1289x10_21 : Sum (page 1289) 320 333 437429 := join (a:=320) (n:=160) (m:=173) (z:=218552) (w:=218877) p1289x10_15 p1289x15_21
private theorem p1289x0_21 : Sum (page 1289) 0 653 264086 := join (a:=0) (n:=320) (m:=333) (z:=(-173343)) (w:=437429) p1289x0_10 p1289x10_21
private theorem r1289 : Mixed 1289 1290 := rect_one (certify (K:=1160) (blocks:=653) (s:=7355) (t:=264086) (by decide +kernel) s1289x0_7 p1289x0_21 (by decide +kernel))
private theorem g1289 : Mixed 1290 1291 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s1291x0_1 : Sum (candidate 1291) 1 192 1568 := checked (by decide +kernel)
private theorem s1291x1_2 : Sum (candidate 1291) 193 192 (-8422) := checked (by decide +kernel)
private theorem s1291x2_3 : Sum (candidate 1291) 385 192 5483 := checked (by decide +kernel)
private theorem s1291x1_3 : Sum (candidate 1291) 193 384 (-2939) := join (a:=193) (n:=192) (m:=192) (z:=(-8422)) (w:=5483) s1291x1_2 s1291x2_3
private theorem s1291x0_3 : Sum (candidate 1291) 1 576 (-1371) := join (a:=1) (n:=192) (m:=384) (z:=1568) (w:=(-2939)) s1291x0_1 s1291x1_3
private theorem s1291x3_4 : Sum (candidate 1291) 577 192 9200 := checked (by decide +kernel)
private theorem s1291x4_5 : Sum (candidate 1291) 769 192 (-20730) := checked (by decide +kernel)
private theorem s1291x3_5 : Sum (candidate 1291) 577 384 (-11530) := join (a:=577) (n:=192) (m:=192) (z:=9200) (w:=(-20730)) s1291x3_4 s1291x4_5
private theorem s1291x5_6 : Sum (candidate 1291) 961 192 19028 := checked (by decide +kernel)
private theorem s1291x6_7 : Sum (candidate 1291) 1153 6 1375 := checked (by decide +kernel)
private theorem s1291x5_7 : Sum (candidate 1291) 961 198 20403 := join (a:=961) (n:=192) (m:=6) (z:=19028) (w:=1375) s1291x5_6 s1291x6_7
private theorem s1291x3_7 : Sum (candidate 1291) 577 582 8873 := join (a:=577) (n:=384) (m:=198) (z:=(-11530)) (w:=20403) s1291x3_5 s1291x5_7
private theorem s1291x0_7 : Sum (candidate 1291) 1 1158 7502 := join (a:=1) (n:=576) (m:=582) (z:=(-1371)) (w:=8873) s1291x0_3 s1291x3_7
private theorem p1291x0_1 : Sum (page 1291) 0 32 713525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x1_2 : Sum (page 1291) 32 32 (-574996) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x0_2 : Sum (page 1291) 0 64 138529 := join (a:=0) (n:=32) (m:=32) (z:=713525) (w:=(-574996)) p1291x0_1 p1291x1_2
private theorem p1291x2_3 : Sum (page 1291) 64 32 (-734759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x3_4 : Sum (page 1291) 96 32 521147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x4_5 : Sum (page 1291) 128 32 77413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x3_5 : Sum (page 1291) 96 64 598560 := join (a:=96) (n:=32) (m:=32) (z:=521147) (w:=77413) p1291x3_4 p1291x4_5
private theorem p1291x2_5 : Sum (page 1291) 64 96 (-136199) := join (a:=64) (n:=32) (m:=64) (z:=(-734759)) (w:=598560) p1291x2_3 p1291x3_5
private theorem p1291x0_5 : Sum (page 1291) 0 160 2330 := join (a:=0) (n:=64) (m:=96) (z:=138529) (w:=(-136199)) p1291x0_2 p1291x2_5
private theorem p1291x5_6 : Sum (page 1291) 160 32 25079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x6_7 : Sum (page 1291) 192 32 (-339438) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x5_7 : Sum (page 1291) 160 64 (-314359) := join (a:=160) (n:=32) (m:=32) (z:=25079) (w:=(-339438)) p1291x5_6 p1291x6_7
private theorem p1291x7_8 : Sum (page 1291) 224 32 374657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x8_9 : Sum (page 1291) 256 32 304015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x9_10 : Sum (page 1291) 288 32 (-539727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x8_10 : Sum (page 1291) 256 64 (-235712) := join (a:=256) (n:=32) (m:=32) (z:=304015) (w:=(-539727)) p1291x8_9 p1291x9_10
private theorem p1291x7_10 : Sum (page 1291) 224 96 138945 := join (a:=224) (n:=32) (m:=64) (z:=374657) (w:=(-235712)) p1291x7_8 p1291x8_10
private theorem p1291x5_10 : Sum (page 1291) 160 160 (-175414) := join (a:=160) (n:=64) (m:=96) (z:=(-314359)) (w:=138945) p1291x5_7 p1291x7_10
private theorem p1291x0_10 : Sum (page 1291) 0 320 (-173084) := join (a:=0) (n:=160) (m:=160) (z:=2330) (w:=(-175414)) p1291x0_5 p1291x5_10
private theorem p1291x10_11 : Sum (page 1291) 320 32 (-174090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x11_12 : Sum (page 1291) 352 32 324338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x10_12 : Sum (page 1291) 320 64 150248 := join (a:=320) (n:=32) (m:=32) (z:=(-174090)) (w:=324338) p1291x10_11 p1291x11_12
private theorem p1291x12_13 : Sum (page 1291) 384 32 247923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x13_14 : Sum (page 1291) 416 32 (-7720) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x14_15 : Sum (page 1291) 448 32 (-172470) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x13_15 : Sum (page 1291) 416 64 (-180190) := join (a:=416) (n:=32) (m:=32) (z:=(-7720)) (w:=(-172470)) p1291x13_14 p1291x14_15
private theorem p1291x12_15 : Sum (page 1291) 384 96 67733 := join (a:=384) (n:=32) (m:=64) (z:=247923) (w:=(-180190)) p1291x12_13 p1291x13_15
private theorem p1291x10_15 : Sum (page 1291) 320 160 217981 := join (a:=320) (n:=64) (m:=96) (z:=150248) (w:=67733) p1291x10_12 p1291x12_15
private theorem p1291x15_16 : Sum (page 1291) 480 32 (-219654) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x16_17 : Sum (page 1291) 512 32 187771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x17_18 : Sum (page 1291) 544 32 (-225142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x16_18 : Sum (page 1291) 512 64 (-37371) := join (a:=512) (n:=32) (m:=32) (z:=187771) (w:=(-225142)) p1291x16_17 p1291x17_18
private theorem p1291x15_18 : Sum (page 1291) 480 96 (-257025) := join (a:=480) (n:=32) (m:=64) (z:=(-219654)) (w:=(-37371)) p1291x15_16 p1291x16_18
private theorem p1291x18_19 : Sum (page 1291) 576 32 (-4485) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x19_20 : Sum (page 1291) 608 32 376285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x20_21 : Sum (page 1291) 640 13 103799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1291x19_21 : Sum (page 1291) 608 45 480084 := join (a:=608) (n:=32) (m:=13) (z:=376285) (w:=103799) p1291x19_20 p1291x20_21
private theorem p1291x18_21 : Sum (page 1291) 576 77 475599 := join (a:=576) (n:=32) (m:=45) (z:=(-4485)) (w:=480084) p1291x18_19 p1291x19_21
private theorem p1291x15_21 : Sum (page 1291) 480 173 218574 := join (a:=480) (n:=96) (m:=77) (z:=(-257025)) (w:=475599) p1291x15_18 p1291x18_21
private theorem p1291x10_21 : Sum (page 1291) 320 333 436555 := join (a:=320) (n:=160) (m:=173) (z:=217981) (w:=218574) p1291x10_15 p1291x15_21
private theorem p1291x0_21 : Sum (page 1291) 0 653 263471 := join (a:=0) (n:=320) (m:=333) (z:=(-173084)) (w:=436555) p1291x0_10 p1291x10_21
private theorem r1291 : Mixed 1291 1292 := rect_one (certify (K:=1158) (blocks:=653) (s:=7502) (t:=263471) (by decide +kernel) s1291x0_7 p1291x0_21 (by decide +kernel))
private theorem g1291 : Mixed 1292 1297 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s1297x0_1 : Sum (candidate 1297) 1 192 2482 := checked (by decide +kernel)
private theorem s1297x1_2 : Sum (candidate 1297) 193 192 (-9519) := checked (by decide +kernel)
private theorem s1297x2_3 : Sum (candidate 1297) 385 192 5416 := checked (by decide +kernel)
private theorem s1297x1_3 : Sum (candidate 1297) 193 384 (-4103) := join (a:=193) (n:=192) (m:=192) (z:=(-9519)) (w:=5416) s1297x1_2 s1297x2_3
private theorem s1297x0_3 : Sum (candidate 1297) 1 576 (-1621) := join (a:=1) (n:=192) (m:=384) (z:=2482) (w:=(-4103)) s1297x0_1 s1297x1_3
private theorem s1297x3_4 : Sum (candidate 1297) 577 192 9806 := checked (by decide +kernel)
private theorem s1297x4_5 : Sum (candidate 1297) 769 192 (-21478) := checked (by decide +kernel)
private theorem s1297x3_5 : Sum (candidate 1297) 577 384 (-11672) := join (a:=577) (n:=192) (m:=192) (z:=9806) (w:=(-21478)) s1297x3_4 s1297x4_5
private theorem s1297x5_6 : Sum (candidate 1297) 961 192 20290 := checked (by decide +kernel)
private theorem s1297x6_7 : Sum (candidate 1297) 1153 4 824 := checked (by decide +kernel)
private theorem s1297x5_7 : Sum (candidate 1297) 961 196 21114 := join (a:=961) (n:=192) (m:=4) (z:=20290) (w:=824) s1297x5_6 s1297x6_7
private theorem s1297x3_7 : Sum (candidate 1297) 577 580 9442 := join (a:=577) (n:=384) (m:=196) (z:=(-11672)) (w:=21114) s1297x3_5 s1297x5_7
private theorem s1297x0_7 : Sum (candidate 1297) 1 1156 7821 := join (a:=1) (n:=576) (m:=580) (z:=(-1621)) (w:=9442) s1297x0_3 s1297x3_7
private theorem p1297x0_1 : Sum (page 1297) 0 32 710331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x1_2 : Sum (page 1297) 32 32 (-572373) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x0_2 : Sum (page 1297) 0 64 137958 := join (a:=0) (n:=32) (m:=32) (z:=710331) (w:=(-572373)) p1297x0_1 p1297x1_2
private theorem p1297x2_3 : Sum (page 1297) 64 32 (-731366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x3_4 : Sum (page 1297) 96 32 518741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x4_5 : Sum (page 1297) 128 32 77170 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x3_5 : Sum (page 1297) 96 64 595911 := join (a:=96) (n:=32) (m:=32) (z:=518741) (w:=77170) p1297x3_4 p1297x4_5
private theorem p1297x2_5 : Sum (page 1297) 64 96 (-135455) := join (a:=64) (n:=32) (m:=64) (z:=(-731366)) (w:=595911) p1297x2_3 p1297x3_5
private theorem p1297x0_5 : Sum (page 1297) 0 160 2503 := join (a:=0) (n:=64) (m:=96) (z:=137958) (w:=(-135455)) p1297x0_2 p1297x2_5
private theorem p1297x5_6 : Sum (page 1297) 160 32 24968 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x6_7 : Sum (page 1297) 192 32 (-337851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x5_7 : Sum (page 1297) 160 64 (-312883) := join (a:=160) (n:=32) (m:=32) (z:=24968) (w:=(-337851)) p1297x5_6 p1297x6_7
private theorem p1297x7_8 : Sum (page 1297) 224 32 372923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x8_9 : Sum (page 1297) 256 32 302580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x9_10 : Sum (page 1297) 288 32 (-537279) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x8_10 : Sum (page 1297) 256 64 (-234699) := join (a:=256) (n:=32) (m:=32) (z:=302580) (w:=(-537279)) p1297x8_9 p1297x9_10
private theorem p1297x7_10 : Sum (page 1297) 224 96 138224 := join (a:=224) (n:=32) (m:=64) (z:=372923) (w:=(-234699)) p1297x7_8 p1297x8_10
private theorem p1297x5_10 : Sum (page 1297) 160 160 (-174659) := join (a:=160) (n:=64) (m:=96) (z:=(-312883)) (w:=138224) p1297x5_7 p1297x7_10
private theorem p1297x0_10 : Sum (page 1297) 0 320 (-172156) := join (a:=0) (n:=160) (m:=160) (z:=2503) (w:=(-174659)) p1297x0_5 p1297x5_10
private theorem p1297x10_11 : Sum (page 1297) 320 32 (-173285) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x11_12 : Sum (page 1297) 352 32 322964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x10_12 : Sum (page 1297) 320 64 149679 := join (a:=320) (n:=32) (m:=32) (z:=(-173285)) (w:=322964) p1297x10_11 p1297x11_12
private theorem p1297x12_13 : Sum (page 1297) 384 32 246871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x13_14 : Sum (page 1297) 416 32 (-7766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x14_15 : Sum (page 1297) 448 32 (-171662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x13_15 : Sum (page 1297) 416 64 (-179428) := join (a:=416) (n:=32) (m:=32) (z:=(-7766)) (w:=(-171662)) p1297x13_14 p1297x14_15
private theorem p1297x12_15 : Sum (page 1297) 384 96 67443 := join (a:=384) (n:=32) (m:=64) (z:=246871) (w:=(-179428)) p1297x12_13 p1297x13_15
private theorem p1297x10_15 : Sum (page 1297) 320 160 217122 := join (a:=320) (n:=64) (m:=96) (z:=149679) (w:=67443) p1297x10_12 p1297x12_15
private theorem p1297x15_16 : Sum (page 1297) 480 32 (-218646) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x16_17 : Sum (page 1297) 512 32 186914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x17_18 : Sum (page 1297) 544 32 (-224129) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x16_18 : Sum (page 1297) 512 64 (-37215) := join (a:=512) (n:=32) (m:=32) (z:=186914) (w:=(-224129)) p1297x16_17 p1297x17_18
private theorem p1297x15_18 : Sum (page 1297) 480 96 (-255861) := join (a:=480) (n:=32) (m:=64) (z:=(-218646)) (w:=(-37215)) p1297x15_16 p1297x16_18
private theorem p1297x18_19 : Sum (page 1297) 576 32 (-4415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x19_20 : Sum (page 1297) 608 32 374532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x20_21 : Sum (page 1297) 640 11 49130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1297x19_21 : Sum (page 1297) 608 43 423662 := join (a:=608) (n:=32) (m:=11) (z:=374532) (w:=49130) p1297x19_20 p1297x20_21
private theorem p1297x18_21 : Sum (page 1297) 576 75 419247 := join (a:=576) (n:=32) (m:=43) (z:=(-4415)) (w:=423662) p1297x18_19 p1297x19_21
private theorem p1297x15_21 : Sum (page 1297) 480 171 163386 := join (a:=480) (n:=96) (m:=75) (z:=(-255861)) (w:=419247) p1297x15_18 p1297x18_21
private theorem p1297x10_21 : Sum (page 1297) 320 331 380508 := join (a:=320) (n:=160) (m:=171) (z:=217122) (w:=163386) p1297x10_15 p1297x15_21
private theorem p1297x0_21 : Sum (page 1297) 0 651 208352 := join (a:=0) (n:=320) (m:=331) (z:=(-172156)) (w:=380508) p1297x0_10 p1297x10_21
private theorem r1297 : Mixed 1297 1298 := rect_one (certify (K:=1156) (blocks:=651) (s:=7821) (t:=208352) (by decide +kernel) s1297x0_7 p1297x0_21 (by decide +kernel))
private theorem g1297 : Mixed 1298 1301 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s1301x0_1 : Sum (candidate 1301) 1 192 2752 := checked (by decide +kernel)
private theorem s1301x1_2 : Sum (candidate 1301) 193 192 (-10026) := checked (by decide +kernel)
private theorem s1301x2_3 : Sum (candidate 1301) 385 192 5549 := checked (by decide +kernel)
private theorem s1301x1_3 : Sum (candidate 1301) 193 384 (-4477) := join (a:=193) (n:=192) (m:=192) (z:=(-10026)) (w:=5549) s1301x1_2 s1301x2_3
private theorem s1301x0_3 : Sum (candidate 1301) 1 576 (-1725) := join (a:=1) (n:=192) (m:=384) (z:=2752) (w:=(-4477)) s1301x0_1 s1301x1_3
private theorem s1301x3_4 : Sum (candidate 1301) 577 192 10477 := checked (by decide +kernel)
private theorem s1301x4_5 : Sum (candidate 1301) 769 192 (-22015) := checked (by decide +kernel)
private theorem s1301x3_5 : Sum (candidate 1301) 577 384 (-11538) := join (a:=577) (n:=192) (m:=192) (z:=10477) (w:=(-22015)) s1301x3_4 s1301x4_5
private theorem s1301x5_6 : Sum (candidate 1301) 961 192 21194 := checked (by decide +kernel)
private theorem s1301x6_7 : Sum (candidate 1301) 1153 2 350 := checked (by decide +kernel)
private theorem s1301x5_7 : Sum (candidate 1301) 961 194 21544 := join (a:=961) (n:=192) (m:=2) (z:=21194) (w:=350) s1301x5_6 s1301x6_7
private theorem s1301x3_7 : Sum (candidate 1301) 577 578 10006 := join (a:=577) (n:=384) (m:=194) (z:=(-11538)) (w:=21544) s1301x3_5 s1301x5_7
private theorem s1301x0_7 : Sum (candidate 1301) 1 1154 8281 := join (a:=1) (n:=576) (m:=578) (z:=(-1725)) (w:=10006) s1301x0_3 s1301x3_7
private theorem p1301x0_1 : Sum (page 1301) 0 32 708101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x1_2 : Sum (page 1301) 32 32 (-570631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x0_2 : Sum (page 1301) 0 64 137470 := join (a:=0) (n:=32) (m:=32) (z:=708101) (w:=(-570631)) p1301x0_1 p1301x1_2
private theorem p1301x2_3 : Sum (page 1301) 64 32 (-729077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x3_4 : Sum (page 1301) 96 32 517096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x4_5 : Sum (page 1301) 128 32 76872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x3_5 : Sum (page 1301) 96 64 593968 := join (a:=96) (n:=32) (m:=32) (z:=517096) (w:=76872) p1301x3_4 p1301x4_5
private theorem p1301x2_5 : Sum (page 1301) 64 96 (-135109) := join (a:=64) (n:=32) (m:=64) (z:=(-729077)) (w:=593968) p1301x2_3 p1301x3_5
private theorem p1301x0_5 : Sum (page 1301) 0 160 2361 := join (a:=0) (n:=64) (m:=96) (z:=137470) (w:=(-135109)) p1301x0_2 p1301x2_5
private theorem p1301x5_6 : Sum (page 1301) 160 32 24813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x6_7 : Sum (page 1301) 192 32 (-336784) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x5_7 : Sum (page 1301) 160 64 (-311971) := join (a:=160) (n:=32) (m:=32) (z:=24813) (w:=(-336784)) p1301x5_6 p1301x6_7
private theorem p1301x7_8 : Sum (page 1301) 224 32 371787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x8_9 : Sum (page 1301) 256 32 301704 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x9_10 : Sum (page 1301) 288 32 (-535668) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x8_10 : Sum (page 1301) 256 64 (-233964) := join (a:=256) (n:=32) (m:=32) (z:=301704) (w:=(-535668)) p1301x8_9 p1301x9_10
private theorem p1301x7_10 : Sum (page 1301) 224 96 137823 := join (a:=224) (n:=32) (m:=64) (z:=371787) (w:=(-233964)) p1301x7_8 p1301x8_10
private theorem p1301x5_10 : Sum (page 1301) 160 160 (-174148) := join (a:=160) (n:=64) (m:=96) (z:=(-311971)) (w:=137823) p1301x5_7 p1301x7_10
private theorem p1301x0_10 : Sum (page 1301) 0 320 (-171787) := join (a:=0) (n:=160) (m:=160) (z:=2361) (w:=(-174148)) p1301x0_5 p1301x5_10
private theorem p1301x10_11 : Sum (page 1301) 320 32 (-172791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x11_12 : Sum (page 1301) 352 32 321932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x10_12 : Sum (page 1301) 320 64 149141 := join (a:=320) (n:=32) (m:=32) (z:=(-172791)) (w:=321932) p1301x10_11 p1301x11_12
private theorem p1301x12_13 : Sum (page 1301) 384 32 246121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x13_14 : Sum (page 1301) 416 32 (-7659) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x14_15 : Sum (page 1301) 448 32 (-171135) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x13_15 : Sum (page 1301) 416 64 (-178794) := join (a:=416) (n:=32) (m:=32) (z:=(-7659)) (w:=(-171135)) p1301x13_14 p1301x14_15
private theorem p1301x12_15 : Sum (page 1301) 384 96 67327 := join (a:=384) (n:=32) (m:=64) (z:=246121) (w:=(-178794)) p1301x12_13 p1301x13_15
private theorem p1301x10_15 : Sum (page 1301) 320 160 216468 := join (a:=320) (n:=64) (m:=96) (z:=149141) (w:=67327) p1301x10_12 p1301x12_15
private theorem p1301x15_16 : Sum (page 1301) 480 32 (-217967) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x16_17 : Sum (page 1301) 512 32 186344 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x17_18 : Sum (page 1301) 544 32 (-223408) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x16_18 : Sum (page 1301) 512 64 (-37064) := join (a:=512) (n:=32) (m:=32) (z:=186344) (w:=(-223408)) p1301x16_17 p1301x17_18
private theorem p1301x15_18 : Sum (page 1301) 480 96 (-255031) := join (a:=480) (n:=32) (m:=64) (z:=(-217967)) (w:=(-37064)) p1301x15_16 p1301x16_18
private theorem p1301x18_19 : Sum (page 1301) 576 32 (-4473) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x19_20 : Sum (page 1301) 608 32 373337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x20_21 : Sum (page 1301) 640 10 24770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1301x19_21 : Sum (page 1301) 608 42 398107 := join (a:=608) (n:=32) (m:=10) (z:=373337) (w:=24770) p1301x19_20 p1301x20_21
private theorem p1301x18_21 : Sum (page 1301) 576 74 393634 := join (a:=576) (n:=32) (m:=42) (z:=(-4473)) (w:=398107) p1301x18_19 p1301x19_21
private theorem p1301x15_21 : Sum (page 1301) 480 170 138603 := join (a:=480) (n:=96) (m:=74) (z:=(-255031)) (w:=393634) p1301x15_18 p1301x18_21
private theorem p1301x10_21 : Sum (page 1301) 320 330 355071 := join (a:=320) (n:=160) (m:=170) (z:=216468) (w:=138603) p1301x10_15 p1301x15_21
private theorem p1301x0_21 : Sum (page 1301) 0 650 183284 := join (a:=0) (n:=320) (m:=330) (z:=(-171787)) (w:=355071) p1301x0_10 p1301x10_21
private theorem r1301 : Mixed 1301 1302 := rect_one (certify (K:=1154) (blocks:=650) (s:=8281) (t:=183284) (by decide +kernel) s1301x0_7 p1301x0_21 (by decide +kernel))
private theorem g1301 : Mixed 1302 1303 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s1303x0_1 : Sum (candidate 1303) 1 192 2015 := checked (by decide +kernel)
private theorem s1303x1_2 : Sum (candidate 1303) 193 192 (-9735) := checked (by decide +kernel)
private theorem s1303x2_3 : Sum (candidate 1303) 385 192 5960 := checked (by decide +kernel)
private theorem s1303x1_3 : Sum (candidate 1303) 193 384 (-3775) := join (a:=193) (n:=192) (m:=192) (z:=(-9735)) (w:=5960) s1303x1_2 s1303x2_3
private theorem s1303x0_3 : Sum (candidate 1303) 1 576 (-1760) := join (a:=1) (n:=192) (m:=384) (z:=2015) (w:=(-3775)) s1303x0_1 s1303x1_3
private theorem s1303x3_4 : Sum (candidate 1303) 577 192 10997 := checked (by decide +kernel)
private theorem s1303x4_5 : Sum (candidate 1303) 769 192 (-22303) := checked (by decide +kernel)
private theorem s1303x3_5 : Sum (candidate 1303) 577 384 (-11306) := join (a:=577) (n:=192) (m:=192) (z:=10997) (w:=(-22303)) s1303x3_4 s1303x4_5
private theorem s1303x5_6 : Sum (candidate 1303) 961 192 21522 := checked (by decide +kernel)
private theorem s1303x6_7 : Sum (candidate 1303) 1153 1 166 := checked (by decide +kernel)
private theorem s1303x5_7 : Sum (candidate 1303) 961 193 21688 := join (a:=961) (n:=192) (m:=1) (z:=21522) (w:=166) s1303x5_6 s1303x6_7
private theorem s1303x3_7 : Sum (candidate 1303) 577 577 10382 := join (a:=577) (n:=384) (m:=193) (z:=(-11306)) (w:=21688) s1303x3_5 s1303x5_7
private theorem s1303x0_7 : Sum (candidate 1303) 1 1153 8622 := join (a:=1) (n:=576) (m:=577) (z:=(-1760)) (w:=10382) s1303x0_3 s1303x3_7
private theorem p1303x0_1 : Sum (page 1303) 0 32 706997 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x1_2 : Sum (page 1303) 32 32 (-569658) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x0_2 : Sum (page 1303) 0 64 137339 := join (a:=0) (n:=32) (m:=32) (z:=706997) (w:=(-569658)) p1303x0_1 p1303x1_2
private theorem p1303x2_3 : Sum (page 1303) 64 32 (-727921) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x3_4 : Sum (page 1303) 96 32 516313 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x4_5 : Sum (page 1303) 128 32 76694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x3_5 : Sum (page 1303) 96 64 593007 := join (a:=96) (n:=32) (m:=32) (z:=516313) (w:=76694) p1303x3_4 p1303x4_5
private theorem p1303x2_5 : Sum (page 1303) 64 96 (-134914) := join (a:=64) (n:=32) (m:=64) (z:=(-727921)) (w:=593007) p1303x2_3 p1303x3_5
private theorem p1303x0_5 : Sum (page 1303) 0 160 2425 := join (a:=0) (n:=64) (m:=96) (z:=137339) (w:=(-134914)) p1303x0_2 p1303x2_5
private theorem p1303x5_6 : Sum (page 1303) 160 32 24957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x6_7 : Sum (page 1303) 192 32 (-336316) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x5_7 : Sum (page 1303) 160 64 (-311359) := join (a:=160) (n:=32) (m:=32) (z:=24957) (w:=(-336316)) p1303x5_6 p1303x6_7
private theorem p1303x7_8 : Sum (page 1303) 224 32 371168 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x8_9 : Sum (page 1303) 256 32 301264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x9_10 : Sum (page 1303) 288 32 (-534836) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x8_10 : Sum (page 1303) 256 64 (-233572) := join (a:=256) (n:=32) (m:=32) (z:=301264) (w:=(-534836)) p1303x8_9 p1303x9_10
private theorem p1303x7_10 : Sum (page 1303) 224 96 137596 := join (a:=224) (n:=32) (m:=64) (z:=371168) (w:=(-233572)) p1303x7_8 p1303x8_10
private theorem p1303x5_10 : Sum (page 1303) 160 160 (-173763) := join (a:=160) (n:=64) (m:=96) (z:=(-311359)) (w:=137596) p1303x5_7 p1303x7_10
private theorem p1303x0_10 : Sum (page 1303) 0 320 (-171338) := join (a:=0) (n:=160) (m:=160) (z:=2425) (w:=(-173763)) p1303x0_5 p1303x5_10
private theorem p1303x10_11 : Sum (page 1303) 320 32 (-172547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x11_12 : Sum (page 1303) 352 32 321372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x10_12 : Sum (page 1303) 320 64 148825 := join (a:=320) (n:=32) (m:=32) (z:=(-172547)) (w:=321372) p1303x10_11 p1303x11_12
private theorem p1303x12_13 : Sum (page 1303) 384 32 245669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x13_14 : Sum (page 1303) 416 32 (-7698) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x14_15 : Sum (page 1303) 448 32 (-170916) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x13_15 : Sum (page 1303) 416 64 (-178614) := join (a:=416) (n:=32) (m:=32) (z:=(-7698)) (w:=(-170916)) p1303x13_14 p1303x14_15
private theorem p1303x12_15 : Sum (page 1303) 384 96 67055 := join (a:=384) (n:=32) (m:=64) (z:=245669) (w:=(-178614)) p1303x12_13 p1303x13_15
private theorem p1303x10_15 : Sum (page 1303) 320 160 215880 := join (a:=320) (n:=64) (m:=96) (z:=148825) (w:=67055) p1303x10_12 p1303x12_15
private theorem p1303x15_16 : Sum (page 1303) 480 32 (-217715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x16_17 : Sum (page 1303) 512 32 186025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x17_18 : Sum (page 1303) 544 32 (-223106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x16_18 : Sum (page 1303) 512 64 (-37081) := join (a:=512) (n:=32) (m:=32) (z:=186025) (w:=(-223106)) p1303x16_17 p1303x17_18
private theorem p1303x15_18 : Sum (page 1303) 480 96 (-254796) := join (a:=480) (n:=32) (m:=64) (z:=(-217715)) (w:=(-37081)) p1303x15_16 p1303x16_18
private theorem p1303x18_19 : Sum (page 1303) 576 32 (-4459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x19_20 : Sum (page 1303) 608 32 372759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x20_21 : Sum (page 1303) 640 10 24731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1303x19_21 : Sum (page 1303) 608 42 397490 := join (a:=608) (n:=32) (m:=10) (z:=372759) (w:=24731) p1303x19_20 p1303x20_21
private theorem p1303x18_21 : Sum (page 1303) 576 74 393031 := join (a:=576) (n:=32) (m:=42) (z:=(-4459)) (w:=397490) p1303x18_19 p1303x19_21
private theorem p1303x15_21 : Sum (page 1303) 480 170 138235 := join (a:=480) (n:=96) (m:=74) (z:=(-254796)) (w:=393031) p1303x15_18 p1303x18_21
private theorem p1303x10_21 : Sum (page 1303) 320 330 354115 := join (a:=320) (n:=160) (m:=170) (z:=215880) (w:=138235) p1303x10_15 p1303x15_21
private theorem p1303x0_21 : Sum (page 1303) 0 650 182777 := join (a:=0) (n:=320) (m:=330) (z:=(-171338)) (w:=354115) p1303x0_10 p1303x10_21
private theorem r1303 : Mixed 1303 1304 := rect_one (certify (K:=1153) (blocks:=650) (s:=8622) (t:=182777) (by decide +kernel) s1303x0_7 p1303x0_21 (by decide +kernel))
private theorem g1303 : Mixed 1304 1307 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s1307x0_1 : Sum (candidate 1307) 1 192 2761 := checked (by decide +kernel)
private theorem s1307x1_2 : Sum (candidate 1307) 193 192 (-10645) := checked (by decide +kernel)
private theorem s1307x2_3 : Sum (candidate 1307) 385 192 6197 := checked (by decide +kernel)
private theorem s1307x1_3 : Sum (candidate 1307) 193 384 (-4448) := join (a:=193) (n:=192) (m:=192) (z:=(-10645)) (w:=6197) s1307x1_2 s1307x2_3
private theorem s1307x0_3 : Sum (candidate 1307) 1 576 (-1687) := join (a:=1) (n:=192) (m:=384) (z:=2761) (w:=(-4448)) s1307x0_1 s1307x1_3
private theorem s1307x3_4 : Sum (candidate 1307) 577 192 11411 := checked (by decide +kernel)
private theorem s1307x4_5 : Sum (candidate 1307) 769 192 (-23269) := checked (by decide +kernel)
private theorem s1307x5_6 : Sum (candidate 1307) 961 191 22134 := checked (by decide +kernel)
private theorem s1307x4_6 : Sum (candidate 1307) 769 383 (-1135) := join (a:=769) (n:=192) (m:=191) (z:=(-23269)) (w:=22134) s1307x4_5 s1307x5_6
private theorem s1307x3_6 : Sum (candidate 1307) 577 575 10276 := join (a:=577) (n:=192) (m:=383) (z:=11411) (w:=(-1135)) s1307x3_4 s1307x4_6
private theorem s1307x0_6 : Sum (candidate 1307) 1 1151 8589 := join (a:=1) (n:=576) (m:=575) (z:=(-1687)) (w:=10276) s1307x0_3 s1307x3_6
private theorem p1307x0_1 : Sum (page 1307) 0 32 704821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x1_2 : Sum (page 1307) 32 32 (-568019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x0_2 : Sum (page 1307) 0 64 136802 := join (a:=0) (n:=32) (m:=32) (z:=704821) (w:=(-568019)) p1307x0_1 p1307x1_2
private theorem p1307x2_3 : Sum (page 1307) 64 32 (-725770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x3_4 : Sum (page 1307) 96 32 514698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x4_5 : Sum (page 1307) 128 32 76484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x3_5 : Sum (page 1307) 96 64 591182 := join (a:=96) (n:=32) (m:=32) (z:=514698) (w:=76484) p1307x3_4 p1307x4_5
private theorem p1307x2_5 : Sum (page 1307) 64 96 (-134588) := join (a:=64) (n:=32) (m:=64) (z:=(-725770)) (w:=591182) p1307x2_3 p1307x3_5
private theorem p1307x0_5 : Sum (page 1307) 0 160 2214 := join (a:=0) (n:=64) (m:=96) (z:=136802) (w:=(-134588)) p1307x0_2 p1307x2_5
private theorem p1307x5_6 : Sum (page 1307) 160 32 24852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x6_7 : Sum (page 1307) 192 32 (-335267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x5_7 : Sum (page 1307) 160 64 (-310415) := join (a:=160) (n:=32) (m:=32) (z:=24852) (w:=(-335267)) p1307x5_6 p1307x6_7
private theorem p1307x7_8 : Sum (page 1307) 224 32 370102 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x8_9 : Sum (page 1307) 256 32 300335 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x9_10 : Sum (page 1307) 288 32 (-533103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x8_10 : Sum (page 1307) 256 64 (-232768) := join (a:=256) (n:=32) (m:=32) (z:=300335) (w:=(-533103)) p1307x8_9 p1307x9_10
private theorem p1307x7_10 : Sum (page 1307) 224 96 137334 := join (a:=224) (n:=32) (m:=64) (z:=370102) (w:=(-232768)) p1307x7_8 p1307x8_10
private theorem p1307x5_10 : Sum (page 1307) 160 160 (-173081) := join (a:=160) (n:=64) (m:=96) (z:=(-310415)) (w:=137334) p1307x5_7 p1307x7_10
private theorem p1307x0_10 : Sum (page 1307) 0 320 (-170867) := join (a:=0) (n:=160) (m:=160) (z:=2214) (w:=(-173081)) p1307x0_5 p1307x5_10
private theorem p1307x10_11 : Sum (page 1307) 320 32 (-171981) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x11_12 : Sum (page 1307) 352 32 320380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x10_12 : Sum (page 1307) 320 64 148399 := join (a:=320) (n:=32) (m:=32) (z:=(-171981)) (w:=320380) p1307x10_11 p1307x11_12
private theorem p1307x12_13 : Sum (page 1307) 384 32 244993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x13_14 : Sum (page 1307) 416 32 (-7610) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x14_15 : Sum (page 1307) 448 32 (-170445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x13_15 : Sum (page 1307) 416 64 (-178055) := join (a:=416) (n:=32) (m:=32) (z:=(-7610)) (w:=(-170445)) p1307x13_14 p1307x14_15
private theorem p1307x12_15 : Sum (page 1307) 384 96 66938 := join (a:=384) (n:=32) (m:=64) (z:=244993) (w:=(-178055)) p1307x12_13 p1307x13_15
private theorem p1307x10_15 : Sum (page 1307) 320 160 215337 := join (a:=320) (n:=64) (m:=96) (z:=148399) (w:=66938) p1307x10_12 p1307x12_15
private theorem p1307x15_16 : Sum (page 1307) 480 32 (-217011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x16_17 : Sum (page 1307) 512 32 185481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x17_18 : Sum (page 1307) 544 32 (-222406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x16_18 : Sum (page 1307) 512 64 (-36925) := join (a:=512) (n:=32) (m:=32) (z:=185481) (w:=(-222406)) p1307x16_17 p1307x17_18
private theorem p1307x15_18 : Sum (page 1307) 480 96 (-253936) := join (a:=480) (n:=32) (m:=64) (z:=(-217011)) (w:=(-36925)) p1307x15_16 p1307x16_18
private theorem p1307x18_19 : Sum (page 1307) 576 32 (-4434) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x19_20 : Sum (page 1307) 608 32 371754 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x20_21 : Sum (page 1307) 640 9 43040 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1307x19_21 : Sum (page 1307) 608 41 414794 := join (a:=608) (n:=32) (m:=9) (z:=371754) (w:=43040) p1307x19_20 p1307x20_21
private theorem p1307x18_21 : Sum (page 1307) 576 73 410360 := join (a:=576) (n:=32) (m:=41) (z:=(-4434)) (w:=414794) p1307x18_19 p1307x19_21
private theorem p1307x15_21 : Sum (page 1307) 480 169 156424 := join (a:=480) (n:=96) (m:=73) (z:=(-253936)) (w:=410360) p1307x15_18 p1307x18_21
private theorem p1307x10_21 : Sum (page 1307) 320 329 371761 := join (a:=320) (n:=160) (m:=169) (z:=215337) (w:=156424) p1307x10_15 p1307x15_21
private theorem p1307x0_21 : Sum (page 1307) 0 649 200894 := join (a:=0) (n:=320) (m:=329) (z:=(-170867)) (w:=371761) p1307x0_10 p1307x10_21
private theorem r1307 : Mixed 1307 1308 := rect_one (certify (K:=1151) (blocks:=649) (s:=8589) (t:=200894) (by decide +kernel) s1307x0_6 p1307x0_21 (by decide +kernel))
private theorem g1307 : Mixed 1308 1319 := from_sparse (skip_interval (n:=11) (w:=0x80604028081a20018080e04) (by decide +kernel))
private theorem h0_1 : Mixed 997 998 := r997
private theorem h1_2 : Mixed 998 1009 := g997
private theorem h2_3 : Mixed 1009 1010 := r1009
private theorem h1_3 : Mixed 998 1010 := mixed_join (b:=1009) h1_2 h2_3
private theorem h0_3 : Mixed 997 1010 := mixed_join (b:=998) h0_1 h1_3
private theorem h3_4 : Mixed 1010 1013 := g1009
private theorem h4_5 : Mixed 1013 1014 := r1013
private theorem h5_6 : Mixed 1014 1019 := g1013
private theorem h4_6 : Mixed 1013 1019 := mixed_join (b:=1014) h4_5 h5_6
private theorem h3_6 : Mixed 1010 1019 := mixed_join (b:=1013) h3_4 h4_6
private theorem h0_6 : Mixed 997 1019 := mixed_join (b:=1010) h0_3 h3_6
private theorem h6_7 : Mixed 1019 1020 := r1019
private theorem h7_8 : Mixed 1020 1021 := g1019
private theorem h8_9 : Mixed 1021 1022 := r1021
private theorem h7_9 : Mixed 1020 1022 := mixed_join (b:=1021) h7_8 h8_9
private theorem h6_9 : Mixed 1019 1022 := mixed_join (b:=1020) h6_7 h7_9
private theorem h9_10 : Mixed 1022 1024 := g1021
private theorem h10_11 : Mixed 1024 1025 := r1024
private theorem h11_12 : Mixed 1025 1031 := g1024
private theorem h10_12 : Mixed 1024 1031 := mixed_join (b:=1025) h10_11 h11_12
private theorem h9_12 : Mixed 1022 1031 := mixed_join (b:=1024) h9_10 h10_12
private theorem h6_12 : Mixed 1019 1031 := mixed_join (b:=1022) h6_9 h9_12
private theorem h0_12 : Mixed 997 1031 := mixed_join (b:=1019) h0_6 h6_12
private theorem h12_13 : Mixed 1031 1032 := r1031
private theorem h13_14 : Mixed 1032 1033 := g1031
private theorem h14_15 : Mixed 1033 1034 := r1033
private theorem h13_15 : Mixed 1032 1034 := mixed_join (b:=1033) h13_14 h14_15
private theorem h12_15 : Mixed 1031 1034 := mixed_join (b:=1032) h12_13 h13_15
private theorem h15_16 : Mixed 1034 1039 := g1033
private theorem h16_17 : Mixed 1039 1040 := r1039
private theorem h17_18 : Mixed 1040 1049 := g1039
private theorem h16_18 : Mixed 1039 1049 := mixed_join (b:=1040) h16_17 h17_18
private theorem h15_18 : Mixed 1034 1049 := mixed_join (b:=1039) h15_16 h16_18
private theorem h12_18 : Mixed 1031 1049 := mixed_join (b:=1034) h12_15 h15_18
private theorem h18_19 : Mixed 1049 1050 := r1049
private theorem h19_20 : Mixed 1050 1051 := g1049
private theorem h20_21 : Mixed 1051 1052 := r1051
private theorem h19_21 : Mixed 1050 1052 := mixed_join (b:=1051) h19_20 h20_21
private theorem h18_21 : Mixed 1049 1052 := mixed_join (b:=1050) h18_19 h19_21
private theorem h21_22 : Mixed 1052 1061 := g1051
private theorem h22_23 : Mixed 1061 1062 := r1061
private theorem h23_24 : Mixed 1062 1063 := g1061
private theorem h22_24 : Mixed 1061 1063 := mixed_join (b:=1062) h22_23 h23_24
private theorem h21_24 : Mixed 1052 1063 := mixed_join (b:=1061) h21_22 h22_24
private theorem h18_24 : Mixed 1049 1063 := mixed_join (b:=1052) h18_21 h21_24
private theorem h12_24 : Mixed 1031 1063 := mixed_join (b:=1049) h12_18 h18_24
private theorem h0_24 : Mixed 997 1063 := mixed_join (b:=1031) h0_12 h12_24
private theorem h24_25 : Mixed 1063 1064 := r1063
private theorem h25_26 : Mixed 1064 1069 := g1063
private theorem h26_27 : Mixed 1069 1070 := r1069
private theorem h25_27 : Mixed 1064 1070 := mixed_join (b:=1069) h25_26 h26_27
private theorem h24_27 : Mixed 1063 1070 := mixed_join (b:=1064) h24_25 h25_27
private theorem h27_28 : Mixed 1070 1087 := g1069
private theorem h28_29 : Mixed 1087 1088 := r1087
private theorem h29_30 : Mixed 1088 1091 := g1087
private theorem h28_30 : Mixed 1087 1091 := mixed_join (b:=1088) h28_29 h29_30
private theorem h27_30 : Mixed 1070 1091 := mixed_join (b:=1087) h27_28 h28_30
private theorem h24_30 : Mixed 1063 1091 := mixed_join (b:=1070) h24_27 h27_30
private theorem h30_31 : Mixed 1091 1092 := r1091
private theorem h31_32 : Mixed 1092 1093 := g1091
private theorem h32_33 : Mixed 1093 1094 := r1093
private theorem h31_33 : Mixed 1092 1094 := mixed_join (b:=1093) h31_32 h32_33
private theorem h30_33 : Mixed 1091 1094 := mixed_join (b:=1092) h30_31 h31_33
private theorem h33_34 : Mixed 1094 1097 := g1093
private theorem h34_35 : Mixed 1097 1098 := r1097
private theorem h35_36 : Mixed 1098 1103 := g1097
private theorem h34_36 : Mixed 1097 1103 := mixed_join (b:=1098) h34_35 h35_36
private theorem h33_36 : Mixed 1094 1103 := mixed_join (b:=1097) h33_34 h34_36
private theorem h30_36 : Mixed 1091 1103 := mixed_join (b:=1094) h30_33 h33_36
private theorem h24_36 : Mixed 1063 1103 := mixed_join (b:=1091) h24_30 h30_36
private theorem h36_37 : Mixed 1103 1104 := r1103
private theorem h37_38 : Mixed 1104 1109 := g1103
private theorem h38_39 : Mixed 1109 1110 := r1109
private theorem h37_39 : Mixed 1104 1110 := mixed_join (b:=1109) h37_38 h38_39
private theorem h36_39 : Mixed 1103 1110 := mixed_join (b:=1104) h36_37 h37_39
private theorem h39_40 : Mixed 1110 1117 := g1109
private theorem h40_41 : Mixed 1117 1118 := r1117
private theorem h41_42 : Mixed 1118 1123 := g1117
private theorem h40_42 : Mixed 1117 1123 := mixed_join (b:=1118) h40_41 h41_42
private theorem h39_42 : Mixed 1110 1123 := mixed_join (b:=1117) h39_40 h40_42
private theorem h36_42 : Mixed 1103 1123 := mixed_join (b:=1110) h36_39 h39_42
private theorem h42_43 : Mixed 1123 1124 := r1123
private theorem h43_44 : Mixed 1124 1129 := g1123
private theorem h44_45 : Mixed 1129 1130 := r1129
private theorem h43_45 : Mixed 1124 1130 := mixed_join (b:=1129) h43_44 h44_45
private theorem h42_45 : Mixed 1123 1130 := mixed_join (b:=1124) h42_43 h43_45
private theorem h45_46 : Mixed 1130 1151 := g1129
private theorem h46_47 : Mixed 1151 1152 := r1151
private theorem h47_48 : Mixed 1152 1153 := g1151
private theorem h46_48 : Mixed 1151 1153 := mixed_join (b:=1152) h46_47 h47_48
private theorem h45_48 : Mixed 1130 1153 := mixed_join (b:=1151) h45_46 h46_48
private theorem h42_48 : Mixed 1123 1153 := mixed_join (b:=1130) h42_45 h45_48
private theorem h36_48 : Mixed 1103 1153 := mixed_join (b:=1123) h36_42 h42_48
private theorem h24_48 : Mixed 1063 1153 := mixed_join (b:=1103) h24_36 h36_48
private theorem h0_48 : Mixed 997 1153 := mixed_join (b:=1063) h0_24 h24_48
private theorem h48_49 : Mixed 1153 1154 := r1153
private theorem h49_50 : Mixed 1154 1163 := g1153
private theorem h50_51 : Mixed 1163 1164 := r1163
private theorem h49_51 : Mixed 1154 1164 := mixed_join (b:=1163) h49_50 h50_51
private theorem h48_51 : Mixed 1153 1164 := mixed_join (b:=1154) h48_49 h49_51
private theorem h51_52 : Mixed 1164 1171 := g1163
private theorem h52_53 : Mixed 1171 1172 := r1171
private theorem h53_54 : Mixed 1172 1181 := g1171
private theorem h52_54 : Mixed 1171 1181 := mixed_join (b:=1172) h52_53 h53_54
private theorem h51_54 : Mixed 1164 1181 := mixed_join (b:=1171) h51_52 h52_54
private theorem h48_54 : Mixed 1153 1181 := mixed_join (b:=1164) h48_51 h51_54
private theorem h54_55 : Mixed 1181 1182 := r1181
private theorem h55_56 : Mixed 1182 1187 := g1181
private theorem h56_57 : Mixed 1187 1188 := r1187
private theorem h55_57 : Mixed 1182 1188 := mixed_join (b:=1187) h55_56 h56_57
private theorem h54_57 : Mixed 1181 1188 := mixed_join (b:=1182) h54_55 h55_57
private theorem h57_58 : Mixed 1188 1193 := g1187
private theorem h58_59 : Mixed 1193 1194 := r1193
private theorem h59_60 : Mixed 1194 1201 := g1193
private theorem h58_60 : Mixed 1193 1201 := mixed_join (b:=1194) h58_59 h59_60
private theorem h57_60 : Mixed 1188 1201 := mixed_join (b:=1193) h57_58 h58_60
private theorem h54_60 : Mixed 1181 1201 := mixed_join (b:=1188) h54_57 h57_60
private theorem h48_60 : Mixed 1153 1201 := mixed_join (b:=1181) h48_54 h54_60
private theorem h60_61 : Mixed 1201 1202 := r1201
private theorem h61_62 : Mixed 1202 1213 := g1201
private theorem h62_63 : Mixed 1213 1214 := r1213
private theorem h61_63 : Mixed 1202 1214 := mixed_join (b:=1213) h61_62 h62_63
private theorem h60_63 : Mixed 1201 1214 := mixed_join (b:=1202) h60_61 h61_63
private theorem h63_64 : Mixed 1214 1217 := g1213
private theorem h64_65 : Mixed 1217 1218 := r1217
private theorem h65_66 : Mixed 1218 1223 := g1217
private theorem h64_66 : Mixed 1217 1223 := mixed_join (b:=1218) h64_65 h65_66
private theorem h63_66 : Mixed 1214 1223 := mixed_join (b:=1217) h63_64 h64_66
private theorem h60_66 : Mixed 1201 1223 := mixed_join (b:=1214) h60_63 h63_66
private theorem h66_67 : Mixed 1223 1224 := r1223
private theorem h67_68 : Mixed 1224 1229 := g1223
private theorem h68_69 : Mixed 1229 1230 := r1229
private theorem h67_69 : Mixed 1224 1230 := mixed_join (b:=1229) h67_68 h68_69
private theorem h66_69 : Mixed 1223 1230 := mixed_join (b:=1224) h66_67 h67_69
private theorem h69_70 : Mixed 1230 1231 := g1229
private theorem h70_71 : Mixed 1231 1232 := r1231
private theorem h71_72 : Mixed 1232 1237 := g1231
private theorem h70_72 : Mixed 1231 1237 := mixed_join (b:=1232) h70_71 h71_72
private theorem h69_72 : Mixed 1230 1237 := mixed_join (b:=1231) h69_70 h70_72
private theorem h66_72 : Mixed 1223 1237 := mixed_join (b:=1230) h66_69 h69_72
private theorem h60_72 : Mixed 1201 1237 := mixed_join (b:=1223) h60_66 h66_72
private theorem h48_72 : Mixed 1153 1237 := mixed_join (b:=1201) h48_60 h60_72
private theorem h72_73 : Mixed 1237 1238 := r1237
private theorem h73_74 : Mixed 1238 1249 := g1237
private theorem h74_75 : Mixed 1249 1250 := r1249
private theorem h73_75 : Mixed 1238 1250 := mixed_join (b:=1249) h73_74 h74_75
private theorem h72_75 : Mixed 1237 1250 := mixed_join (b:=1238) h72_73 h73_75
private theorem h75_76 : Mixed 1250 1259 := g1249
private theorem h76_77 : Mixed 1259 1260 := r1259
private theorem h77_78 : Mixed 1260 1277 := g1259
private theorem h76_78 : Mixed 1259 1277 := mixed_join (b:=1260) h76_77 h77_78
private theorem h75_78 : Mixed 1250 1277 := mixed_join (b:=1259) h75_76 h76_78
private theorem h72_78 : Mixed 1237 1277 := mixed_join (b:=1250) h72_75 h75_78
private theorem h78_79 : Mixed 1277 1278 := r1277
private theorem h79_80 : Mixed 1278 1279 := g1277
private theorem h80_81 : Mixed 1279 1280 := r1279
private theorem h79_81 : Mixed 1278 1280 := mixed_join (b:=1279) h79_80 h80_81
private theorem h78_81 : Mixed 1277 1280 := mixed_join (b:=1278) h78_79 h79_81
private theorem h81_82 : Mixed 1280 1283 := g1279
private theorem h82_83 : Mixed 1283 1284 := r1283
private theorem h83_84 : Mixed 1284 1289 := g1283
private theorem h82_84 : Mixed 1283 1289 := mixed_join (b:=1284) h82_83 h83_84
private theorem h81_84 : Mixed 1280 1289 := mixed_join (b:=1283) h81_82 h82_84
private theorem h78_84 : Mixed 1277 1289 := mixed_join (b:=1280) h78_81 h81_84
private theorem h72_84 : Mixed 1237 1289 := mixed_join (b:=1277) h72_78 h78_84
private theorem h84_85 : Mixed 1289 1290 := r1289
private theorem h85_86 : Mixed 1290 1291 := g1289
private theorem h86_87 : Mixed 1291 1292 := r1291
private theorem h85_87 : Mixed 1290 1292 := mixed_join (b:=1291) h85_86 h86_87
private theorem h84_87 : Mixed 1289 1292 := mixed_join (b:=1290) h84_85 h85_87
private theorem h87_88 : Mixed 1292 1297 := g1291
private theorem h88_89 : Mixed 1297 1298 := r1297
private theorem h89_90 : Mixed 1298 1301 := g1297
private theorem h88_90 : Mixed 1297 1301 := mixed_join (b:=1298) h88_89 h89_90
private theorem h87_90 : Mixed 1292 1301 := mixed_join (b:=1297) h87_88 h88_90
private theorem h84_90 : Mixed 1289 1301 := mixed_join (b:=1292) h84_87 h87_90
private theorem h90_91 : Mixed 1301 1302 := r1301
private theorem h91_92 : Mixed 1302 1303 := g1301
private theorem h92_93 : Mixed 1303 1304 := r1303
private theorem h91_93 : Mixed 1302 1304 := mixed_join (b:=1303) h91_92 h92_93
private theorem h90_93 : Mixed 1301 1304 := mixed_join (b:=1302) h90_91 h91_93
private theorem h93_94 : Mixed 1304 1307 := g1303
private theorem h94_95 : Mixed 1307 1308 := r1307
private theorem h95_96 : Mixed 1308 1319 := g1307
private theorem h94_96 : Mixed 1307 1319 := mixed_join (b:=1308) h94_95 h95_96
private theorem h93_96 : Mixed 1304 1319 := mixed_join (b:=1307) h93_94 h94_96
private theorem h90_96 : Mixed 1301 1319 := mixed_join (b:=1304) h90_93 h93_96
private theorem h84_96 : Mixed 1289 1319 := mixed_join (b:=1301) h84_90 h90_96
private theorem h72_96 : Mixed 1237 1319 := mixed_join (b:=1289) h72_84 h84_96
private theorem h48_96 : Mixed 1153 1319 := mixed_join (b:=1237) h48_72 h72_96
private theorem h0_96 : Mixed 997 1319 := mixed_join (b:=1153) h0_48 h48_96
public theorem rows : Mixed 997 1319 := h0_96
end ButheNumeric.Rect.RectGroup004
