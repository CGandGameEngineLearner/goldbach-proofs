module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup018
private theorem s6301x0_1 : Sum (candidate 6301) 1 192 (-2136) := checked (by decide +kernel)
private theorem s6301x1_2 : Sum (candidate 6301) 193 192 3535 := checked (by decide +kernel)
private theorem s6301x2_3 : Sum (candidate 6301) 385 139 (-4606) := checked (by decide +kernel)
private theorem s6301x1_3 : Sum (candidate 6301) 193 331 (-1071) := join (a:=193) (n:=192) (m:=139) (z:=3535) (w:=(-4606)) s6301x1_2 s6301x2_3
private theorem s6301x0_3 : Sum (candidate 6301) 1 523 (-3207) := join (a:=1) (n:=192) (m:=331) (z:=(-2136)) (w:=(-1071)) s6301x0_1 s6301x1_3
private theorem p6301x0_1 : Sum (page 6301) 0 32 146157 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6301x1_2 : Sum (page 6301) 32 32 (-117852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6301x0_2 : Sum (page 6301) 0 64 28305 := join (a:=0) (n:=32) (m:=32) (z:=146157) (w:=(-117852)) p6301x0_1 p6301x1_2
private theorem p6301x2_3 : Sum (page 6301) 64 32 (-150471) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6301x3_4 : Sum (page 6301) 96 32 106732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6301x4_5 : Sum (page 6301) 128 32 15896 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6301x3_5 : Sum (page 6301) 96 64 122628 := join (a:=96) (n:=32) (m:=32) (z:=106732) (w:=15896) p6301x3_4 p6301x4_5
private theorem p6301x2_5 : Sum (page 6301) 64 96 (-27843) := join (a:=64) (n:=32) (m:=64) (z:=(-150471)) (w:=122628) p6301x2_3 p6301x3_5
private theorem p6301x0_5 : Sum (page 6301) 0 160 462 := join (a:=0) (n:=64) (m:=96) (z:=28305) (w:=(-27843)) p6301x0_2 p6301x2_5
private theorem p6301x5_6 : Sum (page 6301) 160 32 5194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6301x6_7 : Sum (page 6301) 192 32 (-69397) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6301x5_7 : Sum (page 6301) 160 64 (-64203) := join (a:=160) (n:=32) (m:=32) (z:=5194) (w:=(-69397)) p6301x5_6 p6301x6_7
private theorem p6301x7_8 : Sum (page 6301) 224 32 76736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6301x8_9 : Sum (page 6301) 256 32 62229 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6301x9_10 : Sum (page 6301) 288 8 12710 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6301x8_10 : Sum (page 6301) 256 40 74939 := join (a:=256) (n:=32) (m:=8) (z:=62229) (w:=12710) p6301x8_9 p6301x9_10
private theorem p6301x7_10 : Sum (page 6301) 224 72 151675 := join (a:=224) (n:=32) (m:=40) (z:=76736) (w:=74939) p6301x7_8 p6301x8_10
private theorem p6301x5_10 : Sum (page 6301) 160 136 87472 := join (a:=160) (n:=64) (m:=72) (z:=(-64203)) (w:=151675) p6301x5_7 p6301x7_10
private theorem p6301x0_10 : Sum (page 6301) 0 296 87934 := join (a:=0) (n:=160) (m:=136) (z:=462) (w:=87472) p6301x0_5 p6301x5_10
private theorem r6301 : Mixed 6301 6302 := rect_one (certify (K:=523) (blocks:=296) (s:=(-3207)) (t:=87934) (by decide +kernel) s6301x0_3 p6301x0_10 (by decide +kernel))
private theorem g6301 : Mixed 6302 6311 := from_sparse (skip_interval (n:=9) (w:=0x2048100e02028800602) (by decide +kernel))
private theorem s6311x0_1 : Sum (candidate 6311) 1 192 (-2622) := checked (by decide +kernel)
private theorem s6311x1_2 : Sum (candidate 6311) 193 192 4093 := checked (by decide +kernel)
private theorem s6311x2_3 : Sum (candidate 6311) 385 138 (-4545) := checked (by decide +kernel)
private theorem s6311x1_3 : Sum (candidate 6311) 193 330 (-452) := join (a:=193) (n:=192) (m:=138) (z:=4093) (w:=(-4545)) s6311x1_2 s6311x2_3
private theorem s6311x0_3 : Sum (candidate 6311) 1 522 (-3074) := join (a:=1) (n:=192) (m:=330) (z:=(-2622)) (w:=(-452)) s6311x0_1 s6311x1_3
private theorem p6311x0_1 : Sum (page 6311) 0 32 145998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6311x1_2 : Sum (page 6311) 32 32 (-117674) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6311x0_2 : Sum (page 6311) 0 64 28324 := join (a:=0) (n:=32) (m:=32) (z:=145998) (w:=(-117674)) p6311x0_1 p6311x1_2
private theorem p6311x2_3 : Sum (page 6311) 64 32 (-150262) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6311x3_4 : Sum (page 6311) 96 32 106586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6311x4_5 : Sum (page 6311) 128 32 15849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6311x3_5 : Sum (page 6311) 96 64 122435 := join (a:=96) (n:=32) (m:=32) (z:=106586) (w:=15849) p6311x3_4 p6311x4_5
private theorem p6311x2_5 : Sum (page 6311) 64 96 (-27827) := join (a:=64) (n:=32) (m:=64) (z:=(-150262)) (w:=122435) p6311x2_3 p6311x3_5
private theorem p6311x0_5 : Sum (page 6311) 0 160 497 := join (a:=0) (n:=64) (m:=96) (z:=28324) (w:=(-27827)) p6311x0_2 p6311x2_5
private theorem p6311x5_6 : Sum (page 6311) 160 32 5120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6311x6_7 : Sum (page 6311) 192 32 (-69441) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6311x5_7 : Sum (page 6311) 160 64 (-64321) := join (a:=160) (n:=32) (m:=32) (z:=5120) (w:=(-69441)) p6311x5_6 p6311x6_7
private theorem p6311x7_8 : Sum (page 6311) 224 32 76610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6311x8_9 : Sum (page 6311) 256 32 62163 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6311x9_10 : Sum (page 6311) 288 8 12690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6311x8_10 : Sum (page 6311) 256 40 74853 := join (a:=256) (n:=32) (m:=8) (z:=62163) (w:=12690) p6311x8_9 p6311x9_10
private theorem p6311x7_10 : Sum (page 6311) 224 72 151463 := join (a:=224) (n:=32) (m:=40) (z:=76610) (w:=74853) p6311x7_8 p6311x8_10
private theorem p6311x5_10 : Sum (page 6311) 160 136 87142 := join (a:=160) (n:=64) (m:=72) (z:=(-64321)) (w:=151463) p6311x5_7 p6311x7_10
private theorem p6311x0_10 : Sum (page 6311) 0 296 87639 := join (a:=0) (n:=160) (m:=136) (z:=497) (w:=87142) p6311x0_5 p6311x5_10
private theorem r6311 : Mixed 6311 6312 := rect_one (certify (K:=522) (blocks:=296) (s:=(-3074)) (t:=87639) (by decide +kernel) s6311x0_3 p6311x0_10 (by decide +kernel))
private theorem g6311 : Mixed 6312 6317 := from_sparse (skip_interval (n:=5) (w:=0x4018087608) (by decide +kernel))
private theorem s6317x0_1 : Sum (candidate 6317) 1 192 (-2246) := checked (by decide +kernel)
private theorem s6317x1_2 : Sum (candidate 6317) 193 192 3739 := checked (by decide +kernel)
private theorem s6317x2_3 : Sum (candidate 6317) 385 140 (-4313) := checked (by decide +kernel)
private theorem s6317x1_3 : Sum (candidate 6317) 193 332 (-574) := join (a:=193) (n:=192) (m:=140) (z:=3739) (w:=(-4313)) s6317x1_2 s6317x2_3
private theorem s6317x0_3 : Sum (candidate 6317) 1 524 (-2820) := join (a:=1) (n:=192) (m:=332) (z:=(-2246)) (w:=(-574)) s6317x0_1 s6317x1_3
private theorem p6317x0_1 : Sum (page 6317) 0 32 145858 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6317x1_2 : Sum (page 6317) 32 32 (-117452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6317x0_2 : Sum (page 6317) 0 64 28406 := join (a:=0) (n:=32) (m:=32) (z:=145858) (w:=(-117452)) p6317x0_1 p6317x1_2
private theorem p6317x2_3 : Sum (page 6317) 64 32 (-150234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6317x3_4 : Sum (page 6317) 96 32 106483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6317x4_5 : Sum (page 6317) 128 32 15806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6317x3_5 : Sum (page 6317) 96 64 122289 := join (a:=96) (n:=32) (m:=32) (z:=106483) (w:=15806) p6317x3_4 p6317x4_5
private theorem p6317x2_5 : Sum (page 6317) 64 96 (-27945) := join (a:=64) (n:=32) (m:=64) (z:=(-150234)) (w:=122289) p6317x2_3 p6317x3_5
private theorem p6317x0_5 : Sum (page 6317) 0 160 461 := join (a:=0) (n:=64) (m:=96) (z:=28406) (w:=(-27945)) p6317x0_2 p6317x2_5
private theorem p6317x5_6 : Sum (page 6317) 160 32 5217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6317x6_7 : Sum (page 6317) 192 32 (-69246) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6317x5_7 : Sum (page 6317) 160 64 (-64029) := join (a:=160) (n:=32) (m:=32) (z:=5217) (w:=(-69246)) p6317x5_6 p6317x6_7
private theorem p6317x7_8 : Sum (page 6317) 224 32 76555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6317x8_9 : Sum (page 6317) 256 32 62064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6317x9_10 : Sum (page 6317) 288 7 21566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6317x8_10 : Sum (page 6317) 256 39 83630 := join (a:=256) (n:=32) (m:=7) (z:=62064) (w:=21566) p6317x8_9 p6317x9_10
private theorem p6317x7_10 : Sum (page 6317) 224 71 160185 := join (a:=224) (n:=32) (m:=39) (z:=76555) (w:=83630) p6317x7_8 p6317x8_10
private theorem p6317x5_10 : Sum (page 6317) 160 135 96156 := join (a:=160) (n:=64) (m:=71) (z:=(-64029)) (w:=160185) p6317x5_7 p6317x7_10
private theorem p6317x0_10 : Sum (page 6317) 0 295 96617 := join (a:=0) (n:=160) (m:=135) (z:=461) (w:=96156) p6317x0_5 p6317x5_10
private theorem r6317 : Mixed 6317 6318 := rect_one (certify (K:=524) (blocks:=295) (s:=(-2820)) (t:=96617) (by decide +kernel) s6317x0_3 p6317x0_10 (by decide +kernel))
private theorem g6317 : Mixed 6318 6323 := from_sparse (skip_interval (n:=5) (w:=0x2018408e02) (by decide +kernel))
private theorem s6323x0_1 : Sum (candidate 6323) 1 192 (-2299) := checked (by decide +kernel)
private theorem s6323x1_2 : Sum (candidate 6323) 193 192 3944 := checked (by decide +kernel)
private theorem s6323x2_3 : Sum (candidate 6323) 385 139 (-4341) := checked (by decide +kernel)
private theorem s6323x1_3 : Sum (candidate 6323) 193 331 (-397) := join (a:=193) (n:=192) (m:=139) (z:=3944) (w:=(-4341)) s6323x1_2 s6323x2_3
private theorem s6323x0_3 : Sum (candidate 6323) 1 523 (-2696) := join (a:=1) (n:=192) (m:=331) (z:=(-2299)) (w:=(-397)) s6323x0_1 s6323x1_3
private theorem p6323x0_1 : Sum (page 6323) 0 32 145666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6323x1_2 : Sum (page 6323) 32 32 (-117384) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6323x0_2 : Sum (page 6323) 0 64 28282 := join (a:=0) (n:=32) (m:=32) (z:=145666) (w:=(-117384)) p6323x0_1 p6323x1_2
private theorem p6323x2_3 : Sum (page 6323) 64 32 (-149965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6323x3_4 : Sum (page 6323) 96 32 106325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6323x4_5 : Sum (page 6323) 128 32 15815 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6323x3_5 : Sum (page 6323) 96 64 122140 := join (a:=96) (n:=32) (m:=32) (z:=106325) (w:=15815) p6323x3_4 p6323x4_5
private theorem p6323x2_5 : Sum (page 6323) 64 96 (-27825) := join (a:=64) (n:=32) (m:=64) (z:=(-149965)) (w:=122140) p6323x2_3 p6323x3_5
private theorem p6323x0_5 : Sum (page 6323) 0 160 457 := join (a:=0) (n:=64) (m:=96) (z:=28282) (w:=(-27825)) p6323x0_2 p6323x2_5
private theorem p6323x5_6 : Sum (page 6323) 160 32 5127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6323x6_7 : Sum (page 6323) 192 32 (-69243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6323x5_7 : Sum (page 6323) 160 64 (-64116) := join (a:=160) (n:=32) (m:=32) (z:=5127) (w:=(-69243)) p6323x5_6 p6323x6_7
private theorem p6323x7_8 : Sum (page 6323) 224 32 76427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6323x8_9 : Sum (page 6323) 256 32 62010 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6323x9_10 : Sum (page 6323) 288 7 21536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6323x8_10 : Sum (page 6323) 256 39 83546 := join (a:=256) (n:=32) (m:=7) (z:=62010) (w:=21536) p6323x8_9 p6323x9_10
private theorem p6323x7_10 : Sum (page 6323) 224 71 159973 := join (a:=224) (n:=32) (m:=39) (z:=76427) (w:=83546) p6323x7_8 p6323x8_10
private theorem p6323x5_10 : Sum (page 6323) 160 135 95857 := join (a:=160) (n:=64) (m:=71) (z:=(-64116)) (w:=159973) p6323x5_7 p6323x7_10
private theorem p6323x0_10 : Sum (page 6323) 0 295 96314 := join (a:=0) (n:=160) (m:=135) (z:=457) (w:=95857) p6323x0_5 p6323x5_10
private theorem r6323 : Mixed 6323 6324 := rect_one (certify (K:=523) (blocks:=295) (s:=(-2696)) (t:=96314) (by decide +kernel) s6323x0_3 p6323x0_10 (by decide +kernel))
private theorem g6323 : Mixed 6324 6329 := from_sparse (skip_interval (n:=5) (w:=0x8048083204) (by decide +kernel))
private theorem s6329x0_1 : Sum (candidate 6329) 1 192 (-2421) := checked (by decide +kernel)
private theorem s6329x1_2 : Sum (candidate 6329) 193 192 4074 := checked (by decide +kernel)
private theorem s6329x2_3 : Sum (candidate 6329) 385 139 (-4250) := checked (by decide +kernel)
private theorem s6329x1_3 : Sum (candidate 6329) 193 331 (-176) := join (a:=193) (n:=192) (m:=139) (z:=4074) (w:=(-4250)) s6329x1_2 s6329x2_3
private theorem s6329x0_3 : Sum (candidate 6329) 1 523 (-2597) := join (a:=1) (n:=192) (m:=331) (z:=(-2421)) (w:=(-176)) s6329x0_1 s6329x1_3
private theorem p6329x0_1 : Sum (page 6329) 0 32 145619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6329x1_2 : Sum (page 6329) 32 32 (-117338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6329x0_2 : Sum (page 6329) 0 64 28281 := join (a:=0) (n:=32) (m:=32) (z:=145619) (w:=(-117338)) p6329x0_1 p6329x1_2
private theorem p6329x2_3 : Sum (page 6329) 64 32 (-149812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6329x3_4 : Sum (page 6329) 96 32 106324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6329x4_5 : Sum (page 6329) 128 32 15771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6329x3_5 : Sum (page 6329) 96 64 122095 := join (a:=96) (n:=32) (m:=32) (z:=106324) (w:=15771) p6329x3_4 p6329x4_5
private theorem p6329x2_5 : Sum (page 6329) 64 96 (-27717) := join (a:=64) (n:=32) (m:=64) (z:=(-149812)) (w:=122095) p6329x2_3 p6329x3_5
private theorem p6329x0_5 : Sum (page 6329) 0 160 564 := join (a:=0) (n:=64) (m:=96) (z:=28281) (w:=(-27717)) p6329x0_2 p6329x2_5
private theorem p6329x5_6 : Sum (page 6329) 160 32 5069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6329x6_7 : Sum (page 6329) 192 32 (-69287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6329x5_7 : Sum (page 6329) 160 64 (-64218) := join (a:=160) (n:=32) (m:=32) (z:=5069) (w:=(-69287)) p6329x5_6 p6329x6_7
private theorem p6329x7_8 : Sum (page 6329) 224 32 76363 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6329x8_9 : Sum (page 6329) 256 32 61982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6329x9_10 : Sum (page 6329) 288 7 21524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6329x8_10 : Sum (page 6329) 256 39 83506 := join (a:=256) (n:=32) (m:=7) (z:=61982) (w:=21524) p6329x8_9 p6329x9_10
private theorem p6329x7_10 : Sum (page 6329) 224 71 159869 := join (a:=224) (n:=32) (m:=39) (z:=76363) (w:=83506) p6329x7_8 p6329x8_10
private theorem p6329x5_10 : Sum (page 6329) 160 135 95651 := join (a:=160) (n:=64) (m:=71) (z:=(-64218)) (w:=159869) p6329x5_7 p6329x7_10
private theorem p6329x0_10 : Sum (page 6329) 0 295 96215 := join (a:=0) (n:=160) (m:=135) (z:=564) (w:=95651) p6329x0_5 p6329x5_10
private theorem r6329 : Mixed 6329 6330 := rect_one (certify (K:=523) (blocks:=295) (s:=(-2597)) (t:=96215) (by decide +kernel) s6329x0_3 p6329x0_10 (by decide +kernel))
private theorem g6329 : Mixed 6330 6337 := from_sparse (skip_interval (n:=7) (w:=0x1000a02018101a02) (by decide +kernel))
private theorem s6337x0_1 : Sum (candidate 6337) 1 192 (-2409) := checked (by decide +kernel)
private theorem s6337x1_2 : Sum (candidate 6337) 193 192 4084 := checked (by decide +kernel)
private theorem s6337x2_3 : Sum (candidate 6337) 385 138 (-4335) := checked (by decide +kernel)
private theorem s6337x1_3 : Sum (candidate 6337) 193 330 (-251) := join (a:=193) (n:=192) (m:=138) (z:=4084) (w:=(-4335)) s6337x1_2 s6337x2_3
private theorem s6337x0_3 : Sum (candidate 6337) 1 522 (-2660) := join (a:=1) (n:=192) (m:=330) (z:=(-2409)) (w:=(-251)) s6337x0_1 s6337x1_3
private theorem p6337x0_1 : Sum (page 6337) 0 32 145342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6337x1_2 : Sum (page 6337) 32 32 (-117070) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6337x0_2 : Sum (page 6337) 0 64 28272 := join (a:=0) (n:=32) (m:=32) (z:=145342) (w:=(-117070)) p6337x0_1 p6337x1_2
private theorem p6337x2_3 : Sum (page 6337) 64 32 (-149599) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6337x3_4 : Sum (page 6337) 96 32 106072 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6337x4_5 : Sum (page 6337) 128 32 15817 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6337x3_5 : Sum (page 6337) 96 64 121889 := join (a:=96) (n:=32) (m:=32) (z:=106072) (w:=15817) p6337x3_4 p6337x4_5
private theorem p6337x2_5 : Sum (page 6337) 64 96 (-27710) := join (a:=64) (n:=32) (m:=64) (z:=(-149599)) (w:=121889) p6337x2_3 p6337x3_5
private theorem p6337x0_5 : Sum (page 6337) 0 160 562 := join (a:=0) (n:=64) (m:=96) (z:=28272) (w:=(-27710)) p6337x0_2 p6337x2_5
private theorem p6337x5_6 : Sum (page 6337) 160 32 5023 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6337x6_7 : Sum (page 6337) 192 32 (-69130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6337x5_7 : Sum (page 6337) 160 64 (-64107) := join (a:=160) (n:=32) (m:=32) (z:=5023) (w:=(-69130)) p6337x5_6 p6337x6_7
private theorem p6337x7_8 : Sum (page 6337) 224 32 76288 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6337x8_9 : Sum (page 6337) 256 32 61871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6337x9_10 : Sum (page 6337) 288 7 21485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6337x8_10 : Sum (page 6337) 256 39 83356 := join (a:=256) (n:=32) (m:=7) (z:=61871) (w:=21485) p6337x8_9 p6337x9_10
private theorem p6337x7_10 : Sum (page 6337) 224 71 159644 := join (a:=224) (n:=32) (m:=39) (z:=76288) (w:=83356) p6337x7_8 p6337x8_10
private theorem p6337x5_10 : Sum (page 6337) 160 135 95537 := join (a:=160) (n:=64) (m:=71) (z:=(-64107)) (w:=159644) p6337x5_7 p6337x7_10
private theorem p6337x0_10 : Sum (page 6337) 0 295 96099 := join (a:=0) (n:=160) (m:=135) (z:=562) (w:=95537) p6337x0_5 p6337x5_10
private theorem r6337 : Mixed 6337 6338 := rect_one (certify (K:=522) (blocks:=295) (s:=(-2660)) (t:=96099) (by decide +kernel) s6337x0_3 p6337x0_10 (by decide +kernel))
private theorem g6337 : Mixed 6338 6343 := from_sparse (skip_interval (n:=5) (w:=0x2088100602) (by decide +kernel))
private theorem s6343x0_1 : Sum (candidate 6343) 1 192 (-2502) := checked (by decide +kernel)
private theorem s6343x1_2 : Sum (candidate 6343) 193 192 4173 := checked (by decide +kernel)
private theorem s6343x2_3 : Sum (candidate 6343) 385 137 (-4621) := checked (by decide +kernel)
private theorem s6343x1_3 : Sum (candidate 6343) 193 329 (-448) := join (a:=193) (n:=192) (m:=137) (z:=4173) (w:=(-4621)) s6343x1_2 s6343x2_3
private theorem s6343x0_3 : Sum (candidate 6343) 1 521 (-2950) := join (a:=1) (n:=192) (m:=329) (z:=(-2502)) (w:=(-448)) s6343x0_1 s6343x1_3
private theorem p6343x0_1 : Sum (page 6343) 0 32 145195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6343x1_2 : Sum (page 6343) 32 32 (-117048) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6343x0_2 : Sum (page 6343) 0 64 28147 := join (a:=0) (n:=32) (m:=32) (z:=145195) (w:=(-117048)) p6343x0_1 p6343x1_2
private theorem p6343x2_3 : Sum (page 6343) 64 32 (-149511) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6343x3_4 : Sum (page 6343) 96 32 106065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6343x4_5 : Sum (page 6343) 128 32 15824 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6343x3_5 : Sum (page 6343) 96 64 121889 := join (a:=96) (n:=32) (m:=32) (z:=106065) (w:=15824) p6343x3_4 p6343x4_5
private theorem p6343x2_5 : Sum (page 6343) 64 96 (-27622) := join (a:=64) (n:=32) (m:=64) (z:=(-149511)) (w:=121889) p6343x2_3 p6343x3_5
private theorem p6343x0_5 : Sum (page 6343) 0 160 525 := join (a:=0) (n:=64) (m:=96) (z:=28147) (w:=(-27622)) p6343x0_2 p6343x2_5
private theorem p6343x5_6 : Sum (page 6343) 160 32 5139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6343x6_7 : Sum (page 6343) 192 32 (-69009) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6343x5_7 : Sum (page 6343) 160 64 (-63870) := join (a:=160) (n:=32) (m:=32) (z:=5139) (w:=(-69009)) p6343x5_6 p6343x6_7
private theorem p6343x7_8 : Sum (page 6343) 224 32 76185 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6343x8_9 : Sum (page 6343) 256 32 61885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6343x9_10 : Sum (page 6343) 288 7 21485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6343x8_10 : Sum (page 6343) 256 39 83370 := join (a:=256) (n:=32) (m:=7) (z:=61885) (w:=21485) p6343x8_9 p6343x9_10
private theorem p6343x7_10 : Sum (page 6343) 224 71 159555 := join (a:=224) (n:=32) (m:=39) (z:=76185) (w:=83370) p6343x7_8 p6343x8_10
private theorem p6343x5_10 : Sum (page 6343) 160 135 95685 := join (a:=160) (n:=64) (m:=71) (z:=(-63870)) (w:=159555) p6343x5_7 p6343x7_10
private theorem p6343x0_10 : Sum (page 6343) 0 295 96210 := join (a:=0) (n:=160) (m:=135) (z:=525) (w:=95685) p6343x0_5 p6343x5_10
private theorem r6343 : Mixed 6343 6344 := rect_one (certify (K:=521) (blocks:=295) (s:=(-2950)) (t:=96210) (by decide +kernel) s6343x0_3 p6343x0_10 (by decide +kernel))
private theorem g6343 : Mixed 6344 6353 := from_sparse (skip_interval (n:=9) (w:=0x10018080e04058083608) (by decide +kernel))
private theorem s6353x0_1 : Sum (candidate 6353) 1 192 (-2289) := checked (by decide +kernel)
private theorem s6353x1_2 : Sum (candidate 6353) 193 192 4102 := checked (by decide +kernel)
private theorem s6353x2_3 : Sum (candidate 6353) 385 137 (-4515) := checked (by decide +kernel)
private theorem s6353x1_3 : Sum (candidate 6353) 193 329 (-413) := join (a:=193) (n:=192) (m:=137) (z:=4102) (w:=(-4515)) s6353x1_2 s6353x2_3
private theorem s6353x0_3 : Sum (candidate 6353) 1 521 (-2702) := join (a:=1) (n:=192) (m:=329) (z:=(-2289)) (w:=(-413)) s6353x0_1 s6353x1_3
private theorem p6353x0_1 : Sum (page 6353) 0 32 144954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6353x1_2 : Sum (page 6353) 32 32 (-116858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6353x0_2 : Sum (page 6353) 0 64 28096 := join (a:=0) (n:=32) (m:=32) (z:=144954) (w:=(-116858)) p6353x0_1 p6353x1_2
private theorem p6353x2_3 : Sum (page 6353) 64 32 (-149223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6353x3_4 : Sum (page 6353) 96 32 105948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6353x4_5 : Sum (page 6353) 128 32 15752 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6353x3_5 : Sum (page 6353) 96 64 121700 := join (a:=96) (n:=32) (m:=32) (z:=105948) (w:=15752) p6353x3_4 p6353x4_5
private theorem p6353x2_5 : Sum (page 6353) 64 96 (-27523) := join (a:=64) (n:=32) (m:=64) (z:=(-149223)) (w:=121700) p6353x2_3 p6353x3_5
private theorem p6353x0_5 : Sum (page 6353) 0 160 573 := join (a:=0) (n:=64) (m:=96) (z:=28096) (w:=(-27523)) p6353x0_2 p6353x2_5
private theorem p6353x5_6 : Sum (page 6353) 160 32 5081 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6353x6_7 : Sum (page 6353) 192 32 (-68926) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6353x5_7 : Sum (page 6353) 160 64 (-63845) := join (a:=160) (n:=32) (m:=32) (z:=5081) (w:=(-68926)) p6353x5_6 p6353x6_7
private theorem p6353x7_8 : Sum (page 6353) 224 32 76051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6353x8_9 : Sum (page 6353) 256 32 61736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6353x9_10 : Sum (page 6353) 288 7 21447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6353x8_10 : Sum (page 6353) 256 39 83183 := join (a:=256) (n:=32) (m:=7) (z:=61736) (w:=21447) p6353x8_9 p6353x9_10
private theorem p6353x7_10 : Sum (page 6353) 224 71 159234 := join (a:=224) (n:=32) (m:=39) (z:=76051) (w:=83183) p6353x7_8 p6353x8_10
private theorem p6353x5_10 : Sum (page 6353) 160 135 95389 := join (a:=160) (n:=64) (m:=71) (z:=(-63845)) (w:=159234) p6353x5_7 p6353x7_10
private theorem p6353x0_10 : Sum (page 6353) 0 295 95962 := join (a:=0) (n:=160) (m:=135) (z:=573) (w:=95389) p6353x0_5 p6353x5_10
private theorem r6353 : Mixed 6353 6354 := rect_one (certify (K:=521) (blocks:=295) (s:=(-2702)) (t:=95962) (by decide +kernel) s6353x0_3 p6353x0_10 (by decide +kernel))
private theorem g6353 : Mixed 6354 6359 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s6359x0_1 : Sum (candidate 6359) 1 192 (-2348) := checked (by decide +kernel)
private theorem s6359x1_2 : Sum (candidate 6359) 193 192 4193 := checked (by decide +kernel)
private theorem s6359x2_3 : Sum (candidate 6359) 385 138 (-4164) := checked (by decide +kernel)
private theorem s6359x1_3 : Sum (candidate 6359) 193 330 29 := join (a:=193) (n:=192) (m:=138) (z:=4193) (w:=(-4164)) s6359x1_2 s6359x2_3
private theorem s6359x0_3 : Sum (candidate 6359) 1 522 (-2319) := join (a:=1) (n:=192) (m:=330) (z:=(-2348)) (w:=29) s6359x0_1 s6359x1_3
private theorem p6359x0_1 : Sum (page 6359) 0 32 144861 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6359x1_2 : Sum (page 6359) 32 32 (-116779) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6359x0_2 : Sum (page 6359) 0 64 28082 := join (a:=0) (n:=32) (m:=32) (z:=144861) (w:=(-116779)) p6359x0_1 p6359x1_2
private theorem p6359x2_3 : Sum (page 6359) 64 32 (-149053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6359x3_4 : Sum (page 6359) 96 32 105755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6359x4_5 : Sum (page 6359) 128 32 15725 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6359x3_5 : Sum (page 6359) 96 64 121480 := join (a:=96) (n:=32) (m:=32) (z:=105755) (w:=15725) p6359x3_4 p6359x4_5
private theorem p6359x2_5 : Sum (page 6359) 64 96 (-27573) := join (a:=64) (n:=32) (m:=64) (z:=(-149053)) (w:=121480) p6359x2_3 p6359x3_5
private theorem p6359x0_5 : Sum (page 6359) 0 160 509 := join (a:=0) (n:=64) (m:=96) (z:=28082) (w:=(-27573)) p6359x0_2 p6359x2_5
private theorem p6359x5_6 : Sum (page 6359) 160 32 5051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6359x6_7 : Sum (page 6359) 192 32 (-68911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6359x5_7 : Sum (page 6359) 160 64 (-63860) := join (a:=160) (n:=32) (m:=32) (z:=5051) (w:=(-68911)) p6359x5_6 p6359x6_7
private theorem p6359x7_8 : Sum (page 6359) 224 32 76033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6359x8_9 : Sum (page 6359) 256 32 61679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6359x9_10 : Sum (page 6359) 288 6 31315 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6359x8_10 : Sum (page 6359) 256 38 92994 := join (a:=256) (n:=32) (m:=6) (z:=61679) (w:=31315) p6359x8_9 p6359x9_10
private theorem p6359x7_10 : Sum (page 6359) 224 70 169027 := join (a:=224) (n:=32) (m:=38) (z:=76033) (w:=92994) p6359x7_8 p6359x8_10
private theorem p6359x5_10 : Sum (page 6359) 160 134 105167 := join (a:=160) (n:=64) (m:=70) (z:=(-63860)) (w:=169027) p6359x5_7 p6359x7_10
private theorem p6359x0_10 : Sum (page 6359) 0 294 105676 := join (a:=0) (n:=160) (m:=134) (z:=509) (w:=105167) p6359x0_5 p6359x5_10
private theorem r6359 : Mixed 6359 6360 := rect_one (certify (K:=522) (blocks:=294) (s:=(-2319)) (t:=105676) (by decide +kernel) s6359x0_3 p6359x0_10 (by decide +kernel))
private theorem g6359 : Mixed 6360 6361 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s6361x0_1 : Sum (candidate 6361) 1 192 (-2525) := checked (by decide +kernel)
private theorem s6361x1_2 : Sum (candidate 6361) 193 192 4312 := checked (by decide +kernel)
private theorem s6361x2_3 : Sum (candidate 6361) 385 138 (-4051) := checked (by decide +kernel)
private theorem s6361x1_3 : Sum (candidate 6361) 193 330 261 := join (a:=193) (n:=192) (m:=138) (z:=4312) (w:=(-4051)) s6361x1_2 s6361x2_3
private theorem s6361x0_3 : Sum (candidate 6361) 1 522 (-2264) := join (a:=1) (n:=192) (m:=330) (z:=(-2525)) (w:=261) s6361x0_1 s6361x1_3
private theorem p6361x0_1 : Sum (page 6361) 0 32 144829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6361x1_2 : Sum (page 6361) 32 32 (-116761) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6361x0_2 : Sum (page 6361) 0 64 28068 := join (a:=0) (n:=32) (m:=32) (z:=144829) (w:=(-116761)) p6361x0_1 p6361x1_2
private theorem p6361x2_3 : Sum (page 6361) 64 32 (-149093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6361x3_4 : Sum (page 6361) 96 32 105785 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6361x4_5 : Sum (page 6361) 128 32 15734 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6361x3_5 : Sum (page 6361) 96 64 121519 := join (a:=96) (n:=32) (m:=32) (z:=105785) (w:=15734) p6361x3_4 p6361x4_5
private theorem p6361x2_5 : Sum (page 6361) 64 96 (-27574) := join (a:=64) (n:=32) (m:=64) (z:=(-149093)) (w:=121519) p6361x2_3 p6361x3_5
private theorem p6361x0_5 : Sum (page 6361) 0 160 494 := join (a:=0) (n:=64) (m:=96) (z:=28068) (w:=(-27574)) p6361x0_2 p6361x2_5
private theorem p6361x5_6 : Sum (page 6361) 160 32 5081 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6361x6_7 : Sum (page 6361) 192 32 (-68861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6361x5_7 : Sum (page 6361) 160 64 (-63780) := join (a:=160) (n:=32) (m:=32) (z:=5081) (w:=(-68861)) p6361x5_6 p6361x6_7
private theorem p6361x7_8 : Sum (page 6361) 224 32 75994 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6361x8_9 : Sum (page 6361) 256 32 61622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6361x9_10 : Sum (page 6361) 288 6 31291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6361x8_10 : Sum (page 6361) 256 38 92913 := join (a:=256) (n:=32) (m:=6) (z:=61622) (w:=31291) p6361x8_9 p6361x9_10
private theorem p6361x7_10 : Sum (page 6361) 224 70 168907 := join (a:=224) (n:=32) (m:=38) (z:=75994) (w:=92913) p6361x7_8 p6361x8_10
private theorem p6361x5_10 : Sum (page 6361) 160 134 105127 := join (a:=160) (n:=64) (m:=70) (z:=(-63780)) (w:=168907) p6361x5_7 p6361x7_10
private theorem p6361x0_10 : Sum (page 6361) 0 294 105621 := join (a:=0) (n:=160) (m:=134) (z:=494) (w:=105127) p6361x0_5 p6361x5_10
private theorem r6361 : Mixed 6361 6362 := rect_one (certify (K:=522) (blocks:=294) (s:=(-2264)) (t:=105621) (by decide +kernel) s6361x0_3 p6361x0_10 (by decide +kernel))
private theorem g6361 : Mixed 6362 6367 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s6367x0_1 : Sum (candidate 6367) 1 192 (-2423) := checked (by decide +kernel)
private theorem s6367x1_2 : Sum (candidate 6367) 193 192 4362 := checked (by decide +kernel)
private theorem s6367x2_3 : Sum (candidate 6367) 385 137 (-4296) := checked (by decide +kernel)
private theorem s6367x1_3 : Sum (candidate 6367) 193 329 66 := join (a:=193) (n:=192) (m:=137) (z:=4362) (w:=(-4296)) s6367x1_2 s6367x2_3
private theorem s6367x0_3 : Sum (candidate 6367) 1 521 (-2357) := join (a:=1) (n:=192) (m:=329) (z:=(-2423)) (w:=66) s6367x0_1 s6367x1_3
private theorem p6367x0_1 : Sum (page 6367) 0 32 144621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6367x1_2 : Sum (page 6367) 32 32 (-116571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6367x0_2 : Sum (page 6367) 0 64 28050 := join (a:=0) (n:=32) (m:=32) (z:=144621) (w:=(-116571)) p6367x0_1 p6367x1_2
private theorem p6367x2_3 : Sum (page 6367) 64 32 (-148969) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6367x3_4 : Sum (page 6367) 96 32 105601 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6367x4_5 : Sum (page 6367) 128 32 15717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6367x3_5 : Sum (page 6367) 96 64 121318 := join (a:=96) (n:=32) (m:=32) (z:=105601) (w:=15717) p6367x3_4 p6367x4_5
private theorem p6367x2_5 : Sum (page 6367) 64 96 (-27651) := join (a:=64) (n:=32) (m:=64) (z:=(-148969)) (w:=121318) p6367x2_3 p6367x3_5
private theorem p6367x0_5 : Sum (page 6367) 0 160 399 := join (a:=0) (n:=64) (m:=96) (z:=28050) (w:=(-27651)) p6367x0_2 p6367x2_5
private theorem p6367x5_6 : Sum (page 6367) 160 32 5077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6367x6_7 : Sum (page 6367) 192 32 (-68825) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6367x5_7 : Sum (page 6367) 160 64 (-63748) := join (a:=160) (n:=32) (m:=32) (z:=5077) (w:=(-68825)) p6367x5_6 p6367x6_7
private theorem p6367x7_8 : Sum (page 6367) 224 32 75920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6367x8_9 : Sum (page 6367) 256 32 61653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6367x9_10 : Sum (page 6367) 288 6 31292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6367x8_10 : Sum (page 6367) 256 38 92945 := join (a:=256) (n:=32) (m:=6) (z:=61653) (w:=31292) p6367x8_9 p6367x9_10
private theorem p6367x7_10 : Sum (page 6367) 224 70 168865 := join (a:=224) (n:=32) (m:=38) (z:=75920) (w:=92945) p6367x7_8 p6367x8_10
private theorem p6367x5_10 : Sum (page 6367) 160 134 105117 := join (a:=160) (n:=64) (m:=70) (z:=(-63748)) (w:=168865) p6367x5_7 p6367x7_10
private theorem p6367x0_10 : Sum (page 6367) 0 294 105516 := join (a:=0) (n:=160) (m:=134) (z:=399) (w:=105117) p6367x0_5 p6367x5_10
private theorem r6367 : Mixed 6367 6368 := rect_one (certify (K:=521) (blocks:=294) (s:=(-2357)) (t:=105516) (by decide +kernel) s6367x0_3 p6367x0_10 (by decide +kernel))
private theorem g6367 : Mixed 6368 6373 := from_sparse (skip_interval (n:=5) (w:=0x40b8080620) (by decide +kernel))
private theorem s6373x0_1 : Sum (candidate 6373) 1 192 (-2680) := checked (by decide +kernel)
private theorem s6373x1_2 : Sum (candidate 6373) 193 192 4577 := checked (by decide +kernel)
private theorem s6373x2_3 : Sum (candidate 6373) 385 137 (-4209) := checked (by decide +kernel)
private theorem s6373x1_3 : Sum (candidate 6373) 193 329 368 := join (a:=193) (n:=192) (m:=137) (z:=4577) (w:=(-4209)) s6373x1_2 s6373x2_3
private theorem s6373x0_3 : Sum (candidate 6373) 1 521 (-2312) := join (a:=1) (n:=192) (m:=329) (z:=(-2680)) (w:=368) s6373x0_1 s6373x1_3
private theorem p6373x0_1 : Sum (page 6373) 0 32 144636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6373x1_2 : Sum (page 6373) 32 32 (-116492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6373x0_2 : Sum (page 6373) 0 64 28144 := join (a:=0) (n:=32) (m:=32) (z:=144636) (w:=(-116492)) p6373x0_1 p6373x1_2
private theorem p6373x2_3 : Sum (page 6373) 64 32 (-148781) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6373x3_4 : Sum (page 6373) 96 32 105491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6373x4_5 : Sum (page 6373) 128 32 15665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6373x3_5 : Sum (page 6373) 96 64 121156 := join (a:=96) (n:=32) (m:=32) (z:=105491) (w:=15665) p6373x3_4 p6373x4_5
private theorem p6373x2_5 : Sum (page 6373) 64 96 (-27625) := join (a:=64) (n:=32) (m:=64) (z:=(-148781)) (w:=121156) p6373x2_3 p6373x3_5
private theorem p6373x0_5 : Sum (page 6373) 0 160 519 := join (a:=0) (n:=64) (m:=96) (z:=28144) (w:=(-27625)) p6373x0_2 p6373x2_5
private theorem p6373x5_6 : Sum (page 6373) 160 32 5047 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6373x6_7 : Sum (page 6373) 192 32 (-68639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6373x5_7 : Sum (page 6373) 160 64 (-63592) := join (a:=160) (n:=32) (m:=32) (z:=5047) (w:=(-68639)) p6373x5_6 p6373x6_7
private theorem p6373x7_8 : Sum (page 6373) 224 32 75818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6373x8_9 : Sum (page 6373) 256 32 61491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6373x9_10 : Sum (page 6373) 288 6 31235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6373x8_10 : Sum (page 6373) 256 38 92726 := join (a:=256) (n:=32) (m:=6) (z:=61491) (w:=31235) p6373x8_9 p6373x9_10
private theorem p6373x7_10 : Sum (page 6373) 224 70 168544 := join (a:=224) (n:=32) (m:=38) (z:=75818) (w:=92726) p6373x7_8 p6373x8_10
private theorem p6373x5_10 : Sum (page 6373) 160 134 104952 := join (a:=160) (n:=64) (m:=70) (z:=(-63592)) (w:=168544) p6373x5_7 p6373x7_10
private theorem p6373x0_10 : Sum (page 6373) 0 294 105471 := join (a:=0) (n:=160) (m:=134) (z:=519) (w:=104952) p6373x0_5 p6373x5_10
private theorem r6373 : Mixed 6373 6374 := rect_one (certify (K:=521) (blocks:=294) (s:=(-2312)) (t:=105471) (by decide +kernel) s6373x0_3 p6373x0_10 (by decide +kernel))
private theorem g6373 : Mixed 6374 6379 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s6379x0_1 : Sum (candidate 6379) 1 192 (-2481) := checked (by decide +kernel)
private theorem s6379x1_2 : Sum (candidate 6379) 193 192 4274 := checked (by decide +kernel)
private theorem s6379x2_3 : Sum (candidate 6379) 385 136 (-4362) := checked (by decide +kernel)
private theorem s6379x1_3 : Sum (candidate 6379) 193 328 (-88) := join (a:=193) (n:=192) (m:=136) (z:=4274) (w:=(-4362)) s6379x1_2 s6379x2_3
private theorem s6379x0_3 : Sum (candidate 6379) 1 520 (-2569) := join (a:=1) (n:=192) (m:=328) (z:=(-2481)) (w:=(-88)) s6379x0_1 s6379x1_3
private theorem p6379x0_1 : Sum (page 6379) 0 32 144419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6379x1_2 : Sum (page 6379) 32 32 (-116403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6379x0_2 : Sum (page 6379) 0 64 28016 := join (a:=0) (n:=32) (m:=32) (z:=144419) (w:=(-116403)) p6379x0_1 p6379x1_2
private theorem p6379x2_3 : Sum (page 6379) 64 32 (-148679) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6379x3_4 : Sum (page 6379) 96 32 105494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6379x4_5 : Sum (page 6379) 128 32 15621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6379x3_5 : Sum (page 6379) 96 64 121115 := join (a:=96) (n:=32) (m:=32) (z:=105494) (w:=15621) p6379x3_4 p6379x4_5
private theorem p6379x2_5 : Sum (page 6379) 64 96 (-27564) := join (a:=64) (n:=32) (m:=64) (z:=(-148679)) (w:=121115) p6379x2_3 p6379x3_5
private theorem p6379x0_5 : Sum (page 6379) 0 160 452 := join (a:=0) (n:=64) (m:=96) (z:=28016) (w:=(-27564)) p6379x0_2 p6379x2_5
private theorem p6379x5_6 : Sum (page 6379) 160 32 5144 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6379x6_7 : Sum (page 6379) 192 32 (-68661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6379x5_7 : Sum (page 6379) 160 64 (-63517) := join (a:=160) (n:=32) (m:=32) (z:=5144) (w:=(-68661)) p6379x5_6 p6379x6_7
private theorem p6379x7_8 : Sum (page 6379) 224 32 75796 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6379x8_9 : Sum (page 6379) 256 32 61565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6379x9_10 : Sum (page 6379) 288 6 31234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6379x8_10 : Sum (page 6379) 256 38 92799 := join (a:=256) (n:=32) (m:=6) (z:=61565) (w:=31234) p6379x8_9 p6379x9_10
private theorem p6379x7_10 : Sum (page 6379) 224 70 168595 := join (a:=224) (n:=32) (m:=38) (z:=75796) (w:=92799) p6379x7_8 p6379x8_10
private theorem p6379x5_10 : Sum (page 6379) 160 134 105078 := join (a:=160) (n:=64) (m:=70) (z:=(-63517)) (w:=168595) p6379x5_7 p6379x7_10
private theorem p6379x0_10 : Sum (page 6379) 0 294 105530 := join (a:=0) (n:=160) (m:=134) (z:=452) (w:=105078) p6379x0_5 p6379x5_10
private theorem r6379 : Mixed 6379 6380 := rect_one (certify (K:=520) (blocks:=294) (s:=(-2569)) (t:=105530) (by decide +kernel) s6379x0_3 p6379x0_10 (by decide +kernel))
private theorem g6379 : Mixed 6380 6389 := from_sparse (skip_interval (n:=9) (w:=0x4018080a10068081204) (by decide +kernel))
private theorem s6389x0_1 : Sum (candidate 6389) 1 192 (-2628) := checked (by decide +kernel)
private theorem s6389x1_2 : Sum (candidate 6389) 193 192 4553 := checked (by decide +kernel)
private theorem s6389x2_3 : Sum (candidate 6389) 385 135 (-4428) := checked (by decide +kernel)
private theorem s6389x1_3 : Sum (candidate 6389) 193 327 125 := join (a:=193) (n:=192) (m:=135) (z:=4553) (w:=(-4428)) s6389x1_2 s6389x2_3
private theorem s6389x0_3 : Sum (candidate 6389) 1 519 (-2503) := join (a:=1) (n:=192) (m:=327) (z:=(-2628)) (w:=125) s6389x0_1 s6389x1_3
private theorem p6389x0_1 : Sum (page 6389) 0 32 144198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6389x1_2 : Sum (page 6389) 32 32 (-116167) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6389x0_2 : Sum (page 6389) 0 64 28031 := join (a:=0) (n:=32) (m:=32) (z:=144198) (w:=(-116167)) p6389x0_1 p6389x1_2
private theorem p6389x2_3 : Sum (page 6389) 64 32 (-148452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6389x3_4 : Sum (page 6389) 96 32 105223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6389x4_5 : Sum (page 6389) 128 32 15622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6389x3_5 : Sum (page 6389) 96 64 120845 := join (a:=96) (n:=32) (m:=32) (z:=105223) (w:=15622) p6389x3_4 p6389x4_5
private theorem p6389x2_5 : Sum (page 6389) 64 96 (-27607) := join (a:=64) (n:=32) (m:=64) (z:=(-148452)) (w:=120845) p6389x2_3 p6389x3_5
private theorem p6389x0_5 : Sum (page 6389) 0 160 424 := join (a:=0) (n:=64) (m:=96) (z:=28031) (w:=(-27607)) p6389x0_2 p6389x2_5
private theorem p6389x5_6 : Sum (page 6389) 160 32 5056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6389x6_7 : Sum (page 6389) 192 32 (-68439) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6389x5_7 : Sum (page 6389) 160 64 (-63383) := join (a:=160) (n:=32) (m:=32) (z:=5056) (w:=(-68439)) p6389x5_6 p6389x6_7
private theorem p6389x7_8 : Sum (page 6389) 224 32 75648 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6389x8_9 : Sum (page 6389) 256 32 61421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6389x9_10 : Sum (page 6389) 288 6 31156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6389x8_10 : Sum (page 6389) 256 38 92577 := join (a:=256) (n:=32) (m:=6) (z:=61421) (w:=31156) p6389x8_9 p6389x9_10
private theorem p6389x7_10 : Sum (page 6389) 224 70 168225 := join (a:=224) (n:=32) (m:=38) (z:=75648) (w:=92577) p6389x7_8 p6389x8_10
private theorem p6389x5_10 : Sum (page 6389) 160 134 104842 := join (a:=160) (n:=64) (m:=70) (z:=(-63383)) (w:=168225) p6389x5_7 p6389x7_10
private theorem p6389x0_10 : Sum (page 6389) 0 294 105266 := join (a:=0) (n:=160) (m:=134) (z:=424) (w:=104842) p6389x0_5 p6389x5_10
private theorem r6389 : Mixed 6389 6390 := rect_one (certify (K:=519) (blocks:=294) (s:=(-2503)) (t:=105266) (by decide +kernel) s6389x0_3 p6389x0_10 (by decide +kernel))
private theorem g6389 : Mixed 6390 6397 := from_sparse (skip_interval (n:=7) (w:=0x100a02018200e02) (by decide +kernel))
private theorem s6397x0_1 : Sum (candidate 6397) 1 192 (-2453) := checked (by decide +kernel)
private theorem s6397x1_2 : Sum (candidate 6397) 193 192 4574 := checked (by decide +kernel)
private theorem s6397x2_3 : Sum (candidate 6397) 385 135 (-4291) := checked (by decide +kernel)
private theorem s6397x1_3 : Sum (candidate 6397) 193 327 283 := join (a:=193) (n:=192) (m:=135) (z:=4574) (w:=(-4291)) s6397x1_2 s6397x2_3
private theorem s6397x0_3 : Sum (candidate 6397) 1 519 (-2170) := join (a:=1) (n:=192) (m:=327) (z:=(-2453)) (w:=283) s6397x0_1 s6397x1_3
private theorem p6397x0_1 : Sum (page 6397) 0 32 143951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6397x1_2 : Sum (page 6397) 32 32 (-116020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6397x0_2 : Sum (page 6397) 0 64 27931 := join (a:=0) (n:=32) (m:=32) (z:=143951) (w:=(-116020)) p6397x0_1 p6397x1_2
private theorem p6397x2_3 : Sum (page 6397) 64 32 (-148321) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6397x3_4 : Sum (page 6397) 96 32 105133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6397x4_5 : Sum (page 6397) 128 32 15593 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6397x3_5 : Sum (page 6397) 96 64 120726 := join (a:=96) (n:=32) (m:=32) (z:=105133) (w:=15593) p6397x3_4 p6397x4_5
private theorem p6397x2_5 : Sum (page 6397) 64 96 (-27595) := join (a:=64) (n:=32) (m:=64) (z:=(-148321)) (w:=120726) p6397x2_3 p6397x3_5
private theorem p6397x0_5 : Sum (page 6397) 0 160 336 := join (a:=0) (n:=64) (m:=96) (z:=27931) (w:=(-27595)) p6397x0_2 p6397x2_5
private theorem p6397x5_6 : Sum (page 6397) 160 32 5027 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6397x6_7 : Sum (page 6397) 192 32 (-68416) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6397x5_7 : Sum (page 6397) 160 64 (-63389) := join (a:=160) (n:=32) (m:=32) (z:=5027) (w:=(-68416)) p6397x5_6 p6397x6_7
private theorem p6397x7_8 : Sum (page 6397) 224 32 75588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6397x8_9 : Sum (page 6397) 256 32 61258 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6397x9_10 : Sum (page 6397) 288 6 31140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6397x8_10 : Sum (page 6397) 256 38 92398 := join (a:=256) (n:=32) (m:=6) (z:=61258) (w:=31140) p6397x8_9 p6397x9_10
private theorem p6397x7_10 : Sum (page 6397) 224 70 167986 := join (a:=224) (n:=32) (m:=38) (z:=75588) (w:=92398) p6397x7_8 p6397x8_10
private theorem p6397x5_10 : Sum (page 6397) 160 134 104597 := join (a:=160) (n:=64) (m:=70) (z:=(-63389)) (w:=167986) p6397x5_7 p6397x7_10
private theorem p6397x0_10 : Sum (page 6397) 0 294 104933 := join (a:=0) (n:=160) (m:=134) (z:=336) (w:=104597) p6397x0_5 p6397x5_10
private theorem r6397 : Mixed 6397 6398 := rect_one (certify (K:=519) (blocks:=294) (s:=(-2170)) (t:=104933) (by decide +kernel) s6397x0_3 p6397x0_10 (by decide +kernel))
private theorem g6397 : Mixed 6398 6421 := from_sparse (skip_interval (n:=23) (w:=0x106202048400a021a8100602068205602018102602128649e02) (by decide +kernel))
private theorem s6421x0_1 : Sum (candidate 6421) 1 192 (-2526) := checked (by decide +kernel)
private theorem s6421x1_2 : Sum (candidate 6421) 193 192 4785 := checked (by decide +kernel)
private theorem s6421x2_3 : Sum (candidate 6421) 385 135 (-4009) := checked (by decide +kernel)
private theorem s6421x1_3 : Sum (candidate 6421) 193 327 776 := join (a:=193) (n:=192) (m:=135) (z:=4785) (w:=(-4009)) s6421x1_2 s6421x2_3
private theorem s6421x0_3 : Sum (candidate 6421) 1 519 (-1750) := join (a:=1) (n:=192) (m:=327) (z:=(-2526)) (w:=776) s6421x0_1 s6421x1_3
private theorem p6421x0_1 : Sum (page 6421) 0 32 143416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6421x1_2 : Sum (page 6421) 32 32 (-115642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6421x0_2 : Sum (page 6421) 0 64 27774 := join (a:=0) (n:=32) (m:=32) (z:=143416) (w:=(-115642)) p6421x0_1 p6421x1_2
private theorem p6421x2_3 : Sum (page 6421) 64 32 (-147623) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6421x3_4 : Sum (page 6421) 96 32 104737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6421x4_5 : Sum (page 6421) 128 32 15595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6421x3_5 : Sum (page 6421) 96 64 120332 := join (a:=96) (n:=32) (m:=32) (z:=104737) (w:=15595) p6421x3_4 p6421x4_5
private theorem p6421x2_5 : Sum (page 6421) 64 96 (-27291) := join (a:=64) (n:=32) (m:=64) (z:=(-147623)) (w:=120332) p6421x2_3 p6421x3_5
private theorem p6421x0_5 : Sum (page 6421) 0 160 483 := join (a:=0) (n:=64) (m:=96) (z:=27774) (w:=(-27291)) p6421x0_2 p6421x2_5
private theorem p6421x5_6 : Sum (page 6421) 160 32 4988 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6421x6_7 : Sum (page 6421) 192 32 (-68189) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6421x5_7 : Sum (page 6421) 160 64 (-63201) := join (a:=160) (n:=32) (m:=32) (z:=4988) (w:=(-68189)) p6421x5_6 p6421x6_7
private theorem p6421x7_8 : Sum (page 6421) 224 32 75289 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6421x8_9 : Sum (page 6421) 256 32 60999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6421x9_10 : Sum (page 6421) 288 5 43399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6421x8_10 : Sum (page 6421) 256 37 104398 := join (a:=256) (n:=32) (m:=5) (z:=60999) (w:=43399) p6421x8_9 p6421x9_10
private theorem p6421x7_10 : Sum (page 6421) 224 69 179687 := join (a:=224) (n:=32) (m:=37) (z:=75289) (w:=104398) p6421x7_8 p6421x8_10
private theorem p6421x5_10 : Sum (page 6421) 160 133 116486 := join (a:=160) (n:=64) (m:=69) (z:=(-63201)) (w:=179687) p6421x5_7 p6421x7_10
private theorem p6421x0_10 : Sum (page 6421) 0 293 116969 := join (a:=0) (n:=160) (m:=133) (z:=483) (w:=116486) p6421x0_5 p6421x5_10
private theorem r6421 : Mixed 6421 6422 := rect_one (certify (K:=519) (blocks:=293) (s:=(-1750)) (t:=116969) (by decide +kernel) s6421x0_3 p6421x0_10 (by decide +kernel))
private theorem g6421 : Mixed 6422 6427 := from_sparse (skip_interval (n:=5) (w:=0x20c8200602) (by decide +kernel))
private theorem s6427x0_1 : Sum (candidate 6427) 1 192 (-2331) := checked (by decide +kernel)
private theorem s6427x1_2 : Sum (candidate 6427) 193 192 4430 := checked (by decide +kernel)
private theorem s6427x2_3 : Sum (candidate 6427) 385 134 (-4043) := checked (by decide +kernel)
private theorem s6427x1_3 : Sum (candidate 6427) 193 326 387 := join (a:=193) (n:=192) (m:=134) (z:=4430) (w:=(-4043)) s6427x1_2 s6427x2_3
private theorem s6427x0_3 : Sum (candidate 6427) 1 518 (-1944) := join (a:=1) (n:=192) (m:=326) (z:=(-2331)) (w:=387) s6427x0_1 s6427x1_3
private theorem p6427x0_1 : Sum (page 6427) 0 32 143335 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6427x1_2 : Sum (page 6427) 32 32 (-115462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6427x0_2 : Sum (page 6427) 0 64 27873 := join (a:=0) (n:=32) (m:=32) (z:=143335) (w:=(-115462)) p6427x0_1 p6427x1_2
private theorem p6427x2_3 : Sum (page 6427) 64 32 (-147613) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6427x3_4 : Sum (page 6427) 96 32 104659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6427x4_5 : Sum (page 6427) 128 32 15538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6427x3_5 : Sum (page 6427) 96 64 120197 := join (a:=96) (n:=32) (m:=32) (z:=104659) (w:=15538) p6427x3_4 p6427x4_5
private theorem p6427x2_5 : Sum (page 6427) 64 96 (-27416) := join (a:=64) (n:=32) (m:=64) (z:=(-147613)) (w:=120197) p6427x2_3 p6427x3_5
private theorem p6427x0_5 : Sum (page 6427) 0 160 457 := join (a:=0) (n:=64) (m:=96) (z:=27873) (w:=(-27416)) p6427x0_2 p6427x2_5
private theorem p6427x5_6 : Sum (page 6427) 160 32 4995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6427x6_7 : Sum (page 6427) 192 32 (-68204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6427x5_7 : Sum (page 6427) 160 64 (-63209) := join (a:=160) (n:=32) (m:=32) (z:=4995) (w:=(-68204)) p6427x5_6 p6427x6_7
private theorem p6427x7_8 : Sum (page 6427) 224 32 75215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6427x8_9 : Sum (page 6427) 256 32 61102 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6427x9_10 : Sum (page 6427) 288 5 43376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6427x8_10 : Sum (page 6427) 256 37 104478 := join (a:=256) (n:=32) (m:=5) (z:=61102) (w:=43376) p6427x8_9 p6427x9_10
private theorem p6427x7_10 : Sum (page 6427) 224 69 179693 := join (a:=224) (n:=32) (m:=37) (z:=75215) (w:=104478) p6427x7_8 p6427x8_10
private theorem p6427x5_10 : Sum (page 6427) 160 133 116484 := join (a:=160) (n:=64) (m:=69) (z:=(-63209)) (w:=179693) p6427x5_7 p6427x7_10
private theorem p6427x0_10 : Sum (page 6427) 0 293 116941 := join (a:=0) (n:=160) (m:=133) (z:=457) (w:=116484) p6427x0_5 p6427x5_10
private theorem r6427 : Mixed 6427 6428 := rect_one (certify (K:=518) (blocks:=293) (s:=(-1944)) (t:=116941) (by decide +kernel) s6427x0_3 p6427x0_10 (by decide +kernel))
private theorem g6427 : Mixed 6428 6449 := from_sparse (skip_interval (n:=21) (w:=0x10018080a04088080608178085204048080e201d8080604) (by decide +kernel))
private theorem s6449x0_1 : Sum (candidate 6449) 1 192 (-2639) := checked (by decide +kernel)
private theorem s6449x1_2 : Sum (candidate 6449) 193 192 4761 := checked (by decide +kernel)
private theorem s6449x2_3 : Sum (candidate 6449) 385 134 (-3759) := checked (by decide +kernel)
private theorem s6449x1_3 : Sum (candidate 6449) 193 326 1002 := join (a:=193) (n:=192) (m:=134) (z:=4761) (w:=(-3759)) s6449x1_2 s6449x2_3
private theorem s6449x0_3 : Sum (candidate 6449) 1 518 (-1637) := join (a:=1) (n:=192) (m:=326) (z:=(-2639)) (w:=1002) s6449x0_1 s6449x1_3
private theorem p6449x0_1 : Sum (page 6449) 0 32 142877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6449x1_2 : Sum (page 6449) 32 32 (-115183) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6449x0_2 : Sum (page 6449) 0 64 27694 := join (a:=0) (n:=32) (m:=32) (z:=142877) (w:=(-115183)) p6449x0_1 p6449x1_2
private theorem p6449x2_3 : Sum (page 6449) 64 32 (-147038) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6449x3_4 : Sum (page 6449) 96 32 104302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6449x4_5 : Sum (page 6449) 128 32 15502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6449x3_5 : Sum (page 6449) 96 64 119804 := join (a:=96) (n:=32) (m:=32) (z:=104302) (w:=15502) p6449x3_4 p6449x4_5
private theorem p6449x2_5 : Sum (page 6449) 64 96 (-27234) := join (a:=64) (n:=32) (m:=64) (z:=(-147038)) (w:=119804) p6449x2_3 p6449x3_5
private theorem p6449x0_5 : Sum (page 6449) 0 160 460 := join (a:=0) (n:=64) (m:=96) (z:=27694) (w:=(-27234)) p6449x0_2 p6449x2_5
private theorem p6449x5_6 : Sum (page 6449) 160 32 5011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6449x6_7 : Sum (page 6449) 192 32 (-67882) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6449x5_7 : Sum (page 6449) 160 64 (-62871) := join (a:=160) (n:=32) (m:=32) (z:=5011) (w:=(-67882)) p6449x5_6 p6449x6_7
private theorem p6449x7_8 : Sum (page 6449) 224 32 74914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6449x8_9 : Sum (page 6449) 256 32 60920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6449x9_10 : Sum (page 6449) 288 4 42693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6449x8_10 : Sum (page 6449) 256 36 103613 := join (a:=256) (n:=32) (m:=4) (z:=60920) (w:=42693) p6449x8_9 p6449x9_10
private theorem p6449x7_10 : Sum (page 6449) 224 68 178527 := join (a:=224) (n:=32) (m:=36) (z:=74914) (w:=103613) p6449x7_8 p6449x8_10
private theorem p6449x5_10 : Sum (page 6449) 160 132 115656 := join (a:=160) (n:=64) (m:=68) (z:=(-62871)) (w:=178527) p6449x5_7 p6449x7_10
private theorem p6449x0_10 : Sum (page 6449) 0 292 116116 := join (a:=0) (n:=160) (m:=132) (z:=460) (w:=115656) p6449x0_5 p6449x5_10
private theorem r6449 : Mixed 6449 6450 := rect_one (certify (K:=518) (blocks:=292) (s:=(-1637)) (t:=116116) (by decide +kernel) s6449x0_3 p6449x0_10 (by decide +kernel))
private theorem g6449 : Mixed 6450 6451 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s6451x0_1 : Sum (candidate 6451) 1 192 (-2410) := checked (by decide +kernel)
private theorem s6451x1_2 : Sum (candidate 6451) 193 192 4632 := checked (by decide +kernel)
private theorem s6451x2_3 : Sum (candidate 6451) 385 134 (-3700) := checked (by decide +kernel)
private theorem s6451x1_3 : Sum (candidate 6451) 193 326 932 := join (a:=193) (n:=192) (m:=134) (z:=4632) (w:=(-3700)) s6451x1_2 s6451x2_3
private theorem s6451x0_3 : Sum (candidate 6451) 1 518 (-1478) := join (a:=1) (n:=192) (m:=326) (z:=(-2410)) (w:=932) s6451x0_1 s6451x1_3
private theorem p6451x0_1 : Sum (page 6451) 0 32 142809 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6451x1_2 : Sum (page 6451) 32 32 (-115096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6451x0_2 : Sum (page 6451) 0 64 27713 := join (a:=0) (n:=32) (m:=32) (z:=142809) (w:=(-115096)) p6451x0_1 p6451x1_2
private theorem p6451x2_3 : Sum (page 6451) 64 32 (-147044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6451x3_4 : Sum (page 6451) 96 32 104243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6451x4_5 : Sum (page 6451) 128 32 15505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6451x3_5 : Sum (page 6451) 96 64 119748 := join (a:=96) (n:=32) (m:=32) (z:=104243) (w:=15505) p6451x3_4 p6451x4_5
private theorem p6451x2_5 : Sum (page 6451) 64 96 (-27296) := join (a:=64) (n:=32) (m:=64) (z:=(-147044)) (w:=119748) p6451x2_3 p6451x3_5
private theorem p6451x0_5 : Sum (page 6451) 0 160 417 := join (a:=0) (n:=64) (m:=96) (z:=27713) (w:=(-27296)) p6451x0_2 p6451x2_5
private theorem p6451x5_6 : Sum (page 6451) 160 32 5025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6451x6_7 : Sum (page 6451) 192 32 (-67936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6451x5_7 : Sum (page 6451) 160 64 (-62911) := join (a:=160) (n:=32) (m:=32) (z:=5025) (w:=(-67936)) p6451x5_6 p6451x6_7
private theorem p6451x7_8 : Sum (page 6451) 224 32 74895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6451x8_9 : Sum (page 6451) 256 32 60861 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6451x9_10 : Sum (page 6451) 288 4 42695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6451x8_10 : Sum (page 6451) 256 36 103556 := join (a:=256) (n:=32) (m:=4) (z:=60861) (w:=42695) p6451x8_9 p6451x9_10
private theorem p6451x7_10 : Sum (page 6451) 224 68 178451 := join (a:=224) (n:=32) (m:=36) (z:=74895) (w:=103556) p6451x7_8 p6451x8_10
private theorem p6451x5_10 : Sum (page 6451) 160 132 115540 := join (a:=160) (n:=64) (m:=68) (z:=(-62911)) (w:=178451) p6451x5_7 p6451x7_10
private theorem p6451x0_10 : Sum (page 6451) 0 292 115957 := join (a:=0) (n:=160) (m:=132) (z:=417) (w:=115540) p6451x0_5 p6451x5_10
private theorem r6451 : Mixed 6451 6452 := rect_one (certify (K:=518) (blocks:=292) (s:=(-1478)) (t:=115957) (by decide +kernel) s6451x0_3 p6451x0_10 (by decide +kernel))
private theorem g6451 : Mixed 6452 6469 := from_sparse (skip_interval (n:=17) (w:=0x40e80806400b8080e04018081608028083604) (by decide +kernel))
private theorem s6469x0_1 : Sum (candidate 6469) 1 192 (-2555) := checked (by decide +kernel)
private theorem s6469x1_2 : Sum (candidate 6469) 193 192 4869 := checked (by decide +kernel)
private theorem s6469x2_3 : Sum (candidate 6469) 385 132 (-3957) := checked (by decide +kernel)
private theorem s6469x1_3 : Sum (candidate 6469) 193 324 912 := join (a:=193) (n:=192) (m:=132) (z:=4869) (w:=(-3957)) s6469x1_2 s6469x2_3
private theorem s6469x0_3 : Sum (candidate 6469) 1 516 (-1643) := join (a:=1) (n:=192) (m:=324) (z:=(-2555)) (w:=912) s6469x0_1 s6469x1_3
private theorem p6469x0_1 : Sum (page 6469) 0 32 142434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6469x1_2 : Sum (page 6469) 32 32 (-114782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6469x0_2 : Sum (page 6469) 0 64 27652 := join (a:=0) (n:=32) (m:=32) (z:=142434) (w:=(-114782)) p6469x0_1 p6469x1_2
private theorem p6469x2_3 : Sum (page 6469) 64 32 (-146583) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6469x3_4 : Sum (page 6469) 96 32 104017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6469x4_5 : Sum (page 6469) 128 32 15479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6469x3_5 : Sum (page 6469) 96 64 119496 := join (a:=96) (n:=32) (m:=32) (z:=104017) (w:=15479) p6469x3_4 p6469x4_5
private theorem p6469x2_5 : Sum (page 6469) 64 96 (-27087) := join (a:=64) (n:=32) (m:=64) (z:=(-146583)) (w:=119496) p6469x2_3 p6469x3_5
private theorem p6469x0_5 : Sum (page 6469) 0 160 565 := join (a:=0) (n:=64) (m:=96) (z:=27652) (w:=(-27087)) p6469x0_2 p6469x2_5
private theorem p6469x5_6 : Sum (page 6469) 160 32 4978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6469x6_7 : Sum (page 6469) 192 32 (-67721) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6469x5_7 : Sum (page 6469) 160 64 (-62743) := join (a:=160) (n:=32) (m:=32) (z:=4978) (w:=(-67721)) p6469x5_6 p6469x6_7
private theorem p6469x7_8 : Sum (page 6469) 224 32 74703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6469x8_9 : Sum (page 6469) 256 32 60579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6469x9_10 : Sum (page 6469) 288 4 42576 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6469x8_10 : Sum (page 6469) 256 36 103155 := join (a:=256) (n:=32) (m:=4) (z:=60579) (w:=42576) p6469x8_9 p6469x9_10
private theorem p6469x7_10 : Sum (page 6469) 224 68 177858 := join (a:=224) (n:=32) (m:=36) (z:=74703) (w:=103155) p6469x7_8 p6469x8_10
private theorem p6469x5_10 : Sum (page 6469) 160 132 115115 := join (a:=160) (n:=64) (m:=68) (z:=(-62743)) (w:=177858) p6469x5_7 p6469x7_10
private theorem p6469x0_10 : Sum (page 6469) 0 292 115680 := join (a:=0) (n:=160) (m:=132) (z:=565) (w:=115115) p6469x0_5 p6469x5_10
private theorem r6469 : Mixed 6469 6470 := rect_one (certify (K:=516) (blocks:=292) (s:=(-1643)) (t:=115680) (by decide +kernel) s6469x0_3 p6469x0_10 (by decide +kernel))
private theorem g6469 : Mixed 6470 6473 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s6473x0_1 : Sum (candidate 6473) 1 192 (-2958) := checked (by decide +kernel)
private theorem s6473x1_2 : Sum (candidate 6473) 193 192 5018 := checked (by decide +kernel)
private theorem s6473x2_3 : Sum (candidate 6473) 385 132 (-3818) := checked (by decide +kernel)
private theorem s6473x1_3 : Sum (candidate 6473) 193 324 1200 := join (a:=193) (n:=192) (m:=132) (z:=5018) (w:=(-3818)) s6473x1_2 s6473x2_3
private theorem s6473x0_3 : Sum (candidate 6473) 1 516 (-1758) := join (a:=1) (n:=192) (m:=324) (z:=(-2958)) (w:=1200) s6473x0_1 s6473x1_3
private theorem p6473x0_1 : Sum (page 6473) 0 32 142287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6473x1_2 : Sum (page 6473) 32 32 (-114622) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6473x0_2 : Sum (page 6473) 0 64 27665 := join (a:=0) (n:=32) (m:=32) (z:=142287) (w:=(-114622)) p6473x0_1 p6473x1_2
private theorem p6473x2_3 : Sum (page 6473) 64 32 (-146447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6473x3_4 : Sum (page 6473) 96 32 104007 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6473x4_5 : Sum (page 6473) 128 32 15370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6473x3_5 : Sum (page 6473) 96 64 119377 := join (a:=96) (n:=32) (m:=32) (z:=104007) (w:=15370) p6473x3_4 p6473x4_5
private theorem p6473x2_5 : Sum (page 6473) 64 96 (-27070) := join (a:=64) (n:=32) (m:=64) (z:=(-146447)) (w:=119377) p6473x2_3 p6473x3_5
private theorem p6473x0_5 : Sum (page 6473) 0 160 595 := join (a:=0) (n:=64) (m:=96) (z:=27665) (w:=(-27070)) p6473x0_2 p6473x2_5
private theorem p6473x5_6 : Sum (page 6473) 160 32 4983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6473x6_7 : Sum (page 6473) 192 32 (-67626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6473x5_7 : Sum (page 6473) 160 64 (-62643) := join (a:=160) (n:=32) (m:=32) (z:=4983) (w:=(-67626)) p6473x5_6 p6473x6_7
private theorem p6473x7_8 : Sum (page 6473) 224 32 74674 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6473x8_9 : Sum (page 6473) 256 32 60642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6473x9_10 : Sum (page 6473) 288 4 42527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6473x8_10 : Sum (page 6473) 256 36 103169 := join (a:=256) (n:=32) (m:=4) (z:=60642) (w:=42527) p6473x8_9 p6473x9_10
private theorem p6473x7_10 : Sum (page 6473) 224 68 177843 := join (a:=224) (n:=32) (m:=36) (z:=74674) (w:=103169) p6473x7_8 p6473x8_10
private theorem p6473x5_10 : Sum (page 6473) 160 132 115200 := join (a:=160) (n:=64) (m:=68) (z:=(-62643)) (w:=177843) p6473x5_7 p6473x7_10
private theorem p6473x0_10 : Sum (page 6473) 0 292 115795 := join (a:=0) (n:=160) (m:=132) (z:=595) (w:=115200) p6473x0_5 p6473x5_10
private theorem r6473 : Mixed 6473 6474 := rect_one (certify (K:=516) (blocks:=292) (s:=(-1758)) (t:=115795) (by decide +kernel) s6473x0_3 p6473x0_10 (by decide +kernel))
private theorem g6473 : Mixed 6474 6481 := from_sparse (skip_interval (n:=7) (w:=0x401602018103202) (by decide +kernel))
private theorem s6481x0_1 : Sum (candidate 6481) 1 192 (-2503) := checked (by decide +kernel)
private theorem s6481x1_2 : Sum (candidate 6481) 193 192 4814 := checked (by decide +kernel)
private theorem s6481x2_3 : Sum (candidate 6481) 385 132 (-3824) := checked (by decide +kernel)
private theorem s6481x1_3 : Sum (candidate 6481) 193 324 990 := join (a:=193) (n:=192) (m:=132) (z:=4814) (w:=(-3824)) s6481x1_2 s6481x2_3
private theorem s6481x0_3 : Sum (candidate 6481) 1 516 (-1513) := join (a:=1) (n:=192) (m:=324) (z:=(-2503)) (w:=990) s6481x0_1 s6481x1_3
private theorem p6481x0_1 : Sum (page 6481) 0 32 142146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6481x1_2 : Sum (page 6481) 32 32 (-114468) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6481x0_2 : Sum (page 6481) 0 64 27678 := join (a:=0) (n:=32) (m:=32) (z:=142146) (w:=(-114468)) p6481x0_1 p6481x1_2
private theorem p6481x2_3 : Sum (page 6481) 64 32 (-146388) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6481x3_4 : Sum (page 6481) 96 32 103789 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6481x4_5 : Sum (page 6481) 128 32 15468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6481x3_5 : Sum (page 6481) 96 64 119257 := join (a:=96) (n:=32) (m:=32) (z:=103789) (w:=15468) p6481x3_4 p6481x4_5
private theorem p6481x2_5 : Sum (page 6481) 64 96 (-27131) := join (a:=64) (n:=32) (m:=64) (z:=(-146388)) (w:=119257) p6481x2_3 p6481x3_5
private theorem p6481x0_5 : Sum (page 6481) 0 160 547 := join (a:=0) (n:=64) (m:=96) (z:=27678) (w:=(-27131)) p6481x0_2 p6481x2_5
private theorem p6481x5_6 : Sum (page 6481) 160 32 5025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6481x6_7 : Sum (page 6481) 192 32 (-67576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6481x5_7 : Sum (page 6481) 160 64 (-62551) := join (a:=160) (n:=32) (m:=32) (z:=5025) (w:=(-67576)) p6481x5_6 p6481x6_7
private theorem p6481x7_8 : Sum (page 6481) 224 32 74577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6481x8_9 : Sum (page 6481) 256 32 60497 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6481x9_10 : Sum (page 6481) 288 4 42480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6481x8_10 : Sum (page 6481) 256 36 102977 := join (a:=256) (n:=32) (m:=4) (z:=60497) (w:=42480) p6481x8_9 p6481x9_10
private theorem p6481x7_10 : Sum (page 6481) 224 68 177554 := join (a:=224) (n:=32) (m:=36) (z:=74577) (w:=102977) p6481x7_8 p6481x8_10
private theorem p6481x5_10 : Sum (page 6481) 160 132 115003 := join (a:=160) (n:=64) (m:=68) (z:=(-62551)) (w:=177554) p6481x5_7 p6481x7_10
private theorem p6481x0_10 : Sum (page 6481) 0 292 115550 := join (a:=0) (n:=160) (m:=132) (z:=547) (w:=115003) p6481x0_5 p6481x5_10
private theorem r6481 : Mixed 6481 6482 := rect_one (certify (K:=516) (blocks:=292) (s:=(-1513)) (t:=115550) (by decide +kernel) s6481x0_3 p6481x0_10 (by decide +kernel))
private theorem g6481 : Mixed 6482 6491 := from_sparse (skip_interval (n:=9) (w:=0x2048201a02028100602) (by decide +kernel))
private theorem s6491x0_1 : Sum (candidate 6491) 1 192 (-2655) := checked (by decide +kernel)
private theorem s6491x1_2 : Sum (candidate 6491) 193 192 5005 := checked (by decide +kernel)
private theorem s6491x2_3 : Sum (candidate 6491) 385 133 (-3242) := checked (by decide +kernel)
private theorem s6491x1_3 : Sum (candidate 6491) 193 325 1763 := join (a:=193) (n:=192) (m:=133) (z:=5005) (w:=(-3242)) s6491x1_2 s6491x2_3
private theorem s6491x0_3 : Sum (candidate 6491) 1 517 (-892) := join (a:=1) (n:=192) (m:=325) (z:=(-2655)) (w:=1763) s6491x0_1 s6491x1_3
private theorem p6491x0_1 : Sum (page 6491) 0 32 141966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6491x1_2 : Sum (page 6491) 32 32 (-114378) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6491x0_2 : Sum (page 6491) 0 64 27588 := join (a:=0) (n:=32) (m:=32) (z:=141966) (w:=(-114378)) p6491x0_1 p6491x1_2
private theorem p6491x2_3 : Sum (page 6491) 64 32 (-146101) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6491x3_4 : Sum (page 6491) 96 32 103628 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6491x4_5 : Sum (page 6491) 128 32 15340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6491x3_5 : Sum (page 6491) 96 64 118968 := join (a:=96) (n:=32) (m:=32) (z:=103628) (w:=15340) p6491x3_4 p6491x4_5
private theorem p6491x2_5 : Sum (page 6491) 64 96 (-27133) := join (a:=64) (n:=32) (m:=64) (z:=(-146101)) (w:=118968) p6491x2_3 p6491x3_5
private theorem p6491x0_5 : Sum (page 6491) 0 160 455 := join (a:=0) (n:=64) (m:=96) (z:=27588) (w:=(-27133)) p6491x0_2 p6491x2_5
private theorem p6491x5_6 : Sum (page 6491) 160 32 4915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6491x6_7 : Sum (page 6491) 192 32 (-67479) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6491x5_7 : Sum (page 6491) 160 64 (-62564) := join (a:=160) (n:=32) (m:=32) (z:=4915) (w:=(-67479)) p6491x5_6 p6491x6_7
private theorem p6491x7_8 : Sum (page 6491) 224 32 74424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6491x8_9 : Sum (page 6491) 256 32 60370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6491x9_10 : Sum (page 6491) 288 3 29023 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6491x8_10 : Sum (page 6491) 256 35 89393 := join (a:=256) (n:=32) (m:=3) (z:=60370) (w:=29023) p6491x8_9 p6491x9_10
private theorem p6491x7_10 : Sum (page 6491) 224 67 163817 := join (a:=224) (n:=32) (m:=35) (z:=74424) (w:=89393) p6491x7_8 p6491x8_10
private theorem p6491x5_10 : Sum (page 6491) 160 131 101253 := join (a:=160) (n:=64) (m:=67) (z:=(-62564)) (w:=163817) p6491x5_7 p6491x7_10
private theorem p6491x0_10 : Sum (page 6491) 0 291 101708 := join (a:=0) (n:=160) (m:=131) (z:=455) (w:=101253) p6491x0_5 p6491x5_10
private theorem r6491 : Mixed 6491 6492 := rect_one (certify (K:=517) (blocks:=291) (s:=(-892)) (t:=101708) (by decide +kernel) s6491x0_3 p6491x0_10 (by decide +kernel))
private theorem g6491 : Mixed 6492 6521 := from_sparse (skip_interval (n:=29) (w:=0x8018082604028080610088082e040d8080a08038080604218089220018085604) (by decide +kernel))
private theorem s6521x0_1 : Sum (candidate 6521) 1 192 (-2869) := checked (by decide +kernel)
private theorem s6521x1_2 : Sum (candidate 6521) 193 192 5070 := checked (by decide +kernel)
private theorem s6521x2_3 : Sum (candidate 6521) 385 130 (-3383) := checked (by decide +kernel)
private theorem s6521x1_3 : Sum (candidate 6521) 193 322 1687 := join (a:=193) (n:=192) (m:=130) (z:=5070) (w:=(-3383)) s6521x1_2 s6521x2_3
private theorem s6521x0_3 : Sum (candidate 6521) 1 514 (-1182) := join (a:=1) (n:=192) (m:=322) (z:=(-2869)) (w:=1687) s6521x0_1 s6521x1_3
private theorem p6521x0_1 : Sum (page 6521) 0 32 141272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6521x1_2 : Sum (page 6521) 32 32 (-113874) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6521x0_2 : Sum (page 6521) 0 64 27398 := join (a:=0) (n:=32) (m:=32) (z:=141272) (w:=(-113874)) p6521x0_1 p6521x1_2
private theorem p6521x2_3 : Sum (page 6521) 64 32 (-145441) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6521x3_4 : Sum (page 6521) 96 32 103134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6521x4_5 : Sum (page 6521) 128 32 15322 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6521x3_5 : Sum (page 6521) 96 64 118456 := join (a:=96) (n:=32) (m:=32) (z:=103134) (w:=15322) p6521x3_4 p6521x4_5
private theorem p6521x2_5 : Sum (page 6521) 64 96 (-26985) := join (a:=64) (n:=32) (m:=64) (z:=(-145441)) (w:=118456) p6521x2_3 p6521x3_5
private theorem p6521x0_5 : Sum (page 6521) 0 160 413 := join (a:=0) (n:=64) (m:=96) (z:=27398) (w:=(-26985)) p6521x0_2 p6521x2_5
private theorem p6521x5_6 : Sum (page 6521) 160 32 5000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6521x6_7 : Sum (page 6521) 192 32 (-67141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6521x5_7 : Sum (page 6521) 160 64 (-62141) := join (a:=160) (n:=32) (m:=32) (z:=5000) (w:=(-67141)) p6521x5_6 p6521x6_7
private theorem p6521x7_8 : Sum (page 6521) 224 32 74098 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6521x8_9 : Sum (page 6521) 256 32 60154 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6521x9_10 : Sum (page 6521) 288 3 28889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6521x8_10 : Sum (page 6521) 256 35 89043 := join (a:=256) (n:=32) (m:=3) (z:=60154) (w:=28889) p6521x8_9 p6521x9_10
private theorem p6521x7_10 : Sum (page 6521) 224 67 163141 := join (a:=224) (n:=32) (m:=35) (z:=74098) (w:=89043) p6521x7_8 p6521x8_10
private theorem p6521x5_10 : Sum (page 6521) 160 131 101000 := join (a:=160) (n:=64) (m:=67) (z:=(-62141)) (w:=163141) p6521x5_7 p6521x7_10
private theorem p6521x0_10 : Sum (page 6521) 0 291 101413 := join (a:=0) (n:=160) (m:=131) (z:=413) (w:=101000) p6521x0_5 p6521x5_10
private theorem r6521 : Mixed 6521 6522 := rect_one (certify (K:=514) (blocks:=291) (s:=(-1182)) (t:=101413) (by decide +kernel) s6521x0_3 p6521x0_10 (by decide +kernel))
private theorem g6521 : Mixed 6522 6529 := from_sparse (skip_interval (n:=7) (w:=0xcc7a02048101602) (by decide +kernel))
private theorem s6529x0_1 : Sum (candidate 6529) 1 192 (-2744) := checked (by decide +kernel)
private theorem s6529x1_2 : Sum (candidate 6529) 193 192 4884 := checked (by decide +kernel)
private theorem s6529x2_3 : Sum (candidate 6529) 385 129 (-3528) := checked (by decide +kernel)
private theorem s6529x1_3 : Sum (candidate 6529) 193 321 1356 := join (a:=193) (n:=192) (m:=129) (z:=4884) (w:=(-3528)) s6529x1_2 s6529x2_3
private theorem s6529x0_3 : Sum (candidate 6529) 1 513 (-1388) := join (a:=1) (n:=192) (m:=321) (z:=(-2744)) (w:=1356) s6529x0_1 s6529x1_3
private theorem p6529x0_1 : Sum (page 6529) 0 32 141075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6529x1_2 : Sum (page 6529) 32 32 (-113726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6529x0_2 : Sum (page 6529) 0 64 27349 := join (a:=0) (n:=32) (m:=32) (z:=141075) (w:=(-113726)) p6529x0_1 p6529x1_2
private theorem p6529x2_3 : Sum (page 6529) 64 32 (-145270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6529x3_4 : Sum (page 6529) 96 32 103021 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6529x4_5 : Sum (page 6529) 128 32 15274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6529x3_5 : Sum (page 6529) 96 64 118295 := join (a:=96) (n:=32) (m:=32) (z:=103021) (w:=15274) p6529x3_4 p6529x4_5
private theorem p6529x2_5 : Sum (page 6529) 64 96 (-26975) := join (a:=64) (n:=32) (m:=64) (z:=(-145270)) (w:=118295) p6529x2_3 p6529x3_5
private theorem p6529x0_5 : Sum (page 6529) 0 160 374 := join (a:=0) (n:=64) (m:=96) (z:=27349) (w:=(-26975)) p6529x0_2 p6529x2_5
private theorem p6529x5_6 : Sum (page 6529) 160 32 5000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6529x6_7 : Sum (page 6529) 192 32 (-67043) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6529x5_7 : Sum (page 6529) 160 64 (-62043) := join (a:=160) (n:=32) (m:=32) (z:=5000) (w:=(-67043)) p6529x5_6 p6529x6_7
private theorem p6529x7_8 : Sum (page 6529) 224 32 74119 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6529x8_9 : Sum (page 6529) 256 32 60109 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6529x9_10 : Sum (page 6529) 288 3 28865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6529x8_10 : Sum (page 6529) 256 35 88974 := join (a:=256) (n:=32) (m:=3) (z:=60109) (w:=28865) p6529x8_9 p6529x9_10
private theorem p6529x7_10 : Sum (page 6529) 224 67 163093 := join (a:=224) (n:=32) (m:=35) (z:=74119) (w:=88974) p6529x7_8 p6529x8_10
private theorem p6529x5_10 : Sum (page 6529) 160 131 101050 := join (a:=160) (n:=64) (m:=67) (z:=(-62043)) (w:=163093) p6529x5_7 p6529x7_10
private theorem p6529x0_10 : Sum (page 6529) 0 291 101424 := join (a:=0) (n:=160) (m:=131) (z:=374) (w:=101050) p6529x0_5 p6529x5_10
private theorem r6529 : Mixed 6529 6530 := rect_one (certify (K:=513) (blocks:=291) (s:=(-1388)) (t:=101424) (by decide +kernel) s6529x0_3 p6529x0_10 (by decide +kernel))
private theorem g6529 : Mixed 6530 6547 := from_sparse (skip_interval (n:=17) (w:=0x20284012020f8101a02018200a02178100602) (by decide +kernel))
private theorem s6547x0_1 : Sum (candidate 6547) 1 192 (-2770) := checked (by decide +kernel)
private theorem s6547x1_2 : Sum (candidate 6547) 193 192 5068 := checked (by decide +kernel)
private theorem s6547x2_3 : Sum (candidate 6547) 385 130 (-3033) := checked (by decide +kernel)
private theorem s6547x1_3 : Sum (candidate 6547) 193 322 2035 := join (a:=193) (n:=192) (m:=130) (z:=5068) (w:=(-3033)) s6547x1_2 s6547x2_3
private theorem s6547x0_3 : Sum (candidate 6547) 1 514 (-735) := join (a:=1) (n:=192) (m:=322) (z:=(-2770)) (w:=2035) s6547x0_1 s6547x1_3
private theorem p6547x0_1 : Sum (page 6547) 0 32 140731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6547x1_2 : Sum (page 6547) 32 32 (-113359) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6547x0_2 : Sum (page 6547) 0 64 27372 := join (a:=0) (n:=32) (m:=32) (z:=140731) (w:=(-113359)) p6547x0_1 p6547x1_2
private theorem p6547x2_3 : Sum (page 6547) 64 32 (-144789) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6547x3_4 : Sum (page 6547) 96 32 102716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6547x4_5 : Sum (page 6547) 128 32 15179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6547x3_5 : Sum (page 6547) 96 64 117895 := join (a:=96) (n:=32) (m:=32) (z:=102716) (w:=15179) p6547x3_4 p6547x4_5
private theorem p6547x2_5 : Sum (page 6547) 64 96 (-26894) := join (a:=64) (n:=32) (m:=64) (z:=(-144789)) (w:=117895) p6547x2_3 p6547x3_5
private theorem p6547x0_5 : Sum (page 6547) 0 160 478 := join (a:=0) (n:=64) (m:=96) (z:=27372) (w:=(-26894)) p6547x0_2 p6547x2_5
private theorem p6547x5_6 : Sum (page 6547) 160 32 4872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6547x6_7 : Sum (page 6547) 192 32 (-66899) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6547x5_7 : Sum (page 6547) 160 64 (-62027) := join (a:=160) (n:=32) (m:=32) (z:=4872) (w:=(-66899)) p6547x5_6 p6547x6_7
private theorem p6547x7_8 : Sum (page 6547) 224 32 73822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6547x8_9 : Sum (page 6547) 256 32 59882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6547x9_10 : Sum (page 6547) 288 2 6195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6547x8_10 : Sum (page 6547) 256 34 66077 := join (a:=256) (n:=32) (m:=2) (z:=59882) (w:=6195) p6547x8_9 p6547x9_10
private theorem p6547x7_10 : Sum (page 6547) 224 66 139899 := join (a:=224) (n:=32) (m:=34) (z:=73822) (w:=66077) p6547x7_8 p6547x8_10
private theorem p6547x5_10 : Sum (page 6547) 160 130 77872 := join (a:=160) (n:=64) (m:=66) (z:=(-62027)) (w:=139899) p6547x5_7 p6547x7_10
private theorem p6547x0_10 : Sum (page 6547) 0 290 78350 := join (a:=0) (n:=160) (m:=130) (z:=478) (w:=77872) p6547x0_5 p6547x5_10
private theorem r6547 : Mixed 6547 6548 := rect_one (certify (K:=514) (blocks:=290) (s:=(-735)) (t:=78350) (by decide +kernel) s6547x0_3 p6547x0_10 (by decide +kernel))
private theorem g6547 : Mixed 6548 6551 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s6551x0_1 : Sum (candidate 6551) 1 192 (-2799) := checked (by decide +kernel)
private theorem s6551x1_2 : Sum (candidate 6551) 193 192 4858 := checked (by decide +kernel)
private theorem s6551x2_3 : Sum (candidate 6551) 385 130 (-3142) := checked (by decide +kernel)
private theorem s6551x1_3 : Sum (candidate 6551) 193 322 1716 := join (a:=193) (n:=192) (m:=130) (z:=4858) (w:=(-3142)) s6551x1_2 s6551x2_3
private theorem s6551x0_3 : Sum (candidate 6551) 1 514 (-1083) := join (a:=1) (n:=192) (m:=322) (z:=(-2799)) (w:=1716) s6551x0_1 s6551x1_3
private theorem p6551x0_1 : Sum (page 6551) 0 32 140564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6551x1_2 : Sum (page 6551) 32 32 (-113210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6551x0_2 : Sum (page 6551) 0 64 27354 := join (a:=0) (n:=32) (m:=32) (z:=140564) (w:=(-113210)) p6551x0_1 p6551x1_2
private theorem p6551x2_3 : Sum (page 6551) 64 32 (-144705) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6551x3_4 : Sum (page 6551) 96 32 102718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6551x4_5 : Sum (page 6551) 128 32 15269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6551x3_5 : Sum (page 6551) 96 64 117987 := join (a:=96) (n:=32) (m:=32) (z:=102718) (w:=15269) p6551x3_4 p6551x4_5
private theorem p6551x2_5 : Sum (page 6551) 64 96 (-26718) := join (a:=64) (n:=32) (m:=64) (z:=(-144705)) (w:=117987) p6551x2_3 p6551x3_5
private theorem p6551x0_5 : Sum (page 6551) 0 160 636 := join (a:=0) (n:=64) (m:=96) (z:=27354) (w:=(-26718)) p6551x0_2 p6551x2_5
private theorem p6551x5_6 : Sum (page 6551) 160 32 5067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6551x6_7 : Sum (page 6551) 192 32 (-66873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6551x5_7 : Sum (page 6551) 160 64 (-61806) := join (a:=160) (n:=32) (m:=32) (z:=5067) (w:=(-66873)) p6551x5_6 p6551x6_7
private theorem p6551x7_8 : Sum (page 6551) 224 32 73797 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6551x8_9 : Sum (page 6551) 256 32 59860 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6551x9_10 : Sum (page 6551) 288 2 6211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6551x8_10 : Sum (page 6551) 256 34 66071 := join (a:=256) (n:=32) (m:=2) (z:=59860) (w:=6211) p6551x8_9 p6551x9_10
private theorem p6551x7_10 : Sum (page 6551) 224 66 139868 := join (a:=224) (n:=32) (m:=34) (z:=73797) (w:=66071) p6551x7_8 p6551x8_10
private theorem p6551x5_10 : Sum (page 6551) 160 130 78062 := join (a:=160) (n:=64) (m:=66) (z:=(-61806)) (w:=139868) p6551x5_7 p6551x7_10
private theorem p6551x0_10 : Sum (page 6551) 0 290 78698 := join (a:=0) (n:=160) (m:=130) (z:=636) (w:=78062) p6551x0_5 p6551x5_10
private theorem r6551 : Mixed 6551 6552 := rect_one (certify (K:=514) (blocks:=290) (s:=(-1083)) (t:=78698) (by decide +kernel) s6551x0_3 p6551x0_10 (by decide +kernel))
private theorem g6551 : Mixed 6552 6553 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s6553x0_1 : Sum (candidate 6553) 1 192 (-2613) := checked (by decide +kernel)
private theorem s6553x1_2 : Sum (candidate 6553) 193 192 4983 := checked (by decide +kernel)
private theorem s6553x2_3 : Sum (candidate 6553) 385 129 (-3275) := checked (by decide +kernel)
private theorem s6553x1_3 : Sum (candidate 6553) 193 321 1708 := join (a:=193) (n:=192) (m:=129) (z:=4983) (w:=(-3275)) s6553x1_2 s6553x2_3
private theorem s6553x0_3 : Sum (candidate 6553) 1 513 (-905) := join (a:=1) (n:=192) (m:=321) (z:=(-2613)) (w:=1708) s6553x0_1 s6553x1_3
private theorem p6553x0_1 : Sum (page 6553) 0 32 140532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6553x1_2 : Sum (page 6553) 32 32 (-113242) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6553x0_2 : Sum (page 6553) 0 64 27290 := join (a:=0) (n:=32) (m:=32) (z:=140532) (w:=(-113242)) p6553x0_1 p6553x1_2
private theorem p6553x2_3 : Sum (page 6553) 64 32 (-144738) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6553x3_4 : Sum (page 6553) 96 32 102624 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6553x4_5 : Sum (page 6553) 128 32 15210 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6553x3_5 : Sum (page 6553) 96 64 117834 := join (a:=96) (n:=32) (m:=32) (z:=102624) (w:=15210) p6553x3_4 p6553x4_5
private theorem p6553x2_5 : Sum (page 6553) 64 96 (-26904) := join (a:=64) (n:=32) (m:=64) (z:=(-144738)) (w:=117834) p6553x2_3 p6553x3_5
private theorem p6553x0_5 : Sum (page 6553) 0 160 386 := join (a:=0) (n:=64) (m:=96) (z:=27290) (w:=(-26904)) p6553x0_2 p6553x2_5
private theorem p6553x5_6 : Sum (page 6553) 160 32 5003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6553x6_7 : Sum (page 6553) 192 32 (-66843) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6553x5_7 : Sum (page 6553) 160 64 (-61840) := join (a:=160) (n:=32) (m:=32) (z:=5003) (w:=(-66843)) p6553x5_6 p6553x6_7
private theorem p6553x7_8 : Sum (page 6553) 224 32 73759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6553x8_9 : Sum (page 6553) 256 32 59865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6553x9_10 : Sum (page 6553) 288 2 6199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6553x8_10 : Sum (page 6553) 256 34 66064 := join (a:=256) (n:=32) (m:=2) (z:=59865) (w:=6199) p6553x8_9 p6553x9_10
private theorem p6553x7_10 : Sum (page 6553) 224 66 139823 := join (a:=224) (n:=32) (m:=34) (z:=73759) (w:=66064) p6553x7_8 p6553x8_10
private theorem p6553x5_10 : Sum (page 6553) 160 130 77983 := join (a:=160) (n:=64) (m:=66) (z:=(-61840)) (w:=139823) p6553x5_7 p6553x7_10
private theorem p6553x0_10 : Sum (page 6553) 0 290 78369 := join (a:=0) (n:=160) (m:=130) (z:=386) (w:=77983) p6553x0_5 p6553x5_10
private theorem r6553 : Mixed 6553 6554 := rect_one (certify (K:=513) (blocks:=290) (s:=(-905)) (t:=78369) (by decide +kernel) s6553x0_3 p6553x0_10 (by decide +kernel))
private theorem g6553 : Mixed 6554 6561 := from_sparse (skip_interval (n:=7) (w:=0x800e02278100602) (by decide +kernel))
private theorem s6561x0_1 : Sum (candidate 6561) 1 192 (-2582) := checked (by decide +kernel)
private theorem s6561x1_2 : Sum (candidate 6561) 193 192 4829 := checked (by decide +kernel)
private theorem s6561x2_3 : Sum (candidate 6561) 385 129 (-2987) := checked (by decide +kernel)
private theorem s6561x1_3 : Sum (candidate 6561) 193 321 1842 := join (a:=193) (n:=192) (m:=129) (z:=4829) (w:=(-2987)) s6561x1_2 s6561x2_3
private theorem s6561x0_3 : Sum (candidate 6561) 1 513 (-740) := join (a:=1) (n:=192) (m:=321) (z:=(-2582)) (w:=1842) s6561x0_1 s6561x1_3
private theorem p6561x0_1 : Sum (page 6561) 0 32 140373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6561x1_2 : Sum (page 6561) 32 32 (-113140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6561x0_2 : Sum (page 6561) 0 64 27233 := join (a:=0) (n:=32) (m:=32) (z:=140373) (w:=(-113140)) p6561x0_1 p6561x1_2
private theorem p6561x2_3 : Sum (page 6561) 64 32 (-144584) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6561x3_4 : Sum (page 6561) 96 32 102547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6561x4_5 : Sum (page 6561) 128 32 15193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6561x3_5 : Sum (page 6561) 96 64 117740 := join (a:=96) (n:=32) (m:=32) (z:=102547) (w:=15193) p6561x3_4 p6561x4_5
private theorem p6561x2_5 : Sum (page 6561) 64 96 (-26844) := join (a:=64) (n:=32) (m:=64) (z:=(-144584)) (w:=117740) p6561x2_3 p6561x3_5
private theorem p6561x0_5 : Sum (page 6561) 0 160 389 := join (a:=0) (n:=64) (m:=96) (z:=27233) (w:=(-26844)) p6561x0_2 p6561x2_5
private theorem p6561x5_6 : Sum (page 6561) 160 32 4948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6561x6_7 : Sum (page 6561) 192 32 (-66776) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6561x5_7 : Sum (page 6561) 160 64 (-61828) := join (a:=160) (n:=32) (m:=32) (z:=4948) (w:=(-66776)) p6561x5_6 p6561x6_7
private theorem p6561x7_8 : Sum (page 6561) 224 32 73693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6561x8_9 : Sum (page 6561) 256 32 59766 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6561x9_10 : Sum (page 6561) 288 2 6184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6561x8_10 : Sum (page 6561) 256 34 65950 := join (a:=256) (n:=32) (m:=2) (z:=59766) (w:=6184) p6561x8_9 p6561x9_10
private theorem p6561x7_10 : Sum (page 6561) 224 66 139643 := join (a:=224) (n:=32) (m:=34) (z:=73693) (w:=65950) p6561x7_8 p6561x8_10
private theorem p6561x5_10 : Sum (page 6561) 160 130 77815 := join (a:=160) (n:=64) (m:=66) (z:=(-61828)) (w:=139643) p6561x5_7 p6561x7_10
private theorem p6561x0_10 : Sum (page 6561) 0 290 78204 := join (a:=0) (n:=160) (m:=130) (z:=389) (w:=77815) p6561x0_5 p6561x5_10
private theorem r6561 : Mixed 6561 6562 := rect_one (certify (K:=513) (blocks:=290) (s:=(-740)) (t:=78204) (by decide +kernel) s6561x0_3 p6561x0_10 (by decide +kernel))
private theorem g6561 : Mixed 6562 6563 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s6563x0_1 : Sum (candidate 6563) 1 192 (-2651) := checked (by decide +kernel)
private theorem s6563x1_2 : Sum (candidate 6563) 193 192 4849 := checked (by decide +kernel)
private theorem s6563x2_3 : Sum (candidate 6563) 385 129 (-2981) := checked (by decide +kernel)
private theorem s6563x1_3 : Sum (candidate 6563) 193 321 1868 := join (a:=193) (n:=192) (m:=129) (z:=4849) (w:=(-2981)) s6563x1_2 s6563x2_3
private theorem s6563x0_3 : Sum (candidate 6563) 1 513 (-783) := join (a:=1) (n:=192) (m:=321) (z:=(-2651)) (w:=1868) s6563x0_1 s6563x1_3
private theorem p6563x0_1 : Sum (page 6563) 0 32 140351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6563x1_2 : Sum (page 6563) 32 32 (-113120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6563x0_2 : Sum (page 6563) 0 64 27231 := join (a:=0) (n:=32) (m:=32) (z:=140351) (w:=(-113120)) p6563x0_1 p6563x1_2
private theorem p6563x2_3 : Sum (page 6563) 64 32 (-144456) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6563x3_4 : Sum (page 6563) 96 32 102496 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6563x4_5 : Sum (page 6563) 128 32 15237 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6563x3_5 : Sum (page 6563) 96 64 117733 := join (a:=96) (n:=32) (m:=32) (z:=102496) (w:=15237) p6563x3_4 p6563x4_5
private theorem p6563x2_5 : Sum (page 6563) 64 96 (-26723) := join (a:=64) (n:=32) (m:=64) (z:=(-144456)) (w:=117733) p6563x2_3 p6563x3_5
private theorem p6563x0_5 : Sum (page 6563) 0 160 508 := join (a:=0) (n:=64) (m:=96) (z:=27231) (w:=(-26723)) p6563x0_2 p6563x2_5
private theorem p6563x5_6 : Sum (page 6563) 160 32 4863 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6563x6_7 : Sum (page 6563) 192 32 (-66691) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6563x5_7 : Sum (page 6563) 160 64 (-61828) := join (a:=160) (n:=32) (m:=32) (z:=4863) (w:=(-66691)) p6563x5_6 p6563x6_7
private theorem p6563x7_8 : Sum (page 6563) 224 32 73639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6563x8_9 : Sum (page 6563) 256 32 59731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6563x9_10 : Sum (page 6563) 288 2 6197 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6563x8_10 : Sum (page 6563) 256 34 65928 := join (a:=256) (n:=32) (m:=2) (z:=59731) (w:=6197) p6563x8_9 p6563x9_10
private theorem p6563x7_10 : Sum (page 6563) 224 66 139567 := join (a:=224) (n:=32) (m:=34) (z:=73639) (w:=65928) p6563x7_8 p6563x8_10
private theorem p6563x5_10 : Sum (page 6563) 160 130 77739 := join (a:=160) (n:=64) (m:=66) (z:=(-61828)) (w:=139567) p6563x5_7 p6563x7_10
private theorem p6563x0_10 : Sum (page 6563) 0 290 78247 := join (a:=0) (n:=160) (m:=130) (z:=508) (w:=77739) p6563x0_5 p6563x5_10
private theorem r6563 : Mixed 6563 6564 := rect_one (certify (K:=513) (blocks:=290) (s:=(-783)) (t:=78247) (by decide +kernel) s6563x0_3 p6563x0_10 (by decide +kernel))
private theorem g6563 : Mixed 6564 6569 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s6569x0_1 : Sum (candidate 6569) 1 192 (-2699) := checked (by decide +kernel)
private theorem s6569x1_2 : Sum (candidate 6569) 193 192 5012 := checked (by decide +kernel)
private theorem s6569x2_3 : Sum (candidate 6569) 385 128 (-3125) := checked (by decide +kernel)
private theorem s6569x1_3 : Sum (candidate 6569) 193 320 1887 := join (a:=193) (n:=192) (m:=128) (z:=5012) (w:=(-3125)) s6569x1_2 s6569x2_3
private theorem s6569x0_3 : Sum (candidate 6569) 1 512 (-812) := join (a:=1) (n:=192) (m:=320) (z:=(-2699)) (w:=1887) s6569x0_1 s6569x1_3
private theorem p6569x0_1 : Sum (page 6569) 0 32 140236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6569x1_2 : Sum (page 6569) 32 32 (-112959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6569x0_2 : Sum (page 6569) 0 64 27277 := join (a:=0) (n:=32) (m:=32) (z:=140236) (w:=(-112959)) p6569x0_1 p6569x1_2
private theorem p6569x2_3 : Sum (page 6569) 64 32 (-144408) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6569x3_4 : Sum (page 6569) 96 32 102339 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6569x4_5 : Sum (page 6569) 128 32 15185 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6569x3_5 : Sum (page 6569) 96 64 117524 := join (a:=96) (n:=32) (m:=32) (z:=102339) (w:=15185) p6569x3_4 p6569x4_5
private theorem p6569x2_5 : Sum (page 6569) 64 96 (-26884) := join (a:=64) (n:=32) (m:=64) (z:=(-144408)) (w:=117524) p6569x2_3 p6569x3_5
private theorem p6569x0_5 : Sum (page 6569) 0 160 393 := join (a:=0) (n:=64) (m:=96) (z:=27277) (w:=(-26884)) p6569x0_2 p6569x2_5
private theorem p6569x5_6 : Sum (page 6569) 160 32 4948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6569x6_7 : Sum (page 6569) 192 32 (-66728) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6569x5_7 : Sum (page 6569) 160 64 (-61780) := join (a:=160) (n:=32) (m:=32) (z:=4948) (w:=(-66728)) p6569x5_6 p6569x6_7
private theorem p6569x7_8 : Sum (page 6569) 224 32 73606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6569x8_9 : Sum (page 6569) 256 32 59728 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6569x9_10 : Sum (page 6569) 288 2 6178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6569x8_10 : Sum (page 6569) 256 34 65906 := join (a:=256) (n:=32) (m:=2) (z:=59728) (w:=6178) p6569x8_9 p6569x9_10
private theorem p6569x7_10 : Sum (page 6569) 224 66 139512 := join (a:=224) (n:=32) (m:=34) (z:=73606) (w:=65906) p6569x7_8 p6569x8_10
private theorem p6569x5_10 : Sum (page 6569) 160 130 77732 := join (a:=160) (n:=64) (m:=66) (z:=(-61780)) (w:=139512) p6569x5_7 p6569x7_10
private theorem p6569x0_10 : Sum (page 6569) 0 290 78125 := join (a:=0) (n:=160) (m:=130) (z:=393) (w:=77732) p6569x0_5 p6569x5_10
private theorem r6569 : Mixed 6569 6570 := rect_one (certify (K:=512) (blocks:=290) (s:=(-812)) (t:=78125) (by decide +kernel) s6569x0_3 p6569x0_10 (by decide +kernel))
private theorem g6569 : Mixed 6570 6571 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s6571x0_1 : Sum (candidate 6571) 1 192 (-2669) := checked (by decide +kernel)
private theorem s6571x1_2 : Sum (candidate 6571) 193 192 4914 := checked (by decide +kernel)
private theorem s6571x2_3 : Sum (candidate 6571) 385 128 (-3186) := checked (by decide +kernel)
private theorem s6571x1_3 : Sum (candidate 6571) 193 320 1728 := join (a:=193) (n:=192) (m:=128) (z:=4914) (w:=(-3186)) s6571x1_2 s6571x2_3
private theorem s6571x0_3 : Sum (candidate 6571) 1 512 (-941) := join (a:=1) (n:=192) (m:=320) (z:=(-2669)) (w:=1728) s6571x0_1 s6571x1_3
private theorem p6571x0_1 : Sum (page 6571) 0 32 140156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6571x1_2 : Sum (page 6571) 32 32 (-112962) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6571x0_2 : Sum (page 6571) 0 64 27194 := join (a:=0) (n:=32) (m:=32) (z:=140156) (w:=(-112962)) p6571x0_1 p6571x1_2
private theorem p6571x2_3 : Sum (page 6571) 64 32 (-144233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6571x3_4 : Sum (page 6571) 96 32 102388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6571x4_5 : Sum (page 6571) 128 32 15316 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6571x3_5 : Sum (page 6571) 96 64 117704 := join (a:=96) (n:=32) (m:=32) (z:=102388) (w:=15316) p6571x3_4 p6571x4_5
private theorem p6571x2_5 : Sum (page 6571) 64 96 (-26529) := join (a:=64) (n:=32) (m:=64) (z:=(-144233)) (w:=117704) p6571x2_3 p6571x3_5
private theorem p6571x0_5 : Sum (page 6571) 0 160 665 := join (a:=0) (n:=64) (m:=96) (z:=27194) (w:=(-26529)) p6571x0_2 p6571x2_5
private theorem p6571x5_6 : Sum (page 6571) 160 32 4854 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6571x6_7 : Sum (page 6571) 192 32 (-66619) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6571x5_7 : Sum (page 6571) 160 64 (-61765) := join (a:=160) (n:=32) (m:=32) (z:=4854) (w:=(-66619)) p6571x5_6 p6571x6_7
private theorem p6571x7_8 : Sum (page 6571) 224 32 73562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6571x8_9 : Sum (page 6571) 256 32 59624 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6571x9_10 : Sum (page 6571) 288 2 6168 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6571x8_10 : Sum (page 6571) 256 34 65792 := join (a:=256) (n:=32) (m:=2) (z:=59624) (w:=6168) p6571x8_9 p6571x9_10
private theorem p6571x7_10 : Sum (page 6571) 224 66 139354 := join (a:=224) (n:=32) (m:=34) (z:=73562) (w:=65792) p6571x7_8 p6571x8_10
private theorem p6571x5_10 : Sum (page 6571) 160 130 77589 := join (a:=160) (n:=64) (m:=66) (z:=(-61765)) (w:=139354) p6571x5_7 p6571x7_10
private theorem p6571x0_10 : Sum (page 6571) 0 290 78254 := join (a:=0) (n:=160) (m:=130) (z:=665) (w:=77589) p6571x0_5 p6571x5_10
private theorem r6571 : Mixed 6571 6572 := rect_one (certify (K:=512) (blocks:=290) (s:=(-941)) (t:=78254) (by decide +kernel) s6571x0_3 p6571x0_10 (by decide +kernel))
private theorem g6571 : Mixed 6572 6577 := from_sparse (skip_interval (n:=5) (w:=0x100c8080604) (by decide +kernel))
private theorem s6577x0_1 : Sum (candidate 6577) 1 192 (-2857) := checked (by decide +kernel)
private theorem s6577x1_2 : Sum (candidate 6577) 193 192 4939 := checked (by decide +kernel)
private theorem s6577x2_3 : Sum (candidate 6577) 385 129 (-2742) := checked (by decide +kernel)
private theorem s6577x1_3 : Sum (candidate 6577) 193 321 2197 := join (a:=193) (n:=192) (m:=129) (z:=4939) (w:=(-2742)) s6577x1_2 s6577x2_3
private theorem s6577x0_3 : Sum (candidate 6577) 1 513 (-660) := join (a:=1) (n:=192) (m:=321) (z:=(-2857)) (w:=2197) s6577x0_1 s6577x1_3
private theorem p6577x0_1 : Sum (page 6577) 0 32 140020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6577x1_2 : Sum (page 6577) 32 32 (-112790) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6577x0_2 : Sum (page 6577) 0 64 27230 := join (a:=0) (n:=32) (m:=32) (z:=140020) (w:=(-112790)) p6577x0_1 p6577x1_2
private theorem p6577x2_3 : Sum (page 6577) 64 32 (-144209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6577x3_4 : Sum (page 6577) 96 32 102221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6577x4_5 : Sum (page 6577) 128 32 15224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6577x3_5 : Sum (page 6577) 96 64 117445 := join (a:=96) (n:=32) (m:=32) (z:=102221) (w:=15224) p6577x3_4 p6577x4_5
private theorem p6577x2_5 : Sum (page 6577) 64 96 (-26764) := join (a:=64) (n:=32) (m:=64) (z:=(-144209)) (w:=117445) p6577x2_3 p6577x3_5
private theorem p6577x0_5 : Sum (page 6577) 0 160 466 := join (a:=0) (n:=64) (m:=96) (z:=27230) (w:=(-26764)) p6577x0_2 p6577x2_5
private theorem p6577x5_6 : Sum (page 6577) 160 32 4906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6577x6_7 : Sum (page 6577) 192 32 (-66574) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6577x5_7 : Sum (page 6577) 160 64 (-61668) := join (a:=160) (n:=32) (m:=32) (z:=4906) (w:=(-66574)) p6577x5_6 p6577x6_7
private theorem p6577x7_8 : Sum (page 6577) 224 32 73452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6577x8_9 : Sum (page 6577) 256 32 59688 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6577x9_10 : Sum (page 6577) 288 1 9264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6577x8_10 : Sum (page 6577) 256 33 68952 := join (a:=256) (n:=32) (m:=1) (z:=59688) (w:=9264) p6577x8_9 p6577x9_10
private theorem p6577x7_10 : Sum (page 6577) 224 65 142404 := join (a:=224) (n:=32) (m:=33) (z:=73452) (w:=68952) p6577x7_8 p6577x8_10
private theorem p6577x5_10 : Sum (page 6577) 160 129 80736 := join (a:=160) (n:=64) (m:=65) (z:=(-61668)) (w:=142404) p6577x5_7 p6577x7_10
private theorem p6577x0_10 : Sum (page 6577) 0 289 81202 := join (a:=0) (n:=160) (m:=129) (z:=466) (w:=80736) p6577x0_5 p6577x5_10
private theorem r6577 : Mixed 6577 6578 := rect_one (certify (K:=513) (blocks:=289) (s:=(-660)) (t:=81202) (by decide +kernel) s6577x0_3 p6577x0_10 (by decide +kernel))
private theorem g6577 : Mixed 6578 6581 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s6581x0_1 : Sum (candidate 6581) 1 192 (-2749) := checked (by decide +kernel)
private theorem s6581x1_2 : Sum (candidate 6581) 193 192 4812 := checked (by decide +kernel)
private theorem s6581x2_3 : Sum (candidate 6581) 385 129 (-2709) := checked (by decide +kernel)
private theorem s6581x1_3 : Sum (candidate 6581) 193 321 2103 := join (a:=193) (n:=192) (m:=129) (z:=4812) (w:=(-2709)) s6581x1_2 s6581x2_3
private theorem s6581x0_3 : Sum (candidate 6581) 1 513 (-646) := join (a:=1) (n:=192) (m:=321) (z:=(-2749)) (w:=2103) s6581x0_1 s6581x1_3
private theorem p6581x0_1 : Sum (page 6581) 0 32 139973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6581x1_2 : Sum (page 6581) 32 32 (-112812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6581x0_2 : Sum (page 6581) 0 64 27161 := join (a:=0) (n:=32) (m:=32) (z:=139973) (w:=(-112812)) p6581x0_1 p6581x1_2
private theorem p6581x2_3 : Sum (page 6581) 64 32 (-144154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6581x3_4 : Sum (page 6581) 96 32 102236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6581x4_5 : Sum (page 6581) 128 32 15124 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6581x3_5 : Sum (page 6581) 96 64 117360 := join (a:=96) (n:=32) (m:=32) (z:=102236) (w:=15124) p6581x3_4 p6581x4_5
private theorem p6581x2_5 : Sum (page 6581) 64 96 (-26794) := join (a:=64) (n:=32) (m:=64) (z:=(-144154)) (w:=117360) p6581x2_3 p6581x3_5
private theorem p6581x0_5 : Sum (page 6581) 0 160 367 := join (a:=0) (n:=64) (m:=96) (z:=27161) (w:=(-26794)) p6581x0_2 p6581x2_5
private theorem p6581x5_6 : Sum (page 6581) 160 32 4968 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6581x6_7 : Sum (page 6581) 192 32 (-66518) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6581x5_7 : Sum (page 6581) 160 64 (-61550) := join (a:=160) (n:=32) (m:=32) (z:=4968) (w:=(-66518)) p6581x5_6 p6581x6_7
private theorem p6581x7_8 : Sum (page 6581) 224 32 73516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6581x8_9 : Sum (page 6581) 256 32 59605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6581x9_10 : Sum (page 6581) 288 1 9250 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6581x8_10 : Sum (page 6581) 256 33 68855 := join (a:=256) (n:=32) (m:=1) (z:=59605) (w:=9250) p6581x8_9 p6581x9_10
private theorem p6581x7_10 : Sum (page 6581) 224 65 142371 := join (a:=224) (n:=32) (m:=33) (z:=73516) (w:=68855) p6581x7_8 p6581x8_10
private theorem p6581x5_10 : Sum (page 6581) 160 129 80821 := join (a:=160) (n:=64) (m:=65) (z:=(-61550)) (w:=142371) p6581x5_7 p6581x7_10
private theorem p6581x0_10 : Sum (page 6581) 0 289 81188 := join (a:=0) (n:=160) (m:=129) (z:=367) (w:=80821) p6581x0_5 p6581x5_10
private theorem r6581 : Mixed 6581 6582 := rect_one (certify (K:=513) (blocks:=289) (s:=(-646)) (t:=81188) (by decide +kernel) s6581x0_3 p6581x0_10 (by decide +kernel))
private theorem g6581 : Mixed 6582 6599 := from_sparse (skip_interval (n:=17) (w:=0x2048100a02099000602058100e02018203a02) (by decide +kernel))
private theorem s6599x0_1 : Sum (candidate 6599) 1 192 (-2743) := checked (by decide +kernel)
private theorem s6599x1_2 : Sum (candidate 6599) 193 192 5078 := checked (by decide +kernel)
private theorem s6599x2_3 : Sum (candidate 6599) 385 128 (-2724) := checked (by decide +kernel)
private theorem s6599x1_3 : Sum (candidate 6599) 193 320 2354 := join (a:=193) (n:=192) (m:=128) (z:=5078) (w:=(-2724)) s6599x1_2 s6599x2_3
private theorem s6599x0_3 : Sum (candidate 6599) 1 512 (-389) := join (a:=1) (n:=192) (m:=320) (z:=(-2743)) (w:=2354) s6599x0_1 s6599x1_3
private theorem p6599x0_1 : Sum (page 6599) 0 32 139544 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6599x1_2 : Sum (page 6599) 32 32 (-112471) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6599x0_2 : Sum (page 6599) 0 64 27073 := join (a:=0) (n:=32) (m:=32) (z:=139544) (w:=(-112471)) p6599x0_1 p6599x1_2
private theorem p6599x2_3 : Sum (page 6599) 64 32 (-143697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6599x3_4 : Sum (page 6599) 96 32 101938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6599x4_5 : Sum (page 6599) 128 32 15135 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6599x3_5 : Sum (page 6599) 96 64 117073 := join (a:=96) (n:=32) (m:=32) (z:=101938) (w:=15135) p6599x3_4 p6599x4_5
private theorem p6599x2_5 : Sum (page 6599) 64 96 (-26624) := join (a:=64) (n:=32) (m:=64) (z:=(-143697)) (w:=117073) p6599x2_3 p6599x3_5
private theorem p6599x0_5 : Sum (page 6599) 0 160 449 := join (a:=0) (n:=64) (m:=96) (z:=27073) (w:=(-26624)) p6599x0_2 p6599x2_5
private theorem p6599x5_6 : Sum (page 6599) 160 32 4857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6599x6_7 : Sum (page 6599) 192 32 (-66394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6599x5_7 : Sum (page 6599) 160 64 (-61537) := join (a:=160) (n:=32) (m:=32) (z:=4857) (w:=(-66394)) p6599x5_6 p6599x6_7
private theorem p6599x7_8 : Sum (page 6599) 224 32 73184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6599x8_9 : Sum (page 6599) 256 32 59455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6599x9_10 : Sum (page 6599) 288 1 9223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6599x8_10 : Sum (page 6599) 256 33 68678 := join (a:=256) (n:=32) (m:=1) (z:=59455) (w:=9223) p6599x8_9 p6599x9_10
private theorem p6599x7_10 : Sum (page 6599) 224 65 141862 := join (a:=224) (n:=32) (m:=33) (z:=73184) (w:=68678) p6599x7_8 p6599x8_10
private theorem p6599x5_10 : Sum (page 6599) 160 129 80325 := join (a:=160) (n:=64) (m:=65) (z:=(-61537)) (w:=141862) p6599x5_7 p6599x7_10
private theorem p6599x0_10 : Sum (page 6599) 0 289 80774 := join (a:=0) (n:=160) (m:=129) (z:=449) (w:=80325) p6599x0_5 p6599x5_10
private theorem r6599 : Mixed 6599 6600 := rect_one (certify (K:=512) (blocks:=289) (s:=(-389)) (t:=80774) (by decide +kernel) s6599x0_3 p6599x0_10 (by decide +kernel))
private theorem g6599 : Mixed 6600 6607 := from_sparse (skip_interval (n:=7) (w:=0x80a04018080e08) (by decide +kernel))
private theorem s6607x0_1 : Sum (candidate 6607) 1 192 (-2568) := checked (by decide +kernel)
private theorem s6607x1_2 : Sum (candidate 6607) 193 192 4734 := checked (by decide +kernel)
private theorem s6607x2_3 : Sum (candidate 6607) 385 127 (-2703) := checked (by decide +kernel)
private theorem s6607x1_3 : Sum (candidate 6607) 193 319 2031 := join (a:=193) (n:=192) (m:=127) (z:=4734) (w:=(-2703)) s6607x1_2 s6607x2_3
private theorem s6607x0_3 : Sum (candidate 6607) 1 511 (-537) := join (a:=1) (n:=192) (m:=319) (z:=(-2568)) (w:=2031) s6607x0_1 s6607x1_3
private theorem p6607x0_1 : Sum (page 6607) 0 32 139386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6607x1_2 : Sum (page 6607) 32 32 (-112249) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6607x0_2 : Sum (page 6607) 0 64 27137 := join (a:=0) (n:=32) (m:=32) (z:=139386) (w:=(-112249)) p6607x0_1 p6607x1_2
private theorem p6607x2_3 : Sum (page 6607) 64 32 (-143488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6607x3_4 : Sum (page 6607) 96 32 101801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6607x4_5 : Sum (page 6607) 128 32 15075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6607x3_5 : Sum (page 6607) 96 64 116876 := join (a:=96) (n:=32) (m:=32) (z:=101801) (w:=15075) p6607x3_4 p6607x4_5
private theorem p6607x2_5 : Sum (page 6607) 64 96 (-26612) := join (a:=64) (n:=32) (m:=64) (z:=(-143488)) (w:=116876) p6607x2_3 p6607x3_5
private theorem p6607x0_5 : Sum (page 6607) 0 160 525 := join (a:=0) (n:=64) (m:=96) (z:=27137) (w:=(-26612)) p6607x0_2 p6607x2_5
private theorem p6607x5_6 : Sum (page 6607) 160 32 4809 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6607x6_7 : Sum (page 6607) 192 32 (-66330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6607x5_7 : Sum (page 6607) 160 64 (-61521) := join (a:=160) (n:=32) (m:=32) (z:=4809) (w:=(-66330)) p6607x5_6 p6607x6_7
private theorem p6607x7_8 : Sum (page 6607) 224 32 73178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6607x8_9 : Sum (page 6607) 256 32 59369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6607x9_10 : Sum (page 6607) 288 1 9214 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6607x8_10 : Sum (page 6607) 256 33 68583 := join (a:=256) (n:=32) (m:=1) (z:=59369) (w:=9214) p6607x8_9 p6607x9_10
private theorem p6607x7_10 : Sum (page 6607) 224 65 141761 := join (a:=224) (n:=32) (m:=33) (z:=73178) (w:=68583) p6607x7_8 p6607x8_10
private theorem p6607x5_10 : Sum (page 6607) 160 129 80240 := join (a:=160) (n:=64) (m:=65) (z:=(-61521)) (w:=141761) p6607x5_7 p6607x7_10
private theorem p6607x0_10 : Sum (page 6607) 0 289 80765 := join (a:=0) (n:=160) (m:=129) (z:=525) (w:=80240) p6607x0_5 p6607x5_10
private theorem r6607 : Mixed 6607 6608 := rect_one (certify (K:=511) (blocks:=289) (s:=(-537)) (t:=80765) (by decide +kernel) s6607x0_3 p6607x0_10 (by decide +kernel))
private theorem g6607 : Mixed 6608 6619 := from_sparse (skip_interval (n:=11) (w:=0x81a080d8082204058080610) (by decide +kernel))
private theorem s6619x0_1 : Sum (candidate 6619) 1 192 (-2734) := checked (by decide +kernel)
private theorem s6619x1_2 : Sum (candidate 6619) 193 192 4897 := checked (by decide +kernel)
private theorem s6619x2_3 : Sum (candidate 6619) 385 126 (-2759) := checked (by decide +kernel)
private theorem s6619x1_3 : Sum (candidate 6619) 193 318 2138 := join (a:=193) (n:=192) (m:=126) (z:=4897) (w:=(-2759)) s6619x1_2 s6619x2_3
private theorem s6619x0_3 : Sum (candidate 6619) 1 510 (-596) := join (a:=1) (n:=192) (m:=318) (z:=(-2734)) (w:=2138) s6619x0_1 s6619x1_3
private theorem p6619x0_1 : Sum (page 6619) 0 32 139164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6619x1_2 : Sum (page 6619) 32 32 (-112181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6619x0_2 : Sum (page 6619) 0 64 26983 := join (a:=0) (n:=32) (m:=32) (z:=139164) (w:=(-112181)) p6619x0_1 p6619x1_2
private theorem p6619x2_3 : Sum (page 6619) 64 32 (-143249) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6619x3_4 : Sum (page 6619) 96 32 101636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6619x4_5 : Sum (page 6619) 128 32 15027 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6619x3_5 : Sum (page 6619) 96 64 116663 := join (a:=96) (n:=32) (m:=32) (z:=101636) (w:=15027) p6619x3_4 p6619x4_5
private theorem p6619x2_5 : Sum (page 6619) 64 96 (-26586) := join (a:=64) (n:=32) (m:=64) (z:=(-143249)) (w:=116663) p6619x2_3 p6619x3_5
private theorem p6619x0_5 : Sum (page 6619) 0 160 397 := join (a:=0) (n:=64) (m:=96) (z:=26983) (w:=(-26586)) p6619x0_2 p6619x2_5
private theorem p6619x5_6 : Sum (page 6619) 160 32 4939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6619x6_7 : Sum (page 6619) 192 32 (-66157) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6619x5_7 : Sum (page 6619) 160 64 (-61218) := join (a:=160) (n:=32) (m:=32) (z:=4939) (w:=(-66157)) p6619x5_6 p6619x6_7
private theorem p6619x7_8 : Sum (page 6619) 224 32 73013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6619x8_9 : Sum (page 6619) 256 32 59279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6619x9_10 : Sum (page 6619) 288 1 9196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6619x8_10 : Sum (page 6619) 256 33 68475 := join (a:=256) (n:=32) (m:=1) (z:=59279) (w:=9196) p6619x8_9 p6619x9_10
private theorem p6619x7_10 : Sum (page 6619) 224 65 141488 := join (a:=224) (n:=32) (m:=33) (z:=73013) (w:=68475) p6619x7_8 p6619x8_10
private theorem p6619x5_10 : Sum (page 6619) 160 129 80270 := join (a:=160) (n:=64) (m:=65) (z:=(-61218)) (w:=141488) p6619x5_7 p6619x7_10
private theorem p6619x0_10 : Sum (page 6619) 0 289 80667 := join (a:=0) (n:=160) (m:=129) (z:=397) (w:=80270) p6619x0_5 p6619x5_10
private theorem r6619 : Mixed 6619 6620 := rect_one (certify (K:=510) (blocks:=289) (s:=(-596)) (t:=80667) (by decide +kernel) s6619x0_3 p6619x0_10 (by decide +kernel))
private theorem g6619 : Mixed 6620 6637 := from_sparse (skip_interval (n:=17) (w:=0x4028081208098080e04018086a20128080604) (by decide +kernel))
private theorem s6637x0_1 : Sum (candidate 6637) 1 192 (-2669) := checked (by decide +kernel)
private theorem s6637x1_2 : Sum (candidate 6637) 193 192 4803 := checked (by decide +kernel)
private theorem s6637x2_3 : Sum (candidate 6637) 385 126 (-2549) := checked (by decide +kernel)
private theorem s6637x1_3 : Sum (candidate 6637) 193 318 2254 := join (a:=193) (n:=192) (m:=126) (z:=4803) (w:=(-2549)) s6637x1_2 s6637x2_3
private theorem s6637x0_3 : Sum (candidate 6637) 1 510 (-415) := join (a:=1) (n:=192) (m:=318) (z:=(-2669)) (w:=2254) s6637x0_1 s6637x1_3
private theorem p6637x0_1 : Sum (page 6637) 0 32 138771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6637x1_2 : Sum (page 6637) 32 32 (-111838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6637x0_2 : Sum (page 6637) 0 64 26933 := join (a:=0) (n:=32) (m:=32) (z:=138771) (w:=(-111838)) p6637x0_1 p6637x1_2
private theorem p6637x2_3 : Sum (page 6637) 64 32 (-142915) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6637x3_4 : Sum (page 6637) 96 32 101420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6637x2_4 : Sum (page 6637) 64 64 (-41495) := join (a:=64) (n:=32) (m:=32) (z:=(-142915)) (w:=101420) p6637x2_3 p6637x3_4
private theorem p6637x0_4 : Sum (page 6637) 0 128 (-14562) := join (a:=0) (n:=64) (m:=64) (z:=26933) (w:=(-41495)) p6637x0_2 p6637x2_4
private theorem p6637x4_5 : Sum (page 6637) 128 32 15035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6637x5_6 : Sum (page 6637) 160 32 4886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6637x4_6 : Sum (page 6637) 128 64 19921 := join (a:=128) (n:=32) (m:=32) (z:=15035) (w:=4886) p6637x4_5 p6637x5_6
private theorem p6637x6_7 : Sum (page 6637) 192 32 (-66026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6637x7_8 : Sum (page 6637) 224 32 72839 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6637x8_9 : Sum (page 6637) 256 32 59134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6637x7_9 : Sum (page 6637) 224 64 131973 := join (a:=224) (n:=32) (m:=32) (z:=72839) (w:=59134) p6637x7_8 p6637x8_9
private theorem p6637x6_9 : Sum (page 6637) 192 96 65947 := join (a:=192) (n:=32) (m:=64) (z:=(-66026)) (w:=131973) p6637x6_7 p6637x7_9
private theorem p6637x4_9 : Sum (page 6637) 128 160 85868 := join (a:=128) (n:=64) (m:=96) (z:=19921) (w:=65947) p6637x4_6 p6637x6_9
private theorem p6637x0_9 : Sum (page 6637) 0 288 71306 := join (a:=0) (n:=128) (m:=160) (z:=(-14562)) (w:=85868) p6637x0_4 p6637x4_9
private theorem r6637 : Mixed 6637 6638 := rect_one (certify (K:=510) (blocks:=288) (s:=(-415)) (t:=71306) (by decide +kernel) s6637x0_3 p6637x0_9 (by decide +kernel))
private theorem g6637 : Mixed 6638 6653 := from_sparse (skip_interval (n:=15) (w:=0x1012021e8202e02018100e020e8400602) (by decide +kernel))
private theorem s6653x0_1 : Sum (candidate 6653) 1 192 (-2840) := checked (by decide +kernel)
private theorem s6653x1_2 : Sum (candidate 6653) 193 192 5041 := checked (by decide +kernel)
private theorem s6653x2_3 : Sum (candidate 6653) 385 125 (-2515) := checked (by decide +kernel)
private theorem s6653x1_3 : Sum (candidate 6653) 193 317 2526 := join (a:=193) (n:=192) (m:=125) (z:=5041) (w:=(-2515)) s6653x1_2 s6653x2_3
private theorem s6653x0_3 : Sum (candidate 6653) 1 509 (-314) := join (a:=1) (n:=192) (m:=317) (z:=(-2840)) (w:=2526) s6653x0_1 s6653x1_3
private theorem p6653x0_1 : Sum (page 6653) 0 32 138464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6653x1_2 : Sum (page 6653) 32 32 (-111592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6653x0_2 : Sum (page 6653) 0 64 26872 := join (a:=0) (n:=32) (m:=32) (z:=138464) (w:=(-111592)) p6653x0_1 p6653x1_2
private theorem p6653x2_3 : Sum (page 6653) 64 32 (-142544) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6653x3_4 : Sum (page 6653) 96 32 101106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6653x2_4 : Sum (page 6653) 64 64 (-41438) := join (a:=64) (n:=32) (m:=32) (z:=(-142544)) (w:=101106) p6653x2_3 p6653x3_4
private theorem p6653x0_4 : Sum (page 6653) 0 128 (-14566) := join (a:=0) (n:=64) (m:=64) (z:=26872) (w:=(-41438)) p6653x0_2 p6653x2_4
private theorem p6653x4_5 : Sum (page 6653) 128 32 14936 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6653x5_6 : Sum (page 6653) 160 32 4920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6653x4_6 : Sum (page 6653) 128 64 19856 := join (a:=128) (n:=32) (m:=32) (z:=14936) (w:=4920) p6653x4_5 p6653x5_6
private theorem p6653x6_7 : Sum (page 6653) 192 32 (-65810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6653x7_8 : Sum (page 6653) 224 32 72625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6653x8_9 : Sum (page 6653) 256 32 58961 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6653x7_9 : Sum (page 6653) 224 64 131586 := join (a:=224) (n:=32) (m:=32) (z:=72625) (w:=58961) p6653x7_8 p6653x8_9
private theorem p6653x6_9 : Sum (page 6653) 192 96 65776 := join (a:=192) (n:=32) (m:=64) (z:=(-65810)) (w:=131586) p6653x6_7 p6653x7_9
private theorem p6653x4_9 : Sum (page 6653) 128 160 85632 := join (a:=128) (n:=64) (m:=96) (z:=19856) (w:=65776) p6653x4_6 p6653x6_9
private theorem p6653x0_9 : Sum (page 6653) 0 288 71066 := join (a:=0) (n:=128) (m:=160) (z:=(-14566)) (w:=85632) p6653x0_4 p6653x4_9
private theorem r6653 : Mixed 6653 6654 := rect_one (certify (K:=509) (blocks:=288) (s:=(-314)) (t:=71066) (by decide +kernel) s6653x0_3 p6653x0_9 (by decide +kernel))
private theorem g6653 : Mixed 6654 6659 := from_sparse (skip_interval (n:=5) (w:=0x2018340a02) (by decide +kernel))
private theorem s6659x0_1 : Sum (candidate 6659) 1 192 (-2525) := checked (by decide +kernel)
private theorem s6659x1_2 : Sum (candidate 6659) 193 192 4673 := checked (by decide +kernel)
private theorem s6659x2_3 : Sum (candidate 6659) 385 125 (-2431) := checked (by decide +kernel)
private theorem s6659x1_3 : Sum (candidate 6659) 193 317 2242 := join (a:=193) (n:=192) (m:=125) (z:=4673) (w:=(-2431)) s6659x1_2 s6659x2_3
private theorem s6659x0_3 : Sum (candidate 6659) 1 509 (-283) := join (a:=1) (n:=192) (m:=317) (z:=(-2525)) (w:=2242) s6659x0_1 s6659x1_3
private theorem p6659x0_1 : Sum (page 6659) 0 32 138345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6659x1_2 : Sum (page 6659) 32 32 (-111494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6659x0_2 : Sum (page 6659) 0 64 26851 := join (a:=0) (n:=32) (m:=32) (z:=138345) (w:=(-111494)) p6659x0_1 p6659x1_2
private theorem p6659x2_3 : Sum (page 6659) 64 32 (-142462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6659x3_4 : Sum (page 6659) 96 32 101037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6659x2_4 : Sum (page 6659) 64 64 (-41425) := join (a:=64) (n:=32) (m:=32) (z:=(-142462)) (w:=101037) p6659x2_3 p6659x3_4
private theorem p6659x0_4 : Sum (page 6659) 0 128 (-14574) := join (a:=0) (n:=64) (m:=64) (z:=26851) (w:=(-41425)) p6659x0_2 p6659x2_4
private theorem p6659x4_5 : Sum (page 6659) 128 32 14972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6659x5_6 : Sum (page 6659) 160 32 4855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6659x4_6 : Sum (page 6659) 128 64 19827 := join (a:=128) (n:=32) (m:=32) (z:=14972) (w:=4855) p6659x4_5 p6659x5_6
private theorem p6659x6_7 : Sum (page 6659) 192 32 (-65781) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6659x7_8 : Sum (page 6659) 224 32 72640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6659x8_9 : Sum (page 6659) 256 32 58923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6659x7_9 : Sum (page 6659) 224 64 131563 := join (a:=224) (n:=32) (m:=32) (z:=72640) (w:=58923) p6659x7_8 p6659x8_9
private theorem p6659x6_9 : Sum (page 6659) 192 96 65782 := join (a:=192) (n:=32) (m:=64) (z:=(-65781)) (w:=131563) p6659x6_7 p6659x7_9
private theorem p6659x4_9 : Sum (page 6659) 128 160 85609 := join (a:=128) (n:=64) (m:=96) (z:=19827) (w:=65782) p6659x4_6 p6659x6_9
private theorem p6659x0_9 : Sum (page 6659) 0 288 71035 := join (a:=0) (n:=128) (m:=160) (z:=(-14574)) (w:=85609) p6659x0_4 p6659x4_9
private theorem r6659 : Mixed 6659 6660 := rect_one (certify (K:=509) (blocks:=288) (s:=(-283)) (t:=71035) (by decide +kernel) s6659x0_3 p6659x0_9 (by decide +kernel))
private theorem g6659 : Mixed 6660 6661 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s6661x0_1 : Sum (candidate 6661) 1 192 (-2537) := checked (by decide +kernel)
private theorem s6661x1_2 : Sum (candidate 6661) 193 192 4604 := checked (by decide +kernel)
private theorem s6661x2_3 : Sum (candidate 6661) 385 125 (-2393) := checked (by decide +kernel)
private theorem s6661x1_3 : Sum (candidate 6661) 193 317 2211 := join (a:=193) (n:=192) (m:=125) (z:=4604) (w:=(-2393)) s6661x1_2 s6661x2_3
private theorem s6661x0_3 : Sum (candidate 6661) 1 509 (-326) := join (a:=1) (n:=192) (m:=317) (z:=(-2537)) (w:=2211) s6661x0_1 s6661x1_3
private theorem p6661x0_1 : Sum (page 6661) 0 32 138319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6661x1_2 : Sum (page 6661) 32 32 (-111425) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6661x0_2 : Sum (page 6661) 0 64 26894 := join (a:=0) (n:=32) (m:=32) (z:=138319) (w:=(-111425)) p6661x0_1 p6661x1_2
private theorem p6661x2_3 : Sum (page 6661) 64 32 (-142351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6661x3_4 : Sum (page 6661) 96 32 100931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6661x2_4 : Sum (page 6661) 64 64 (-41420) := join (a:=64) (n:=32) (m:=32) (z:=(-142351)) (w:=100931) p6661x2_3 p6661x3_4
private theorem p6661x0_4 : Sum (page 6661) 0 128 (-14526) := join (a:=0) (n:=64) (m:=64) (z:=26894) (w:=(-41420)) p6661x0_2 p6661x2_4
private theorem p6661x4_5 : Sum (page 6661) 128 32 14939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6661x5_6 : Sum (page 6661) 160 32 4869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6661x4_6 : Sum (page 6661) 128 64 19808 := join (a:=128) (n:=32) (m:=32) (z:=14939) (w:=4869) p6661x4_5 p6661x5_6
private theorem p6661x6_7 : Sum (page 6661) 192 32 (-65709) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6661x7_8 : Sum (page 6661) 224 32 72592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6661x8_9 : Sum (page 6661) 256 32 58913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6661x7_9 : Sum (page 6661) 224 64 131505 := join (a:=224) (n:=32) (m:=32) (z:=72592) (w:=58913) p6661x7_8 p6661x8_9
private theorem p6661x6_9 : Sum (page 6661) 192 96 65796 := join (a:=192) (n:=32) (m:=64) (z:=(-65709)) (w:=131505) p6661x6_7 p6661x7_9
private theorem p6661x4_9 : Sum (page 6661) 128 160 85604 := join (a:=128) (n:=64) (m:=96) (z:=19808) (w:=65796) p6661x4_6 p6661x6_9
private theorem p6661x0_9 : Sum (page 6661) 0 288 71078 := join (a:=0) (n:=128) (m:=160) (z:=(-14526)) (w:=85604) p6661x0_4 p6661x4_9
private theorem r6661 : Mixed 6661 6662 := rect_one (certify (K:=509) (blocks:=288) (s:=(-326)) (t:=71078) (by decide +kernel) s6661x0_3 p6661x0_9 (by decide +kernel))
private theorem g6661 : Mixed 6662 6673 := from_sparse (skip_interval (n:=11) (w:=0x400e020d8107602028200602) (by decide +kernel))
private theorem s6673x0_1 : Sum (candidate 6673) 1 192 (-2697) := checked (by decide +kernel)
private theorem s6673x1_2 : Sum (candidate 6673) 193 192 4940 := checked (by decide +kernel)
private theorem s6673x2_3 : Sum (candidate 6673) 385 125 (-2425) := checked (by decide +kernel)
private theorem s6673x1_3 : Sum (candidate 6673) 193 317 2515 := join (a:=193) (n:=192) (m:=125) (z:=4940) (w:=(-2425)) s6673x1_2 s6673x2_3
private theorem s6673x0_3 : Sum (candidate 6673) 1 509 (-182) := join (a:=1) (n:=192) (m:=317) (z:=(-2697)) (w:=2515) s6673x0_1 s6673x1_3
private theorem p6673x0_1 : Sum (page 6673) 0 32 138001 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6673x1_2 : Sum (page 6673) 32 32 (-111245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6673x0_2 : Sum (page 6673) 0 64 26756 := join (a:=0) (n:=32) (m:=32) (z:=138001) (w:=(-111245)) p6673x0_1 p6673x1_2
private theorem p6673x2_3 : Sum (page 6673) 64 32 (-142157) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6673x3_4 : Sum (page 6673) 96 32 100803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6673x2_4 : Sum (page 6673) 64 64 (-41354) := join (a:=64) (n:=32) (m:=32) (z:=(-142157)) (w:=100803) p6673x2_3 p6673x3_4
private theorem p6673x0_4 : Sum (page 6673) 0 128 (-14598) := join (a:=0) (n:=64) (m:=64) (z:=26756) (w:=(-41354)) p6673x0_2 p6673x2_4
private theorem p6673x4_5 : Sum (page 6673) 128 32 14963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6673x5_6 : Sum (page 6673) 160 32 4907 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6673x4_6 : Sum (page 6673) 128 64 19870 := join (a:=128) (n:=32) (m:=32) (z:=14963) (w:=4907) p6673x4_5 p6673x5_6
private theorem p6673x6_7 : Sum (page 6673) 192 32 (-65669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6673x7_8 : Sum (page 6673) 224 32 72477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6673x8_9 : Sum (page 6673) 256 31 52746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6673x7_9 : Sum (page 6673) 224 63 125223 := join (a:=224) (n:=32) (m:=31) (z:=72477) (w:=52746) p6673x7_8 p6673x8_9
private theorem p6673x6_9 : Sum (page 6673) 192 95 59554 := join (a:=192) (n:=32) (m:=63) (z:=(-65669)) (w:=125223) p6673x6_7 p6673x7_9
private theorem p6673x4_9 : Sum (page 6673) 128 159 79424 := join (a:=128) (n:=64) (m:=95) (z:=19870) (w:=59554) p6673x4_6 p6673x6_9
private theorem p6673x0_9 : Sum (page 6673) 0 287 64826 := join (a:=0) (n:=128) (m:=159) (z:=(-14598)) (w:=79424) p6673x0_4 p6673x4_9
private theorem r6673 : Mixed 6673 6674 := rect_one (certify (K:=509) (blocks:=287) (s:=(-182)) (t:=64826) (by decide +kernel) s6673x0_3 p6673x0_9 (by decide +kernel))
private theorem g6673 : Mixed 6674 6679 := from_sparse (skip_interval (n:=5) (w:=0x2058100602) (by decide +kernel))
private theorem s6679x0_1 : Sum (candidate 6679) 1 192 (-2801) := checked (by decide +kernel)
private theorem s6679x1_2 : Sum (candidate 6679) 193 192 4933 := checked (by decide +kernel)
private theorem s6679x2_3 : Sum (candidate 6679) 385 125 (-2268) := checked (by decide +kernel)
private theorem s6679x1_3 : Sum (candidate 6679) 193 317 2665 := join (a:=193) (n:=192) (m:=125) (z:=4933) (w:=(-2268)) s6679x1_2 s6679x2_3
private theorem s6679x0_3 : Sum (candidate 6679) 1 509 (-136) := join (a:=1) (n:=192) (m:=317) (z:=(-2801)) (w:=2665) s6679x0_1 s6679x1_3
private theorem p6679x0_1 : Sum (page 6679) 0 32 137879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6679x1_2 : Sum (page 6679) 32 32 (-111081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6679x0_2 : Sum (page 6679) 0 64 26798 := join (a:=0) (n:=32) (m:=32) (z:=137879) (w:=(-111081)) p6679x0_1 p6679x1_2
private theorem p6679x2_3 : Sum (page 6679) 64 32 (-141976) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6679x3_4 : Sum (page 6679) 96 32 100659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6679x2_4 : Sum (page 6679) 64 64 (-41317) := join (a:=64) (n:=32) (m:=32) (z:=(-141976)) (w:=100659) p6679x2_3 p6679x3_4
private theorem p6679x0_4 : Sum (page 6679) 0 128 (-14519) := join (a:=0) (n:=64) (m:=64) (z:=26798) (w:=(-41317)) p6679x0_2 p6679x2_4
private theorem p6679x4_5 : Sum (page 6679) 128 32 14981 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6679x5_6 : Sum (page 6679) 160 32 4864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6679x4_6 : Sum (page 6679) 128 64 19845 := join (a:=128) (n:=32) (m:=32) (z:=14981) (w:=4864) p6679x4_5 p6679x5_6
private theorem p6679x6_7 : Sum (page 6679) 192 32 (-65536) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6679x7_8 : Sum (page 6679) 224 32 72388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6679x8_9 : Sum (page 6679) 256 31 52602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6679x7_9 : Sum (page 6679) 224 63 124990 := join (a:=224) (n:=32) (m:=31) (z:=72388) (w:=52602) p6679x7_8 p6679x8_9
private theorem p6679x6_9 : Sum (page 6679) 192 95 59454 := join (a:=192) (n:=32) (m:=63) (z:=(-65536)) (w:=124990) p6679x6_7 p6679x7_9
private theorem p6679x4_9 : Sum (page 6679) 128 159 79299 := join (a:=128) (n:=64) (m:=95) (z:=19845) (w:=59454) p6679x4_6 p6679x6_9
private theorem p6679x0_9 : Sum (page 6679) 0 287 64780 := join (a:=0) (n:=128) (m:=159) (z:=(-14519)) (w:=79299) p6679x0_4 p6679x4_9
private theorem r6679 : Mixed 6679 6680 := rect_one (certify (K:=509) (blocks:=287) (s:=(-136)) (t:=64780) (by decide +kernel) s6679x0_3 p6679x0_9 (by decide +kernel))
private theorem g6679 : Mixed 6680 6689 := from_sparse (skip_interval (n:=9) (w:=0x20048080a04148080608) (by decide +kernel))
private theorem s6689x0_1 : Sum (candidate 6689) 1 192 (-2431) := checked (by decide +kernel)
private theorem s6689x1_2 : Sum (candidate 6689) 193 192 4884 := checked (by decide +kernel)
private theorem s6689x2_3 : Sum (candidate 6689) 385 124 (-2436) := checked (by decide +kernel)
private theorem s6689x1_3 : Sum (candidate 6689) 193 316 2448 := join (a:=193) (n:=192) (m:=124) (z:=4884) (w:=(-2436)) s6689x1_2 s6689x2_3
private theorem s6689x0_3 : Sum (candidate 6689) 1 508 17 := join (a:=1) (n:=192) (m:=316) (z:=(-2431)) (w:=2448) s6689x0_1 s6689x1_3
private theorem p6689x0_1 : Sum (page 6689) 0 32 137704 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6689x1_2 : Sum (page 6689) 32 32 (-110997) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6689x0_2 : Sum (page 6689) 0 64 26707 := join (a:=0) (n:=32) (m:=32) (z:=137704) (w:=(-110997)) p6689x0_1 p6689x1_2
private theorem p6689x2_3 : Sum (page 6689) 64 32 (-141759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6689x3_4 : Sum (page 6689) 96 32 100532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6689x2_4 : Sum (page 6689) 64 64 (-41227) := join (a:=64) (n:=32) (m:=32) (z:=(-141759)) (w:=100532) p6689x2_3 p6689x3_4
private theorem p6689x0_4 : Sum (page 6689) 0 128 (-14520) := join (a:=0) (n:=64) (m:=64) (z:=26707) (w:=(-41227)) p6689x0_2 p6689x2_4
private theorem p6689x4_5 : Sum (page 6689) 128 32 14883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6689x5_6 : Sum (page 6689) 160 32 4821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6689x4_6 : Sum (page 6689) 128 64 19704 := join (a:=128) (n:=32) (m:=32) (z:=14883) (w:=4821) p6689x4_5 p6689x5_6
private theorem p6689x6_7 : Sum (page 6689) 192 32 (-65455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6689x7_8 : Sum (page 6689) 224 32 72198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6689x8_9 : Sum (page 6689) 256 31 52573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6689x7_9 : Sum (page 6689) 224 63 124771 := join (a:=224) (n:=32) (m:=31) (z:=72198) (w:=52573) p6689x7_8 p6689x8_9
private theorem p6689x6_9 : Sum (page 6689) 192 95 59316 := join (a:=192) (n:=32) (m:=63) (z:=(-65455)) (w:=124771) p6689x6_7 p6689x7_9
private theorem p6689x4_9 : Sum (page 6689) 128 159 79020 := join (a:=128) (n:=64) (m:=95) (z:=19704) (w:=59316) p6689x4_6 p6689x6_9
private theorem p6689x0_9 : Sum (page 6689) 0 287 64500 := join (a:=0) (n:=128) (m:=159) (z:=(-14520)) (w:=79020) p6689x0_4 p6689x4_9
private theorem r6689 : Mixed 6689 6690 := rect_one (certify (K:=508) (blocks:=287) (s:=17) (t:=64500) (by decide +kernel) s6689x0_3 p6689x0_9 (by decide +kernel))
private theorem g6689 : Mixed 6690 6691 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s6691x0_1 : Sum (candidate 6691) 1 192 (-2698) := checked (by decide +kernel)
private theorem s6691x1_2 : Sum (candidate 6691) 193 192 4843 := checked (by decide +kernel)
private theorem s6691x2_3 : Sum (candidate 6691) 385 124 (-2262) := checked (by decide +kernel)
private theorem s6691x1_3 : Sum (candidate 6691) 193 316 2581 := join (a:=193) (n:=192) (m:=124) (z:=4843) (w:=(-2262)) s6691x1_2 s6691x2_3
private theorem s6691x0_3 : Sum (candidate 6691) 1 508 (-117) := join (a:=1) (n:=192) (m:=316) (z:=(-2698)) (w:=2581) s6691x0_1 s6691x1_3
private theorem p6691x0_1 : Sum (page 6691) 0 32 137646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6691x1_2 : Sum (page 6691) 32 32 (-111026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6691x0_2 : Sum (page 6691) 0 64 26620 := join (a:=0) (n:=32) (m:=32) (z:=137646) (w:=(-111026)) p6691x0_1 p6691x1_2
private theorem p6691x2_3 : Sum (page 6691) 64 32 (-141757) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6691x3_4 : Sum (page 6691) 96 32 100502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6691x2_4 : Sum (page 6691) 64 64 (-41255) := join (a:=64) (n:=32) (m:=32) (z:=(-141757)) (w:=100502) p6691x2_3 p6691x3_4
private theorem p6691x0_4 : Sum (page 6691) 0 128 (-14635) := join (a:=0) (n:=64) (m:=64) (z:=26620) (w:=(-41255)) p6691x0_2 p6691x2_4
private theorem p6691x4_5 : Sum (page 6691) 128 32 14988 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6691x5_6 : Sum (page 6691) 160 32 4864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6691x4_6 : Sum (page 6691) 128 64 19852 := join (a:=128) (n:=32) (m:=32) (z:=14988) (w:=4864) p6691x4_5 p6691x5_6
private theorem p6691x6_7 : Sum (page 6691) 192 32 (-65423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6691x7_8 : Sum (page 6691) 224 32 72294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6691x8_9 : Sum (page 6691) 256 31 52546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6691x7_9 : Sum (page 6691) 224 63 124840 := join (a:=224) (n:=32) (m:=31) (z:=72294) (w:=52546) p6691x7_8 p6691x8_9
private theorem p6691x6_9 : Sum (page 6691) 192 95 59417 := join (a:=192) (n:=32) (m:=63) (z:=(-65423)) (w:=124840) p6691x6_7 p6691x7_9
private theorem p6691x4_9 : Sum (page 6691) 128 159 79269 := join (a:=128) (n:=64) (m:=95) (z:=19852) (w:=59417) p6691x4_6 p6691x6_9
private theorem p6691x0_9 : Sum (page 6691) 0 287 64634 := join (a:=0) (n:=128) (m:=159) (z:=(-14635)) (w:=79269) p6691x0_4 p6691x4_9
private theorem r6691 : Mixed 6691 6692 := rect_one (certify (K:=508) (blocks:=287) (s:=(-117)) (t:=64634) (by decide +kernel) s6691x0_3 p6691x0_9 (by decide +kernel))
private theorem g6691 : Mixed 6692 6701 := from_sparse (skip_interval (n:=9) (w:=0x4018084a08028080604) (by decide +kernel))
private theorem s6701x0_1 : Sum (candidate 6701) 1 192 (-2475) := checked (by decide +kernel)
private theorem s6701x1_2 : Sum (candidate 6701) 193 192 4975 := checked (by decide +kernel)
private theorem s6701x2_3 : Sum (candidate 6701) 385 123 (-2605) := checked (by decide +kernel)
private theorem s6701x1_3 : Sum (candidate 6701) 193 315 2370 := join (a:=193) (n:=192) (m:=123) (z:=4975) (w:=(-2605)) s6701x1_2 s6701x2_3
private theorem s6701x0_3 : Sum (candidate 6701) 1 507 (-105) := join (a:=1) (n:=192) (m:=315) (z:=(-2475)) (w:=2370) s6701x0_1 s6701x1_3
private theorem p6701x0_1 : Sum (page 6701) 0 32 137447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6701x1_2 : Sum (page 6701) 32 32 (-110746) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6701x0_2 : Sum (page 6701) 0 64 26701 := join (a:=0) (n:=32) (m:=32) (z:=137447) (w:=(-110746)) p6701x0_1 p6701x1_2
private theorem p6701x2_3 : Sum (page 6701) 64 32 (-141484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6701x3_4 : Sum (page 6701) 96 32 100383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6701x2_4 : Sum (page 6701) 64 64 (-41101) := join (a:=64) (n:=32) (m:=32) (z:=(-141484)) (w:=100383) p6701x2_3 p6701x3_4
private theorem p6701x0_4 : Sum (page 6701) 0 128 (-14400) := join (a:=0) (n:=64) (m:=64) (z:=26701) (w:=(-41101)) p6701x0_2 p6701x2_4
private theorem p6701x4_5 : Sum (page 6701) 128 32 14879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6701x5_6 : Sum (page 6701) 160 32 4784 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6701x4_6 : Sum (page 6701) 128 64 19663 := join (a:=128) (n:=32) (m:=32) (z:=14879) (w:=4784) p6701x4_5 p6701x5_6
private theorem p6701x6_7 : Sum (page 6701) 192 32 (-65349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6701x7_8 : Sum (page 6701) 224 32 72109 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6701x8_9 : Sum (page 6701) 256 31 52472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6701x7_9 : Sum (page 6701) 224 63 124581 := join (a:=224) (n:=32) (m:=31) (z:=72109) (w:=52472) p6701x7_8 p6701x8_9
private theorem p6701x6_9 : Sum (page 6701) 192 95 59232 := join (a:=192) (n:=32) (m:=63) (z:=(-65349)) (w:=124581) p6701x6_7 p6701x7_9
private theorem p6701x4_9 : Sum (page 6701) 128 159 78895 := join (a:=128) (n:=64) (m:=95) (z:=19663) (w:=59232) p6701x4_6 p6701x6_9
private theorem p6701x0_9 : Sum (page 6701) 0 287 64495 := join (a:=0) (n:=128) (m:=159) (z:=(-14400)) (w:=78895) p6701x0_4 p6701x4_9
private theorem r6701 : Mixed 6701 6702 := rect_one (certify (K:=507) (blocks:=287) (s:=(-105)) (t:=64495) (by decide +kernel) s6701x0_3 p6701x0_9 (by decide +kernel))
private theorem g6701 : Mixed 6702 6703 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s6703x0_1 : Sum (candidate 6703) 1 192 (-2522) := checked (by decide +kernel)
private theorem s6703x1_2 : Sum (candidate 6703) 193 192 4883 := checked (by decide +kernel)
private theorem s6703x2_3 : Sum (candidate 6703) 385 123 (-2507) := checked (by decide +kernel)
private theorem s6703x1_3 : Sum (candidate 6703) 193 315 2376 := join (a:=193) (n:=192) (m:=123) (z:=4883) (w:=(-2507)) s6703x1_2 s6703x2_3
private theorem s6703x0_3 : Sum (candidate 6703) 1 507 (-146) := join (a:=1) (n:=192) (m:=315) (z:=(-2522)) (w:=2376) s6703x0_1 s6703x1_3
private theorem p6703x0_1 : Sum (page 6703) 0 32 137454 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6703x1_2 : Sum (page 6703) 32 32 (-110769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6703x0_2 : Sum (page 6703) 0 64 26685 := join (a:=0) (n:=32) (m:=32) (z:=137454) (w:=(-110769)) p6703x0_1 p6703x1_2
private theorem p6703x2_3 : Sum (page 6703) 64 32 (-141474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6703x3_4 : Sum (page 6703) 96 32 100333 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6703x2_4 : Sum (page 6703) 64 64 (-41141) := join (a:=64) (n:=32) (m:=32) (z:=(-141474)) (w:=100333) p6703x2_3 p6703x3_4
private theorem p6703x0_4 : Sum (page 6703) 0 128 (-14456) := join (a:=0) (n:=64) (m:=64) (z:=26685) (w:=(-41141)) p6703x0_2 p6703x2_4
private theorem p6703x4_5 : Sum (page 6703) 128 32 14856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6703x5_6 : Sum (page 6703) 160 32 4810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6703x4_6 : Sum (page 6703) 128 64 19666 := join (a:=128) (n:=32) (m:=32) (z:=14856) (w:=4810) p6703x4_5 p6703x5_6
private theorem p6703x6_7 : Sum (page 6703) 192 32 (-65300) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6703x7_8 : Sum (page 6703) 224 32 72150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6703x8_9 : Sum (page 6703) 256 31 52476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6703x7_9 : Sum (page 6703) 224 63 124626 := join (a:=224) (n:=32) (m:=31) (z:=72150) (w:=52476) p6703x7_8 p6703x8_9
private theorem p6703x6_9 : Sum (page 6703) 192 95 59326 := join (a:=192) (n:=32) (m:=63) (z:=(-65300)) (w:=124626) p6703x6_7 p6703x7_9
private theorem p6703x4_9 : Sum (page 6703) 128 159 78992 := join (a:=128) (n:=64) (m:=95) (z:=19666) (w:=59326) p6703x4_6 p6703x6_9
private theorem p6703x0_9 : Sum (page 6703) 0 287 64536 := join (a:=0) (n:=128) (m:=159) (z:=(-14456)) (w:=78992) p6703x0_4 p6703x4_9
private theorem r6703 : Mixed 6703 6704 := rect_one (certify (K:=507) (blocks:=287) (s:=(-146)) (t:=64536) (by decide +kernel) s6703x0_3 p6703x0_9 (by decide +kernel))
private theorem g6703 : Mixed 6704 6709 := from_sparse (skip_interval (n:=5) (w:=0x4098081210) (by decide +kernel))
private theorem s6709x0_1 : Sum (candidate 6709) 1 192 (-2806) := checked (by decide +kernel)
private theorem s6709x1_2 : Sum (candidate 6709) 193 192 5095 := checked (by decide +kernel)
private theorem s6709x2_3 : Sum (candidate 6709) 385 123 (-2292) := checked (by decide +kernel)
private theorem s6709x1_3 : Sum (candidate 6709) 193 315 2803 := join (a:=193) (n:=192) (m:=123) (z:=5095) (w:=(-2292)) s6709x1_2 s6709x2_3
private theorem s6709x0_3 : Sum (candidate 6709) 1 507 (-3) := join (a:=1) (n:=192) (m:=315) (z:=(-2806)) (w:=2803) s6709x0_1 s6709x1_3
private theorem p6709x0_1 : Sum (page 6709) 0 32 137347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6709x1_2 : Sum (page 6709) 32 32 (-110659) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6709x0_2 : Sum (page 6709) 0 64 26688 := join (a:=0) (n:=32) (m:=32) (z:=137347) (w:=(-110659)) p6709x0_1 p6709x1_2
private theorem p6709x2_3 : Sum (page 6709) 64 32 (-141356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6709x3_4 : Sum (page 6709) 96 32 100281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6709x2_4 : Sum (page 6709) 64 64 (-41075) := join (a:=64) (n:=32) (m:=32) (z:=(-141356)) (w:=100281) p6709x2_3 p6709x3_4
private theorem p6709x0_4 : Sum (page 6709) 0 128 (-14387) := join (a:=0) (n:=64) (m:=64) (z:=26688) (w:=(-41075)) p6709x0_2 p6709x2_4
private theorem p6709x4_5 : Sum (page 6709) 128 32 14832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6709x5_6 : Sum (page 6709) 160 32 4769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6709x4_6 : Sum (page 6709) 128 64 19601 := join (a:=128) (n:=32) (m:=32) (z:=14832) (w:=4769) p6709x4_5 p6709x5_6
private theorem p6709x6_7 : Sum (page 6709) 192 32 (-65278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6709x7_8 : Sum (page 6709) 224 32 72035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6709x8_9 : Sum (page 6709) 256 31 52422 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6709x7_9 : Sum (page 6709) 224 63 124457 := join (a:=224) (n:=32) (m:=31) (z:=72035) (w:=52422) p6709x7_8 p6709x8_9
private theorem p6709x6_9 : Sum (page 6709) 192 95 59179 := join (a:=192) (n:=32) (m:=63) (z:=(-65278)) (w:=124457) p6709x6_7 p6709x7_9
private theorem p6709x4_9 : Sum (page 6709) 128 159 78780 := join (a:=128) (n:=64) (m:=95) (z:=19601) (w:=59179) p6709x4_6 p6709x6_9
private theorem p6709x0_9 : Sum (page 6709) 0 287 64393 := join (a:=0) (n:=128) (m:=159) (z:=(-14387)) (w:=78780) p6709x0_4 p6709x4_9
private theorem r6709 : Mixed 6709 6710 := rect_one (certify (K:=507) (blocks:=287) (s:=(-3)) (t:=64393) (by decide +kernel) s6709x0_3 p6709x0_9 (by decide +kernel))
private theorem g6709 : Mixed 6710 6719 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02188200602) (by decide +kernel))
private theorem h0_1 : Mixed 6301 6302 := r6301
private theorem h1_2 : Mixed 6302 6311 := g6301
private theorem h2_3 : Mixed 6311 6312 := r6311
private theorem h1_3 : Mixed 6302 6312 := mixed_join (b:=6311) h1_2 h2_3
private theorem h0_3 : Mixed 6301 6312 := mixed_join (b:=6302) h0_1 h1_3
private theorem h3_4 : Mixed 6312 6317 := g6311
private theorem h4_5 : Mixed 6317 6318 := r6317
private theorem h5_6 : Mixed 6318 6323 := g6317
private theorem h4_6 : Mixed 6317 6323 := mixed_join (b:=6318) h4_5 h5_6
private theorem h3_6 : Mixed 6312 6323 := mixed_join (b:=6317) h3_4 h4_6
private theorem h0_6 : Mixed 6301 6323 := mixed_join (b:=6312) h0_3 h3_6
private theorem h6_7 : Mixed 6323 6324 := r6323
private theorem h7_8 : Mixed 6324 6329 := g6323
private theorem h8_9 : Mixed 6329 6330 := r6329
private theorem h7_9 : Mixed 6324 6330 := mixed_join (b:=6329) h7_8 h8_9
private theorem h6_9 : Mixed 6323 6330 := mixed_join (b:=6324) h6_7 h7_9
private theorem h9_10 : Mixed 6330 6337 := g6329
private theorem h10_11 : Mixed 6337 6338 := r6337
private theorem h11_12 : Mixed 6338 6343 := g6337
private theorem h10_12 : Mixed 6337 6343 := mixed_join (b:=6338) h10_11 h11_12
private theorem h9_12 : Mixed 6330 6343 := mixed_join (b:=6337) h9_10 h10_12
private theorem h6_12 : Mixed 6323 6343 := mixed_join (b:=6330) h6_9 h9_12
private theorem h0_12 : Mixed 6301 6343 := mixed_join (b:=6323) h0_6 h6_12
private theorem h12_13 : Mixed 6343 6344 := r6343
private theorem h13_14 : Mixed 6344 6353 := g6343
private theorem h14_15 : Mixed 6353 6354 := r6353
private theorem h13_15 : Mixed 6344 6354 := mixed_join (b:=6353) h13_14 h14_15
private theorem h12_15 : Mixed 6343 6354 := mixed_join (b:=6344) h12_13 h13_15
private theorem h15_16 : Mixed 6354 6359 := g6353
private theorem h16_17 : Mixed 6359 6360 := r6359
private theorem h17_18 : Mixed 6360 6361 := g6359
private theorem h16_18 : Mixed 6359 6361 := mixed_join (b:=6360) h16_17 h17_18
private theorem h15_18 : Mixed 6354 6361 := mixed_join (b:=6359) h15_16 h16_18
private theorem h12_18 : Mixed 6343 6361 := mixed_join (b:=6354) h12_15 h15_18
private theorem h18_19 : Mixed 6361 6362 := r6361
private theorem h19_20 : Mixed 6362 6367 := g6361
private theorem h20_21 : Mixed 6367 6368 := r6367
private theorem h19_21 : Mixed 6362 6368 := mixed_join (b:=6367) h19_20 h20_21
private theorem h18_21 : Mixed 6361 6368 := mixed_join (b:=6362) h18_19 h19_21
private theorem h21_22 : Mixed 6368 6373 := g6367
private theorem h22_23 : Mixed 6373 6374 := r6373
private theorem h23_24 : Mixed 6374 6379 := g6373
private theorem h22_24 : Mixed 6373 6379 := mixed_join (b:=6374) h22_23 h23_24
private theorem h21_24 : Mixed 6368 6379 := mixed_join (b:=6373) h21_22 h22_24
private theorem h18_24 : Mixed 6361 6379 := mixed_join (b:=6368) h18_21 h21_24
private theorem h12_24 : Mixed 6343 6379 := mixed_join (b:=6361) h12_18 h18_24
private theorem h0_24 : Mixed 6301 6379 := mixed_join (b:=6343) h0_12 h12_24
private theorem h24_25 : Mixed 6379 6380 := r6379
private theorem h25_26 : Mixed 6380 6389 := g6379
private theorem h26_27 : Mixed 6389 6390 := r6389
private theorem h25_27 : Mixed 6380 6390 := mixed_join (b:=6389) h25_26 h26_27
private theorem h24_27 : Mixed 6379 6390 := mixed_join (b:=6380) h24_25 h25_27
private theorem h27_28 : Mixed 6390 6397 := g6389
private theorem h28_29 : Mixed 6397 6398 := r6397
private theorem h29_30 : Mixed 6398 6421 := g6397
private theorem h28_30 : Mixed 6397 6421 := mixed_join (b:=6398) h28_29 h29_30
private theorem h27_30 : Mixed 6390 6421 := mixed_join (b:=6397) h27_28 h28_30
private theorem h24_30 : Mixed 6379 6421 := mixed_join (b:=6390) h24_27 h27_30
private theorem h30_31 : Mixed 6421 6422 := r6421
private theorem h31_32 : Mixed 6422 6427 := g6421
private theorem h32_33 : Mixed 6427 6428 := r6427
private theorem h31_33 : Mixed 6422 6428 := mixed_join (b:=6427) h31_32 h32_33
private theorem h30_33 : Mixed 6421 6428 := mixed_join (b:=6422) h30_31 h31_33
private theorem h33_34 : Mixed 6428 6449 := g6427
private theorem h34_35 : Mixed 6449 6450 := r6449
private theorem h35_36 : Mixed 6450 6451 := g6449
private theorem h34_36 : Mixed 6449 6451 := mixed_join (b:=6450) h34_35 h35_36
private theorem h33_36 : Mixed 6428 6451 := mixed_join (b:=6449) h33_34 h34_36
private theorem h30_36 : Mixed 6421 6451 := mixed_join (b:=6428) h30_33 h33_36
private theorem h24_36 : Mixed 6379 6451 := mixed_join (b:=6421) h24_30 h30_36
private theorem h36_37 : Mixed 6451 6452 := r6451
private theorem h37_38 : Mixed 6452 6469 := g6451
private theorem h38_39 : Mixed 6469 6470 := r6469
private theorem h37_39 : Mixed 6452 6470 := mixed_join (b:=6469) h37_38 h38_39
private theorem h36_39 : Mixed 6451 6470 := mixed_join (b:=6452) h36_37 h37_39
private theorem h39_40 : Mixed 6470 6473 := g6469
private theorem h40_41 : Mixed 6473 6474 := r6473
private theorem h41_42 : Mixed 6474 6481 := g6473
private theorem h40_42 : Mixed 6473 6481 := mixed_join (b:=6474) h40_41 h41_42
private theorem h39_42 : Mixed 6470 6481 := mixed_join (b:=6473) h39_40 h40_42
private theorem h36_42 : Mixed 6451 6481 := mixed_join (b:=6470) h36_39 h39_42
private theorem h42_43 : Mixed 6481 6482 := r6481
private theorem h43_44 : Mixed 6482 6491 := g6481
private theorem h44_45 : Mixed 6491 6492 := r6491
private theorem h43_45 : Mixed 6482 6492 := mixed_join (b:=6491) h43_44 h44_45
private theorem h42_45 : Mixed 6481 6492 := mixed_join (b:=6482) h42_43 h43_45
private theorem h45_46 : Mixed 6492 6521 := g6491
private theorem h46_47 : Mixed 6521 6522 := r6521
private theorem h47_48 : Mixed 6522 6529 := g6521
private theorem h46_48 : Mixed 6521 6529 := mixed_join (b:=6522) h46_47 h47_48
private theorem h45_48 : Mixed 6492 6529 := mixed_join (b:=6521) h45_46 h46_48
private theorem h42_48 : Mixed 6481 6529 := mixed_join (b:=6492) h42_45 h45_48
private theorem h36_48 : Mixed 6451 6529 := mixed_join (b:=6481) h36_42 h42_48
private theorem h24_48 : Mixed 6379 6529 := mixed_join (b:=6451) h24_36 h36_48
private theorem h0_48 : Mixed 6301 6529 := mixed_join (b:=6379) h0_24 h24_48
private theorem h48_49 : Mixed 6529 6530 := r6529
private theorem h49_50 : Mixed 6530 6547 := g6529
private theorem h50_51 : Mixed 6547 6548 := r6547
private theorem h49_51 : Mixed 6530 6548 := mixed_join (b:=6547) h49_50 h50_51
private theorem h48_51 : Mixed 6529 6548 := mixed_join (b:=6530) h48_49 h49_51
private theorem h51_52 : Mixed 6548 6551 := g6547
private theorem h52_53 : Mixed 6551 6552 := r6551
private theorem h53_54 : Mixed 6552 6553 := g6551
private theorem h52_54 : Mixed 6551 6553 := mixed_join (b:=6552) h52_53 h53_54
private theorem h51_54 : Mixed 6548 6553 := mixed_join (b:=6551) h51_52 h52_54
private theorem h48_54 : Mixed 6529 6553 := mixed_join (b:=6548) h48_51 h51_54
private theorem h54_55 : Mixed 6553 6554 := r6553
private theorem h55_56 : Mixed 6554 6561 := g6553
private theorem h56_57 : Mixed 6561 6562 := r6561
private theorem h55_57 : Mixed 6554 6562 := mixed_join (b:=6561) h55_56 h56_57
private theorem h54_57 : Mixed 6553 6562 := mixed_join (b:=6554) h54_55 h55_57
private theorem h57_58 : Mixed 6562 6563 := g6561
private theorem h58_59 : Mixed 6563 6564 := r6563
private theorem h59_60 : Mixed 6564 6569 := g6563
private theorem h58_60 : Mixed 6563 6569 := mixed_join (b:=6564) h58_59 h59_60
private theorem h57_60 : Mixed 6562 6569 := mixed_join (b:=6563) h57_58 h58_60
private theorem h54_60 : Mixed 6553 6569 := mixed_join (b:=6562) h54_57 h57_60
private theorem h48_60 : Mixed 6529 6569 := mixed_join (b:=6553) h48_54 h54_60
private theorem h60_61 : Mixed 6569 6570 := r6569
private theorem h61_62 : Mixed 6570 6571 := g6569
private theorem h62_63 : Mixed 6571 6572 := r6571
private theorem h61_63 : Mixed 6570 6572 := mixed_join (b:=6571) h61_62 h62_63
private theorem h60_63 : Mixed 6569 6572 := mixed_join (b:=6570) h60_61 h61_63
private theorem h63_64 : Mixed 6572 6577 := g6571
private theorem h64_65 : Mixed 6577 6578 := r6577
private theorem h65_66 : Mixed 6578 6581 := g6577
private theorem h64_66 : Mixed 6577 6581 := mixed_join (b:=6578) h64_65 h65_66
private theorem h63_66 : Mixed 6572 6581 := mixed_join (b:=6577) h63_64 h64_66
private theorem h60_66 : Mixed 6569 6581 := mixed_join (b:=6572) h60_63 h63_66
private theorem h66_67 : Mixed 6581 6582 := r6581
private theorem h67_68 : Mixed 6582 6599 := g6581
private theorem h68_69 : Mixed 6599 6600 := r6599
private theorem h67_69 : Mixed 6582 6600 := mixed_join (b:=6599) h67_68 h68_69
private theorem h66_69 : Mixed 6581 6600 := mixed_join (b:=6582) h66_67 h67_69
private theorem h69_70 : Mixed 6600 6607 := g6599
private theorem h70_71 : Mixed 6607 6608 := r6607
private theorem h71_72 : Mixed 6608 6619 := g6607
private theorem h70_72 : Mixed 6607 6619 := mixed_join (b:=6608) h70_71 h71_72
private theorem h69_72 : Mixed 6600 6619 := mixed_join (b:=6607) h69_70 h70_72
private theorem h66_72 : Mixed 6581 6619 := mixed_join (b:=6600) h66_69 h69_72
private theorem h60_72 : Mixed 6569 6619 := mixed_join (b:=6581) h60_66 h66_72
private theorem h48_72 : Mixed 6529 6619 := mixed_join (b:=6569) h48_60 h60_72
private theorem h72_73 : Mixed 6619 6620 := r6619
private theorem h73_74 : Mixed 6620 6637 := g6619
private theorem h74_75 : Mixed 6637 6638 := r6637
private theorem h73_75 : Mixed 6620 6638 := mixed_join (b:=6637) h73_74 h74_75
private theorem h72_75 : Mixed 6619 6638 := mixed_join (b:=6620) h72_73 h73_75
private theorem h75_76 : Mixed 6638 6653 := g6637
private theorem h76_77 : Mixed 6653 6654 := r6653
private theorem h77_78 : Mixed 6654 6659 := g6653
private theorem h76_78 : Mixed 6653 6659 := mixed_join (b:=6654) h76_77 h77_78
private theorem h75_78 : Mixed 6638 6659 := mixed_join (b:=6653) h75_76 h76_78
private theorem h72_78 : Mixed 6619 6659 := mixed_join (b:=6638) h72_75 h75_78
private theorem h78_79 : Mixed 6659 6660 := r6659
private theorem h79_80 : Mixed 6660 6661 := g6659
private theorem h80_81 : Mixed 6661 6662 := r6661
private theorem h79_81 : Mixed 6660 6662 := mixed_join (b:=6661) h79_80 h80_81
private theorem h78_81 : Mixed 6659 6662 := mixed_join (b:=6660) h78_79 h79_81
private theorem h81_82 : Mixed 6662 6673 := g6661
private theorem h82_83 : Mixed 6673 6674 := r6673
private theorem h83_84 : Mixed 6674 6679 := g6673
private theorem h82_84 : Mixed 6673 6679 := mixed_join (b:=6674) h82_83 h83_84
private theorem h81_84 : Mixed 6662 6679 := mixed_join (b:=6673) h81_82 h82_84
private theorem h78_84 : Mixed 6659 6679 := mixed_join (b:=6662) h78_81 h81_84
private theorem h72_84 : Mixed 6619 6679 := mixed_join (b:=6659) h72_78 h78_84
private theorem h84_85 : Mixed 6679 6680 := r6679
private theorem h85_86 : Mixed 6680 6689 := g6679
private theorem h86_87 : Mixed 6689 6690 := r6689
private theorem h85_87 : Mixed 6680 6690 := mixed_join (b:=6689) h85_86 h86_87
private theorem h84_87 : Mixed 6679 6690 := mixed_join (b:=6680) h84_85 h85_87
private theorem h87_88 : Mixed 6690 6691 := g6689
private theorem h88_89 : Mixed 6691 6692 := r6691
private theorem h89_90 : Mixed 6692 6701 := g6691
private theorem h88_90 : Mixed 6691 6701 := mixed_join (b:=6692) h88_89 h89_90
private theorem h87_90 : Mixed 6690 6701 := mixed_join (b:=6691) h87_88 h88_90
private theorem h84_90 : Mixed 6679 6701 := mixed_join (b:=6690) h84_87 h87_90
private theorem h90_91 : Mixed 6701 6702 := r6701
private theorem h91_92 : Mixed 6702 6703 := g6701
private theorem h92_93 : Mixed 6703 6704 := r6703
private theorem h91_93 : Mixed 6702 6704 := mixed_join (b:=6703) h91_92 h92_93
private theorem h90_93 : Mixed 6701 6704 := mixed_join (b:=6702) h90_91 h91_93
private theorem h93_94 : Mixed 6704 6709 := g6703
private theorem h94_95 : Mixed 6709 6710 := r6709
private theorem h95_96 : Mixed 6710 6719 := g6709
private theorem h94_96 : Mixed 6709 6719 := mixed_join (b:=6710) h94_95 h95_96
private theorem h93_96 : Mixed 6704 6719 := mixed_join (b:=6709) h93_94 h94_96
private theorem h90_96 : Mixed 6701 6719 := mixed_join (b:=6704) h90_93 h93_96
private theorem h84_96 : Mixed 6679 6719 := mixed_join (b:=6701) h84_90 h90_96
private theorem h72_96 : Mixed 6619 6719 := mixed_join (b:=6679) h72_84 h84_96
private theorem h48_96 : Mixed 6529 6719 := mixed_join (b:=6619) h48_72 h72_96
private theorem h0_96 : Mixed 6301 6719 := mixed_join (b:=6529) h0_48 h48_96
public theorem rows : Mixed 6301 6719 := h0_96
end ButheNumeric.Rect.RectGroup018
