module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup006
private theorem s1663x0_1 : Sum (candidate 1663) 1 192 (-4537) := checked (by decide +kernel)
private theorem s1663x1_2 : Sum (candidate 1663) 193 192 10874 := checked (by decide +kernel)
private theorem s1663x2_3 : Sum (candidate 1663) 385 192 (-2790) := checked (by decide +kernel)
private theorem s1663x1_3 : Sum (candidate 1663) 193 384 8084 := join (a:=193) (n:=192) (m:=192) (z:=10874) (w:=(-2790)) s1663x1_2 s1663x2_3
private theorem s1663x0_3 : Sum (candidate 1663) 1 576 3547 := join (a:=1) (n:=192) (m:=384) (z:=(-4537)) (w:=8084) s1663x0_1 s1663x1_3
private theorem s1663x3_4 : Sum (candidate 1663) 577 192 (-13938) := checked (by decide +kernel)
private theorem s1663x4_5 : Sum (candidate 1663) 769 192 21175 := checked (by decide +kernel)
private theorem s1663x5_6 : Sum (candidate 1663) 961 61 (-12457) := checked (by decide +kernel)
private theorem s1663x4_6 : Sum (candidate 1663) 769 253 8718 := join (a:=769) (n:=192) (m:=61) (z:=21175) (w:=(-12457)) s1663x4_5 s1663x5_6
private theorem s1663x3_6 : Sum (candidate 1663) 577 445 (-5220) := join (a:=577) (n:=192) (m:=253) (z:=(-13938)) (w:=8718) s1663x3_4 s1663x4_6
private theorem s1663x0_6 : Sum (candidate 1663) 1 1021 (-1673) := join (a:=1) (n:=576) (m:=445) (z:=3547) (w:=(-5220)) s1663x0_3 s1663x3_6
private theorem p1663x0_1 : Sum (page 1663) 0 32 553883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x1_2 : Sum (page 1663) 32 32 (-446370) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x0_2 : Sum (page 1663) 0 64 107513 := join (a:=0) (n:=32) (m:=32) (z:=553883) (w:=(-446370)) p1663x0_1 p1663x1_2
private theorem p1663x2_3 : Sum (page 1663) 64 32 (-570377) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x3_4 : Sum (page 1663) 96 32 404572 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x2_4 : Sum (page 1663) 64 64 (-165805) := join (a:=64) (n:=32) (m:=32) (z:=(-570377)) (w:=404572) p1663x2_3 p1663x3_4
private theorem p1663x0_4 : Sum (page 1663) 0 128 (-58292) := join (a:=0) (n:=64) (m:=64) (z:=107513) (w:=(-165805)) p1663x0_2 p1663x2_4
private theorem p1663x4_5 : Sum (page 1663) 128 32 60143 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x5_6 : Sum (page 1663) 160 32 19494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x4_6 : Sum (page 1663) 128 64 79637 := join (a:=128) (n:=32) (m:=32) (z:=60143) (w:=19494) p1663x4_5 p1663x5_6
private theorem p1663x6_7 : Sum (page 1663) 192 32 (-263545) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x7_8 : Sum (page 1663) 224 32 290793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x8_9 : Sum (page 1663) 256 32 235917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x7_9 : Sum (page 1663) 224 64 526710 := join (a:=224) (n:=32) (m:=32) (z:=290793) (w:=235917) p1663x7_8 p1663x8_9
private theorem p1663x6_9 : Sum (page 1663) 192 96 263165 := join (a:=192) (n:=32) (m:=64) (z:=(-263545)) (w:=526710) p1663x6_7 p1663x7_9
private theorem p1663x4_9 : Sum (page 1663) 128 160 342802 := join (a:=128) (n:=64) (m:=96) (z:=79637) (w:=263165) p1663x4_6 p1663x6_9
private theorem p1663x0_9 : Sum (page 1663) 0 288 284510 := join (a:=0) (n:=128) (m:=160) (z:=(-58292)) (w:=342802) p1663x0_4 p1663x4_9
private theorem p1663x9_10 : Sum (page 1663) 288 32 (-419009) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x10_11 : Sum (page 1663) 320 32 (-135168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x9_11 : Sum (page 1663) 288 64 (-554177) := join (a:=288) (n:=32) (m:=32) (z:=(-419009)) (w:=(-135168)) p1663x9_10 p1663x10_11
private theorem p1663x11_12 : Sum (page 1663) 352 32 251808 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x12_13 : Sum (page 1663) 384 32 192439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x11_13 : Sum (page 1663) 352 64 444247 := join (a:=352) (n:=32) (m:=32) (z:=251808) (w:=192439) p1663x11_12 p1663x12_13
private theorem p1663x9_13 : Sum (page 1663) 288 128 (-109930) := join (a:=288) (n:=64) (m:=64) (z:=(-554177)) (w:=444247) p1663x9_11 p1663x11_13
private theorem p1663x13_14 : Sum (page 1663) 416 32 (-5935) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x14_15 : Sum (page 1663) 448 32 (-133827) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x13_15 : Sum (page 1663) 416 64 (-139762) := join (a:=416) (n:=32) (m:=32) (z:=(-5935)) (w:=(-133827)) p1663x13_14 p1663x14_15
private theorem p1663x15_16 : Sum (page 1663) 480 32 (-170583) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x16_17 : Sum (page 1663) 512 32 145784 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x17_18 : Sum (page 1663) 544 31 (-166600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1663x16_18 : Sum (page 1663) 512 63 (-20816) := join (a:=512) (n:=32) (m:=31) (z:=145784) (w:=(-166600)) p1663x16_17 p1663x17_18
private theorem p1663x15_18 : Sum (page 1663) 480 95 (-191399) := join (a:=480) (n:=32) (m:=63) (z:=(-170583)) (w:=(-20816)) p1663x15_16 p1663x16_18
private theorem p1663x13_18 : Sum (page 1663) 416 159 (-331161) := join (a:=416) (n:=64) (m:=95) (z:=(-139762)) (w:=(-191399)) p1663x13_15 p1663x15_18
private theorem p1663x9_18 : Sum (page 1663) 288 287 (-441091) := join (a:=288) (n:=128) (m:=159) (z:=(-109930)) (w:=(-331161)) p1663x9_13 p1663x13_18
private theorem p1663x0_18 : Sum (page 1663) 0 575 (-156581) := join (a:=0) (n:=288) (m:=287) (z:=284510) (w:=(-441091)) p1663x0_9 p1663x9_18
private theorem r1663 : Mixed 1663 1664 := rect_one (certify (K:=1021) (blocks:=575) (s:=(-1673)) (t:=(-156581)) (by decide +kernel) s1663x0_6 p1663x0_18 (by decide +kernel))
private theorem g1663 : Mixed 1664 1667 := from_sparse (skip_interval (n:=3) (w:=0x8120d) (by decide +kernel))
private theorem s1667x0_1 : Sum (candidate 1667) 1 192 (-4345) := checked (by decide +kernel)
private theorem s1667x1_2 : Sum (candidate 1667) 193 192 10297 := checked (by decide +kernel)
private theorem s1667x2_3 : Sum (candidate 1667) 385 192 (-2287) := checked (by decide +kernel)
private theorem s1667x1_3 : Sum (candidate 1667) 193 384 8010 := join (a:=193) (n:=192) (m:=192) (z:=10297) (w:=(-2287)) s1667x1_2 s1667x2_3
private theorem s1667x0_3 : Sum (candidate 1667) 1 576 3665 := join (a:=1) (n:=192) (m:=384) (z:=(-4345)) (w:=8010) s1667x0_1 s1667x1_3
private theorem s1667x3_4 : Sum (candidate 1667) 577 192 (-14082) := checked (by decide +kernel)
private theorem s1667x4_5 : Sum (candidate 1667) 769 192 20693 := checked (by decide +kernel)
private theorem s1667x5_6 : Sum (candidate 1667) 961 58 (-11981) := checked (by decide +kernel)
private theorem s1667x4_6 : Sum (candidate 1667) 769 250 8712 := join (a:=769) (n:=192) (m:=58) (z:=20693) (w:=(-11981)) s1667x4_5 s1667x5_6
private theorem s1667x3_6 : Sum (candidate 1667) 577 442 (-5370) := join (a:=577) (n:=192) (m:=250) (z:=(-14082)) (w:=8712) s1667x3_4 s1667x4_6
private theorem s1667x0_6 : Sum (candidate 1667) 1 1018 (-1705) := join (a:=1) (n:=576) (m:=442) (z:=3665) (w:=(-5370)) s1667x0_3 s1667x3_6
private theorem p1667x0_1 : Sum (page 1667) 0 32 552585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x1_2 : Sum (page 1667) 32 32 (-445333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x0_2 : Sum (page 1667) 0 64 107252 := join (a:=0) (n:=32) (m:=32) (z:=552585) (w:=(-445333)) p1667x0_1 p1667x1_2
private theorem p1667x2_3 : Sum (page 1667) 64 32 (-569000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x3_4 : Sum (page 1667) 96 32 403536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x2_4 : Sum (page 1667) 64 64 (-165464) := join (a:=64) (n:=32) (m:=32) (z:=(-569000)) (w:=403536) p1667x2_3 p1667x3_4
private theorem p1667x0_4 : Sum (page 1667) 0 128 (-58212) := join (a:=0) (n:=64) (m:=64) (z:=107252) (w:=(-165464)) p1667x0_2 p1667x2_4
private theorem p1667x4_5 : Sum (page 1667) 128 32 60021 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x5_6 : Sum (page 1667) 160 32 19373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x4_6 : Sum (page 1667) 128 64 79394 := join (a:=128) (n:=32) (m:=32) (z:=60021) (w:=19373) p1667x4_5 p1667x5_6
private theorem p1667x6_7 : Sum (page 1667) 192 32 (-262890) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x7_8 : Sum (page 1667) 224 32 290199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x8_9 : Sum (page 1667) 256 32 235432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x7_9 : Sum (page 1667) 224 64 525631 := join (a:=224) (n:=32) (m:=32) (z:=290199) (w:=235432) p1667x7_8 p1667x8_9
private theorem p1667x6_9 : Sum (page 1667) 192 96 262741 := join (a:=192) (n:=32) (m:=64) (z:=(-262890)) (w:=525631) p1667x6_7 p1667x7_9
private theorem p1667x4_9 : Sum (page 1667) 128 160 342135 := join (a:=128) (n:=64) (m:=96) (z:=79394) (w:=262741) p1667x4_6 p1667x6_9
private theorem p1667x0_9 : Sum (page 1667) 0 288 283923 := join (a:=0) (n:=128) (m:=160) (z:=(-58212)) (w:=342135) p1667x0_4 p1667x4_9
private theorem p1667x9_10 : Sum (page 1667) 288 32 (-417993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x10_11 : Sum (page 1667) 320 32 (-134829) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x9_11 : Sum (page 1667) 288 64 (-552822) := join (a:=288) (n:=32) (m:=32) (z:=(-417993)) (w:=(-134829)) p1667x9_10 p1667x10_11
private theorem p1667x11_12 : Sum (page 1667) 352 32 251175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x12_13 : Sum (page 1667) 384 32 192072 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x11_13 : Sum (page 1667) 352 64 443247 := join (a:=352) (n:=32) (m:=32) (z:=251175) (w:=192072) p1667x11_12 p1667x12_13
private theorem p1667x9_13 : Sum (page 1667) 288 128 (-109575) := join (a:=288) (n:=64) (m:=64) (z:=(-552822)) (w:=443247) p1667x9_11 p1667x11_13
private theorem p1667x13_14 : Sum (page 1667) 416 32 (-5987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x14_15 : Sum (page 1667) 448 32 (-133521) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x13_15 : Sum (page 1667) 416 64 (-139508) := join (a:=416) (n:=32) (m:=32) (z:=(-5987)) (w:=(-133521)) p1667x13_14 p1667x14_15
private theorem p1667x15_16 : Sum (page 1667) 480 32 (-170151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x16_17 : Sum (page 1667) 512 32 145394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x17_18 : Sum (page 1667) 544 31 (-166167) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1667x16_18 : Sum (page 1667) 512 63 (-20773) := join (a:=512) (n:=32) (m:=31) (z:=145394) (w:=(-166167)) p1667x16_17 p1667x17_18
private theorem p1667x15_18 : Sum (page 1667) 480 95 (-190924) := join (a:=480) (n:=32) (m:=63) (z:=(-170151)) (w:=(-20773)) p1667x15_16 p1667x16_18
private theorem p1667x13_18 : Sum (page 1667) 416 159 (-330432) := join (a:=416) (n:=64) (m:=95) (z:=(-139508)) (w:=(-190924)) p1667x13_15 p1667x15_18
private theorem p1667x9_18 : Sum (page 1667) 288 287 (-440007) := join (a:=288) (n:=128) (m:=159) (z:=(-109575)) (w:=(-330432)) p1667x9_13 p1667x13_18
private theorem p1667x0_18 : Sum (page 1667) 0 575 (-156084) := join (a:=0) (n:=288) (m:=287) (z:=283923) (w:=(-440007)) p1667x0_9 p1667x9_18
private theorem r1667 : Mixed 1667 1668 := rect_one (certify (K:=1018) (blocks:=575) (s:=(-1705)) (t:=(-156084)) (by decide +kernel) s1667x0_6 p1667x0_18 (by decide +kernel))
private theorem g1667 : Mixed 1668 1669 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s1669x0_1 : Sum (candidate 1669) 1 192 (-4900) := checked (by decide +kernel)
private theorem s1669x1_2 : Sum (candidate 1669) 193 192 10508 := checked (by decide +kernel)
private theorem s1669x2_3 : Sum (candidate 1669) 385 192 (-1987) := checked (by decide +kernel)
private theorem s1669x1_3 : Sum (candidate 1669) 193 384 8521 := join (a:=193) (n:=192) (m:=192) (z:=10508) (w:=(-1987)) s1669x1_2 s1669x2_3
private theorem s1669x0_3 : Sum (candidate 1669) 1 576 3621 := join (a:=1) (n:=192) (m:=384) (z:=(-4900)) (w:=8521) s1669x0_1 s1669x1_3
private theorem s1669x3_4 : Sum (candidate 1669) 577 192 (-14208) := checked (by decide +kernel)
private theorem s1669x4_5 : Sum (candidate 1669) 769 192 20478 := checked (by decide +kernel)
private theorem s1669x5_6 : Sum (candidate 1669) 961 59 (-12028) := checked (by decide +kernel)
private theorem s1669x4_6 : Sum (candidate 1669) 769 251 8450 := join (a:=769) (n:=192) (m:=59) (z:=20478) (w:=(-12028)) s1669x4_5 s1669x5_6
private theorem s1669x3_6 : Sum (candidate 1669) 577 443 (-5758) := join (a:=577) (n:=192) (m:=251) (z:=(-14208)) (w:=8450) s1669x3_4 s1669x4_6
private theorem s1669x0_6 : Sum (candidate 1669) 1 1019 (-2137) := join (a:=1) (n:=576) (m:=443) (z:=3621) (w:=(-5758)) s1669x0_3 s1669x3_6
private theorem p1669x0_1 : Sum (page 1669) 0 32 551964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x1_2 : Sum (page 1669) 32 32 (-444854) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x0_2 : Sum (page 1669) 0 64 107110 := join (a:=0) (n:=32) (m:=32) (z:=551964) (w:=(-444854)) p1669x0_1 p1669x1_2
private theorem p1669x2_3 : Sum (page 1669) 64 32 (-568294) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x3_4 : Sum (page 1669) 96 32 403130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x2_4 : Sum (page 1669) 64 64 (-165164) := join (a:=64) (n:=32) (m:=32) (z:=(-568294)) (w:=403130) p1669x2_3 p1669x3_4
private theorem p1669x0_4 : Sum (page 1669) 0 128 (-58054) := join (a:=0) (n:=64) (m:=64) (z:=107110) (w:=(-165164)) p1669x0_2 p1669x2_4
private theorem p1669x4_5 : Sum (page 1669) 128 32 59822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x5_6 : Sum (page 1669) 160 32 19417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x4_6 : Sum (page 1669) 128 64 79239 := join (a:=128) (n:=32) (m:=32) (z:=59822) (w:=19417) p1669x4_5 p1669x5_6
private theorem p1669x6_7 : Sum (page 1669) 192 32 (-262516) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x7_8 : Sum (page 1669) 224 32 289862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x8_9 : Sum (page 1669) 256 32 235150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x7_9 : Sum (page 1669) 224 64 525012 := join (a:=224) (n:=32) (m:=32) (z:=289862) (w:=235150) p1669x7_8 p1669x8_9
private theorem p1669x6_9 : Sum (page 1669) 192 96 262496 := join (a:=192) (n:=32) (m:=64) (z:=(-262516)) (w:=525012) p1669x6_7 p1669x7_9
private theorem p1669x4_9 : Sum (page 1669) 128 160 341735 := join (a:=128) (n:=64) (m:=96) (z:=79239) (w:=262496) p1669x4_6 p1669x6_9
private theorem p1669x0_9 : Sum (page 1669) 0 288 283681 := join (a:=0) (n:=128) (m:=160) (z:=(-58054)) (w:=341735) p1669x0_4 p1669x4_9
private theorem p1669x9_10 : Sum (page 1669) 288 32 (-417466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x10_11 : Sum (page 1669) 320 32 (-134667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x9_11 : Sum (page 1669) 288 64 (-552133) := join (a:=288) (n:=32) (m:=32) (z:=(-417466)) (w:=(-134667)) p1669x9_10 p1669x10_11
private theorem p1669x11_12 : Sum (page 1669) 352 32 250895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x12_13 : Sum (page 1669) 384 32 191771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x11_13 : Sum (page 1669) 352 64 442666 := join (a:=352) (n:=32) (m:=32) (z:=250895) (w:=191771) p1669x11_12 p1669x12_13
private theorem p1669x9_13 : Sum (page 1669) 288 128 (-109467) := join (a:=288) (n:=64) (m:=64) (z:=(-552133)) (w:=442666) p1669x9_11 p1669x11_13
private theorem p1669x13_14 : Sum (page 1669) 416 32 (-5925) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x14_15 : Sum (page 1669) 448 32 (-133425) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x13_15 : Sum (page 1669) 416 64 (-139350) := join (a:=416) (n:=32) (m:=32) (z:=(-5925)) (w:=(-133425)) p1669x13_14 p1669x14_15
private theorem p1669x15_16 : Sum (page 1669) 480 32 (-169870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x16_17 : Sum (page 1669) 512 32 145207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x17_18 : Sum (page 1669) 544 30 (-171103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1669x16_18 : Sum (page 1669) 512 62 (-25896) := join (a:=512) (n:=32) (m:=30) (z:=145207) (w:=(-171103)) p1669x16_17 p1669x17_18
private theorem p1669x15_18 : Sum (page 1669) 480 94 (-195766) := join (a:=480) (n:=32) (m:=62) (z:=(-169870)) (w:=(-25896)) p1669x15_16 p1669x16_18
private theorem p1669x13_18 : Sum (page 1669) 416 158 (-335116) := join (a:=416) (n:=64) (m:=94) (z:=(-139350)) (w:=(-195766)) p1669x13_15 p1669x15_18
private theorem p1669x9_18 : Sum (page 1669) 288 286 (-444583) := join (a:=288) (n:=128) (m:=158) (z:=(-109467)) (w:=(-335116)) p1669x9_13 p1669x13_18
private theorem p1669x0_18 : Sum (page 1669) 0 574 (-160902) := join (a:=0) (n:=288) (m:=286) (z:=283681) (w:=(-444583)) p1669x0_9 p1669x9_18
private theorem r1669 : Mixed 1669 1670 := rect_one (certify (K:=1019) (blocks:=574) (s:=(-2137)) (t:=(-160902)) (by decide +kernel) s1669x0_6 p1669x0_18 (by decide +kernel))
private theorem g1669 : Mixed 1670 1681 := from_sparse (skip_interval (n:=11) (w:=0x402e02018103202038200602) (by decide +kernel))
private theorem s1681x0_1 : Sum (candidate 1681) 1 192 (-4308) := checked (by decide +kernel)
private theorem s1681x1_2 : Sum (candidate 1681) 193 192 9635 := checked (by decide +kernel)
private theorem s1681x2_3 : Sum (candidate 1681) 385 192 (-1013) := checked (by decide +kernel)
private theorem s1681x1_3 : Sum (candidate 1681) 193 384 8622 := join (a:=193) (n:=192) (m:=192) (z:=9635) (w:=(-1013)) s1681x1_2 s1681x2_3
private theorem s1681x0_3 : Sum (candidate 1681) 1 576 4314 := join (a:=1) (n:=192) (m:=384) (z:=(-4308)) (w:=8622) s1681x0_1 s1681x1_3
private theorem s1681x3_4 : Sum (candidate 1681) 577 192 (-14600) := checked (by decide +kernel)
private theorem s1681x4_5 : Sum (candidate 1681) 769 192 18985 := checked (by decide +kernel)
private theorem s1681x5_6 : Sum (candidate 1681) 961 55 (-11035) := checked (by decide +kernel)
private theorem s1681x4_6 : Sum (candidate 1681) 769 247 7950 := join (a:=769) (n:=192) (m:=55) (z:=18985) (w:=(-11035)) s1681x4_5 s1681x5_6
private theorem s1681x3_6 : Sum (candidate 1681) 577 439 (-6650) := join (a:=577) (n:=192) (m:=247) (z:=(-14600)) (w:=7950) s1681x3_4 s1681x4_6
private theorem s1681x0_6 : Sum (candidate 1681) 1 1015 (-2336) := join (a:=1) (n:=576) (m:=439) (z:=4314) (w:=(-6650)) s1681x0_3 s1681x3_6
private theorem p1681x0_1 : Sum (page 1681) 0 32 548022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x1_2 : Sum (page 1681) 32 32 (-441633) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x0_2 : Sum (page 1681) 0 64 106389 := join (a:=0) (n:=32) (m:=32) (z:=548022) (w:=(-441633)) p1681x0_1 p1681x1_2
private theorem p1681x2_3 : Sum (page 1681) 64 32 (-564272) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x3_4 : Sum (page 1681) 96 32 400201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x2_4 : Sum (page 1681) 64 64 (-164071) := join (a:=64) (n:=32) (m:=32) (z:=(-564272)) (w:=400201) p1681x2_3 p1681x3_4
private theorem p1681x0_4 : Sum (page 1681) 0 128 (-57682) := join (a:=0) (n:=64) (m:=64) (z:=106389) (w:=(-164071)) p1681x0_2 p1681x2_4
private theorem p1681x4_5 : Sum (page 1681) 128 32 59508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x5_6 : Sum (page 1681) 160 32 19278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x4_6 : Sum (page 1681) 128 64 78786 := join (a:=128) (n:=32) (m:=32) (z:=59508) (w:=19278) p1681x4_5 p1681x5_6
private theorem p1681x6_7 : Sum (page 1681) 192 32 (-260637) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x7_8 : Sum (page 1681) 224 32 287695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x8_9 : Sum (page 1681) 256 32 233524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x7_9 : Sum (page 1681) 224 64 521219 := join (a:=224) (n:=32) (m:=32) (z:=287695) (w:=233524) p1681x7_8 p1681x8_9
private theorem p1681x6_9 : Sum (page 1681) 192 96 260582 := join (a:=192) (n:=32) (m:=64) (z:=(-260637)) (w:=521219) p1681x6_7 p1681x7_9
private theorem p1681x4_9 : Sum (page 1681) 128 160 339368 := join (a:=128) (n:=64) (m:=96) (z:=78786) (w:=260582) p1681x4_6 p1681x6_9
private theorem p1681x0_9 : Sum (page 1681) 0 288 281686 := join (a:=0) (n:=128) (m:=160) (z:=(-57682)) (w:=339368) p1681x0_4 p1681x4_9
private theorem p1681x9_10 : Sum (page 1681) 288 32 (-414541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x10_11 : Sum (page 1681) 320 32 (-133795) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x9_11 : Sum (page 1681) 288 64 (-548336) := join (a:=288) (n:=32) (m:=32) (z:=(-414541)) (w:=(-133795)) p1681x9_10 p1681x10_11
private theorem p1681x11_12 : Sum (page 1681) 352 32 249145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x12_13 : Sum (page 1681) 384 32 190454 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x11_13 : Sum (page 1681) 352 64 439599 := join (a:=352) (n:=32) (m:=32) (z:=249145) (w:=190454) p1681x11_12 p1681x12_13
private theorem p1681x9_13 : Sum (page 1681) 288 128 (-108737) := join (a:=288) (n:=64) (m:=64) (z:=(-548336)) (w:=439599) p1681x9_11 p1681x11_13
private theorem p1681x13_14 : Sum (page 1681) 416 32 (-5958) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x14_15 : Sum (page 1681) 448 32 (-132493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x13_15 : Sum (page 1681) 416 64 (-138451) := join (a:=416) (n:=32) (m:=32) (z:=(-5958)) (w:=(-132493)) p1681x13_14 p1681x14_15
private theorem p1681x15_16 : Sum (page 1681) 480 32 (-168670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x16_17 : Sum (page 1681) 512 32 144092 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x17_18 : Sum (page 1681) 544 28 (-96903) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1681x16_18 : Sum (page 1681) 512 60 47189 := join (a:=512) (n:=32) (m:=28) (z:=144092) (w:=(-96903)) p1681x16_17 p1681x17_18
private theorem p1681x15_18 : Sum (page 1681) 480 92 (-121481) := join (a:=480) (n:=32) (m:=60) (z:=(-168670)) (w:=47189) p1681x15_16 p1681x16_18
private theorem p1681x13_18 : Sum (page 1681) 416 156 (-259932) := join (a:=416) (n:=64) (m:=92) (z:=(-138451)) (w:=(-121481)) p1681x13_15 p1681x15_18
private theorem p1681x9_18 : Sum (page 1681) 288 284 (-368669) := join (a:=288) (n:=128) (m:=156) (z:=(-108737)) (w:=(-259932)) p1681x9_13 p1681x13_18
private theorem p1681x0_18 : Sum (page 1681) 0 572 (-86983) := join (a:=0) (n:=288) (m:=284) (z:=281686) (w:=(-368669)) p1681x0_9 p1681x9_18
private theorem r1681 : Mixed 1681 1682 := rect_one (certify (K:=1015) (blocks:=572) (s:=(-2336)) (t:=(-86983)) (by decide +kernel) s1681x0_6 p1681x0_18 (by decide +kernel))
private theorem g1681 : Mixed 1682 1693 := from_sparse (skip_interval (n:=11) (w:=0x102602018200e02028101202) (by decide +kernel))
private theorem s1693x0_1 : Sum (candidate 1693) 1 192 (-3505) := checked (by decide +kernel)
private theorem s1693x1_2 : Sum (candidate 1693) 193 192 8612 := checked (by decide +kernel)
private theorem s1693x2_3 : Sum (candidate 1693) 385 192 (-386) := checked (by decide +kernel)
private theorem s1693x1_3 : Sum (candidate 1693) 193 384 8226 := join (a:=193) (n:=192) (m:=192) (z:=8612) (w:=(-386)) s1693x1_2 s1693x2_3
private theorem s1693x0_3 : Sum (candidate 1693) 1 576 4721 := join (a:=1) (n:=192) (m:=384) (z:=(-3505)) (w:=8226) s1693x0_1 s1693x1_3
private theorem s1693x3_4 : Sum (candidate 1693) 577 192 (-14856) := checked (by decide +kernel)
private theorem s1693x4_5 : Sum (candidate 1693) 769 192 17086 := checked (by decide +kernel)
private theorem s1693x5_6 : Sum (candidate 1693) 961 51 (-9769) := checked (by decide +kernel)
private theorem s1693x4_6 : Sum (candidate 1693) 769 243 7317 := join (a:=769) (n:=192) (m:=51) (z:=17086) (w:=(-9769)) s1693x4_5 s1693x5_6
private theorem s1693x3_6 : Sum (candidate 1693) 577 435 (-7539) := join (a:=577) (n:=192) (m:=243) (z:=(-14856)) (w:=7317) s1693x3_4 s1693x4_6
private theorem s1693x0_6 : Sum (candidate 1693) 1 1011 (-2818) := join (a:=1) (n:=576) (m:=435) (z:=4721) (w:=(-7539)) s1693x0_3 s1693x3_6
private theorem p1693x0_1 : Sum (page 1693) 0 32 544157 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x1_2 : Sum (page 1693) 32 32 (-438480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x0_2 : Sum (page 1693) 0 64 105677 := join (a:=0) (n:=32) (m:=32) (z:=544157) (w:=(-438480)) p1693x0_1 p1693x1_2
private theorem p1693x2_3 : Sum (page 1693) 64 32 (-560226) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x3_4 : Sum (page 1693) 96 32 397314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x2_4 : Sum (page 1693) 64 64 (-162912) := join (a:=64) (n:=32) (m:=32) (z:=(-560226)) (w:=397314) p1693x2_3 p1693x3_4
private theorem p1693x0_4 : Sum (page 1693) 0 128 (-57235) := join (a:=0) (n:=64) (m:=64) (z:=105677) (w:=(-162912)) p1693x0_2 p1693x2_4
private theorem p1693x4_5 : Sum (page 1693) 128 32 58994 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x5_6 : Sum (page 1693) 160 32 19121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x4_6 : Sum (page 1693) 128 64 78115 := join (a:=128) (n:=32) (m:=32) (z:=58994) (w:=19121) p1693x4_5 p1693x5_6
private theorem p1693x6_7 : Sum (page 1693) 192 32 (-258821) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x7_8 : Sum (page 1693) 224 32 285677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x8_9 : Sum (page 1693) 256 32 231860 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x7_9 : Sum (page 1693) 224 64 517537 := join (a:=224) (n:=32) (m:=32) (z:=285677) (w:=231860) p1693x7_8 p1693x8_9
private theorem p1693x6_9 : Sum (page 1693) 192 96 258716 := join (a:=192) (n:=32) (m:=64) (z:=(-258821)) (w:=517537) p1693x6_7 p1693x7_9
private theorem p1693x4_9 : Sum (page 1693) 128 160 336831 := join (a:=128) (n:=64) (m:=96) (z:=78115) (w:=258716) p1693x4_6 p1693x6_9
private theorem p1693x0_9 : Sum (page 1693) 0 288 279596 := join (a:=0) (n:=128) (m:=160) (z:=(-57235)) (w:=336831) p1693x0_4 p1693x4_9
private theorem p1693x9_10 : Sum (page 1693) 288 32 (-411552) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x10_11 : Sum (page 1693) 320 32 (-132747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x9_11 : Sum (page 1693) 288 64 (-544299) := join (a:=288) (n:=32) (m:=32) (z:=(-411552)) (w:=(-132747)) p1693x9_10 p1693x10_11
private theorem p1693x11_12 : Sum (page 1693) 352 32 247401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x12_13 : Sum (page 1693) 384 32 189100 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x11_13 : Sum (page 1693) 352 64 436501 := join (a:=352) (n:=32) (m:=32) (z:=247401) (w:=189100) p1693x11_12 p1693x12_13
private theorem p1693x9_13 : Sum (page 1693) 288 128 (-107798) := join (a:=288) (n:=64) (m:=64) (z:=(-544299)) (w:=436501) p1693x9_11 p1693x11_13
private theorem p1693x13_14 : Sum (page 1693) 416 32 (-5865) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x14_15 : Sum (page 1693) 448 32 (-131454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x13_15 : Sum (page 1693) 416 64 (-137319) := join (a:=416) (n:=32) (m:=32) (z:=(-5865)) (w:=(-131454)) p1693x13_14 p1693x14_15
private theorem p1693x15_16 : Sum (page 1693) 480 32 (-167588) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x16_17 : Sum (page 1693) 512 32 143208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x17_18 : Sum (page 1693) 544 26 (-99281) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1693x16_18 : Sum (page 1693) 512 58 43927 := join (a:=512) (n:=32) (m:=26) (z:=143208) (w:=(-99281)) p1693x16_17 p1693x17_18
private theorem p1693x15_18 : Sum (page 1693) 480 90 (-123661) := join (a:=480) (n:=32) (m:=58) (z:=(-167588)) (w:=43927) p1693x15_16 p1693x16_18
private theorem p1693x13_18 : Sum (page 1693) 416 154 (-260980) := join (a:=416) (n:=64) (m:=90) (z:=(-137319)) (w:=(-123661)) p1693x13_15 p1693x15_18
private theorem p1693x9_18 : Sum (page 1693) 288 282 (-368778) := join (a:=288) (n:=128) (m:=154) (z:=(-107798)) (w:=(-260980)) p1693x9_13 p1693x13_18
private theorem p1693x0_18 : Sum (page 1693) 0 570 (-89182) := join (a:=0) (n:=288) (m:=282) (z:=279596) (w:=(-368778)) p1693x0_9 p1693x9_18
private theorem r1693 : Mixed 1693 1694 := rect_one (certify (K:=1011) (blocks:=570) (s:=(-2818)) (t:=(-89182)) (by decide +kernel) s1693x0_6 p1693x0_18 (by decide +kernel))
private theorem g1693 : Mixed 1694 1697 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s1697x0_1 : Sum (candidate 1697) 1 192 (-4134) := checked (by decide +kernel)
private theorem s1697x1_2 : Sum (candidate 1697) 193 192 8425 := checked (by decide +kernel)
private theorem s1697x2_3 : Sum (candidate 1697) 385 192 132 := checked (by decide +kernel)
private theorem s1697x1_3 : Sum (candidate 1697) 193 384 8557 := join (a:=193) (n:=192) (m:=192) (z:=8425) (w:=132) s1697x1_2 s1697x2_3
private theorem s1697x0_3 : Sum (candidate 1697) 1 576 4423 := join (a:=1) (n:=192) (m:=384) (z:=(-4134)) (w:=8557) s1697x0_1 s1697x1_3
private theorem s1697x3_4 : Sum (candidate 1697) 577 192 (-14194) := checked (by decide +kernel)
private theorem s1697x4_5 : Sum (candidate 1697) 769 192 16480 := checked (by decide +kernel)
private theorem s1697x5_6 : Sum (candidate 1697) 961 51 (-9519) := checked (by decide +kernel)
private theorem s1697x4_6 : Sum (candidate 1697) 769 243 6961 := join (a:=769) (n:=192) (m:=51) (z:=16480) (w:=(-9519)) s1697x4_5 s1697x5_6
private theorem s1697x3_6 : Sum (candidate 1697) 577 435 (-7233) := join (a:=577) (n:=192) (m:=243) (z:=(-14194)) (w:=6961) s1697x3_4 s1697x4_6
private theorem s1697x0_6 : Sum (candidate 1697) 1 1011 (-2810) := join (a:=1) (n:=576) (m:=435) (z:=4423) (w:=(-7233)) s1697x0_3 s1697x3_6
private theorem p1697x0_1 : Sum (page 1697) 0 32 542880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x1_2 : Sum (page 1697) 32 32 (-437447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x0_2 : Sum (page 1697) 0 64 105433 := join (a:=0) (n:=32) (m:=32) (z:=542880) (w:=(-437447)) p1697x0_1 p1697x1_2
private theorem p1697x2_3 : Sum (page 1697) 64 32 (-558866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x3_4 : Sum (page 1697) 96 32 396401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x2_4 : Sum (page 1697) 64 64 (-162465) := join (a:=64) (n:=32) (m:=32) (z:=(-558866)) (w:=396401) p1697x2_3 p1697x3_4
private theorem p1697x0_4 : Sum (page 1697) 0 128 (-57032) := join (a:=0) (n:=64) (m:=64) (z:=105433) (w:=(-162465)) p1697x0_2 p1697x2_4
private theorem p1697x4_5 : Sum (page 1697) 128 32 58891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x5_6 : Sum (page 1697) 160 32 19031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x4_6 : Sum (page 1697) 128 64 77922 := join (a:=128) (n:=32) (m:=32) (z:=58891) (w:=19031) p1697x4_5 p1697x5_6
private theorem p1697x6_7 : Sum (page 1697) 192 32 (-258202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x7_8 : Sum (page 1697) 224 32 284958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x8_9 : Sum (page 1697) 256 32 231298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x7_9 : Sum (page 1697) 224 64 516256 := join (a:=224) (n:=32) (m:=32) (z:=284958) (w:=231298) p1697x7_8 p1697x8_9
private theorem p1697x6_9 : Sum (page 1697) 192 96 258054 := join (a:=192) (n:=32) (m:=64) (z:=(-258202)) (w:=516256) p1697x6_7 p1697x7_9
private theorem p1697x4_9 : Sum (page 1697) 128 160 335976 := join (a:=128) (n:=64) (m:=96) (z:=77922) (w:=258054) p1697x4_6 p1697x6_9
private theorem p1697x0_9 : Sum (page 1697) 0 288 278944 := join (a:=0) (n:=128) (m:=160) (z:=(-57032)) (w:=335976) p1697x0_4 p1697x4_9
private theorem p1697x9_10 : Sum (page 1697) 288 32 (-410626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x10_11 : Sum (page 1697) 320 32 (-132453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x9_11 : Sum (page 1697) 288 64 (-543079) := join (a:=288) (n:=32) (m:=32) (z:=(-410626)) (w:=(-132453)) p1697x9_10 p1697x10_11
private theorem p1697x11_12 : Sum (page 1697) 352 32 246737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x12_13 : Sum (page 1697) 384 32 188614 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x11_13 : Sum (page 1697) 352 64 435351 := join (a:=352) (n:=32) (m:=32) (z:=246737) (w:=188614) p1697x11_12 p1697x12_13
private theorem p1697x9_13 : Sum (page 1697) 288 128 (-107728) := join (a:=288) (n:=64) (m:=64) (z:=(-543079)) (w:=435351) p1697x9_11 p1697x11_13
private theorem p1697x13_14 : Sum (page 1697) 416 32 (-5839) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x14_15 : Sum (page 1697) 448 32 (-131210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x13_15 : Sum (page 1697) 416 64 (-137049) := join (a:=416) (n:=32) (m:=32) (z:=(-5839)) (w:=(-131210)) p1697x13_14 p1697x14_15
private theorem p1697x15_16 : Sum (page 1697) 480 32 (-167106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x16_17 : Sum (page 1697) 512 32 142793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x17_18 : Sum (page 1697) 544 25 (-67703) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1697x16_18 : Sum (page 1697) 512 57 75090 := join (a:=512) (n:=32) (m:=25) (z:=142793) (w:=(-67703)) p1697x16_17 p1697x17_18
private theorem p1697x15_18 : Sum (page 1697) 480 89 (-92016) := join (a:=480) (n:=32) (m:=57) (z:=(-167106)) (w:=75090) p1697x15_16 p1697x16_18
private theorem p1697x13_18 : Sum (page 1697) 416 153 (-229065) := join (a:=416) (n:=64) (m:=89) (z:=(-137049)) (w:=(-92016)) p1697x13_15 p1697x15_18
private theorem p1697x9_18 : Sum (page 1697) 288 281 (-336793) := join (a:=288) (n:=128) (m:=153) (z:=(-107728)) (w:=(-229065)) p1697x9_13 p1697x13_18
private theorem p1697x0_18 : Sum (page 1697) 0 569 (-57849) := join (a:=0) (n:=288) (m:=281) (z:=278944) (w:=(-336793)) p1697x0_9 p1697x9_18
private theorem r1697 : Mixed 1697 1698 := rect_one (certify (K:=1011) (blocks:=569) (s:=(-2810)) (t:=(-57849)) (by decide +kernel) s1697x0_6 p1697x0_18 (by decide +kernel))
private theorem g1697 : Mixed 1698 1699 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s1699x0_1 : Sum (candidate 1699) 1 192 (-3069) := checked (by decide +kernel)
private theorem s1699x1_2 : Sum (candidate 1699) 193 192 8014 := checked (by decide +kernel)
private theorem s1699x2_3 : Sum (candidate 1699) 385 192 (-377) := checked (by decide +kernel)
private theorem s1699x1_3 : Sum (candidate 1699) 193 384 7637 := join (a:=193) (n:=192) (m:=192) (z:=8014) (w:=(-377)) s1699x1_2 s1699x2_3
private theorem s1699x0_3 : Sum (candidate 1699) 1 576 4568 := join (a:=1) (n:=192) (m:=384) (z:=(-3069)) (w:=7637) s1699x0_1 s1699x1_3
private theorem s1699x3_4 : Sum (candidate 1699) 577 192 (-14454) := checked (by decide +kernel)
private theorem s1699x4_5 : Sum (candidate 1699) 769 192 16183 := checked (by decide +kernel)
private theorem s1699x5_6 : Sum (candidate 1699) 961 50 (-9303) := checked (by decide +kernel)
private theorem s1699x4_6 : Sum (candidate 1699) 769 242 6880 := join (a:=769) (n:=192) (m:=50) (z:=16183) (w:=(-9303)) s1699x4_5 s1699x5_6
private theorem s1699x3_6 : Sum (candidate 1699) 577 434 (-7574) := join (a:=577) (n:=192) (m:=242) (z:=(-14454)) (w:=6880) s1699x3_4 s1699x4_6
private theorem s1699x0_6 : Sum (candidate 1699) 1 1010 (-3006) := join (a:=1) (n:=576) (m:=434) (z:=4568) (w:=(-7574)) s1699x0_3 s1699x3_6
private theorem p1699x0_1 : Sum (page 1699) 0 32 542165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x1_2 : Sum (page 1699) 32 32 (-436866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x0_2 : Sum (page 1699) 0 64 105299 := join (a:=0) (n:=32) (m:=32) (z:=542165) (w:=(-436866)) p1699x0_1 p1699x1_2
private theorem p1699x2_3 : Sum (page 1699) 64 32 (-558317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x3_4 : Sum (page 1699) 96 32 395925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x2_4 : Sum (page 1699) 64 64 (-162392) := join (a:=64) (n:=32) (m:=32) (z:=(-558317)) (w:=395925) p1699x2_3 p1699x3_4
private theorem p1699x0_4 : Sum (page 1699) 0 128 (-57093) := join (a:=0) (n:=64) (m:=64) (z:=105299) (w:=(-162392)) p1699x0_2 p1699x2_4
private theorem p1699x4_5 : Sum (page 1699) 128 32 58815 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x5_6 : Sum (page 1699) 160 32 19010 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x4_6 : Sum (page 1699) 128 64 77825 := join (a:=128) (n:=32) (m:=32) (z:=58815) (w:=19010) p1699x4_5 p1699x5_6
private theorem p1699x6_7 : Sum (page 1699) 192 32 (-257872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x7_8 : Sum (page 1699) 224 32 284711 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x8_9 : Sum (page 1699) 256 32 230998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x7_9 : Sum (page 1699) 224 64 515709 := join (a:=224) (n:=32) (m:=32) (z:=284711) (w:=230998) p1699x7_8 p1699x8_9
private theorem p1699x6_9 : Sum (page 1699) 192 96 257837 := join (a:=192) (n:=32) (m:=64) (z:=(-257872)) (w:=515709) p1699x6_7 p1699x7_9
private theorem p1699x4_9 : Sum (page 1699) 128 160 335662 := join (a:=128) (n:=64) (m:=96) (z:=77825) (w:=257837) p1699x4_6 p1699x6_9
private theorem p1699x0_9 : Sum (page 1699) 0 288 278569 := join (a:=0) (n:=128) (m:=160) (z:=(-57093)) (w:=335662) p1699x0_4 p1699x4_9
private theorem p1699x9_10 : Sum (page 1699) 288 32 (-410103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x10_11 : Sum (page 1699) 320 32 (-132274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x9_11 : Sum (page 1699) 288 64 (-542377) := join (a:=288) (n:=32) (m:=32) (z:=(-410103)) (w:=(-132274)) p1699x9_10 p1699x10_11
private theorem p1699x11_12 : Sum (page 1699) 352 32 246465 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x12_13 : Sum (page 1699) 384 32 188490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x11_13 : Sum (page 1699) 352 64 434955 := join (a:=352) (n:=32) (m:=32) (z:=246465) (w:=188490) p1699x11_12 p1699x12_13
private theorem p1699x9_13 : Sum (page 1699) 288 128 (-107422) := join (a:=288) (n:=64) (m:=64) (z:=(-542377)) (w:=434955) p1699x9_11 p1699x11_13
private theorem p1699x13_14 : Sum (page 1699) 416 32 (-5896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x14_15 : Sum (page 1699) 448 32 (-130957) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x13_15 : Sum (page 1699) 416 64 (-136853) := join (a:=416) (n:=32) (m:=32) (z:=(-5896)) (w:=(-130957)) p1699x13_14 p1699x14_15
private theorem p1699x15_16 : Sum (page 1699) 480 32 (-166933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x16_17 : Sum (page 1699) 512 32 142616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x17_18 : Sum (page 1699) 544 25 (-67570) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1699x16_18 : Sum (page 1699) 512 57 75046 := join (a:=512) (n:=32) (m:=25) (z:=142616) (w:=(-67570)) p1699x16_17 p1699x17_18
private theorem p1699x15_18 : Sum (page 1699) 480 89 (-91887) := join (a:=480) (n:=32) (m:=57) (z:=(-166933)) (w:=75046) p1699x15_16 p1699x16_18
private theorem p1699x13_18 : Sum (page 1699) 416 153 (-228740) := join (a:=416) (n:=64) (m:=89) (z:=(-136853)) (w:=(-91887)) p1699x13_15 p1699x15_18
private theorem p1699x9_18 : Sum (page 1699) 288 281 (-336162) := join (a:=288) (n:=128) (m:=153) (z:=(-107422)) (w:=(-228740)) p1699x9_13 p1699x13_18
private theorem p1699x0_18 : Sum (page 1699) 0 569 (-57593) := join (a:=0) (n:=288) (m:=281) (z:=278569) (w:=(-336162)) p1699x0_9 p1699x9_18
private theorem r1699 : Mixed 1699 1700 := rect_one (certify (K:=1010) (blocks:=569) (s:=(-3006)) (t:=(-57593)) (by decide +kernel) s1699x0_6 p1699x0_18 (by decide +kernel))
private theorem g1699 : Mixed 1700 1709 := from_sparse (skip_interval (n:=9) (w:=0x4018080a08068080e04) (by decide +kernel))
private theorem s1709x0_1 : Sum (candidate 1709) 1 192 (-3228) := checked (by decide +kernel)
private theorem s1709x1_2 : Sum (candidate 1709) 193 192 7458 := checked (by decide +kernel)
private theorem s1709x2_3 : Sum (candidate 1709) 385 192 888 := checked (by decide +kernel)
private theorem s1709x1_3 : Sum (candidate 1709) 193 384 8346 := join (a:=193) (n:=192) (m:=192) (z:=7458) (w:=888) s1709x1_2 s1709x2_3
private theorem s1709x0_3 : Sum (candidate 1709) 1 576 5118 := join (a:=1) (n:=192) (m:=384) (z:=(-3228)) (w:=8346) s1709x0_1 s1709x1_3
private theorem s1709x3_4 : Sum (candidate 1709) 577 192 (-14436) := checked (by decide +kernel)
private theorem s1709x4_5 : Sum (candidate 1709) 769 192 14305 := checked (by decide +kernel)
private theorem s1709x5_6 : Sum (candidate 1709) 961 47 (-8126) := checked (by decide +kernel)
private theorem s1709x4_6 : Sum (candidate 1709) 769 239 6179 := join (a:=769) (n:=192) (m:=47) (z:=14305) (w:=(-8126)) s1709x4_5 s1709x5_6
private theorem s1709x3_6 : Sum (candidate 1709) 577 431 (-8257) := join (a:=577) (n:=192) (m:=239) (z:=(-14436)) (w:=6179) s1709x3_4 s1709x4_6
private theorem s1709x0_6 : Sum (candidate 1709) 1 1007 (-3139) := join (a:=1) (n:=576) (m:=431) (z:=5118) (w:=(-8257)) s1709x0_3 s1709x3_6
private theorem p1709x0_1 : Sum (page 1709) 0 32 539021 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x1_2 : Sum (page 1709) 32 32 (-434411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x0_2 : Sum (page 1709) 0 64 104610 := join (a:=0) (n:=32) (m:=32) (z:=539021) (w:=(-434411)) p1709x0_1 p1709x1_2
private theorem p1709x2_3 : Sum (page 1709) 64 32 (-554950) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x3_4 : Sum (page 1709) 96 32 393680 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x2_4 : Sum (page 1709) 64 64 (-161270) := join (a:=64) (n:=32) (m:=32) (z:=(-554950)) (w:=393680) p1709x2_3 p1709x3_4
private theorem p1709x0_4 : Sum (page 1709) 0 128 (-56660) := join (a:=0) (n:=64) (m:=64) (z:=104610) (w:=(-161270)) p1709x0_2 p1709x2_4
private theorem p1709x4_5 : Sum (page 1709) 128 32 58566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x5_6 : Sum (page 1709) 160 32 18990 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x4_6 : Sum (page 1709) 128 64 77556 := join (a:=128) (n:=32) (m:=32) (z:=58566) (w:=18990) p1709x4_5 p1709x5_6
private theorem p1709x6_7 : Sum (page 1709) 192 32 (-256461) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x7_8 : Sum (page 1709) 224 32 283037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x8_9 : Sum (page 1709) 256 32 229651 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x7_9 : Sum (page 1709) 224 64 512688 := join (a:=224) (n:=32) (m:=32) (z:=283037) (w:=229651) p1709x7_8 p1709x8_9
private theorem p1709x6_9 : Sum (page 1709) 192 96 256227 := join (a:=192) (n:=32) (m:=64) (z:=(-256461)) (w:=512688) p1709x6_7 p1709x7_9
private theorem p1709x4_9 : Sum (page 1709) 128 160 333783 := join (a:=128) (n:=64) (m:=96) (z:=77556) (w:=256227) p1709x4_6 p1709x6_9
private theorem p1709x0_9 : Sum (page 1709) 0 288 277123 := join (a:=0) (n:=128) (m:=160) (z:=(-56660)) (w:=333783) p1709x0_4 p1709x4_9
private theorem p1709x9_10 : Sum (page 1709) 288 32 (-407756) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x10_11 : Sum (page 1709) 320 32 (-131489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x9_11 : Sum (page 1709) 288 64 (-539245) := join (a:=288) (n:=32) (m:=32) (z:=(-407756)) (w:=(-131489)) p1709x9_10 p1709x10_11
private theorem p1709x11_12 : Sum (page 1709) 352 32 245011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x12_13 : Sum (page 1709) 384 32 187336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x11_13 : Sum (page 1709) 352 64 432347 := join (a:=352) (n:=32) (m:=32) (z:=245011) (w:=187336) p1709x11_12 p1709x12_13
private theorem p1709x9_13 : Sum (page 1709) 288 128 (-106898) := join (a:=288) (n:=64) (m:=64) (z:=(-539245)) (w:=432347) p1709x9_11 p1709x11_13
private theorem p1709x13_14 : Sum (page 1709) 416 32 (-5864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x14_15 : Sum (page 1709) 448 32 (-130299) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x13_15 : Sum (page 1709) 416 64 (-136163) := join (a:=416) (n:=32) (m:=32) (z:=(-5864)) (w:=(-130299)) p1709x13_14 p1709x14_15
private theorem p1709x15_16 : Sum (page 1709) 480 32 (-166005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x16_17 : Sum (page 1709) 512 32 141856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x17_18 : Sum (page 1709) 544 23 (-50074) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1709x16_18 : Sum (page 1709) 512 55 91782 := join (a:=512) (n:=32) (m:=23) (z:=141856) (w:=(-50074)) p1709x16_17 p1709x17_18
private theorem p1709x15_18 : Sum (page 1709) 480 87 (-74223) := join (a:=480) (n:=32) (m:=55) (z:=(-166005)) (w:=91782) p1709x15_16 p1709x16_18
private theorem p1709x13_18 : Sum (page 1709) 416 151 (-210386) := join (a:=416) (n:=64) (m:=87) (z:=(-136163)) (w:=(-74223)) p1709x13_15 p1709x15_18
private theorem p1709x9_18 : Sum (page 1709) 288 279 (-317284) := join (a:=288) (n:=128) (m:=151) (z:=(-106898)) (w:=(-210386)) p1709x9_13 p1709x13_18
private theorem p1709x0_18 : Sum (page 1709) 0 567 (-40161) := join (a:=0) (n:=288) (m:=279) (z:=277123) (w:=(-317284)) p1709x0_9 p1709x9_18
private theorem r1709 : Mixed 1709 1710 := rect_one (certify (K:=1007) (blocks:=567) (s:=(-3139)) (t:=(-40161)) (by decide +kernel) s1709x0_6 p1709x0_18 (by decide +kernel))
private theorem g1709 : Mixed 1710 1721 := from_sparse (skip_interval (n:=11) (w:=0x201202088100a02018403a02) (by decide +kernel))
private theorem s1721x0_1 : Sum (candidate 1721) 1 192 (-2580) := checked (by decide +kernel)
private theorem s1721x1_2 : Sum (candidate 1721) 193 192 6079 := checked (by decide +kernel)
private theorem s1721x2_3 : Sum (candidate 1721) 385 192 2189 := checked (by decide +kernel)
private theorem s1721x1_3 : Sum (candidate 1721) 193 384 8268 := join (a:=193) (n:=192) (m:=192) (z:=6079) (w:=2189) s1721x1_2 s1721x2_3
private theorem s1721x0_3 : Sum (candidate 1721) 1 576 5688 := join (a:=1) (n:=192) (m:=384) (z:=(-2580)) (w:=8268) s1721x0_1 s1721x1_3
private theorem s1721x3_4 : Sum (candidate 1721) 577 192 (-14653) := checked (by decide +kernel)
private theorem s1721x4_5 : Sum (candidate 1721) 769 192 12609 := checked (by decide +kernel)
private theorem s1721x5_6 : Sum (candidate 1721) 961 44 (-6953) := checked (by decide +kernel)
private theorem s1721x4_6 : Sum (candidate 1721) 769 236 5656 := join (a:=769) (n:=192) (m:=44) (z:=12609) (w:=(-6953)) s1721x4_5 s1721x5_6
private theorem s1721x3_6 : Sum (candidate 1721) 577 428 (-8997) := join (a:=577) (n:=192) (m:=236) (z:=(-14653)) (w:=5656) s1721x3_4 s1721x4_6
private theorem s1721x0_6 : Sum (candidate 1721) 1 1004 (-3309) := join (a:=1) (n:=576) (m:=428) (z:=5688) (w:=(-8997)) s1721x0_3 s1721x3_6
private theorem p1721x0_1 : Sum (page 1721) 0 32 535242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x1_2 : Sum (page 1721) 32 32 (-431264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x0_2 : Sum (page 1721) 0 64 103978 := join (a:=0) (n:=32) (m:=32) (z:=535242) (w:=(-431264)) p1721x0_1 p1721x1_2
private theorem p1721x2_3 : Sum (page 1721) 64 32 (-551093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x3_4 : Sum (page 1721) 96 32 390791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x2_4 : Sum (page 1721) 64 64 (-160302) := join (a:=64) (n:=32) (m:=32) (z:=(-551093)) (w:=390791) p1721x2_3 p1721x3_4
private theorem p1721x0_4 : Sum (page 1721) 0 128 (-56324) := join (a:=0) (n:=64) (m:=64) (z:=103978) (w:=(-160302)) p1721x0_2 p1721x2_4
private theorem p1721x4_5 : Sum (page 1721) 128 32 58091 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x5_6 : Sum (page 1721) 160 32 18891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x4_6 : Sum (page 1721) 128 64 76982 := join (a:=128) (n:=32) (m:=32) (z:=58091) (w:=18891) p1721x4_5 p1721x5_6
private theorem p1721x6_7 : Sum (page 1721) 192 32 (-254555) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x7_8 : Sum (page 1721) 224 32 281108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x8_9 : Sum (page 1721) 256 32 228064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x7_9 : Sum (page 1721) 224 64 509172 := join (a:=224) (n:=32) (m:=32) (z:=281108) (w:=228064) p1721x7_8 p1721x8_9
private theorem p1721x6_9 : Sum (page 1721) 192 96 254617 := join (a:=192) (n:=32) (m:=64) (z:=(-254555)) (w:=509172) p1721x6_7 p1721x7_9
private theorem p1721x4_9 : Sum (page 1721) 128 160 331599 := join (a:=128) (n:=64) (m:=96) (z:=76982) (w:=254617) p1721x4_6 p1721x6_9
private theorem p1721x0_9 : Sum (page 1721) 0 288 275275 := join (a:=0) (n:=128) (m:=160) (z:=(-56324)) (w:=331599) p1721x0_4 p1721x4_9
private theorem p1721x9_10 : Sum (page 1721) 288 32 (-404935) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x10_11 : Sum (page 1721) 320 32 (-130660) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x9_11 : Sum (page 1721) 288 64 (-535595) := join (a:=288) (n:=32) (m:=32) (z:=(-404935)) (w:=(-130660)) p1721x9_10 p1721x10_11
private theorem p1721x11_12 : Sum (page 1721) 352 32 243375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x12_13 : Sum (page 1721) 384 32 185981 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x11_13 : Sum (page 1721) 352 64 429356 := join (a:=352) (n:=32) (m:=32) (z:=243375) (w:=185981) p1721x11_12 p1721x12_13
private theorem p1721x9_13 : Sum (page 1721) 288 128 (-106239) := join (a:=288) (n:=64) (m:=64) (z:=(-535595)) (w:=429356) p1721x9_11 p1721x11_13
private theorem p1721x13_14 : Sum (page 1721) 416 32 (-5846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x14_15 : Sum (page 1721) 448 32 (-129405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x13_15 : Sum (page 1721) 416 64 (-135251) := join (a:=416) (n:=32) (m:=32) (z:=(-5846)) (w:=(-129405)) p1721x13_14 p1721x14_15
private theorem p1721x15_16 : Sum (page 1721) 480 32 (-164751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x16_17 : Sum (page 1721) 512 32 140817 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x17_18 : Sum (page 1721) 544 21 (-81841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1721x16_18 : Sum (page 1721) 512 53 58976 := join (a:=512) (n:=32) (m:=21) (z:=140817) (w:=(-81841)) p1721x16_17 p1721x17_18
private theorem p1721x15_18 : Sum (page 1721) 480 85 (-105775) := join (a:=480) (n:=32) (m:=53) (z:=(-164751)) (w:=58976) p1721x15_16 p1721x16_18
private theorem p1721x13_18 : Sum (page 1721) 416 149 (-241026) := join (a:=416) (n:=64) (m:=85) (z:=(-135251)) (w:=(-105775)) p1721x13_15 p1721x15_18
private theorem p1721x9_18 : Sum (page 1721) 288 277 (-347265) := join (a:=288) (n:=128) (m:=149) (z:=(-106239)) (w:=(-241026)) p1721x9_13 p1721x13_18
private theorem p1721x0_18 : Sum (page 1721) 0 565 (-71990) := join (a:=0) (n:=288) (m:=277) (z:=275275) (w:=(-347265)) p1721x0_9 p1721x9_18
private theorem r1721 : Mixed 1721 1722 := rect_one (certify (K:=1004) (blocks:=565) (s:=(-3309)) (t:=(-71990)) (by decide +kernel) s1721x0_6 p1721x0_18 (by decide +kernel))
private theorem g1721 : Mixed 1722 1723 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s1723x0_1 : Sum (candidate 1723) 1 192 (-2709) := checked (by decide +kernel)
private theorem s1723x1_2 : Sum (candidate 1723) 193 192 5822 := checked (by decide +kernel)
private theorem s1723x2_3 : Sum (candidate 1723) 385 192 2689 := checked (by decide +kernel)
private theorem s1723x1_3 : Sum (candidate 1723) 193 384 8511 := join (a:=193) (n:=192) (m:=192) (z:=5822) (w:=2689) s1723x1_2 s1723x2_3
private theorem s1723x0_3 : Sum (candidate 1723) 1 576 5802 := join (a:=1) (n:=192) (m:=384) (z:=(-2709)) (w:=8511) s1723x0_1 s1723x1_3
private theorem s1723x3_4 : Sum (candidate 1723) 577 192 (-14694) := checked (by decide +kernel)
private theorem s1723x4_5 : Sum (candidate 1723) 769 192 12333 := checked (by decide +kernel)
private theorem s1723x5_6 : Sum (candidate 1723) 961 43 (-6721) := checked (by decide +kernel)
private theorem s1723x4_6 : Sum (candidate 1723) 769 235 5612 := join (a:=769) (n:=192) (m:=43) (z:=12333) (w:=(-6721)) s1723x4_5 s1723x5_6
private theorem s1723x3_6 : Sum (candidate 1723) 577 427 (-9082) := join (a:=577) (n:=192) (m:=235) (z:=(-14694)) (w:=5612) s1723x3_4 s1723x4_6
private theorem s1723x0_6 : Sum (candidate 1723) 1 1003 (-3280) := join (a:=1) (n:=576) (m:=427) (z:=5802) (w:=(-9082)) s1723x0_3 s1723x3_6
private theorem p1723x0_1 : Sum (page 1723) 0 32 534587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x1_2 : Sum (page 1723) 32 32 (-430842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x0_2 : Sum (page 1723) 0 64 103745 := join (a:=0) (n:=32) (m:=32) (z:=534587) (w:=(-430842)) p1723x0_1 p1723x1_2
private theorem p1723x2_3 : Sum (page 1723) 64 32 (-550504) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x3_4 : Sum (page 1723) 96 32 390469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x2_4 : Sum (page 1723) 64 64 (-160035) := join (a:=64) (n:=32) (m:=32) (z:=(-550504)) (w:=390469) p1723x2_3 p1723x3_4
private theorem p1723x0_4 : Sum (page 1723) 0 128 (-56290) := join (a:=0) (n:=64) (m:=64) (z:=103745) (w:=(-160035)) p1723x0_2 p1723x2_4
private theorem p1723x4_5 : Sum (page 1723) 128 32 58066 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x5_6 : Sum (page 1723) 160 32 18792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x4_6 : Sum (page 1723) 128 64 76858 := join (a:=128) (n:=32) (m:=32) (z:=58066) (w:=18792) p1723x4_5 p1723x5_6
private theorem p1723x6_7 : Sum (page 1723) 192 32 (-254323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x7_8 : Sum (page 1723) 224 32 280718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x8_9 : Sum (page 1723) 256 32 227783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x7_9 : Sum (page 1723) 224 64 508501 := join (a:=224) (n:=32) (m:=32) (z:=280718) (w:=227783) p1723x7_8 p1723x8_9
private theorem p1723x6_9 : Sum (page 1723) 192 96 254178 := join (a:=192) (n:=32) (m:=64) (z:=(-254323)) (w:=508501) p1723x6_7 p1723x7_9
private theorem p1723x4_9 : Sum (page 1723) 128 160 331036 := join (a:=128) (n:=64) (m:=96) (z:=76858) (w:=254178) p1723x4_6 p1723x6_9
private theorem p1723x0_9 : Sum (page 1723) 0 288 274746 := join (a:=0) (n:=128) (m:=160) (z:=(-56290)) (w:=331036) p1723x0_4 p1723x4_9
private theorem p1723x9_10 : Sum (page 1723) 288 32 (-404360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x10_11 : Sum (page 1723) 320 32 (-130489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x9_11 : Sum (page 1723) 288 64 (-534849) := join (a:=288) (n:=32) (m:=32) (z:=(-404360)) (w:=(-130489)) p1723x9_10 p1723x10_11
private theorem p1723x11_12 : Sum (page 1723) 352 32 243033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x12_13 : Sum (page 1723) 384 32 185780 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x11_13 : Sum (page 1723) 352 64 428813 := join (a:=352) (n:=32) (m:=32) (z:=243033) (w:=185780) p1723x11_12 p1723x12_13
private theorem p1723x9_13 : Sum (page 1723) 288 128 (-106036) := join (a:=288) (n:=64) (m:=64) (z:=(-534849)) (w:=428813) p1723x9_11 p1723x11_13
private theorem p1723x13_14 : Sum (page 1723) 416 32 (-5718) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x14_15 : Sum (page 1723) 448 32 (-129247) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x13_15 : Sum (page 1723) 416 64 (-134965) := join (a:=416) (n:=32) (m:=32) (z:=(-5718)) (w:=(-129247)) p1723x13_14 p1723x14_15
private theorem p1723x15_16 : Sum (page 1723) 480 32 (-164581) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x16_17 : Sum (page 1723) 512 32 140650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x17_18 : Sum (page 1723) 544 21 (-81758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1723x16_18 : Sum (page 1723) 512 53 58892 := join (a:=512) (n:=32) (m:=21) (z:=140650) (w:=(-81758)) p1723x16_17 p1723x17_18
private theorem p1723x15_18 : Sum (page 1723) 480 85 (-105689) := join (a:=480) (n:=32) (m:=53) (z:=(-164581)) (w:=58892) p1723x15_16 p1723x16_18
private theorem p1723x13_18 : Sum (page 1723) 416 149 (-240654) := join (a:=416) (n:=64) (m:=85) (z:=(-134965)) (w:=(-105689)) p1723x13_15 p1723x15_18
private theorem p1723x9_18 : Sum (page 1723) 288 277 (-346690) := join (a:=288) (n:=128) (m:=149) (z:=(-106036)) (w:=(-240654)) p1723x9_13 p1723x13_18
private theorem p1723x0_18 : Sum (page 1723) 0 565 (-71944) := join (a:=0) (n:=288) (m:=277) (z:=274746) (w:=(-346690)) p1723x0_9 p1723x9_18
private theorem r1723 : Mixed 1723 1724 := rect_one (certify (K:=1003) (blocks:=565) (s:=(-3280)) (t:=(-71944)) (by decide +kernel) s1723x0_6 p1723x0_18 (by decide +kernel))
private theorem g1723 : Mixed 1724 1733 := from_sparse (skip_interval (n:=9) (w:=0x4018080e1b058080604) (by decide +kernel))
private theorem s1733x0_1 : Sum (candidate 1733) 1 192 (-2789) := checked (by decide +kernel)
private theorem s1733x1_2 : Sum (candidate 1733) 193 192 5129 := checked (by decide +kernel)
private theorem s1733x2_3 : Sum (candidate 1733) 385 192 4374 := checked (by decide +kernel)
private theorem s1733x1_3 : Sum (candidate 1733) 193 384 9503 := join (a:=193) (n:=192) (m:=192) (z:=5129) (w:=4374) s1733x1_2 s1733x2_3
private theorem s1733x0_3 : Sum (candidate 1733) 1 576 6714 := join (a:=1) (n:=192) (m:=384) (z:=(-2789)) (w:=9503) s1733x0_1 s1733x1_3
private theorem s1733x3_4 : Sum (candidate 1733) 577 192 (-14763) := checked (by decide +kernel)
private theorem s1733x4_5 : Sum (candidate 1733) 769 192 10160 := checked (by decide +kernel)
private theorem s1733x5_6 : Sum (candidate 1733) 961 40 (-5536) := checked (by decide +kernel)
private theorem s1733x4_6 : Sum (candidate 1733) 769 232 4624 := join (a:=769) (n:=192) (m:=40) (z:=10160) (w:=(-5536)) s1733x4_5 s1733x5_6
private theorem s1733x3_6 : Sum (candidate 1733) 577 424 (-10139) := join (a:=577) (n:=192) (m:=232) (z:=(-14763)) (w:=4624) s1733x3_4 s1733x4_6
private theorem s1733x0_6 : Sum (candidate 1733) 1 1000 (-3425) := join (a:=1) (n:=576) (m:=424) (z:=6714) (w:=(-10139)) s1733x0_3 s1733x3_6
private theorem p1733x0_1 : Sum (page 1733) 0 32 531599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x1_2 : Sum (page 1733) 32 32 (-428375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x0_2 : Sum (page 1733) 0 64 103224 := join (a:=0) (n:=32) (m:=32) (z:=531599) (w:=(-428375)) p1733x0_1 p1733x1_2
private theorem p1733x2_3 : Sum (page 1733) 64 32 (-547245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x3_4 : Sum (page 1733) 96 32 388267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x2_4 : Sum (page 1733) 64 64 (-158978) := join (a:=64) (n:=32) (m:=32) (z:=(-547245)) (w:=388267) p1733x2_3 p1733x3_4
private theorem p1733x0_4 : Sum (page 1733) 0 128 (-55754) := join (a:=0) (n:=64) (m:=64) (z:=103224) (w:=(-158978)) p1733x0_2 p1733x2_4
private theorem p1733x4_5 : Sum (page 1733) 128 32 57630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x5_6 : Sum (page 1733) 160 32 18674 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x4_6 : Sum (page 1733) 128 64 76304 := join (a:=128) (n:=32) (m:=32) (z:=57630) (w:=18674) p1733x4_5 p1733x5_6
private theorem p1733x6_7 : Sum (page 1733) 192 32 (-252863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x7_8 : Sum (page 1733) 224 32 279140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x8_9 : Sum (page 1733) 256 32 226480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x7_9 : Sum (page 1733) 224 64 505620 := join (a:=224) (n:=32) (m:=32) (z:=279140) (w:=226480) p1733x7_8 p1733x8_9
private theorem p1733x6_9 : Sum (page 1733) 192 96 252757 := join (a:=192) (n:=32) (m:=64) (z:=(-252863)) (w:=505620) p1733x6_7 p1733x7_9
private theorem p1733x4_9 : Sum (page 1733) 128 160 329061 := join (a:=128) (n:=64) (m:=96) (z:=76304) (w:=252757) p1733x4_6 p1733x6_9
private theorem p1733x0_9 : Sum (page 1733) 0 288 273307 := join (a:=0) (n:=128) (m:=160) (z:=(-55754)) (w:=329061) p1733x0_4 p1733x4_9
private theorem p1733x9_10 : Sum (page 1733) 288 32 (-402036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x10_11 : Sum (page 1733) 320 32 (-129723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x9_11 : Sum (page 1733) 288 64 (-531759) := join (a:=288) (n:=32) (m:=32) (z:=(-402036)) (w:=(-129723)) p1733x9_10 p1733x10_11
private theorem p1733x11_12 : Sum (page 1733) 352 32 241588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x12_13 : Sum (page 1733) 384 32 184718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x11_13 : Sum (page 1733) 352 64 426306 := join (a:=352) (n:=32) (m:=32) (z:=241588) (w:=184718) p1733x11_12 p1733x12_13
private theorem p1733x9_13 : Sum (page 1733) 288 128 (-105453) := join (a:=288) (n:=64) (m:=64) (z:=(-531759)) (w:=426306) p1733x9_11 p1733x11_13
private theorem p1733x13_14 : Sum (page 1733) 416 32 (-5779) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x14_15 : Sum (page 1733) 448 32 (-128539) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x13_15 : Sum (page 1733) 416 64 (-134318) := join (a:=416) (n:=32) (m:=32) (z:=(-5779)) (w:=(-128539)) p1733x13_14 p1733x14_15
private theorem p1733x15_16 : Sum (page 1733) 480 32 (-163647) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x16_17 : Sum (page 1733) 512 32 139810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x17_18 : Sum (page 1733) 544 19 (-85273) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1733x16_18 : Sum (page 1733) 512 51 54537 := join (a:=512) (n:=32) (m:=19) (z:=139810) (w:=(-85273)) p1733x16_17 p1733x17_18
private theorem p1733x15_18 : Sum (page 1733) 480 83 (-109110) := join (a:=480) (n:=32) (m:=51) (z:=(-163647)) (w:=54537) p1733x15_16 p1733x16_18
private theorem p1733x13_18 : Sum (page 1733) 416 147 (-243428) := join (a:=416) (n:=64) (m:=83) (z:=(-134318)) (w:=(-109110)) p1733x13_15 p1733x15_18
private theorem p1733x9_18 : Sum (page 1733) 288 275 (-348881) := join (a:=288) (n:=128) (m:=147) (z:=(-105453)) (w:=(-243428)) p1733x9_13 p1733x13_18
private theorem p1733x0_18 : Sum (page 1733) 0 563 (-75574) := join (a:=0) (n:=288) (m:=275) (z:=273307) (w:=(-348881)) p1733x0_9 p1733x9_18
private theorem r1733 : Mixed 1733 1734 := rect_one (certify (K:=1000) (blocks:=563) (s:=(-3425)) (t:=(-75574)) (by decide +kernel) s1733x0_6 p1733x0_18 (by decide +kernel))
private theorem g1733 : Mixed 1734 1741 := from_sparse (skip_interval (n:=7) (w:=0x104a02048200a02) (by decide +kernel))
private theorem s1741x0_1 : Sum (candidate 1741) 1 192 (-2576) := checked (by decide +kernel)
private theorem s1741x1_2 : Sum (candidate 1741) 193 192 4571 := checked (by decide +kernel)
private theorem s1741x2_3 : Sum (candidate 1741) 385 192 5206 := checked (by decide +kernel)
private theorem s1741x1_3 : Sum (candidate 1741) 193 384 9777 := join (a:=193) (n:=192) (m:=192) (z:=4571) (w:=5206) s1741x1_2 s1741x2_3
private theorem s1741x0_3 : Sum (candidate 1741) 1 576 7201 := join (a:=1) (n:=192) (m:=384) (z:=(-2576)) (w:=9777) s1741x0_1 s1741x1_3
private theorem s1741x3_4 : Sum (candidate 1741) 577 192 (-14759) := checked (by decide +kernel)
private theorem s1741x4_5 : Sum (candidate 1741) 769 192 8683 := checked (by decide +kernel)
private theorem s1741x5_6 : Sum (candidate 1741) 961 38 (-4621) := checked (by decide +kernel)
private theorem s1741x4_6 : Sum (candidate 1741) 769 230 4062 := join (a:=769) (n:=192) (m:=38) (z:=8683) (w:=(-4621)) s1741x4_5 s1741x5_6
private theorem s1741x3_6 : Sum (candidate 1741) 577 422 (-10697) := join (a:=577) (n:=192) (m:=230) (z:=(-14759)) (w:=4062) s1741x3_4 s1741x4_6
private theorem s1741x0_6 : Sum (candidate 1741) 1 998 (-3496) := join (a:=1) (n:=576) (m:=422) (z:=7201) (w:=(-10697)) s1741x0_3 s1741x3_6
private theorem p1741x0_1 : Sum (page 1741) 0 32 529128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x1_2 : Sum (page 1741) 32 32 (-426406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x0_2 : Sum (page 1741) 0 64 102722 := join (a:=0) (n:=32) (m:=32) (z:=529128) (w:=(-426406)) p1741x0_1 p1741x1_2
private theorem p1741x2_3 : Sum (page 1741) 64 32 (-544795) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x3_4 : Sum (page 1741) 96 32 386453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x2_4 : Sum (page 1741) 64 64 (-158342) := join (a:=64) (n:=32) (m:=32) (z:=(-544795)) (w:=386453) p1741x2_3 p1741x3_4
private theorem p1741x0_4 : Sum (page 1741) 0 128 (-55620) := join (a:=0) (n:=64) (m:=64) (z:=102722) (w:=(-158342)) p1741x0_2 p1741x2_4
private theorem p1741x4_5 : Sum (page 1741) 128 32 57354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x5_6 : Sum (page 1741) 160 32 18645 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x4_6 : Sum (page 1741) 128 64 75999 := join (a:=128) (n:=32) (m:=32) (z:=57354) (w:=18645) p1741x4_5 p1741x5_6
private theorem p1741x6_7 : Sum (page 1741) 192 32 (-251725) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x7_8 : Sum (page 1741) 224 32 277794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x8_9 : Sum (page 1741) 256 32 225422 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x7_9 : Sum (page 1741) 224 64 503216 := join (a:=224) (n:=32) (m:=32) (z:=277794) (w:=225422) p1741x7_8 p1741x8_9
private theorem p1741x6_9 : Sum (page 1741) 192 96 251491 := join (a:=192) (n:=32) (m:=64) (z:=(-251725)) (w:=503216) p1741x6_7 p1741x7_9
private theorem p1741x4_9 : Sum (page 1741) 128 160 327490 := join (a:=128) (n:=64) (m:=96) (z:=75999) (w:=251491) p1741x4_6 p1741x6_9
private theorem p1741x0_9 : Sum (page 1741) 0 288 271870 := join (a:=0) (n:=128) (m:=160) (z:=(-55620)) (w:=327490) p1741x0_4 p1741x4_9
private theorem p1741x9_10 : Sum (page 1741) 288 32 (-400215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x10_11 : Sum (page 1741) 320 32 (-129161) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x9_11 : Sum (page 1741) 288 64 (-529376) := join (a:=288) (n:=32) (m:=32) (z:=(-400215)) (w:=(-129161)) p1741x9_10 p1741x10_11
private theorem p1741x11_12 : Sum (page 1741) 352 32 240475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x12_13 : Sum (page 1741) 384 32 183839 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x11_13 : Sum (page 1741) 352 64 424314 := join (a:=352) (n:=32) (m:=32) (z:=240475) (w:=183839) p1741x11_12 p1741x12_13
private theorem p1741x9_13 : Sum (page 1741) 288 128 (-105062) := join (a:=288) (n:=64) (m:=64) (z:=(-529376)) (w:=424314) p1741x9_11 p1741x11_13
private theorem p1741x13_14 : Sum (page 1741) 416 32 (-5737) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x14_15 : Sum (page 1741) 448 32 (-127841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x13_15 : Sum (page 1741) 416 64 (-133578) := join (a:=416) (n:=32) (m:=32) (z:=(-5737)) (w:=(-127841)) p1741x13_14 p1741x14_15
private theorem p1741x15_16 : Sum (page 1741) 480 32 (-162820) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x16_17 : Sum (page 1741) 512 32 139115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x17_18 : Sum (page 1741) 544 18 (-48942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1741x16_18 : Sum (page 1741) 512 50 90173 := join (a:=512) (n:=32) (m:=18) (z:=139115) (w:=(-48942)) p1741x16_17 p1741x17_18
private theorem p1741x15_18 : Sum (page 1741) 480 82 (-72647) := join (a:=480) (n:=32) (m:=50) (z:=(-162820)) (w:=90173) p1741x15_16 p1741x16_18
private theorem p1741x13_18 : Sum (page 1741) 416 146 (-206225) := join (a:=416) (n:=64) (m:=82) (z:=(-133578)) (w:=(-72647)) p1741x13_15 p1741x15_18
private theorem p1741x9_18 : Sum (page 1741) 288 274 (-311287) := join (a:=288) (n:=128) (m:=146) (z:=(-105062)) (w:=(-206225)) p1741x9_13 p1741x13_18
private theorem p1741x0_18 : Sum (page 1741) 0 562 (-39417) := join (a:=0) (n:=288) (m:=274) (z:=271870) (w:=(-311287)) p1741x0_9 p1741x9_18
private theorem r1741 : Mixed 1741 1742 := rect_one (certify (K:=998) (blocks:=562) (s:=(-3496)) (t:=(-39417)) (by decide +kernel) s1741x0_6 p1741x0_18 (by decide +kernel))
private theorem g1741 : Mixed 1742 1747 := from_sparse (skip_interval (n:=5) (w:=0x2028400602) (by decide +kernel))
private theorem s1747x0_1 : Sum (candidate 1747) 1 192 (-2419) := checked (by decide +kernel)
private theorem s1747x1_2 : Sum (candidate 1747) 193 192 3984 := checked (by decide +kernel)
private theorem s1747x2_3 : Sum (candidate 1747) 385 192 5885 := checked (by decide +kernel)
private theorem s1747x1_3 : Sum (candidate 1747) 193 384 9869 := join (a:=193) (n:=192) (m:=192) (z:=3984) (w:=5885) s1747x1_2 s1747x2_3
private theorem s1747x0_3 : Sum (candidate 1747) 1 576 7450 := join (a:=1) (n:=192) (m:=384) (z:=(-2419)) (w:=9869) s1747x0_1 s1747x1_3
private theorem s1747x3_4 : Sum (candidate 1747) 577 192 (-14960) := checked (by decide +kernel)
private theorem s1747x4_5 : Sum (candidate 1747) 769 192 7643 := checked (by decide +kernel)
private theorem s1747x5_6 : Sum (candidate 1747) 961 36 (-3957) := checked (by decide +kernel)
private theorem s1747x4_6 : Sum (candidate 1747) 769 228 3686 := join (a:=769) (n:=192) (m:=36) (z:=7643) (w:=(-3957)) s1747x4_5 s1747x5_6
private theorem s1747x3_6 : Sum (candidate 1747) 577 420 (-11274) := join (a:=577) (n:=192) (m:=228) (z:=(-14960)) (w:=3686) s1747x3_4 s1747x4_6
private theorem s1747x0_6 : Sum (candidate 1747) 1 996 (-3824) := join (a:=1) (n:=576) (m:=420) (z:=7450) (w:=(-11274)) s1747x0_3 s1747x3_6
private theorem p1747x0_1 : Sum (page 1747) 0 32 527293 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x1_2 : Sum (page 1747) 32 32 (-424942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x0_2 : Sum (page 1747) 0 64 102351 := join (a:=0) (n:=32) (m:=32) (z:=527293) (w:=(-424942)) p1747x0_1 p1747x1_2
private theorem p1747x2_3 : Sum (page 1747) 64 32 (-542899) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x3_4 : Sum (page 1747) 96 32 385146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x2_4 : Sum (page 1747) 64 64 (-157753) := join (a:=64) (n:=32) (m:=32) (z:=(-542899)) (w:=385146) p1747x2_3 p1747x3_4
private theorem p1747x0_4 : Sum (page 1747) 0 128 (-55402) := join (a:=0) (n:=64) (m:=64) (z:=102351) (w:=(-157753)) p1747x0_2 p1747x2_4
private theorem p1747x4_5 : Sum (page 1747) 128 32 57258 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x5_6 : Sum (page 1747) 160 32 18570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x4_6 : Sum (page 1747) 128 64 75828 := join (a:=128) (n:=32) (m:=32) (z:=57258) (w:=18570) p1747x4_5 p1747x5_6
private theorem p1747x6_7 : Sum (page 1747) 192 32 (-250852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x7_8 : Sum (page 1747) 224 32 276872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x8_9 : Sum (page 1747) 256 32 224678 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x7_9 : Sum (page 1747) 224 64 501550 := join (a:=224) (n:=32) (m:=32) (z:=276872) (w:=224678) p1747x7_8 p1747x8_9
private theorem p1747x6_9 : Sum (page 1747) 192 96 250698 := join (a:=192) (n:=32) (m:=64) (z:=(-250852)) (w:=501550) p1747x6_7 p1747x7_9
private theorem p1747x4_9 : Sum (page 1747) 128 160 326526 := join (a:=128) (n:=64) (m:=96) (z:=75828) (w:=250698) p1747x4_6 p1747x6_9
private theorem p1747x0_9 : Sum (page 1747) 0 288 271124 := join (a:=0) (n:=128) (m:=160) (z:=(-55402)) (w:=326526) p1747x0_4 p1747x4_9
private theorem p1747x9_10 : Sum (page 1747) 288 32 (-398858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x10_11 : Sum (page 1747) 320 32 (-128577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x9_11 : Sum (page 1747) 288 64 (-527435) := join (a:=288) (n:=32) (m:=32) (z:=(-398858)) (w:=(-128577)) p1747x9_10 p1747x10_11
private theorem p1747x11_12 : Sum (page 1747) 352 32 239665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x12_13 : Sum (page 1747) 384 32 183176 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x11_13 : Sum (page 1747) 352 64 422841 := join (a:=352) (n:=32) (m:=32) (z:=239665) (w:=183176) p1747x11_12 p1747x12_13
private theorem p1747x9_13 : Sum (page 1747) 288 128 (-104594) := join (a:=288) (n:=64) (m:=64) (z:=(-527435)) (w:=422841) p1747x9_11 p1747x11_13
private theorem p1747x13_14 : Sum (page 1747) 416 32 (-5685) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x14_15 : Sum (page 1747) 448 32 (-127473) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x13_15 : Sum (page 1747) 416 64 (-133158) := join (a:=416) (n:=32) (m:=32) (z:=(-5685)) (w:=(-127473)) p1747x13_14 p1747x14_15
private theorem p1747x15_16 : Sum (page 1747) 480 32 (-162359) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x16_17 : Sum (page 1747) 512 32 138804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x17_18 : Sum (page 1747) 544 17 (-40852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1747x16_18 : Sum (page 1747) 512 49 97952 := join (a:=512) (n:=32) (m:=17) (z:=138804) (w:=(-40852)) p1747x16_17 p1747x17_18
private theorem p1747x15_18 : Sum (page 1747) 480 81 (-64407) := join (a:=480) (n:=32) (m:=49) (z:=(-162359)) (w:=97952) p1747x15_16 p1747x16_18
private theorem p1747x13_18 : Sum (page 1747) 416 145 (-197565) := join (a:=416) (n:=64) (m:=81) (z:=(-133158)) (w:=(-64407)) p1747x13_15 p1747x15_18
private theorem p1747x9_18 : Sum (page 1747) 288 273 (-302159) := join (a:=288) (n:=128) (m:=145) (z:=(-104594)) (w:=(-197565)) p1747x9_13 p1747x13_18
private theorem p1747x0_18 : Sum (page 1747) 0 561 (-31035) := join (a:=0) (n:=288) (m:=273) (z:=271124) (w:=(-302159)) p1747x0_9 p1747x9_18
private theorem r1747 : Mixed 1747 1748 := rect_one (certify (K:=996) (blocks:=561) (s:=(-3824)) (t:=(-31035)) (by decide +kernel) s1747x0_6 p1747x0_18 (by decide +kernel))
private theorem g1747 : Mixed 1748 1753 := from_sparse (skip_interval (n:=5) (w:=0x8088080604) (by decide +kernel))
private theorem s1753x0_1 : Sum (candidate 1753) 1 192 (-2182) := checked (by decide +kernel)
private theorem s1753x1_2 : Sum (candidate 1753) 193 192 3497 := checked (by decide +kernel)
private theorem s1753x2_3 : Sum (candidate 1753) 385 192 6705 := checked (by decide +kernel)
private theorem s1753x1_3 : Sum (candidate 1753) 193 384 10202 := join (a:=193) (n:=192) (m:=192) (z:=3497) (w:=6705) s1753x1_2 s1753x2_3
private theorem s1753x0_3 : Sum (candidate 1753) 1 576 8020 := join (a:=1) (n:=192) (m:=384) (z:=(-2182)) (w:=10202) s1753x0_1 s1753x1_3
private theorem s1753x3_4 : Sum (candidate 1753) 577 192 (-15484) := checked (by decide +kernel)
private theorem s1753x4_5 : Sum (candidate 1753) 769 192 6998 := checked (by decide +kernel)
private theorem s1753x5_6 : Sum (candidate 1753) 961 34 (-3361) := checked (by decide +kernel)
private theorem s1753x4_6 : Sum (candidate 1753) 769 226 3637 := join (a:=769) (n:=192) (m:=34) (z:=6998) (w:=(-3361)) s1753x4_5 s1753x5_6
private theorem s1753x3_6 : Sum (candidate 1753) 577 418 (-11847) := join (a:=577) (n:=192) (m:=226) (z:=(-15484)) (w:=3637) s1753x3_4 s1753x4_6
private theorem s1753x0_6 : Sum (candidate 1753) 1 994 (-3827) := join (a:=1) (n:=576) (m:=418) (z:=8020) (w:=(-11847)) s1753x0_3 s1753x3_6
private theorem p1753x0_1 : Sum (page 1753) 0 32 525490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x1_2 : Sum (page 1753) 32 32 (-423452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x0_2 : Sum (page 1753) 0 64 102038 := join (a:=0) (n:=32) (m:=32) (z:=525490) (w:=(-423452)) p1753x0_1 p1753x1_2
private theorem p1753x2_3 : Sum (page 1753) 64 32 (-541060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x3_4 : Sum (page 1753) 96 32 383798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x2_4 : Sum (page 1753) 64 64 (-157262) := join (a:=64) (n:=32) (m:=32) (z:=(-541060)) (w:=383798) p1753x2_3 p1753x3_4
private theorem p1753x0_4 : Sum (page 1753) 0 128 (-55224) := join (a:=0) (n:=64) (m:=64) (z:=102038) (w:=(-157262)) p1753x0_2 p1753x2_4
private theorem p1753x4_5 : Sum (page 1753) 128 32 56992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x5_6 : Sum (page 1753) 160 32 18437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x4_6 : Sum (page 1753) 128 64 75429 := join (a:=128) (n:=32) (m:=32) (z:=56992) (w:=18437) p1753x4_5 p1753x5_6
private theorem p1753x6_7 : Sum (page 1753) 192 32 (-249951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x7_8 : Sum (page 1753) 224 32 275872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x8_9 : Sum (page 1753) 256 32 223914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x7_9 : Sum (page 1753) 224 64 499786 := join (a:=224) (n:=32) (m:=32) (z:=275872) (w:=223914) p1753x7_8 p1753x8_9
private theorem p1753x6_9 : Sum (page 1753) 192 96 249835 := join (a:=192) (n:=32) (m:=64) (z:=(-249951)) (w:=499786) p1753x6_7 p1753x7_9
private theorem p1753x4_9 : Sum (page 1753) 128 160 325264 := join (a:=128) (n:=64) (m:=96) (z:=75429) (w:=249835) p1753x4_6 p1753x6_9
private theorem p1753x0_9 : Sum (page 1753) 0 288 270040 := join (a:=0) (n:=128) (m:=160) (z:=(-55224)) (w:=325264) p1753x0_4 p1753x4_9
private theorem p1753x9_10 : Sum (page 1753) 288 32 (-397462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x10_11 : Sum (page 1753) 320 32 (-128257) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x9_11 : Sum (page 1753) 288 64 (-525719) := join (a:=288) (n:=32) (m:=32) (z:=(-397462)) (w:=(-128257)) p1753x9_10 p1753x10_11
private theorem p1753x11_12 : Sum (page 1753) 352 32 238943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x12_13 : Sum (page 1753) 384 32 182687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x11_13 : Sum (page 1753) 352 64 421630 := join (a:=352) (n:=32) (m:=32) (z:=238943) (w:=182687) p1753x11_12 p1753x12_13
private theorem p1753x9_13 : Sum (page 1753) 288 128 (-104089) := join (a:=288) (n:=64) (m:=64) (z:=(-525719)) (w:=421630) p1753x9_11 p1753x11_13
private theorem p1753x13_14 : Sum (page 1753) 416 32 (-5702) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x14_15 : Sum (page 1753) 448 32 (-127035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x13_15 : Sum (page 1753) 416 64 (-132737) := join (a:=416) (n:=32) (m:=32) (z:=(-5702)) (w:=(-127035)) p1753x13_14 p1753x14_15
private theorem p1753x15_16 : Sum (page 1753) 480 32 (-161818) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x16_17 : Sum (page 1753) 512 32 138287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x17_18 : Sum (page 1753) 544 16 (-41639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1753x16_18 : Sum (page 1753) 512 48 96648 := join (a:=512) (n:=32) (m:=16) (z:=138287) (w:=(-41639)) p1753x16_17 p1753x17_18
private theorem p1753x15_18 : Sum (page 1753) 480 80 (-65170) := join (a:=480) (n:=32) (m:=48) (z:=(-161818)) (w:=96648) p1753x15_16 p1753x16_18
private theorem p1753x13_18 : Sum (page 1753) 416 144 (-197907) := join (a:=416) (n:=64) (m:=80) (z:=(-132737)) (w:=(-65170)) p1753x13_15 p1753x15_18
private theorem p1753x9_18 : Sum (page 1753) 288 272 (-301996) := join (a:=288) (n:=128) (m:=144) (z:=(-104089)) (w:=(-197907)) p1753x9_13 p1753x13_18
private theorem p1753x0_18 : Sum (page 1753) 0 560 (-31956) := join (a:=0) (n:=288) (m:=272) (z:=270040) (w:=(-301996)) p1753x0_9 p1753x9_18
private theorem r1753 : Mixed 1753 1754 := rect_one (certify (K:=994) (blocks:=560) (s:=(-3827)) (t:=(-31956)) (by decide +kernel) s1753x0_6 p1753x0_18 (by decide +kernel))
private theorem g1753 : Mixed 1754 1759 := from_sparse (skip_interval (n:=5) (w:=0x2038103602) (by decide +kernel))
private theorem s1759x0_1 : Sum (candidate 1759) 1 192 (-2267) := checked (by decide +kernel)
private theorem s1759x1_2 : Sum (candidate 1759) 193 192 3429 := checked (by decide +kernel)
private theorem s1759x2_3 : Sum (candidate 1759) 385 192 7349 := checked (by decide +kernel)
private theorem s1759x1_3 : Sum (candidate 1759) 193 384 10778 := join (a:=193) (n:=192) (m:=192) (z:=3429) (w:=7349) s1759x1_2 s1759x2_3
private theorem s1759x0_3 : Sum (candidate 1759) 1 576 8511 := join (a:=1) (n:=192) (m:=384) (z:=(-2267)) (w:=10778) s1759x0_1 s1759x1_3
private theorem s1759x3_4 : Sum (candidate 1759) 577 192 (-15580) := checked (by decide +kernel)
private theorem s1759x4_5 : Sum (candidate 1759) 769 192 6187 := checked (by decide +kernel)
private theorem s1759x5_6 : Sum (candidate 1759) 961 33 (-2912) := checked (by decide +kernel)
private theorem s1759x4_6 : Sum (candidate 1759) 769 225 3275 := join (a:=769) (n:=192) (m:=33) (z:=6187) (w:=(-2912)) s1759x4_5 s1759x5_6
private theorem s1759x3_6 : Sum (candidate 1759) 577 417 (-12305) := join (a:=577) (n:=192) (m:=225) (z:=(-15580)) (w:=3275) s1759x3_4 s1759x4_6
private theorem s1759x0_6 : Sum (candidate 1759) 1 993 (-3794) := join (a:=1) (n:=576) (m:=417) (z:=8511) (w:=(-12305)) s1759x0_3 s1759x3_6
private theorem p1759x0_1 : Sum (page 1759) 0 32 523711 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x1_2 : Sum (page 1759) 32 32 (-422086) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x0_2 : Sum (page 1759) 0 64 101625 := join (a:=0) (n:=32) (m:=32) (z:=523711) (w:=(-422086)) p1759x0_1 p1759x1_2
private theorem p1759x2_3 : Sum (page 1759) 64 32 (-539251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x3_4 : Sum (page 1759) 96 32 382449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x2_4 : Sum (page 1759) 64 64 (-156802) := join (a:=64) (n:=32) (m:=32) (z:=(-539251)) (w:=382449) p1759x2_3 p1759x3_4
private theorem p1759x0_4 : Sum (page 1759) 0 128 (-55177) := join (a:=0) (n:=64) (m:=64) (z:=101625) (w:=(-156802)) p1759x0_2 p1759x2_4
private theorem p1759x4_5 : Sum (page 1759) 128 32 56900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x5_6 : Sum (page 1759) 160 32 18445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x4_6 : Sum (page 1759) 128 64 75345 := join (a:=128) (n:=32) (m:=32) (z:=56900) (w:=18445) p1759x4_5 p1759x5_6
private theorem p1759x6_7 : Sum (page 1759) 192 32 (-249121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x7_8 : Sum (page 1759) 224 32 274951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x8_9 : Sum (page 1759) 256 32 223058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x7_9 : Sum (page 1759) 224 64 498009 := join (a:=224) (n:=32) (m:=32) (z:=274951) (w:=223058) p1759x7_8 p1759x8_9
private theorem p1759x6_9 : Sum (page 1759) 192 96 248888 := join (a:=192) (n:=32) (m:=64) (z:=(-249121)) (w:=498009) p1759x6_7 p1759x7_9
private theorem p1759x4_9 : Sum (page 1759) 128 160 324233 := join (a:=128) (n:=64) (m:=96) (z:=75345) (w:=248888) p1759x4_6 p1759x6_9
private theorem p1759x0_9 : Sum (page 1759) 0 288 269056 := join (a:=0) (n:=128) (m:=160) (z:=(-55177)) (w:=324233) p1759x0_4 p1759x4_9
private theorem p1759x9_10 : Sum (page 1759) 288 32 (-396077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x10_11 : Sum (page 1759) 320 32 (-127731) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x9_11 : Sum (page 1759) 288 64 (-523808) := join (a:=288) (n:=32) (m:=32) (z:=(-396077)) (w:=(-127731)) p1759x9_10 p1759x10_11
private theorem p1759x11_12 : Sum (page 1759) 352 32 238056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x12_13 : Sum (page 1759) 384 32 182027 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x11_13 : Sum (page 1759) 352 64 420083 := join (a:=352) (n:=32) (m:=32) (z:=238056) (w:=182027) p1759x11_12 p1759x12_13
private theorem p1759x9_13 : Sum (page 1759) 288 128 (-103725) := join (a:=288) (n:=64) (m:=64) (z:=(-523808)) (w:=420083) p1759x9_11 p1759x11_13
private theorem p1759x13_14 : Sum (page 1759) 416 32 (-5723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x14_15 : Sum (page 1759) 448 32 (-126645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x13_15 : Sum (page 1759) 416 64 (-132368) := join (a:=416) (n:=32) (m:=32) (z:=(-5723)) (w:=(-126645)) p1759x13_14 p1759x14_15
private theorem p1759x15_16 : Sum (page 1759) 480 32 (-161239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x16_17 : Sum (page 1759) 512 32 137895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x17_18 : Sum (page 1759) 544 15 (-14761) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1759x16_18 : Sum (page 1759) 512 47 123134 := join (a:=512) (n:=32) (m:=15) (z:=137895) (w:=(-14761)) p1759x16_17 p1759x17_18
private theorem p1759x15_18 : Sum (page 1759) 480 79 (-38105) := join (a:=480) (n:=32) (m:=47) (z:=(-161239)) (w:=123134) p1759x15_16 p1759x16_18
private theorem p1759x13_18 : Sum (page 1759) 416 143 (-170473) := join (a:=416) (n:=64) (m:=79) (z:=(-132368)) (w:=(-38105)) p1759x13_15 p1759x15_18
private theorem p1759x9_18 : Sum (page 1759) 288 271 (-274198) := join (a:=288) (n:=128) (m:=143) (z:=(-103725)) (w:=(-170473)) p1759x9_13 p1759x13_18
private theorem p1759x0_18 : Sum (page 1759) 0 559 (-5142) := join (a:=0) (n:=288) (m:=271) (z:=269056) (w:=(-274198)) p1759x0_9 p1759x9_18
private theorem r1759 : Mixed 1759 1760 := rect_one (certify (K:=993) (blocks:=559) (s:=(-3794)) (t:=(-5142)) (by decide +kernel) s1759x0_6 p1759x0_18 (by decide +kernel))
private theorem g1759 : Mixed 1760 1777 := from_sparse (skip_interval (n:=17) (w:=0x100c8081204038083a08018080a04148080620) (by decide +kernel))
private theorem s1777x0_1 : Sum (candidate 1777) 1 192 (-2610) := checked (by decide +kernel)
private theorem s1777x1_2 : Sum (candidate 1777) 193 192 3662 := checked (by decide +kernel)
private theorem s1777x2_3 : Sum (candidate 1777) 385 192 8064 := checked (by decide +kernel)
private theorem s1777x1_3 : Sum (candidate 1777) 193 384 11726 := join (a:=193) (n:=192) (m:=192) (z:=3662) (w:=8064) s1777x1_2 s1777x2_3
private theorem s1777x0_3 : Sum (candidate 1777) 1 576 9116 := join (a:=1) (n:=192) (m:=384) (z:=(-2610)) (w:=11726) s1777x0_1 s1777x1_3
private theorem s1777x3_4 : Sum (candidate 1777) 577 192 (-15826) := checked (by decide +kernel)
private theorem s1777x4_5 : Sum (candidate 1777) 769 192 4295 := checked (by decide +kernel)
private theorem s1777x5_6 : Sum (candidate 1777) 961 28 (-1404) := checked (by decide +kernel)
private theorem s1777x4_6 : Sum (candidate 1777) 769 220 2891 := join (a:=769) (n:=192) (m:=28) (z:=4295) (w:=(-1404)) s1777x4_5 s1777x5_6
private theorem s1777x3_6 : Sum (candidate 1777) 577 412 (-12935) := join (a:=577) (n:=192) (m:=220) (z:=(-15826)) (w:=2891) s1777x3_4 s1777x4_6
private theorem s1777x0_6 : Sum (candidate 1777) 1 988 (-3819) := join (a:=1) (n:=576) (m:=412) (z:=9116) (w:=(-12935)) s1777x0_3 s1777x3_6
private theorem p1777x0_1 : Sum (page 1777) 0 32 518361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x1_2 : Sum (page 1777) 32 32 (-417745) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x0_2 : Sum (page 1777) 0 64 100616 := join (a:=0) (n:=32) (m:=32) (z:=518361) (w:=(-417745)) p1777x0_1 p1777x1_2
private theorem p1777x2_3 : Sum (page 1777) 64 32 (-533802) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x3_4 : Sum (page 1777) 96 32 378636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x2_4 : Sum (page 1777) 64 64 (-155166) := join (a:=64) (n:=32) (m:=32) (z:=(-533802)) (w:=378636) p1777x2_3 p1777x3_4
private theorem p1777x0_4 : Sum (page 1777) 0 128 (-54550) := join (a:=0) (n:=64) (m:=64) (z:=100616) (w:=(-155166)) p1777x0_2 p1777x2_4
private theorem p1777x4_5 : Sum (page 1777) 128 32 56265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x5_6 : Sum (page 1777) 160 32 18260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x4_6 : Sum (page 1777) 128 64 74525 := join (a:=128) (n:=32) (m:=32) (z:=56265) (w:=18260) p1777x4_5 p1777x5_6
private theorem p1777x6_7 : Sum (page 1777) 192 32 (-246580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x7_8 : Sum (page 1777) 224 32 272208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x8_9 : Sum (page 1777) 256 32 220926 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x7_9 : Sum (page 1777) 224 64 493134 := join (a:=224) (n:=32) (m:=32) (z:=272208) (w:=220926) p1777x7_8 p1777x8_9
private theorem p1777x6_9 : Sum (page 1777) 192 96 246554 := join (a:=192) (n:=32) (m:=64) (z:=(-246580)) (w:=493134) p1777x6_7 p1777x7_9
private theorem p1777x4_9 : Sum (page 1777) 128 160 321079 := join (a:=128) (n:=64) (m:=96) (z:=74525) (w:=246554) p1777x4_6 p1777x6_9
private theorem p1777x0_9 : Sum (page 1777) 0 288 266529 := join (a:=0) (n:=128) (m:=160) (z:=(-54550)) (w:=321079) p1777x0_4 p1777x4_9
private theorem p1777x9_10 : Sum (page 1777) 288 32 (-392106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x10_11 : Sum (page 1777) 320 32 (-126488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x9_11 : Sum (page 1777) 288 64 (-518594) := join (a:=288) (n:=32) (m:=32) (z:=(-392106)) (w:=(-126488)) p1777x9_10 p1777x10_11
private theorem p1777x11_12 : Sum (page 1777) 352 32 235617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x12_13 : Sum (page 1777) 384 32 180182 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x11_13 : Sum (page 1777) 352 64 415799 := join (a:=352) (n:=32) (m:=32) (z:=235617) (w:=180182) p1777x11_12 p1777x12_13
private theorem p1777x9_13 : Sum (page 1777) 288 128 (-102795) := join (a:=288) (n:=64) (m:=64) (z:=(-518594)) (w:=415799) p1777x9_11 p1777x11_13
private theorem p1777x13_14 : Sum (page 1777) 416 32 (-5637) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x14_15 : Sum (page 1777) 448 32 (-125259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x13_15 : Sum (page 1777) 416 64 (-130896) := join (a:=416) (n:=32) (m:=32) (z:=(-5637)) (w:=(-125259)) p1777x13_14 p1777x14_15
private theorem p1777x15_16 : Sum (page 1777) 480 32 (-159608) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x16_17 : Sum (page 1777) 512 32 136388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x17_18 : Sum (page 1777) 544 12 25818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1777x16_18 : Sum (page 1777) 512 44 162206 := join (a:=512) (n:=32) (m:=12) (z:=136388) (w:=25818) p1777x16_17 p1777x17_18
private theorem p1777x15_18 : Sum (page 1777) 480 76 2598 := join (a:=480) (n:=32) (m:=44) (z:=(-159608)) (w:=162206) p1777x15_16 p1777x16_18
private theorem p1777x13_18 : Sum (page 1777) 416 140 (-128298) := join (a:=416) (n:=64) (m:=76) (z:=(-130896)) (w:=2598) p1777x13_15 p1777x15_18
private theorem p1777x9_18 : Sum (page 1777) 288 268 (-231093) := join (a:=288) (n:=128) (m:=140) (z:=(-102795)) (w:=(-128298)) p1777x9_13 p1777x13_18
private theorem p1777x0_18 : Sum (page 1777) 0 556 35436 := join (a:=0) (n:=288) (m:=268) (z:=266529) (w:=(-231093)) p1777x0_9 p1777x9_18
private theorem r1777 : Mixed 1777 1778 := rect_one (certify (K:=988) (blocks:=556) (s:=(-3819)) (t:=35436) (by decide +kernel) s1777x0_6 p1777x0_18 (by decide +kernel))
private theorem g1777 : Mixed 1778 1783 := from_sparse (skip_interval (n:=5) (w:=0x2068100602) (by decide +kernel))
private theorem s1783x0_1 : Sum (candidate 1783) 1 192 (-2926) := checked (by decide +kernel)
private theorem s1783x1_2 : Sum (candidate 1783) 193 192 3679 := checked (by decide +kernel)
private theorem s1783x2_3 : Sum (candidate 1783) 385 192 7895 := checked (by decide +kernel)
private theorem s1783x1_3 : Sum (candidate 1783) 193 384 11574 := join (a:=193) (n:=192) (m:=192) (z:=3679) (w:=7895) s1783x1_2 s1783x2_3
private theorem s1783x0_3 : Sum (candidate 1783) 1 576 8648 := join (a:=1) (n:=192) (m:=384) (z:=(-2926)) (w:=11574) s1783x0_1 s1783x1_3
private theorem s1783x3_4 : Sum (candidate 1783) 577 192 (-15367) := checked (by decide +kernel)
private theorem s1783x4_5 : Sum (candidate 1783) 769 192 3931 := checked (by decide +kernel)
private theorem s1783x5_6 : Sum (candidate 1783) 961 25 (-1091) := checked (by decide +kernel)
private theorem s1783x4_6 : Sum (candidate 1783) 769 217 2840 := join (a:=769) (n:=192) (m:=25) (z:=3931) (w:=(-1091)) s1783x4_5 s1783x5_6
private theorem s1783x3_6 : Sum (candidate 1783) 577 409 (-12527) := join (a:=577) (n:=192) (m:=217) (z:=(-15367)) (w:=2840) s1783x3_4 s1783x4_6
private theorem s1783x0_6 : Sum (candidate 1783) 1 985 (-3879) := join (a:=1) (n:=576) (m:=409) (z:=8648) (w:=(-12527)) s1783x0_3 s1783x3_6
private theorem p1783x0_1 : Sum (page 1783) 0 32 516602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x1_2 : Sum (page 1783) 32 32 (-416309) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x0_2 : Sum (page 1783) 0 64 100293 := join (a:=0) (n:=32) (m:=32) (z:=516602) (w:=(-416309)) p1783x0_1 p1783x1_2
private theorem p1783x2_3 : Sum (page 1783) 64 32 (-531917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x3_4 : Sum (page 1783) 96 32 377368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x2_4 : Sum (page 1783) 64 64 (-154549) := join (a:=64) (n:=32) (m:=32) (z:=(-531917)) (w:=377368) p1783x2_3 p1783x3_4
private theorem p1783x0_4 : Sum (page 1783) 0 128 (-54256) := join (a:=0) (n:=64) (m:=64) (z:=100293) (w:=(-154549)) p1783x0_2 p1783x2_4
private theorem p1783x4_5 : Sum (page 1783) 128 32 56093 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x5_6 : Sum (page 1783) 160 32 18080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x4_6 : Sum (page 1783) 128 64 74173 := join (a:=128) (n:=32) (m:=32) (z:=56093) (w:=18080) p1783x4_5 p1783x5_6
private theorem p1783x6_7 : Sum (page 1783) 192 32 (-245814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x7_8 : Sum (page 1783) 224 32 271228 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x8_9 : Sum (page 1783) 256 32 220203 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x7_9 : Sum (page 1783) 224 64 491431 := join (a:=224) (n:=32) (m:=32) (z:=271228) (w:=220203) p1783x7_8 p1783x8_9
private theorem p1783x6_9 : Sum (page 1783) 192 96 245617 := join (a:=192) (n:=32) (m:=64) (z:=(-245814)) (w:=491431) p1783x6_7 p1783x7_9
private theorem p1783x4_9 : Sum (page 1783) 128 160 319790 := join (a:=128) (n:=64) (m:=96) (z:=74173) (w:=245617) p1783x4_6 p1783x6_9
private theorem p1783x0_9 : Sum (page 1783) 0 288 265534 := join (a:=0) (n:=128) (m:=160) (z:=(-54256)) (w:=319790) p1783x0_4 p1783x4_9
private theorem p1783x9_10 : Sum (page 1783) 288 32 (-390762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x10_11 : Sum (page 1783) 320 32 (-126006) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x9_11 : Sum (page 1783) 288 64 (-516768) := join (a:=288) (n:=32) (m:=32) (z:=(-390762)) (w:=(-126006)) p1783x9_10 p1783x10_11
private theorem p1783x11_12 : Sum (page 1783) 352 32 234792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x12_13 : Sum (page 1783) 384 32 179532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x11_13 : Sum (page 1783) 352 64 414324 := join (a:=352) (n:=32) (m:=32) (z:=234792) (w:=179532) p1783x11_12 p1783x12_13
private theorem p1783x9_13 : Sum (page 1783) 288 128 (-102444) := join (a:=288) (n:=64) (m:=64) (z:=(-516768)) (w:=414324) p1783x9_11 p1783x11_13
private theorem p1783x13_14 : Sum (page 1783) 416 32 (-5512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x14_15 : Sum (page 1783) 448 32 (-124861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x13_15 : Sum (page 1783) 416 64 (-130373) := join (a:=416) (n:=32) (m:=32) (z:=(-5512)) (w:=(-124861)) p1783x13_14 p1783x14_15
private theorem p1783x15_16 : Sum (page 1783) 480 32 (-159024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x16_17 : Sum (page 1783) 512 32 135934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x17_18 : Sum (page 1783) 544 12 25773 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1783x16_18 : Sum (page 1783) 512 44 161707 := join (a:=512) (n:=32) (m:=12) (z:=135934) (w:=25773) p1783x16_17 p1783x17_18
private theorem p1783x15_18 : Sum (page 1783) 480 76 2683 := join (a:=480) (n:=32) (m:=44) (z:=(-159024)) (w:=161707) p1783x15_16 p1783x16_18
private theorem p1783x13_18 : Sum (page 1783) 416 140 (-127690) := join (a:=416) (n:=64) (m:=76) (z:=(-130373)) (w:=2683) p1783x13_15 p1783x15_18
private theorem p1783x9_18 : Sum (page 1783) 288 268 (-230134) := join (a:=288) (n:=128) (m:=140) (z:=(-102444)) (w:=(-127690)) p1783x9_13 p1783x13_18
private theorem p1783x0_18 : Sum (page 1783) 0 556 35400 := join (a:=0) (n:=288) (m:=268) (z:=265534) (w:=(-230134)) p1783x0_9 p1783x9_18
private theorem r1783 : Mixed 1783 1784 := rect_one (certify (K:=985) (blocks:=556) (s:=(-3879)) (t:=35400) (by decide +kernel) s1783x0_6 p1783x0_18 (by decide +kernel))
private theorem g1783 : Mixed 1784 1787 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s1787x0_1 : Sum (candidate 1787) 1 192 (-2021) := checked (by decide +kernel)
private theorem s1787x1_2 : Sum (candidate 1787) 193 192 2818 := checked (by decide +kernel)
private theorem s1787x2_3 : Sum (candidate 1787) 385 192 8221 := checked (by decide +kernel)
private theorem s1787x1_3 : Sum (candidate 1787) 193 384 11039 := join (a:=193) (n:=192) (m:=192) (z:=2818) (w:=8221) s1787x1_2 s1787x2_3
private theorem s1787x0_3 : Sum (candidate 1787) 1 576 9018 := join (a:=1) (n:=192) (m:=384) (z:=(-2021)) (w:=11039) s1787x0_1 s1787x1_3
private theorem s1787x3_4 : Sum (candidate 1787) 577 192 (-15572) := checked (by decide +kernel)
private theorem s1787x4_5 : Sum (candidate 1787) 769 192 3823 := checked (by decide +kernel)
private theorem s1787x5_6 : Sum (candidate 1787) 961 24 (-894) := checked (by decide +kernel)
private theorem s1787x4_6 : Sum (candidate 1787) 769 216 2929 := join (a:=769) (n:=192) (m:=24) (z:=3823) (w:=(-894)) s1787x4_5 s1787x5_6
private theorem s1787x3_6 : Sum (candidate 1787) 577 408 (-12643) := join (a:=577) (n:=192) (m:=216) (z:=(-15572)) (w:=2929) s1787x3_4 s1787x4_6
private theorem s1787x0_6 : Sum (candidate 1787) 1 984 (-3625) := join (a:=1) (n:=576) (m:=408) (z:=9018) (w:=(-12643)) s1787x0_3 s1787x3_6
private theorem p1787x0_1 : Sum (page 1787) 0 32 515412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x1_2 : Sum (page 1787) 32 32 (-415360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x0_2 : Sum (page 1787) 0 64 100052 := join (a:=0) (n:=32) (m:=32) (z:=515412) (w:=(-415360)) p1787x0_1 p1787x1_2
private theorem p1787x2_3 : Sum (page 1787) 64 32 (-530835) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x3_4 : Sum (page 1787) 96 32 376458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x2_4 : Sum (page 1787) 64 64 (-154377) := join (a:=64) (n:=32) (m:=32) (z:=(-530835)) (w:=376458) p1787x2_3 p1787x3_4
private theorem p1787x0_4 : Sum (page 1787) 0 128 (-54325) := join (a:=0) (n:=64) (m:=64) (z:=100052) (w:=(-154377)) p1787x0_2 p1787x2_4
private theorem p1787x4_5 : Sum (page 1787) 128 32 56000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x5_6 : Sum (page 1787) 160 32 18139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x4_6 : Sum (page 1787) 128 64 74139 := join (a:=128) (n:=32) (m:=32) (z:=56000) (w:=18139) p1787x4_5 p1787x5_6
private theorem p1787x6_7 : Sum (page 1787) 192 32 (-245196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x7_8 : Sum (page 1787) 224 32 270699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x8_9 : Sum (page 1787) 256 32 219599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x7_9 : Sum (page 1787) 224 64 490298 := join (a:=224) (n:=32) (m:=32) (z:=270699) (w:=219599) p1787x7_8 p1787x8_9
private theorem p1787x6_9 : Sum (page 1787) 192 96 245102 := join (a:=192) (n:=32) (m:=64) (z:=(-245196)) (w:=490298) p1787x6_7 p1787x7_9
private theorem p1787x4_9 : Sum (page 1787) 128 160 319241 := join (a:=128) (n:=64) (m:=96) (z:=74139) (w:=245102) p1787x4_6 p1787x6_9
private theorem p1787x0_9 : Sum (page 1787) 0 288 264916 := join (a:=0) (n:=128) (m:=160) (z:=(-54325)) (w:=319241) p1787x0_4 p1787x4_9
private theorem p1787x9_10 : Sum (page 1787) 288 32 (-389900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x10_11 : Sum (page 1787) 320 32 (-125799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x9_11 : Sum (page 1787) 288 64 (-515699) := join (a:=288) (n:=32) (m:=32) (z:=(-389900)) (w:=(-125799)) p1787x9_10 p1787x10_11
private theorem p1787x11_12 : Sum (page 1787) 352 32 234367 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x12_13 : Sum (page 1787) 384 32 179081 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x11_13 : Sum (page 1787) 352 64 413448 := join (a:=352) (n:=32) (m:=32) (z:=234367) (w:=179081) p1787x11_12 p1787x12_13
private theorem p1787x9_13 : Sum (page 1787) 288 128 (-102251) := join (a:=288) (n:=64) (m:=64) (z:=(-515699)) (w:=413448) p1787x9_11 p1787x11_13
private theorem p1787x13_14 : Sum (page 1787) 416 32 (-5588) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x14_15 : Sum (page 1787) 448 32 (-124600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x13_15 : Sum (page 1787) 416 64 (-130188) := join (a:=416) (n:=32) (m:=32) (z:=(-5588)) (w:=(-124600)) p1787x13_14 p1787x14_15
private theorem p1787x15_16 : Sum (page 1787) 480 32 (-158718) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x16_17 : Sum (page 1787) 512 32 135618 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x17_18 : Sum (page 1787) 544 11 (-14607) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1787x16_18 : Sum (page 1787) 512 43 121011 := join (a:=512) (n:=32) (m:=11) (z:=135618) (w:=(-14607)) p1787x16_17 p1787x17_18
private theorem p1787x15_18 : Sum (page 1787) 480 75 (-37707) := join (a:=480) (n:=32) (m:=43) (z:=(-158718)) (w:=121011) p1787x15_16 p1787x16_18
private theorem p1787x13_18 : Sum (page 1787) 416 139 (-167895) := join (a:=416) (n:=64) (m:=75) (z:=(-130188)) (w:=(-37707)) p1787x13_15 p1787x15_18
private theorem p1787x9_18 : Sum (page 1787) 288 267 (-270146) := join (a:=288) (n:=128) (m:=139) (z:=(-102251)) (w:=(-167895)) p1787x9_13 p1787x13_18
private theorem p1787x0_18 : Sum (page 1787) 0 555 (-5230) := join (a:=0) (n:=288) (m:=267) (z:=264916) (w:=(-270146)) p1787x0_9 p1787x9_18
private theorem r1787 : Mixed 1787 1788 := rect_one (certify (K:=984) (blocks:=555) (s:=(-3625)) (t:=(-5230)) (by decide +kernel) s1787x0_6 p1787x0_18 (by decide +kernel))
private theorem g1787 : Mixed 1788 1789 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s1789x0_1 : Sum (candidate 1789) 1 192 (-2509) := checked (by decide +kernel)
private theorem s1789x1_2 : Sum (candidate 1789) 193 192 3037 := checked (by decide +kernel)
private theorem s1789x2_3 : Sum (candidate 1789) 385 192 8106 := checked (by decide +kernel)
private theorem s1789x1_3 : Sum (candidate 1789) 193 384 11143 := join (a:=193) (n:=192) (m:=192) (z:=3037) (w:=8106) s1789x1_2 s1789x2_3
private theorem s1789x0_3 : Sum (candidate 1789) 1 576 8634 := join (a:=1) (n:=192) (m:=384) (z:=(-2509)) (w:=11143) s1789x0_1 s1789x1_3
private theorem s1789x3_4 : Sum (candidate 1789) 577 192 (-15266) := checked (by decide +kernel)
private theorem s1789x4_5 : Sum (candidate 1789) 769 192 3746 := checked (by decide +kernel)
private theorem s1789x5_6 : Sum (candidate 1789) 961 23 (-799) := checked (by decide +kernel)
private theorem s1789x4_6 : Sum (candidate 1789) 769 215 2947 := join (a:=769) (n:=192) (m:=23) (z:=3746) (w:=(-799)) s1789x4_5 s1789x5_6
private theorem s1789x3_6 : Sum (candidate 1789) 577 407 (-12319) := join (a:=577) (n:=192) (m:=215) (z:=(-15266)) (w:=2947) s1789x3_4 s1789x4_6
private theorem s1789x0_6 : Sum (candidate 1789) 1 983 (-3685) := join (a:=1) (n:=576) (m:=407) (z:=8634) (w:=(-12319)) s1789x0_3 s1789x3_6
private theorem p1789x0_1 : Sum (page 1789) 0 32 514904 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x1_2 : Sum (page 1789) 32 32 (-414989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x0_2 : Sum (page 1789) 0 64 99915 := join (a:=0) (n:=32) (m:=32) (z:=514904) (w:=(-414989)) p1789x0_1 p1789x1_2
private theorem p1789x2_3 : Sum (page 1789) 64 32 (-530180) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x3_4 : Sum (page 1789) 96 32 376115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x2_4 : Sum (page 1789) 64 64 (-154065) := join (a:=64) (n:=32) (m:=32) (z:=(-530180)) (w:=376115) p1789x2_3 p1789x3_4
private theorem p1789x0_4 : Sum (page 1789) 0 128 (-54150) := join (a:=0) (n:=64) (m:=64) (z:=99915) (w:=(-154065)) p1789x0_2 p1789x2_4
private theorem p1789x4_5 : Sum (page 1789) 128 32 55904 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x5_6 : Sum (page 1789) 160 32 18123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x4_6 : Sum (page 1789) 128 64 74027 := join (a:=128) (n:=32) (m:=32) (z:=55904) (w:=18123) p1789x4_5 p1789x5_6
private theorem p1789x6_7 : Sum (page 1789) 192 32 (-244954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x7_8 : Sum (page 1789) 224 32 270311 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x8_9 : Sum (page 1789) 256 32 219383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x7_9 : Sum (page 1789) 224 64 489694 := join (a:=224) (n:=32) (m:=32) (z:=270311) (w:=219383) p1789x7_8 p1789x8_9
private theorem p1789x6_9 : Sum (page 1789) 192 96 244740 := join (a:=192) (n:=32) (m:=64) (z:=(-244954)) (w:=489694) p1789x6_7 p1789x7_9
private theorem p1789x4_9 : Sum (page 1789) 128 160 318767 := join (a:=128) (n:=64) (m:=96) (z:=74027) (w:=244740) p1789x4_6 p1789x6_9
private theorem p1789x0_9 : Sum (page 1789) 0 288 264617 := join (a:=0) (n:=128) (m:=160) (z:=(-54150)) (w:=318767) p1789x0_4 p1789x4_9
private theorem p1789x9_10 : Sum (page 1789) 288 32 (-389508) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x10_11 : Sum (page 1789) 320 32 (-125666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x9_11 : Sum (page 1789) 288 64 (-515174) := join (a:=288) (n:=32) (m:=32) (z:=(-389508)) (w:=(-125666)) p1789x9_10 p1789x10_11
private theorem p1789x11_12 : Sum (page 1789) 352 32 234030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x12_13 : Sum (page 1789) 384 32 178983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x11_13 : Sum (page 1789) 352 64 413013 := join (a:=352) (n:=32) (m:=32) (z:=234030) (w:=178983) p1789x11_12 p1789x12_13
private theorem p1789x9_13 : Sum (page 1789) 288 128 (-102161) := join (a:=288) (n:=64) (m:=64) (z:=(-515174)) (w:=413013) p1789x9_11 p1789x11_13
private theorem p1789x13_14 : Sum (page 1789) 416 32 (-5555) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x14_15 : Sum (page 1789) 448 32 (-124457) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x13_15 : Sum (page 1789) 416 64 (-130012) := join (a:=416) (n:=32) (m:=32) (z:=(-5555)) (w:=(-124457)) p1789x13_14 p1789x14_15
private theorem p1789x15_16 : Sum (page 1789) 480 32 (-158509) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x16_17 : Sum (page 1789) 512 32 135500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x17_18 : Sum (page 1789) 544 11 (-14596) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1789x16_18 : Sum (page 1789) 512 43 120904 := join (a:=512) (n:=32) (m:=11) (z:=135500) (w:=(-14596)) p1789x16_17 p1789x17_18
private theorem p1789x15_18 : Sum (page 1789) 480 75 (-37605) := join (a:=480) (n:=32) (m:=43) (z:=(-158509)) (w:=120904) p1789x15_16 p1789x16_18
private theorem p1789x13_18 : Sum (page 1789) 416 139 (-167617) := join (a:=416) (n:=64) (m:=75) (z:=(-130012)) (w:=(-37605)) p1789x13_15 p1789x15_18
private theorem p1789x9_18 : Sum (page 1789) 288 267 (-269778) := join (a:=288) (n:=128) (m:=139) (z:=(-102161)) (w:=(-167617)) p1789x9_13 p1789x13_18
private theorem p1789x0_18 : Sum (page 1789) 0 555 (-5161) := join (a:=0) (n:=288) (m:=267) (z:=264617) (w:=(-269778)) p1789x0_9 p1789x9_18
private theorem r1789 : Mixed 1789 1790 := rect_one (certify (K:=983) (blocks:=555) (s:=(-3685)) (t:=(-5161)) (by decide +kernel) s1789x0_6 p1789x0_18 (by decide +kernel))
private theorem g1789 : Mixed 1790 1801 := from_sparse (skip_interval (n:=11) (w:=0x200e02018100a020581c1202) (by decide +kernel))
private theorem s1801x0_1 : Sum (candidate 1801) 1 192 (-2565) := checked (by decide +kernel)
private theorem s1801x1_2 : Sum (candidate 1801) 193 192 2990 := checked (by decide +kernel)
private theorem s1801x2_3 : Sum (candidate 1801) 385 192 8453 := checked (by decide +kernel)
private theorem s1801x1_3 : Sum (candidate 1801) 193 384 11443 := join (a:=193) (n:=192) (m:=192) (z:=2990) (w:=8453) s1801x1_2 s1801x2_3
private theorem s1801x0_3 : Sum (candidate 1801) 1 576 8878 := join (a:=1) (n:=192) (m:=384) (z:=(-2565)) (w:=11443) s1801x0_1 s1801x1_3
private theorem s1801x3_4 : Sum (candidate 1801) 577 192 (-15155) := checked (by decide +kernel)
private theorem s1801x4_5 : Sum (candidate 1801) 769 192 2764 := checked (by decide +kernel)
private theorem s1801x5_6 : Sum (candidate 1801) 961 20 (-378) := checked (by decide +kernel)
private theorem s1801x4_6 : Sum (candidate 1801) 769 212 2386 := join (a:=769) (n:=192) (m:=20) (z:=2764) (w:=(-378)) s1801x4_5 s1801x5_6
private theorem s1801x3_6 : Sum (candidate 1801) 577 404 (-12769) := join (a:=577) (n:=192) (m:=212) (z:=(-15155)) (w:=2386) s1801x3_4 s1801x4_6
private theorem s1801x0_6 : Sum (candidate 1801) 1 980 (-3891) := join (a:=1) (n:=576) (m:=404) (z:=8878) (w:=(-12769)) s1801x0_3 s1801x3_6
private theorem p1801x0_1 : Sum (page 1801) 0 32 511465 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x1_2 : Sum (page 1801) 32 32 (-412195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x0_2 : Sum (page 1801) 0 64 99270 := join (a:=0) (n:=32) (m:=32) (z:=511465) (w:=(-412195)) p1801x0_1 p1801x1_2
private theorem p1801x2_3 : Sum (page 1801) 64 32 (-526634) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x3_4 : Sum (page 1801) 96 32 373546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x2_4 : Sum (page 1801) 64 64 (-153088) := join (a:=64) (n:=32) (m:=32) (z:=(-526634)) (w:=373546) p1801x2_3 p1801x3_4
private theorem p1801x0_4 : Sum (page 1801) 0 128 (-53818) := join (a:=0) (n:=64) (m:=64) (z:=99270) (w:=(-153088)) p1801x0_2 p1801x2_4
private theorem p1801x4_5 : Sum (page 1801) 128 32 55585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x5_6 : Sum (page 1801) 160 32 17981 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x4_6 : Sum (page 1801) 128 64 73566 := join (a:=128) (n:=32) (m:=32) (z:=55585) (w:=17981) p1801x4_5 p1801x5_6
private theorem p1801x6_7 : Sum (page 1801) 192 32 (-243286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x7_8 : Sum (page 1801) 224 32 268511 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x8_9 : Sum (page 1801) 256 32 217868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x7_9 : Sum (page 1801) 224 64 486379 := join (a:=224) (n:=32) (m:=32) (z:=268511) (w:=217868) p1801x7_8 p1801x8_9
private theorem p1801x6_9 : Sum (page 1801) 192 96 243093 := join (a:=192) (n:=32) (m:=64) (z:=(-243286)) (w:=486379) p1801x6_7 p1801x7_9
private theorem p1801x4_9 : Sum (page 1801) 128 160 316659 := join (a:=128) (n:=64) (m:=96) (z:=73566) (w:=243093) p1801x4_6 p1801x6_9
private theorem p1801x0_9 : Sum (page 1801) 0 288 262841 := join (a:=0) (n:=128) (m:=160) (z:=(-53818)) (w:=316659) p1801x0_4 p1801x4_9
private theorem p1801x9_10 : Sum (page 1801) 288 32 (-386886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x10_11 : Sum (page 1801) 320 32 (-124784) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x9_11 : Sum (page 1801) 288 64 (-511670) := join (a:=288) (n:=32) (m:=32) (z:=(-386886)) (w:=(-124784)) p1801x9_10 p1801x10_11
private theorem p1801x11_12 : Sum (page 1801) 352 32 232600 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x12_13 : Sum (page 1801) 384 32 177803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x11_13 : Sum (page 1801) 352 64 410403 := join (a:=352) (n:=32) (m:=32) (z:=232600) (w:=177803) p1801x11_12 p1801x12_13
private theorem p1801x9_13 : Sum (page 1801) 288 128 (-101267) := join (a:=288) (n:=64) (m:=64) (z:=(-511670)) (w:=410403) p1801x9_11 p1801x11_13
private theorem p1801x13_14 : Sum (page 1801) 416 32 (-5566) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x14_15 : Sum (page 1801) 448 32 (-123593) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x13_15 : Sum (page 1801) 416 64 (-129159) := join (a:=416) (n:=32) (m:=32) (z:=(-5566)) (w:=(-123593)) p1801x13_14 p1801x14_15
private theorem p1801x15_16 : Sum (page 1801) 480 32 (-157393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x16_17 : Sum (page 1801) 512 32 134629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x17_18 : Sum (page 1801) 544 9 15801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1801x16_18 : Sum (page 1801) 512 41 150430 := join (a:=512) (n:=32) (m:=9) (z:=134629) (w:=15801) p1801x16_17 p1801x17_18
private theorem p1801x15_18 : Sum (page 1801) 480 73 (-6963) := join (a:=480) (n:=32) (m:=41) (z:=(-157393)) (w:=150430) p1801x15_16 p1801x16_18
private theorem p1801x13_18 : Sum (page 1801) 416 137 (-136122) := join (a:=416) (n:=64) (m:=73) (z:=(-129159)) (w:=(-6963)) p1801x13_15 p1801x15_18
private theorem p1801x9_18 : Sum (page 1801) 288 265 (-237389) := join (a:=288) (n:=128) (m:=137) (z:=(-101267)) (w:=(-136122)) p1801x9_13 p1801x13_18
private theorem p1801x0_18 : Sum (page 1801) 0 553 25452 := join (a:=0) (n:=288) (m:=265) (z:=262841) (w:=(-237389)) p1801x0_9 p1801x9_18
private theorem r1801 : Mixed 1801 1802 := rect_one (certify (K:=980) (blocks:=553) (s:=(-3891)) (t:=25452) (by decide +kernel) s1801x0_6 p1801x0_18 (by decide +kernel))
private theorem g1801 : Mixed 1802 1811 := from_sparse (skip_interval (n:=9) (w:=0x20d8401a02028100602) (by decide +kernel))
private theorem s1811x0_1 : Sum (candidate 1811) 1 192 (-3114) := checked (by decide +kernel)
private theorem s1811x1_2 : Sum (candidate 1811) 193 192 3197 := checked (by decide +kernel)
private theorem s1811x2_3 : Sum (candidate 1811) 385 192 8851 := checked (by decide +kernel)
private theorem s1811x1_3 : Sum (candidate 1811) 193 384 12048 := join (a:=193) (n:=192) (m:=192) (z:=3197) (w:=8851) s1811x1_2 s1811x2_3
private theorem s1811x0_3 : Sum (candidate 1811) 1 576 8934 := join (a:=1) (n:=192) (m:=384) (z:=(-3114)) (w:=12048) s1811x0_1 s1811x1_3
private theorem s1811x3_4 : Sum (candidate 1811) 577 192 (-14307) := checked (by decide +kernel)
private theorem s1811x4_5 : Sum (candidate 1811) 769 192 1900 := checked (by decide +kernel)
private theorem s1811x5_6 : Sum (candidate 1811) 961 18 (-2) := checked (by decide +kernel)
private theorem s1811x4_6 : Sum (candidate 1811) 769 210 1898 := join (a:=769) (n:=192) (m:=18) (z:=1900) (w:=(-2)) s1811x4_5 s1811x5_6
private theorem s1811x3_6 : Sum (candidate 1811) 577 402 (-12409) := join (a:=577) (n:=192) (m:=210) (z:=(-14307)) (w:=1898) s1811x3_4 s1811x4_6
private theorem s1811x0_6 : Sum (candidate 1811) 1 978 (-3475) := join (a:=1) (n:=576) (m:=402) (z:=8934) (w:=(-12409)) s1811x0_3 s1811x3_6
private theorem p1811x0_1 : Sum (page 1811) 0 32 508705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x1_2 : Sum (page 1811) 32 32 (-409851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x0_2 : Sum (page 1811) 0 64 98854 := join (a:=0) (n:=32) (m:=32) (z:=508705) (w:=(-409851)) p1811x0_1 p1811x1_2
private theorem p1811x2_3 : Sum (page 1811) 64 32 (-523848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x3_4 : Sum (page 1811) 96 32 371520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x2_4 : Sum (page 1811) 64 64 (-152328) := join (a:=64) (n:=32) (m:=32) (z:=(-523848)) (w:=371520) p1811x2_3 p1811x3_4
private theorem p1811x0_4 : Sum (page 1811) 0 128 (-53474) := join (a:=0) (n:=64) (m:=64) (z:=98854) (w:=(-152328)) p1811x0_2 p1811x2_4
private theorem p1811x4_5 : Sum (page 1811) 128 32 55193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x5_6 : Sum (page 1811) 160 32 17843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x4_6 : Sum (page 1811) 128 64 73036 := join (a:=128) (n:=32) (m:=32) (z:=55193) (w:=17843) p1811x4_5 p1811x5_6
private theorem p1811x6_7 : Sum (page 1811) 192 32 (-242008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x7_8 : Sum (page 1811) 224 32 267083 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x8_9 : Sum (page 1811) 256 32 216736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x7_9 : Sum (page 1811) 224 64 483819 := join (a:=224) (n:=32) (m:=32) (z:=267083) (w:=216736) p1811x7_8 p1811x8_9
private theorem p1811x6_9 : Sum (page 1811) 192 96 241811 := join (a:=192) (n:=32) (m:=64) (z:=(-242008)) (w:=483819) p1811x6_7 p1811x7_9
private theorem p1811x4_9 : Sum (page 1811) 128 160 314847 := join (a:=128) (n:=64) (m:=96) (z:=73036) (w:=241811) p1811x4_6 p1811x6_9
private theorem p1811x0_9 : Sum (page 1811) 0 288 261373 := join (a:=0) (n:=128) (m:=160) (z:=(-53474)) (w:=314847) p1811x0_4 p1811x4_9
private theorem p1811x9_10 : Sum (page 1811) 288 32 (-384750) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x10_11 : Sum (page 1811) 320 32 (-124129) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x9_11 : Sum (page 1811) 288 64 (-508879) := join (a:=288) (n:=32) (m:=32) (z:=(-384750)) (w:=(-124129)) p1811x9_10 p1811x10_11
private theorem p1811x11_12 : Sum (page 1811) 352 32 231181 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x12_13 : Sum (page 1811) 384 32 176724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x11_13 : Sum (page 1811) 352 64 407905 := join (a:=352) (n:=32) (m:=32) (z:=231181) (w:=176724) p1811x11_12 p1811x12_13
private theorem p1811x9_13 : Sum (page 1811) 288 128 (-100974) := join (a:=288) (n:=64) (m:=64) (z:=(-508879)) (w:=407905) p1811x9_11 p1811x11_13
private theorem p1811x13_14 : Sum (page 1811) 416 32 (-5535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x14_15 : Sum (page 1811) 448 32 (-122929) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x13_15 : Sum (page 1811) 416 64 (-128464) := join (a:=416) (n:=32) (m:=32) (z:=(-5535)) (w:=(-122929)) p1811x13_14 p1811x14_15
private theorem p1811x15_16 : Sum (page 1811) 480 32 (-156566) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x16_17 : Sum (page 1811) 512 32 133877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x17_18 : Sum (page 1811) 544 7 9878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1811x16_18 : Sum (page 1811) 512 39 143755 := join (a:=512) (n:=32) (m:=7) (z:=133877) (w:=9878) p1811x16_17 p1811x17_18
private theorem p1811x15_18 : Sum (page 1811) 480 71 (-12811) := join (a:=480) (n:=32) (m:=39) (z:=(-156566)) (w:=143755) p1811x15_16 p1811x16_18
private theorem p1811x13_18 : Sum (page 1811) 416 135 (-141275) := join (a:=416) (n:=64) (m:=71) (z:=(-128464)) (w:=(-12811)) p1811x13_15 p1811x15_18
private theorem p1811x9_18 : Sum (page 1811) 288 263 (-242249) := join (a:=288) (n:=128) (m:=135) (z:=(-100974)) (w:=(-141275)) p1811x9_13 p1811x13_18
private theorem p1811x0_18 : Sum (page 1811) 0 551 19124 := join (a:=0) (n:=288) (m:=263) (z:=261373) (w:=(-242249)) p1811x0_9 p1811x9_18
private theorem r1811 : Mixed 1811 1812 := rect_one (certify (K:=978) (blocks:=551) (s:=(-3475)) (t:=19124) (by decide +kernel) s1811x0_6 p1811x0_18 (by decide +kernel))
private theorem g1811 : Mixed 1812 1823 := from_sparse (skip_interval (n:=11) (w:=0x80604088082e08018084a04) (by decide +kernel))
private theorem s1823x0_1 : Sum (candidate 1823) 1 192 (-2778) := checked (by decide +kernel)
private theorem s1823x1_2 : Sum (candidate 1823) 193 192 3220 := checked (by decide +kernel)
private theorem s1823x2_3 : Sum (candidate 1823) 385 192 8269 := checked (by decide +kernel)
private theorem s1823x1_3 : Sum (candidate 1823) 193 384 11489 := join (a:=193) (n:=192) (m:=192) (z:=3220) (w:=8269) s1823x1_2 s1823x2_3
private theorem s1823x0_3 : Sum (candidate 1823) 1 576 8711 := join (a:=1) (n:=192) (m:=384) (z:=(-2778)) (w:=11489) s1823x0_1 s1823x1_3
private theorem s1823x3_4 : Sum (candidate 1823) 577 192 (-13498) := checked (by decide +kernel)
private theorem s1823x4_5 : Sum (candidate 1823) 769 192 1100 := checked (by decide +kernel)
private theorem s1823x5_6 : Sum (candidate 1823) 961 15 249 := checked (by decide +kernel)
private theorem s1823x4_6 : Sum (candidate 1823) 769 207 1349 := join (a:=769) (n:=192) (m:=15) (z:=1100) (w:=249) s1823x4_5 s1823x5_6
private theorem s1823x3_6 : Sum (candidate 1823) 577 399 (-12149) := join (a:=577) (n:=192) (m:=207) (z:=(-13498)) (w:=1349) s1823x3_4 s1823x4_6
private theorem s1823x0_6 : Sum (candidate 1823) 1 975 (-3438) := join (a:=1) (n:=576) (m:=399) (z:=8711) (w:=(-12149)) s1823x0_3 s1823x3_6
private theorem p1823x0_1 : Sum (page 1823) 0 32 505348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x1_2 : Sum (page 1823) 32 32 (-407169) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x0_2 : Sum (page 1823) 0 64 98179 := join (a:=0) (n:=32) (m:=32) (z:=505348) (w:=(-407169)) p1823x0_1 p1823x1_2
private theorem p1823x2_3 : Sum (page 1823) 64 32 (-520344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x3_4 : Sum (page 1823) 96 32 369004 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x2_4 : Sum (page 1823) 64 64 (-151340) := join (a:=64) (n:=32) (m:=32) (z:=(-520344)) (w:=369004) p1823x2_3 p1823x3_4
private theorem p1823x0_4 : Sum (page 1823) 0 128 (-53161) := join (a:=0) (n:=64) (m:=64) (z:=98179) (w:=(-151340)) p1823x0_2 p1823x2_4
private theorem p1823x4_5 : Sum (page 1823) 128 32 54866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x5_6 : Sum (page 1823) 160 32 17719 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x4_6 : Sum (page 1823) 128 64 72585 := join (a:=128) (n:=32) (m:=32) (z:=54866) (w:=17719) p1823x4_5 p1823x5_6
private theorem p1823x6_7 : Sum (page 1823) 192 32 (-240293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x7_8 : Sum (page 1823) 224 32 265274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x8_9 : Sum (page 1823) 256 32 215324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x7_9 : Sum (page 1823) 224 64 480598 := join (a:=224) (n:=32) (m:=32) (z:=265274) (w:=215324) p1823x7_8 p1823x8_9
private theorem p1823x6_9 : Sum (page 1823) 192 96 240305 := join (a:=192) (n:=32) (m:=64) (z:=(-240293)) (w:=480598) p1823x6_7 p1823x7_9
private theorem p1823x4_9 : Sum (page 1823) 128 160 312890 := join (a:=128) (n:=64) (m:=96) (z:=72585) (w:=240305) p1823x4_6 p1823x6_9
private theorem p1823x0_9 : Sum (page 1823) 0 288 259729 := join (a:=0) (n:=128) (m:=160) (z:=(-53161)) (w:=312890) p1823x0_4 p1823x4_9
private theorem p1823x9_10 : Sum (page 1823) 288 32 (-382231) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x10_11 : Sum (page 1823) 320 32 (-123354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x9_11 : Sum (page 1823) 288 64 (-505585) := join (a:=288) (n:=32) (m:=32) (z:=(-382231)) (w:=(-123354)) p1823x9_10 p1823x10_11
private theorem p1823x11_12 : Sum (page 1823) 352 32 229761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x12_13 : Sum (page 1823) 384 32 175608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x11_13 : Sum (page 1823) 352 64 405369 := join (a:=352) (n:=32) (m:=32) (z:=229761) (w:=175608) p1823x11_12 p1823x12_13
private theorem p1823x9_13 : Sum (page 1823) 288 128 (-100216) := join (a:=288) (n:=64) (m:=64) (z:=(-505585)) (w:=405369) p1823x9_11 p1823x11_13
private theorem p1823x13_14 : Sum (page 1823) 416 32 (-5541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x14_15 : Sum (page 1823) 448 32 (-122108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x13_15 : Sum (page 1823) 416 64 (-127649) := join (a:=416) (n:=32) (m:=32) (z:=(-5541)) (w:=(-122108)) p1823x13_14 p1823x14_15
private theorem p1823x15_16 : Sum (page 1823) 480 32 (-155599) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x16_17 : Sum (page 1823) 512 32 132978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x17_18 : Sum (page 1823) 544 5 22471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1823x16_18 : Sum (page 1823) 512 37 155449 := join (a:=512) (n:=32) (m:=5) (z:=132978) (w:=22471) p1823x16_17 p1823x17_18
private theorem p1823x15_18 : Sum (page 1823) 480 69 (-150) := join (a:=480) (n:=32) (m:=37) (z:=(-155599)) (w:=155449) p1823x15_16 p1823x16_18
private theorem p1823x13_18 : Sum (page 1823) 416 133 (-127799) := join (a:=416) (n:=64) (m:=69) (z:=(-127649)) (w:=(-150)) p1823x13_15 p1823x15_18
private theorem p1823x9_18 : Sum (page 1823) 288 261 (-228015) := join (a:=288) (n:=128) (m:=133) (z:=(-100216)) (w:=(-127799)) p1823x9_13 p1823x13_18
private theorem p1823x0_18 : Sum (page 1823) 0 549 31714 := join (a:=0) (n:=288) (m:=261) (z:=259729) (w:=(-228015)) p1823x0_9 p1823x9_18
private theorem r1823 : Mixed 1823 1824 := rect_one (certify (K:=975) (blocks:=549) (s:=(-3438)) (t:=31714) (by decide +kernel) s1823x0_6 p1823x0_18 (by decide +kernel))
private theorem g1823 : Mixed 1824 1831 := from_sparse (skip_interval (n:=7) (w:=0x83e04048083220) (by decide +kernel))
private theorem s1831x0_1 : Sum (candidate 1831) 1 192 (-3226) := checked (by decide +kernel)
private theorem s1831x1_2 : Sum (candidate 1831) 193 192 3722 := checked (by decide +kernel)
private theorem s1831x2_3 : Sum (candidate 1831) 385 192 7486 := checked (by decide +kernel)
private theorem s1831x1_3 : Sum (candidate 1831) 193 384 11208 := join (a:=193) (n:=192) (m:=192) (z:=3722) (w:=7486) s1831x1_2 s1831x2_3
private theorem s1831x0_3 : Sum (candidate 1831) 1 576 7982 := join (a:=1) (n:=192) (m:=384) (z:=(-3226)) (w:=11208) s1831x0_1 s1831x1_3
private theorem s1831x3_4 : Sum (candidate 1831) 577 192 (-12614) := checked (by decide +kernel)
private theorem s1831x4_5 : Sum (candidate 1831) 769 192 960 := checked (by decide +kernel)
private theorem s1831x5_6 : Sum (candidate 1831) 961 13 160 := checked (by decide +kernel)
private theorem s1831x4_6 : Sum (candidate 1831) 769 205 1120 := join (a:=769) (n:=192) (m:=13) (z:=960) (w:=160) s1831x4_5 s1831x5_6
private theorem s1831x3_6 : Sum (candidate 1831) 577 397 (-11494) := join (a:=577) (n:=192) (m:=205) (z:=(-12614)) (w:=1120) s1831x3_4 s1831x4_6
private theorem s1831x0_6 : Sum (candidate 1831) 1 973 (-3512) := join (a:=1) (n:=576) (m:=397) (z:=7982) (w:=(-11494)) s1831x0_3 s1831x3_6
private theorem p1831x0_1 : Sum (page 1831) 0 32 503148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x1_2 : Sum (page 1831) 32 32 (-405444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x0_2 : Sum (page 1831) 0 64 97704 := join (a:=0) (n:=32) (m:=32) (z:=503148) (w:=(-405444)) p1831x0_1 p1831x1_2
private theorem p1831x2_3 : Sum (page 1831) 64 32 (-518051) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x3_4 : Sum (page 1831) 96 32 367388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x2_4 : Sum (page 1831) 64 64 (-150663) := join (a:=64) (n:=32) (m:=32) (z:=(-518051)) (w:=367388) p1831x2_3 p1831x3_4
private theorem p1831x0_4 : Sum (page 1831) 0 128 (-52959) := join (a:=0) (n:=64) (m:=64) (z:=97704) (w:=(-150663)) p1831x0_2 p1831x2_4
private theorem p1831x4_5 : Sum (page 1831) 128 32 54601 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x5_6 : Sum (page 1831) 160 32 17640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x4_6 : Sum (page 1831) 128 64 72241 := join (a:=128) (n:=32) (m:=32) (z:=54601) (w:=17640) p1831x4_5 p1831x5_6
private theorem p1831x6_7 : Sum (page 1831) 192 32 (-239289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x7_8 : Sum (page 1831) 224 32 264176 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x8_9 : Sum (page 1831) 256 32 214326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x7_9 : Sum (page 1831) 224 64 478502 := join (a:=224) (n:=32) (m:=32) (z:=264176) (w:=214326) p1831x7_8 p1831x8_9
private theorem p1831x6_9 : Sum (page 1831) 192 96 239213 := join (a:=192) (n:=32) (m:=64) (z:=(-239289)) (w:=478502) p1831x6_7 p1831x7_9
private theorem p1831x4_9 : Sum (page 1831) 128 160 311454 := join (a:=128) (n:=64) (m:=96) (z:=72241) (w:=239213) p1831x4_6 p1831x6_9
private theorem p1831x0_9 : Sum (page 1831) 0 288 258495 := join (a:=0) (n:=128) (m:=160) (z:=(-52959)) (w:=311454) p1831x0_4 p1831x4_9
private theorem p1831x9_10 : Sum (page 1831) 288 32 (-380509) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x10_11 : Sum (page 1831) 320 32 (-122817) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x9_11 : Sum (page 1831) 288 64 (-503326) := join (a:=288) (n:=32) (m:=32) (z:=(-380509)) (w:=(-122817)) p1831x9_10 p1831x10_11
private theorem p1831x11_12 : Sum (page 1831) 352 32 228728 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x12_13 : Sum (page 1831) 384 32 174853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x11_13 : Sum (page 1831) 352 64 403581 := join (a:=352) (n:=32) (m:=32) (z:=228728) (w:=174853) p1831x11_12 p1831x12_13
private theorem p1831x9_13 : Sum (page 1831) 288 128 (-99745) := join (a:=288) (n:=64) (m:=64) (z:=(-503326)) (w:=403581) p1831x9_11 p1831x11_13
private theorem p1831x13_14 : Sum (page 1831) 416 32 (-5421) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x14_15 : Sum (page 1831) 448 32 (-121587) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x13_15 : Sum (page 1831) 416 64 (-127008) := join (a:=416) (n:=32) (m:=32) (z:=(-5421)) (w:=(-121587)) p1831x13_14 p1831x14_15
private theorem p1831x15_16 : Sum (page 1831) 480 32 (-154805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x16_17 : Sum (page 1831) 512 32 132329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x17_18 : Sum (page 1831) 544 4 (-43700) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1831x16_18 : Sum (page 1831) 512 36 88629 := join (a:=512) (n:=32) (m:=4) (z:=132329) (w:=(-43700)) p1831x16_17 p1831x17_18
private theorem p1831x15_18 : Sum (page 1831) 480 68 (-66176) := join (a:=480) (n:=32) (m:=36) (z:=(-154805)) (w:=88629) p1831x15_16 p1831x16_18
private theorem p1831x13_18 : Sum (page 1831) 416 132 (-193184) := join (a:=416) (n:=64) (m:=68) (z:=(-127008)) (w:=(-66176)) p1831x13_15 p1831x15_18
private theorem p1831x9_18 : Sum (page 1831) 288 260 (-292929) := join (a:=288) (n:=128) (m:=132) (z:=(-99745)) (w:=(-193184)) p1831x9_13 p1831x13_18
private theorem p1831x0_18 : Sum (page 1831) 0 548 (-34434) := join (a:=0) (n:=288) (m:=260) (z:=258495) (w:=(-292929)) p1831x0_9 p1831x9_18
private theorem r1831 : Mixed 1831 1832 := rect_one (certify (K:=973) (blocks:=548) (s:=(-3512)) (t:=(-34434)) (by decide +kernel) s1831x0_6 p1831x0_18 (by decide +kernel))
private theorem g1831 : Mixed 1832 1847 := from_sparse (skip_interval (n:=15) (w:=0x81204098080e10018081604028080608) (by decide +kernel))
private theorem s1847x0_1 : Sum (candidate 1847) 1 192 (-3147) := checked (by decide +kernel)
private theorem s1847x1_2 : Sum (candidate 1847) 193 192 3378 := checked (by decide +kernel)
private theorem s1847x2_3 : Sum (candidate 1847) 385 192 6488 := checked (by decide +kernel)
private theorem s1847x1_3 : Sum (candidate 1847) 193 384 9866 := join (a:=193) (n:=192) (m:=192) (z:=3378) (w:=6488) s1847x1_2 s1847x2_3
private theorem s1847x0_3 : Sum (candidate 1847) 1 576 6719 := join (a:=1) (n:=192) (m:=384) (z:=(-3147)) (w:=9866) s1847x0_1 s1847x1_3
private theorem s1847x3_4 : Sum (candidate 1847) 577 192 (-10106) := checked (by decide +kernel)
private theorem s1847x4_5 : Sum (candidate 1847) 769 192 (-116) := checked (by decide +kernel)
private theorem s1847x5_6 : Sum (candidate 1847) 961 8 49 := checked (by decide +kernel)
private theorem s1847x4_6 : Sum (candidate 1847) 769 200 (-67) := join (a:=769) (n:=192) (m:=8) (z:=(-116)) (w:=49) s1847x4_5 s1847x5_6
private theorem s1847x3_6 : Sum (candidate 1847) 577 392 (-10173) := join (a:=577) (n:=192) (m:=200) (z:=(-10106)) (w:=(-67)) s1847x3_4 s1847x4_6
private theorem s1847x0_6 : Sum (candidate 1847) 1 968 (-3454) := join (a:=1) (n:=576) (m:=392) (z:=6719) (w:=(-10173)) s1847x0_3 s1847x3_6
private theorem p1847x0_1 : Sum (page 1847) 0 32 498742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x1_2 : Sum (page 1847) 32 32 (-401816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x0_2 : Sum (page 1847) 0 64 96926 := join (a:=0) (n:=32) (m:=32) (z:=498742) (w:=(-401816)) p1847x0_1 p1847x1_2
private theorem p1847x2_3 : Sum (page 1847) 64 32 (-513556) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x3_4 : Sum (page 1847) 96 32 364264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x2_4 : Sum (page 1847) 64 64 (-149292) := join (a:=64) (n:=32) (m:=32) (z:=(-513556)) (w:=364264) p1847x2_3 p1847x3_4
private theorem p1847x0_4 : Sum (page 1847) 0 128 (-52366) := join (a:=0) (n:=64) (m:=64) (z:=96926) (w:=(-149292)) p1847x0_2 p1847x2_4
private theorem p1847x4_5 : Sum (page 1847) 128 32 54071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x5_6 : Sum (page 1847) 160 32 17598 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x4_6 : Sum (page 1847) 128 64 71669 := join (a:=128) (n:=32) (m:=32) (z:=54071) (w:=17598) p1847x4_5 p1847x5_6
private theorem p1847x6_7 : Sum (page 1847) 192 32 (-237274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x7_8 : Sum (page 1847) 224 32 261861 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x8_9 : Sum (page 1847) 256 32 212524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x7_9 : Sum (page 1847) 224 64 474385 := join (a:=224) (n:=32) (m:=32) (z:=261861) (w:=212524) p1847x7_8 p1847x8_9
private theorem p1847x6_9 : Sum (page 1847) 192 96 237111 := join (a:=192) (n:=32) (m:=64) (z:=(-237274)) (w:=474385) p1847x6_7 p1847x7_9
private theorem p1847x4_9 : Sum (page 1847) 128 160 308780 := join (a:=128) (n:=64) (m:=96) (z:=71669) (w:=237111) p1847x4_6 p1847x6_9
private theorem p1847x0_9 : Sum (page 1847) 0 288 256414 := join (a:=0) (n:=128) (m:=160) (z:=(-52366)) (w:=308780) p1847x0_4 p1847x4_9
private theorem p1847x9_10 : Sum (page 1847) 288 32 (-377235) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x10_11 : Sum (page 1847) 320 32 (-121718) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x9_11 : Sum (page 1847) 288 64 (-498953) := join (a:=288) (n:=32) (m:=32) (z:=(-377235)) (w:=(-121718)) p1847x9_10 p1847x10_11
private theorem p1847x11_12 : Sum (page 1847) 352 32 226659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x12_13 : Sum (page 1847) 384 32 173312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x11_13 : Sum (page 1847) 352 64 399971 := join (a:=352) (n:=32) (m:=32) (z:=226659) (w:=173312) p1847x11_12 p1847x12_13
private theorem p1847x9_13 : Sum (page 1847) 288 128 (-98982) := join (a:=288) (n:=64) (m:=64) (z:=(-498953)) (w:=399971) p1847x9_11 p1847x11_13
private theorem p1847x13_14 : Sum (page 1847) 416 32 (-5388) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x14_15 : Sum (page 1847) 448 32 (-120501) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x13_15 : Sum (page 1847) 416 64 (-125889) := join (a:=416) (n:=32) (m:=32) (z:=(-5388)) (w:=(-120501)) p1847x13_14 p1847x14_15
private theorem p1847x15_16 : Sum (page 1847) 480 32 (-153590) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x16_17 : Sum (page 1847) 512 32 131205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x17_18 : Sum (page 1847) 544 2 18497 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1847x16_18 : Sum (page 1847) 512 34 149702 := join (a:=512) (n:=32) (m:=2) (z:=131205) (w:=18497) p1847x16_17 p1847x17_18
private theorem p1847x15_18 : Sum (page 1847) 480 66 (-3888) := join (a:=480) (n:=32) (m:=34) (z:=(-153590)) (w:=149702) p1847x15_16 p1847x16_18
private theorem p1847x13_18 : Sum (page 1847) 416 130 (-129777) := join (a:=416) (n:=64) (m:=66) (z:=(-125889)) (w:=(-3888)) p1847x13_15 p1847x15_18
private theorem p1847x9_18 : Sum (page 1847) 288 258 (-228759) := join (a:=288) (n:=128) (m:=130) (z:=(-98982)) (w:=(-129777)) p1847x9_13 p1847x13_18
private theorem p1847x0_18 : Sum (page 1847) 0 546 27655 := join (a:=0) (n:=288) (m:=258) (z:=256414) (w:=(-228759)) p1847x0_9 p1847x9_18
private theorem r1847 : Mixed 1847 1848 := rect_one (certify (K:=968) (blocks:=546) (s:=(-3454)) (t:=27655) (by decide +kernel) s1847x0_6 p1847x0_18 (by decide +kernel))
private theorem g1847 : Mixed 1848 1849 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s1849x0_1 : Sum (candidate 1849) 1 192 (-2907) := checked (by decide +kernel)
private theorem s1849x1_2 : Sum (candidate 1849) 193 192 2956 := checked (by decide +kernel)
private theorem s1849x2_3 : Sum (candidate 1849) 385 192 6784 := checked (by decide +kernel)
private theorem s1849x1_3 : Sum (candidate 1849) 193 384 9740 := join (a:=193) (n:=192) (m:=192) (z:=2956) (w:=6784) s1849x1_2 s1849x2_3
private theorem s1849x0_3 : Sum (candidate 1849) 1 576 6833 := join (a:=1) (n:=192) (m:=384) (z:=(-2907)) (w:=9740) s1849x0_1 s1849x1_3
private theorem s1849x3_4 : Sum (candidate 1849) 577 192 (-9930) := checked (by decide +kernel)
private theorem s1849x4_5 : Sum (candidate 1849) 769 192 (-359) := checked (by decide +kernel)
private theorem s1849x5_6 : Sum (candidate 1849) 961 7 13 := checked (by decide +kernel)
private theorem s1849x4_6 : Sum (candidate 1849) 769 199 (-346) := join (a:=769) (n:=192) (m:=7) (z:=(-359)) (w:=13) s1849x4_5 s1849x5_6
private theorem s1849x3_6 : Sum (candidate 1849) 577 391 (-10276) := join (a:=577) (n:=192) (m:=199) (z:=(-9930)) (w:=(-346)) s1849x3_4 s1849x4_6
private theorem s1849x0_6 : Sum (candidate 1849) 1 967 (-3443) := join (a:=1) (n:=576) (m:=391) (z:=6833) (w:=(-10276)) s1849x0_3 s1849x3_6
private theorem p1849x0_1 : Sum (page 1849) 0 32 498187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x1_2 : Sum (page 1849) 32 32 (-401481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x0_2 : Sum (page 1849) 0 64 96706 := join (a:=0) (n:=32) (m:=32) (z:=498187) (w:=(-401481)) p1849x0_1 p1849x1_2
private theorem p1849x2_3 : Sum (page 1849) 64 32 (-512985) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x3_4 : Sum (page 1849) 96 32 363823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x2_4 : Sum (page 1849) 64 64 (-149162) := join (a:=64) (n:=32) (m:=32) (z:=(-512985)) (w:=363823) p1849x2_3 p1849x3_4
private theorem p1849x0_4 : Sum (page 1849) 0 128 (-52456) := join (a:=0) (n:=64) (m:=64) (z:=96706) (w:=(-149162)) p1849x0_2 p1849x2_4
private theorem p1849x4_5 : Sum (page 1849) 128 32 54033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x5_6 : Sum (page 1849) 160 32 17529 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x4_6 : Sum (page 1849) 128 64 71562 := join (a:=128) (n:=32) (m:=32) (z:=54033) (w:=17529) p1849x4_5 p1849x5_6
private theorem p1849x6_7 : Sum (page 1849) 192 32 (-236954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x7_8 : Sum (page 1849) 224 32 261543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x8_9 : Sum (page 1849) 256 32 212307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x7_9 : Sum (page 1849) 224 64 473850 := join (a:=224) (n:=32) (m:=32) (z:=261543) (w:=212307) p1849x7_8 p1849x8_9
private theorem p1849x6_9 : Sum (page 1849) 192 96 236896 := join (a:=192) (n:=32) (m:=64) (z:=(-236954)) (w:=473850) p1849x6_7 p1849x7_9
private theorem p1849x4_9 : Sum (page 1849) 128 160 308458 := join (a:=128) (n:=64) (m:=96) (z:=71562) (w:=236896) p1849x4_6 p1849x6_9
private theorem p1849x0_9 : Sum (page 1849) 0 288 256002 := join (a:=0) (n:=128) (m:=160) (z:=(-52456)) (w:=308458) p1849x0_4 p1849x4_9
private theorem p1849x9_10 : Sum (page 1849) 288 32 (-376843) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x10_11 : Sum (page 1849) 320 32 (-121573) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x9_11 : Sum (page 1849) 288 64 (-498416) := join (a:=288) (n:=32) (m:=32) (z:=(-376843)) (w:=(-121573)) p1849x9_10 p1849x10_11
private theorem p1849x11_12 : Sum (page 1849) 352 32 226502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x12_13 : Sum (page 1849) 384 32 173141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x11_13 : Sum (page 1849) 352 64 399643 := join (a:=352) (n:=32) (m:=32) (z:=226502) (w:=173141) p1849x11_12 p1849x12_13
private theorem p1849x9_13 : Sum (page 1849) 288 128 (-98773) := join (a:=288) (n:=64) (m:=64) (z:=(-498416)) (w:=399643) p1849x9_11 p1849x11_13
private theorem p1849x13_14 : Sum (page 1849) 416 32 (-5409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x14_15 : Sum (page 1849) 448 32 (-120458) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x13_15 : Sum (page 1849) 416 64 (-125867) := join (a:=416) (n:=32) (m:=32) (z:=(-5409)) (w:=(-120458)) p1849x13_14 p1849x14_15
private theorem p1849x15_16 : Sum (page 1849) 480 32 (-153294) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x16_17 : Sum (page 1849) 512 32 131069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x17_18 : Sum (page 1849) 544 2 18482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1849x16_18 : Sum (page 1849) 512 34 149551 := join (a:=512) (n:=32) (m:=2) (z:=131069) (w:=18482) p1849x16_17 p1849x17_18
private theorem p1849x15_18 : Sum (page 1849) 480 66 (-3743) := join (a:=480) (n:=32) (m:=34) (z:=(-153294)) (w:=149551) p1849x15_16 p1849x16_18
private theorem p1849x13_18 : Sum (page 1849) 416 130 (-129610) := join (a:=416) (n:=64) (m:=66) (z:=(-125867)) (w:=(-3743)) p1849x13_15 p1849x15_18
private theorem p1849x9_18 : Sum (page 1849) 288 258 (-228383) := join (a:=288) (n:=128) (m:=130) (z:=(-98773)) (w:=(-129610)) p1849x9_13 p1849x13_18
private theorem p1849x0_18 : Sum (page 1849) 0 546 27619 := join (a:=0) (n:=288) (m:=258) (z:=256002) (w:=(-228383)) p1849x0_9 p1849x9_18
private theorem r1849 : Mixed 1849 1850 := rect_one (certify (K:=967) (blocks:=546) (s:=(-3443)) (t:=27619) (by decide +kernel) s1849x0_6 p1849x0_18 (by decide +kernel))
private theorem g1849 : Mixed 1850 1861 := from_sparse (skip_interval (n:=11) (w:=0x101602018740a02088100602) (by decide +kernel))
private theorem s1861x0_1 : Sum (candidate 1861) 1 192 (-3031) := checked (by decide +kernel)
private theorem s1861x1_2 : Sum (candidate 1861) 193 192 2553 := checked (by decide +kernel)
private theorem s1861x2_3 : Sum (candidate 1861) 385 192 5982 := checked (by decide +kernel)
private theorem s1861x1_3 : Sum (candidate 1861) 193 384 8535 := join (a:=193) (n:=192) (m:=192) (z:=2553) (w:=5982) s1861x1_2 s1861x2_3
private theorem s1861x0_3 : Sum (candidate 1861) 1 576 5504 := join (a:=1) (n:=192) (m:=384) (z:=(-3031)) (w:=8535) s1861x0_1 s1861x1_3
private theorem s1861x3_4 : Sum (candidate 1861) 577 192 (-7773) := checked (by decide +kernel)
private theorem s1861x4_5 : Sum (candidate 1861) 769 192 (-1522) := checked (by decide +kernel)
private theorem s1861x5_6 : Sum (candidate 1861) 961 4 147 := checked (by decide +kernel)
private theorem s1861x4_6 : Sum (candidate 1861) 769 196 (-1375) := join (a:=769) (n:=192) (m:=4) (z:=(-1522)) (w:=147) s1861x4_5 s1861x5_6
private theorem s1861x3_6 : Sum (candidate 1861) 577 388 (-9148) := join (a:=577) (n:=192) (m:=196) (z:=(-7773)) (w:=(-1375)) s1861x3_4 s1861x4_6
private theorem s1861x0_6 : Sum (candidate 1861) 1 964 (-3644) := join (a:=1) (n:=576) (m:=388) (z:=5504) (w:=(-9148)) s1861x0_3 s1861x3_6
private theorem p1861x0_1 : Sum (page 1861) 0 32 495020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x1_2 : Sum (page 1861) 32 32 (-398866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x0_2 : Sum (page 1861) 0 64 96154 := join (a:=0) (n:=32) (m:=32) (z:=495020) (w:=(-398866)) p1861x0_1 p1861x1_2
private theorem p1861x2_3 : Sum (page 1861) 64 32 (-509665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x3_4 : Sum (page 1861) 96 32 361471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x2_4 : Sum (page 1861) 64 64 (-148194) := join (a:=64) (n:=32) (m:=32) (z:=(-509665)) (w:=361471) p1861x2_3 p1861x3_4
private theorem p1861x0_4 : Sum (page 1861) 0 128 (-52040) := join (a:=0) (n:=64) (m:=64) (z:=96154) (w:=(-148194)) p1861x0_2 p1861x2_4
private theorem p1861x4_5 : Sum (page 1861) 128 32 53726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x5_6 : Sum (page 1861) 160 32 17385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x4_6 : Sum (page 1861) 128 64 71111 := join (a:=128) (n:=32) (m:=32) (z:=53726) (w:=17385) p1861x4_5 p1861x5_6
private theorem p1861x6_7 : Sum (page 1861) 192 32 (-235455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x7_8 : Sum (page 1861) 224 32 259917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x6_8 : Sum (page 1861) 192 64 24462 := join (a:=192) (n:=32) (m:=32) (z:=(-235455)) (w:=259917) p1861x6_7 p1861x7_8
private theorem p1861x4_8 : Sum (page 1861) 128 128 95573 := join (a:=128) (n:=64) (m:=64) (z:=71111) (w:=24462) p1861x4_6 p1861x6_8
private theorem p1861x0_8 : Sum (page 1861) 0 256 43533 := join (a:=0) (n:=128) (m:=128) (z:=(-52040)) (w:=95573) p1861x0_4 p1861x4_8
private theorem p1861x8_9 : Sum (page 1861) 256 32 210927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x9_10 : Sum (page 1861) 288 32 (-374345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x8_10 : Sum (page 1861) 256 64 (-163418) := join (a:=256) (n:=32) (m:=32) (z:=210927) (w:=(-374345)) p1861x8_9 p1861x9_10
private theorem p1861x10_11 : Sum (page 1861) 320 32 (-120756) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x11_12 : Sum (page 1861) 352 32 224973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x10_12 : Sum (page 1861) 320 64 104217 := join (a:=320) (n:=32) (m:=32) (z:=(-120756)) (w:=224973) p1861x10_11 p1861x11_12
private theorem p1861x8_12 : Sum (page 1861) 256 128 (-59201) := join (a:=256) (n:=64) (m:=64) (z:=(-163418)) (w:=104217) p1861x8_10 p1861x10_12
private theorem p1861x12_13 : Sum (page 1861) 384 32 172058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x13_14 : Sum (page 1861) 416 32 (-5286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x12_14 : Sum (page 1861) 384 64 166772 := join (a:=384) (n:=32) (m:=32) (z:=172058) (w:=(-5286)) p1861x12_13 p1861x13_14
private theorem p1861x14_15 : Sum (page 1861) 448 32 (-119578) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x15_16 : Sum (page 1861) 480 32 (-152347) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x16_17 : Sum (page 1861) 512 32 130250 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1861x15_17 : Sum (page 1861) 480 64 (-22097) := join (a:=480) (n:=32) (m:=32) (z:=(-152347)) (w:=130250) p1861x15_16 p1861x16_17
private theorem p1861x14_17 : Sum (page 1861) 448 96 (-141675) := join (a:=448) (n:=32) (m:=64) (z:=(-119578)) (w:=(-22097)) p1861x14_15 p1861x15_17
private theorem p1861x12_17 : Sum (page 1861) 384 160 25097 := join (a:=384) (n:=64) (m:=96) (z:=166772) (w:=(-141675)) p1861x12_14 p1861x14_17
private theorem p1861x8_17 : Sum (page 1861) 256 288 (-34104) := join (a:=256) (n:=128) (m:=160) (z:=(-59201)) (w:=25097) p1861x8_12 p1861x12_17
private theorem p1861x0_17 : Sum (page 1861) 0 544 9429 := join (a:=0) (n:=256) (m:=288) (z:=43533) (w:=(-34104)) p1861x0_8 p1861x8_17
private theorem r1861 : Mixed 1861 1862 := rect_one (certify (K:=964) (blocks:=544) (s:=(-3644)) (t:=9429) (by decide +kernel) s1861x0_6 p1861x0_17 (by decide +kernel))
private theorem g1861 : Mixed 1862 1867 := from_sparse (skip_interval (n:=5) (w:=0x2028202e02) (by decide +kernel))
private theorem s1867x0_1 : Sum (candidate 1867) 1 192 (-2793) := checked (by decide +kernel)
private theorem s1867x1_2 : Sum (candidate 1867) 193 192 1951 := checked (by decide +kernel)
private theorem s1867x2_3 : Sum (candidate 1867) 385 192 5966 := checked (by decide +kernel)
private theorem s1867x1_3 : Sum (candidate 1867) 193 384 7917 := join (a:=193) (n:=192) (m:=192) (z:=1951) (w:=5966) s1867x1_2 s1867x2_3
private theorem s1867x0_3 : Sum (candidate 1867) 1 576 5124 := join (a:=1) (n:=192) (m:=384) (z:=(-2793)) (w:=7917) s1867x0_1 s1867x1_3
private theorem s1867x3_4 : Sum (candidate 1867) 577 192 (-6712) := checked (by decide +kernel)
private theorem s1867x4_5 : Sum (candidate 1867) 769 192 (-1906) := checked (by decide +kernel)
private theorem s1867x5_6 : Sum (candidate 1867) 961 3 96 := checked (by decide +kernel)
private theorem s1867x4_6 : Sum (candidate 1867) 769 195 (-1810) := join (a:=769) (n:=192) (m:=3) (z:=(-1906)) (w:=96) s1867x4_5 s1867x5_6
private theorem s1867x3_6 : Sum (candidate 1867) 577 387 (-8522) := join (a:=577) (n:=192) (m:=195) (z:=(-6712)) (w:=(-1810)) s1867x3_4 s1867x4_6
private theorem s1867x0_6 : Sum (candidate 1867) 1 963 (-3398) := join (a:=1) (n:=576) (m:=387) (z:=5124) (w:=(-8522)) s1867x0_3 s1867x3_6
private theorem p1867x0_1 : Sum (page 1867) 0 32 493370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x1_2 : Sum (page 1867) 32 32 (-397643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x0_2 : Sum (page 1867) 0 64 95727 := join (a:=0) (n:=32) (m:=32) (z:=493370) (w:=(-397643)) p1867x0_1 p1867x1_2
private theorem p1867x2_3 : Sum (page 1867) 64 32 (-508068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x3_4 : Sum (page 1867) 96 32 360379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x2_4 : Sum (page 1867) 64 64 (-147689) := join (a:=64) (n:=32) (m:=32) (z:=(-508068)) (w:=360379) p1867x2_3 p1867x3_4
private theorem p1867x0_4 : Sum (page 1867) 0 128 (-51962) := join (a:=0) (n:=64) (m:=64) (z:=95727) (w:=(-147689)) p1867x0_2 p1867x2_4
private theorem p1867x4_5 : Sum (page 1867) 128 32 53540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x5_6 : Sum (page 1867) 160 32 17439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x4_6 : Sum (page 1867) 128 64 70979 := join (a:=128) (n:=32) (m:=32) (z:=53540) (w:=17439) p1867x4_5 p1867x5_6
private theorem p1867x6_7 : Sum (page 1867) 192 32 (-234655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x7_8 : Sum (page 1867) 224 32 259077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x6_8 : Sum (page 1867) 192 64 24422 := join (a:=192) (n:=32) (m:=32) (z:=(-234655)) (w:=259077) p1867x6_7 p1867x7_8
private theorem p1867x4_8 : Sum (page 1867) 128 128 95401 := join (a:=128) (n:=64) (m:=64) (z:=70979) (w:=24422) p1867x4_6 p1867x6_8
private theorem p1867x0_8 : Sum (page 1867) 0 256 43439 := join (a:=0) (n:=128) (m:=128) (z:=(-51962)) (w:=95401) p1867x0_4 p1867x4_8
private theorem p1867x8_9 : Sum (page 1867) 256 32 210257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x9_10 : Sum (page 1867) 288 32 (-373239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x8_10 : Sum (page 1867) 256 64 (-162982) := join (a:=256) (n:=32) (m:=32) (z:=210257) (w:=(-373239)) p1867x8_9 p1867x9_10
private theorem p1867x10_11 : Sum (page 1867) 320 32 (-120417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x11_12 : Sum (page 1867) 352 32 224313 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x10_12 : Sum (page 1867) 320 64 103896 := join (a:=320) (n:=32) (m:=32) (z:=(-120417)) (w:=224313) p1867x10_11 p1867x11_12
private theorem p1867x8_12 : Sum (page 1867) 256 128 (-59086) := join (a:=256) (n:=64) (m:=64) (z:=(-162982)) (w:=103896) p1867x8_10 p1867x10_12
private theorem p1867x12_13 : Sum (page 1867) 384 32 171477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x13_14 : Sum (page 1867) 416 32 (-5274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x12_14 : Sum (page 1867) 384 64 166203 := join (a:=384) (n:=32) (m:=32) (z:=171477) (w:=(-5274)) p1867x12_13 p1867x13_14
private theorem p1867x14_15 : Sum (page 1867) 448 32 (-119269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x15_16 : Sum (page 1867) 480 32 (-151840) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x16_17 : Sum (page 1867) 512 31 162472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1867x15_17 : Sum (page 1867) 480 63 10632 := join (a:=480) (n:=32) (m:=31) (z:=(-151840)) (w:=162472) p1867x15_16 p1867x16_17
private theorem p1867x14_17 : Sum (page 1867) 448 95 (-108637) := join (a:=448) (n:=32) (m:=63) (z:=(-119269)) (w:=10632) p1867x14_15 p1867x15_17
private theorem p1867x12_17 : Sum (page 1867) 384 159 57566 := join (a:=384) (n:=64) (m:=95) (z:=166203) (w:=(-108637)) p1867x12_14 p1867x14_17
private theorem p1867x8_17 : Sum (page 1867) 256 287 (-1520) := join (a:=256) (n:=128) (m:=159) (z:=(-59086)) (w:=57566) p1867x8_12 p1867x12_17
private theorem p1867x0_17 : Sum (page 1867) 0 543 41919 := join (a:=0) (n:=256) (m:=287) (z:=43439) (w:=(-1520)) p1867x0_8 p1867x8_17
private theorem r1867 : Mixed 1867 1868 := rect_one (certify (K:=963) (blocks:=543) (s:=(-3398)) (t:=41919) (by decide +kernel) s1867x0_6 p1867x0_17 (by decide +kernel))
private theorem g1867 : Mixed 1868 1871 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s1871x0_1 : Sum (candidate 1871) 1 192 (-2583) := checked (by decide +kernel)
private theorem s1871x1_2 : Sum (candidate 1871) 193 192 1994 := checked (by decide +kernel)
private theorem s1871x2_3 : Sum (candidate 1871) 385 192 5499 := checked (by decide +kernel)
private theorem s1871x1_3 : Sum (candidate 1871) 193 384 7493 := join (a:=193) (n:=192) (m:=192) (z:=1994) (w:=5499) s1871x1_2 s1871x2_3
private theorem s1871x0_3 : Sum (candidate 1871) 1 576 4910 := join (a:=1) (n:=192) (m:=384) (z:=(-2583)) (w:=7493) s1871x0_1 s1871x1_3
private theorem s1871x3_4 : Sum (candidate 1871) 577 192 (-5909) := checked (by decide +kernel)
private theorem s1871x4_5 : Sum (candidate 1871) 769 192 (-2277) := checked (by decide +kernel)
private theorem s1871x5_6 : Sum (candidate 1871) 961 3 97 := checked (by decide +kernel)
private theorem s1871x4_6 : Sum (candidate 1871) 769 195 (-2180) := join (a:=769) (n:=192) (m:=3) (z:=(-2277)) (w:=97) s1871x4_5 s1871x5_6
private theorem s1871x3_6 : Sum (candidate 1871) 577 387 (-8089) := join (a:=577) (n:=192) (m:=195) (z:=(-5909)) (w:=(-2180)) s1871x3_4 s1871x4_6
private theorem s1871x0_6 : Sum (candidate 1871) 1 963 (-3179) := join (a:=1) (n:=576) (m:=387) (z:=4910) (w:=(-8089)) s1871x0_3 s1871x3_6
private theorem p1871x0_1 : Sum (page 1871) 0 32 492340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x1_2 : Sum (page 1871) 32 32 (-396798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x0_2 : Sum (page 1871) 0 64 95542 := join (a:=0) (n:=32) (m:=32) (z:=492340) (w:=(-396798)) p1871x0_1 p1871x1_2
private theorem p1871x2_3 : Sum (page 1871) 64 32 (-507009) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x3_4 : Sum (page 1871) 96 32 359580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x2_4 : Sum (page 1871) 64 64 (-147429) := join (a:=64) (n:=32) (m:=32) (z:=(-507009)) (w:=359580) p1871x2_3 p1871x3_4
private theorem p1871x0_4 : Sum (page 1871) 0 128 (-51887) := join (a:=0) (n:=64) (m:=64) (z:=95542) (w:=(-147429)) p1871x0_2 p1871x2_4
private theorem p1871x4_5 : Sum (page 1871) 128 32 53464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x5_6 : Sum (page 1871) 160 32 17295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x4_6 : Sum (page 1871) 128 64 70759 := join (a:=128) (n:=32) (m:=32) (z:=53464) (w:=17295) p1871x4_5 p1871x5_6
private theorem p1871x6_7 : Sum (page 1871) 192 32 (-234191) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x7_8 : Sum (page 1871) 224 32 258561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x6_8 : Sum (page 1871) 192 64 24370 := join (a:=192) (n:=32) (m:=32) (z:=(-234191)) (w:=258561) p1871x6_7 p1871x7_8
private theorem p1871x4_8 : Sum (page 1871) 128 128 95129 := join (a:=128) (n:=64) (m:=64) (z:=70759) (w:=24370) p1871x4_6 p1871x6_8
private theorem p1871x0_8 : Sum (page 1871) 0 256 43242 := join (a:=0) (n:=128) (m:=128) (z:=(-51887)) (w:=95129) p1871x0_4 p1871x4_8
private theorem p1871x8_9 : Sum (page 1871) 256 32 209815 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x9_10 : Sum (page 1871) 288 32 (-372409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x8_10 : Sum (page 1871) 256 64 (-162594) := join (a:=256) (n:=32) (m:=32) (z:=209815) (w:=(-372409)) p1871x8_9 p1871x9_10
private theorem p1871x10_11 : Sum (page 1871) 320 32 (-120095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x11_12 : Sum (page 1871) 352 32 223804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x10_12 : Sum (page 1871) 320 64 103709 := join (a:=320) (n:=32) (m:=32) (z:=(-120095)) (w:=223804) p1871x10_11 p1871x11_12
private theorem p1871x8_12 : Sum (page 1871) 256 128 (-58885) := join (a:=256) (n:=64) (m:=64) (z:=(-162594)) (w:=103709) p1871x8_10 p1871x10_12
private theorem p1871x12_13 : Sum (page 1871) 384 32 171112 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x13_14 : Sum (page 1871) 416 32 (-5407) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x12_14 : Sum (page 1871) 384 64 165705 := join (a:=384) (n:=32) (m:=32) (z:=171112) (w:=(-5407)) p1871x12_13 p1871x13_14
private theorem p1871x14_15 : Sum (page 1871) 448 32 (-118973) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x15_16 : Sum (page 1871) 480 32 (-151595) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x16_17 : Sum (page 1871) 512 30 137168 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1871x15_17 : Sum (page 1871) 480 62 (-14427) := join (a:=480) (n:=32) (m:=30) (z:=(-151595)) (w:=137168) p1871x15_16 p1871x16_17
private theorem p1871x14_17 : Sum (page 1871) 448 94 (-133400) := join (a:=448) (n:=32) (m:=62) (z:=(-118973)) (w:=(-14427)) p1871x14_15 p1871x15_17
private theorem p1871x12_17 : Sum (page 1871) 384 158 32305 := join (a:=384) (n:=64) (m:=94) (z:=165705) (w:=(-133400)) p1871x12_14 p1871x14_17
private theorem p1871x8_17 : Sum (page 1871) 256 286 (-26580) := join (a:=256) (n:=128) (m:=158) (z:=(-58885)) (w:=32305) p1871x8_12 p1871x12_17
private theorem p1871x0_17 : Sum (page 1871) 0 542 16662 := join (a:=0) (n:=256) (m:=286) (z:=43242) (w:=(-26580)) p1871x0_8 p1871x8_17
private theorem r1871 : Mixed 1871 1872 := rect_one (certify (K:=963) (blocks:=542) (s:=(-3179)) (t:=16662) (by decide +kernel) s1871x0_6 p1871x0_17 (by decide +kernel))
private theorem g1871 : Mixed 1872 1873 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s1873x0_1 : Sum (candidate 1873) 1 192 (-2202) := checked (by decide +kernel)
private theorem s1873x1_2 : Sum (candidate 1873) 193 192 1762 := checked (by decide +kernel)
private theorem s1873x2_3 : Sum (candidate 1873) 385 192 5317 := checked (by decide +kernel)
private theorem s1873x1_3 : Sum (candidate 1873) 193 384 7079 := join (a:=193) (n:=192) (m:=192) (z:=1762) (w:=5317) s1873x1_2 s1873x2_3
private theorem s1873x0_3 : Sum (candidate 1873) 1 576 4877 := join (a:=1) (n:=192) (m:=384) (z:=(-2202)) (w:=7079) s1873x0_1 s1873x1_3
private theorem s1873x3_4 : Sum (candidate 1873) 577 192 (-5680) := checked (by decide +kernel)
private theorem s1873x4_5 : Sum (candidate 1873) 769 192 (-2323) := checked (by decide +kernel)
private theorem s1873x5_6 : Sum (candidate 1873) 961 1 34 := checked (by decide +kernel)
private theorem s1873x4_6 : Sum (candidate 1873) 769 193 (-2289) := join (a:=769) (n:=192) (m:=1) (z:=(-2323)) (w:=34) s1873x4_5 s1873x5_6
private theorem s1873x3_6 : Sum (candidate 1873) 577 385 (-7969) := join (a:=577) (n:=192) (m:=193) (z:=(-5680)) (w:=(-2289)) s1873x3_4 s1873x4_6
private theorem s1873x0_6 : Sum (candidate 1873) 1 961 (-3092) := join (a:=1) (n:=576) (m:=385) (z:=4877) (w:=(-7969)) s1873x0_3 s1873x3_6
private theorem p1873x0_1 : Sum (page 1873) 0 32 491831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x1_2 : Sum (page 1873) 32 32 (-396320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x0_2 : Sum (page 1873) 0 64 95511 := join (a:=0) (n:=32) (m:=32) (z:=491831) (w:=(-396320)) p1873x0_1 p1873x1_2
private theorem p1873x2_3 : Sum (page 1873) 64 32 (-506407) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x3_4 : Sum (page 1873) 96 32 359192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x2_4 : Sum (page 1873) 64 64 (-147215) := join (a:=64) (n:=32) (m:=32) (z:=(-506407)) (w:=359192) p1873x2_3 p1873x3_4
private theorem p1873x0_4 : Sum (page 1873) 0 128 (-51704) := join (a:=0) (n:=64) (m:=64) (z:=95511) (w:=(-147215)) p1873x0_2 p1873x2_4
private theorem p1873x4_5 : Sum (page 1873) 128 32 53336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x5_6 : Sum (page 1873) 160 32 17309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x4_6 : Sum (page 1873) 128 64 70645 := join (a:=128) (n:=32) (m:=32) (z:=53336) (w:=17309) p1873x4_5 p1873x5_6
private theorem p1873x6_7 : Sum (page 1873) 192 32 (-233994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x7_8 : Sum (page 1873) 224 32 258225 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x6_8 : Sum (page 1873) 192 64 24231 := join (a:=192) (n:=32) (m:=32) (z:=(-233994)) (w:=258225) p1873x6_7 p1873x7_8
private theorem p1873x4_8 : Sum (page 1873) 128 128 94876 := join (a:=128) (n:=64) (m:=64) (z:=70645) (w:=24231) p1873x4_6 p1873x6_8
private theorem p1873x0_8 : Sum (page 1873) 0 256 43172 := join (a:=0) (n:=128) (m:=128) (z:=(-51704)) (w:=94876) p1873x0_4 p1873x4_8
private theorem p1873x8_9 : Sum (page 1873) 256 32 209570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x9_10 : Sum (page 1873) 288 32 (-371942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x8_10 : Sum (page 1873) 256 64 (-162372) := join (a:=256) (n:=32) (m:=32) (z:=209570) (w:=(-371942)) p1873x8_9 p1873x9_10
private theorem p1873x10_11 : Sum (page 1873) 320 32 (-120081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x11_12 : Sum (page 1873) 352 32 223561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x10_12 : Sum (page 1873) 320 64 103480 := join (a:=320) (n:=32) (m:=32) (z:=(-120081)) (w:=223561) p1873x10_11 p1873x11_12
private theorem p1873x8_12 : Sum (page 1873) 256 128 (-58892) := join (a:=256) (n:=64) (m:=64) (z:=(-162372)) (w:=103480) p1873x8_10 p1873x10_12
private theorem p1873x12_13 : Sum (page 1873) 384 32 170899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x13_14 : Sum (page 1873) 416 32 (-5332) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x12_14 : Sum (page 1873) 384 64 165567 := join (a:=384) (n:=32) (m:=32) (z:=170899) (w:=(-5332)) p1873x12_13 p1873x13_14
private theorem p1873x14_15 : Sum (page 1873) 448 32 (-118876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x15_16 : Sum (page 1873) 480 32 (-151460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x16_17 : Sum (page 1873) 512 30 137036 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1873x15_17 : Sum (page 1873) 480 62 (-14424) := join (a:=480) (n:=32) (m:=30) (z:=(-151460)) (w:=137036) p1873x15_16 p1873x16_17
private theorem p1873x14_17 : Sum (page 1873) 448 94 (-133300) := join (a:=448) (n:=32) (m:=62) (z:=(-118876)) (w:=(-14424)) p1873x14_15 p1873x15_17
private theorem p1873x12_17 : Sum (page 1873) 384 158 32267 := join (a:=384) (n:=64) (m:=94) (z:=165567) (w:=(-133300)) p1873x12_14 p1873x14_17
private theorem p1873x8_17 : Sum (page 1873) 256 286 (-26625) := join (a:=256) (n:=128) (m:=158) (z:=(-58892)) (w:=32267) p1873x8_12 p1873x12_17
private theorem p1873x0_17 : Sum (page 1873) 0 542 16547 := join (a:=0) (n:=256) (m:=286) (z:=43172) (w:=(-26625)) p1873x0_8 p1873x8_17
private theorem r1873 : Mixed 1873 1874 := rect_one (certify (K:=961) (blocks:=542) (s:=(-3092)) (t:=16547) (by decide +kernel) s1873x0_6 p1873x0_17 (by decide +kernel))
private theorem g1873 : Mixed 1874 1877 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s1877x0_1 : Sum (candidate 1877) 1 192 (-2601) := checked (by decide +kernel)
private theorem s1877x1_2 : Sum (candidate 1877) 193 192 1628 := checked (by decide +kernel)
private theorem s1877x2_3 : Sum (candidate 1877) 385 192 5079 := checked (by decide +kernel)
private theorem s1877x1_3 : Sum (candidate 1877) 193 384 6707 := join (a:=193) (n:=192) (m:=192) (z:=1628) (w:=5079) s1877x1_2 s1877x2_3
private theorem s1877x0_3 : Sum (candidate 1877) 1 576 4106 := join (a:=1) (n:=192) (m:=384) (z:=(-2601)) (w:=6707) s1877x0_1 s1877x1_3
private theorem s1877x3_4 : Sum (candidate 1877) 577 192 (-4731) := checked (by decide +kernel)
private theorem s1877x4_5 : Sum (candidate 1877) 769 192 (-2489) := checked (by decide +kernel)
private theorem s1877x5_6 : Sum (candidate 1877) 961 1 1 := checked (by decide +kernel)
private theorem s1877x4_6 : Sum (candidate 1877) 769 193 (-2488) := join (a:=769) (n:=192) (m:=1) (z:=(-2489)) (w:=1) s1877x4_5 s1877x5_6
private theorem s1877x3_6 : Sum (candidate 1877) 577 385 (-7219) := join (a:=577) (n:=192) (m:=193) (z:=(-4731)) (w:=(-2488)) s1877x3_4 s1877x4_6
private theorem s1877x0_6 : Sum (candidate 1877) 1 961 (-3113) := join (a:=1) (n:=576) (m:=385) (z:=4106) (w:=(-7219)) s1877x0_3 s1877x3_6
private theorem p1877x0_1 : Sum (page 1877) 0 32 490742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x1_2 : Sum (page 1877) 32 32 (-395441) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x0_2 : Sum (page 1877) 0 64 95301 := join (a:=0) (n:=32) (m:=32) (z:=490742) (w:=(-395441)) p1877x0_1 p1877x1_2
private theorem p1877x2_3 : Sum (page 1877) 64 32 (-505275) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x3_4 : Sum (page 1877) 96 32 358474 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x2_4 : Sum (page 1877) 64 64 (-146801) := join (a:=64) (n:=32) (m:=32) (z:=(-505275)) (w:=358474) p1877x2_3 p1877x3_4
private theorem p1877x0_4 : Sum (page 1877) 0 128 (-51500) := join (a:=0) (n:=64) (m:=64) (z:=95301) (w:=(-146801)) p1877x0_2 p1877x2_4
private theorem p1877x4_5 : Sum (page 1877) 128 32 53229 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x5_6 : Sum (page 1877) 160 32 17300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x4_6 : Sum (page 1877) 128 64 70529 := join (a:=128) (n:=32) (m:=32) (z:=53229) (w:=17300) p1877x4_5 p1877x5_6
private theorem p1877x6_7 : Sum (page 1877) 192 32 (-233448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x7_8 : Sum (page 1877) 224 32 257645 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x6_8 : Sum (page 1877) 192 64 24197 := join (a:=192) (n:=32) (m:=32) (z:=(-233448)) (w:=257645) p1877x6_7 p1877x7_8
private theorem p1877x4_8 : Sum (page 1877) 128 128 94726 := join (a:=128) (n:=64) (m:=64) (z:=70529) (w:=24197) p1877x4_6 p1877x6_8
private theorem p1877x0_8 : Sum (page 1877) 0 256 43226 := join (a:=0) (n:=128) (m:=128) (z:=(-51500)) (w:=94726) p1877x0_4 p1877x4_8
private theorem p1877x8_9 : Sum (page 1877) 256 32 209140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x9_10 : Sum (page 1877) 288 32 (-371209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x8_10 : Sum (page 1877) 256 64 (-162069) := join (a:=256) (n:=32) (m:=32) (z:=209140) (w:=(-371209)) p1877x8_9 p1877x9_10
private theorem p1877x10_11 : Sum (page 1877) 320 32 (-119755) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x11_12 : Sum (page 1877) 352 32 223077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x10_12 : Sum (page 1877) 320 64 103322 := join (a:=320) (n:=32) (m:=32) (z:=(-119755)) (w:=223077) p1877x10_11 p1877x11_12
private theorem p1877x8_12 : Sum (page 1877) 256 128 (-58747) := join (a:=256) (n:=64) (m:=64) (z:=(-162069)) (w:=103322) p1877x8_10 p1877x10_12
private theorem p1877x12_13 : Sum (page 1877) 384 32 170502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x13_14 : Sum (page 1877) 416 32 (-5372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x12_14 : Sum (page 1877) 384 64 165130 := join (a:=384) (n:=32) (m:=32) (z:=170502) (w:=(-5372)) p1877x12_13 p1877x13_14
private theorem p1877x14_15 : Sum (page 1877) 448 32 (-118622) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x15_16 : Sum (page 1877) 480 32 (-151149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x16_17 : Sum (page 1877) 512 29 122315 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1877x15_17 : Sum (page 1877) 480 61 (-28834) := join (a:=480) (n:=32) (m:=29) (z:=(-151149)) (w:=122315) p1877x15_16 p1877x16_17
private theorem p1877x14_17 : Sum (page 1877) 448 93 (-147456) := join (a:=448) (n:=32) (m:=61) (z:=(-118622)) (w:=(-28834)) p1877x14_15 p1877x15_17
private theorem p1877x12_17 : Sum (page 1877) 384 157 17674 := join (a:=384) (n:=64) (m:=93) (z:=165130) (w:=(-147456)) p1877x12_14 p1877x14_17
private theorem p1877x8_17 : Sum (page 1877) 256 285 (-41073) := join (a:=256) (n:=128) (m:=157) (z:=(-58747)) (w:=17674) p1877x8_12 p1877x12_17
private theorem p1877x0_17 : Sum (page 1877) 0 541 2153 := join (a:=0) (n:=256) (m:=285) (z:=43226) (w:=(-41073)) p1877x0_8 p1877x8_17
private theorem r1877 : Mixed 1877 1878 := rect_one (certify (K:=961) (blocks:=541) (s:=(-3113)) (t:=2153) (by decide +kernel) s1877x0_6 p1877x0_17 (by decide +kernel))
private theorem g1877 : Mixed 1878 1879 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s1879x0_1 : Sum (candidate 1879) 1 192 (-2466) := checked (by decide +kernel)
private theorem s1879x1_2 : Sum (candidate 1879) 193 192 1834 := checked (by decide +kernel)
private theorem s1879x0_2 : Sum (candidate 1879) 1 384 (-632) := join (a:=1) (n:=192) (m:=192) (z:=(-2466)) (w:=1834) s1879x0_1 s1879x1_2
private theorem s1879x2_3 : Sum (candidate 1879) 385 192 4444 := checked (by decide +kernel)
private theorem s1879x3_4 : Sum (candidate 1879) 577 192 (-4588) := checked (by decide +kernel)
private theorem s1879x4_5 : Sum (candidate 1879) 769 192 (-2636) := checked (by decide +kernel)
private theorem s1879x3_5 : Sum (candidate 1879) 577 384 (-7224) := join (a:=577) (n:=192) (m:=192) (z:=(-4588)) (w:=(-2636)) s1879x3_4 s1879x4_5
private theorem s1879x2_5 : Sum (candidate 1879) 385 576 (-2780) := join (a:=385) (n:=192) (m:=384) (z:=4444) (w:=(-7224)) s1879x2_3 s1879x3_5
private theorem s1879x0_5 : Sum (candidate 1879) 1 960 (-3412) := join (a:=1) (n:=384) (m:=576) (z:=(-632)) (w:=(-2780)) s1879x0_2 s1879x2_5
private theorem p1879x0_1 : Sum (page 1879) 0 32 490262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x1_2 : Sum (page 1879) 32 32 (-395095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x0_2 : Sum (page 1879) 0 64 95167 := join (a:=0) (n:=32) (m:=32) (z:=490262) (w:=(-395095)) p1879x0_1 p1879x1_2
private theorem p1879x2_3 : Sum (page 1879) 64 32 (-504872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x3_4 : Sum (page 1879) 96 32 358085 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x2_4 : Sum (page 1879) 64 64 (-146787) := join (a:=64) (n:=32) (m:=32) (z:=(-504872)) (w:=358085) p1879x2_3 p1879x3_4
private theorem p1879x0_4 : Sum (page 1879) 0 128 (-51620) := join (a:=0) (n:=64) (m:=64) (z:=95167) (w:=(-146787)) p1879x0_2 p1879x2_4
private theorem p1879x4_5 : Sum (page 1879) 128 32 53307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x5_6 : Sum (page 1879) 160 32 17198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x4_6 : Sum (page 1879) 128 64 70505 := join (a:=128) (n:=32) (m:=32) (z:=53307) (w:=17198) p1879x4_5 p1879x5_6
private theorem p1879x6_7 : Sum (page 1879) 192 32 (-233149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x7_8 : Sum (page 1879) 224 32 257391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x6_8 : Sum (page 1879) 192 64 24242 := join (a:=192) (n:=32) (m:=32) (z:=(-233149)) (w:=257391) p1879x6_7 p1879x7_8
private theorem p1879x4_8 : Sum (page 1879) 128 128 94747 := join (a:=128) (n:=64) (m:=64) (z:=70505) (w:=24242) p1879x4_6 p1879x6_8
private theorem p1879x0_8 : Sum (page 1879) 0 256 43127 := join (a:=0) (n:=128) (m:=128) (z:=(-51620)) (w:=94747) p1879x0_4 p1879x4_8
private theorem p1879x8_9 : Sum (page 1879) 256 32 208924 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x9_10 : Sum (page 1879) 288 32 (-370785) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x8_10 : Sum (page 1879) 256 64 (-161861) := join (a:=256) (n:=32) (m:=32) (z:=208924) (w:=(-370785)) p1879x8_9 p1879x9_10
private theorem p1879x10_11 : Sum (page 1879) 320 32 (-119662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x11_12 : Sum (page 1879) 352 32 222850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x10_12 : Sum (page 1879) 320 64 103188 := join (a:=320) (n:=32) (m:=32) (z:=(-119662)) (w:=222850) p1879x10_11 p1879x11_12
private theorem p1879x8_12 : Sum (page 1879) 256 128 (-58673) := join (a:=256) (n:=64) (m:=64) (z:=(-161861)) (w:=103188) p1879x8_10 p1879x10_12
private theorem p1879x12_13 : Sum (page 1879) 384 32 170442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x13_14 : Sum (page 1879) 416 32 (-5310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x12_14 : Sum (page 1879) 384 64 165132 := join (a:=384) (n:=32) (m:=32) (z:=170442) (w:=(-5310)) p1879x12_13 p1879x13_14
private theorem p1879x14_15 : Sum (page 1879) 448 32 (-118393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x15_16 : Sum (page 1879) 480 32 (-150919) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x16_17 : Sum (page 1879) 512 29 122179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1879x15_17 : Sum (page 1879) 480 61 (-28740) := join (a:=480) (n:=32) (m:=29) (z:=(-150919)) (w:=122179) p1879x15_16 p1879x16_17
private theorem p1879x14_17 : Sum (page 1879) 448 93 (-147133) := join (a:=448) (n:=32) (m:=61) (z:=(-118393)) (w:=(-28740)) p1879x14_15 p1879x15_17
private theorem p1879x12_17 : Sum (page 1879) 384 157 17999 := join (a:=384) (n:=64) (m:=93) (z:=165132) (w:=(-147133)) p1879x12_14 p1879x14_17
private theorem p1879x8_17 : Sum (page 1879) 256 285 (-40674) := join (a:=256) (n:=128) (m:=157) (z:=(-58673)) (w:=17999) p1879x8_12 p1879x12_17
private theorem p1879x0_17 : Sum (page 1879) 0 541 2453 := join (a:=0) (n:=256) (m:=285) (z:=43127) (w:=(-40674)) p1879x0_8 p1879x8_17
private theorem r1879 : Mixed 1879 1880 := rect_one (certify (K:=960) (blocks:=541) (s:=(-3412)) (t:=2453) (by decide +kernel) s1879x0_5 p1879x0_17 (by decide +kernel))
private theorem g1879 : Mixed 1880 1889 := from_sparse (skip_interval (n:=9) (w:=0x20018080a04038081208) (by decide +kernel))
private theorem s1889x0_1 : Sum (candidate 1889) 1 192 (-2018) := checked (by decide +kernel)
private theorem s1889x1_2 : Sum (candidate 1889) 193 192 1074 := checked (by decide +kernel)
private theorem s1889x0_2 : Sum (candidate 1889) 1 384 (-944) := join (a:=1) (n:=192) (m:=192) (z:=(-2018)) (w:=1074) s1889x0_1 s1889x1_2
private theorem s1889x2_3 : Sum (candidate 1889) 385 192 4377 := checked (by decide +kernel)
private theorem s1889x3_4 : Sum (candidate 1889) 577 192 (-2883) := checked (by decide +kernel)
private theorem s1889x4_5 : Sum (candidate 1889) 769 189 (-3547) := checked (by decide +kernel)
private theorem s1889x3_5 : Sum (candidate 1889) 577 381 (-6430) := join (a:=577) (n:=192) (m:=189) (z:=(-2883)) (w:=(-3547)) s1889x3_4 s1889x4_5
private theorem s1889x2_5 : Sum (candidate 1889) 385 573 (-2053) := join (a:=385) (n:=192) (m:=381) (z:=4377) (w:=(-6430)) s1889x2_3 s1889x3_5
private theorem s1889x0_5 : Sum (candidate 1889) 1 957 (-2997) := join (a:=1) (n:=384) (m:=573) (z:=(-944)) (w:=(-2053)) s1889x0_2 s1889x2_5
private theorem p1889x0_1 : Sum (page 1889) 0 32 487632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x1_2 : Sum (page 1889) 32 32 (-392976) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x0_2 : Sum (page 1889) 0 64 94656 := join (a:=0) (n:=32) (m:=32) (z:=487632) (w:=(-392976)) p1889x0_1 p1889x1_2
private theorem p1889x2_3 : Sum (page 1889) 64 32 (-502124) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x3_4 : Sum (page 1889) 96 32 356213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x2_4 : Sum (page 1889) 64 64 (-145911) := join (a:=64) (n:=32) (m:=32) (z:=(-502124)) (w:=356213) p1889x2_3 p1889x3_4
private theorem p1889x0_4 : Sum (page 1889) 0 128 (-51255) := join (a:=0) (n:=64) (m:=64) (z:=94656) (w:=(-145911)) p1889x0_2 p1889x2_4
private theorem p1889x4_5 : Sum (page 1889) 128 32 52877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x5_6 : Sum (page 1889) 160 32 17170 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x4_6 : Sum (page 1889) 128 64 70047 := join (a:=128) (n:=32) (m:=32) (z:=52877) (w:=17170) p1889x4_5 p1889x5_6
private theorem p1889x6_7 : Sum (page 1889) 192 32 (-231965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x7_8 : Sum (page 1889) 224 32 256005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x6_8 : Sum (page 1889) 192 64 24040 := join (a:=192) (n:=32) (m:=32) (z:=(-231965)) (w:=256005) p1889x6_7 p1889x7_8
private theorem p1889x4_8 : Sum (page 1889) 128 128 94087 := join (a:=128) (n:=64) (m:=64) (z:=70047) (w:=24040) p1889x4_6 p1889x6_8
private theorem p1889x0_8 : Sum (page 1889) 0 256 42832 := join (a:=0) (n:=128) (m:=128) (z:=(-51255)) (w:=94087) p1889x0_4 p1889x4_8
private theorem p1889x8_9 : Sum (page 1889) 256 32 207780 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x9_10 : Sum (page 1889) 288 32 (-368857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x8_10 : Sum (page 1889) 256 64 (-161077) := join (a:=256) (n:=32) (m:=32) (z:=207780) (w:=(-368857)) p1889x8_9 p1889x9_10
private theorem p1889x10_11 : Sum (page 1889) 320 32 (-119019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x11_12 : Sum (page 1889) 352 32 221677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x10_12 : Sum (page 1889) 320 64 102658 := join (a:=320) (n:=32) (m:=32) (z:=(-119019)) (w:=221677) p1889x10_11 p1889x11_12
private theorem p1889x8_12 : Sum (page 1889) 256 128 (-58419) := join (a:=256) (n:=64) (m:=64) (z:=(-161077)) (w:=102658) p1889x8_10 p1889x10_12
private theorem p1889x12_13 : Sum (page 1889) 384 32 169463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x13_14 : Sum (page 1889) 416 32 (-5280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x12_14 : Sum (page 1889) 384 64 164183 := join (a:=384) (n:=32) (m:=32) (z:=169463) (w:=(-5280)) p1889x12_13 p1889x13_14
private theorem p1889x14_15 : Sum (page 1889) 448 32 (-117827) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x15_16 : Sum (page 1889) 480 32 (-150126) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x16_17 : Sum (page 1889) 512 28 157764 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1889x15_17 : Sum (page 1889) 480 60 7638 := join (a:=480) (n:=32) (m:=28) (z:=(-150126)) (w:=157764) p1889x15_16 p1889x16_17
private theorem p1889x14_17 : Sum (page 1889) 448 92 (-110189) := join (a:=448) (n:=32) (m:=60) (z:=(-117827)) (w:=7638) p1889x14_15 p1889x15_17
private theorem p1889x12_17 : Sum (page 1889) 384 156 53994 := join (a:=384) (n:=64) (m:=92) (z:=164183) (w:=(-110189)) p1889x12_14 p1889x14_17
private theorem p1889x8_17 : Sum (page 1889) 256 284 (-4425) := join (a:=256) (n:=128) (m:=156) (z:=(-58419)) (w:=53994) p1889x8_12 p1889x12_17
private theorem p1889x0_17 : Sum (page 1889) 0 540 38407 := join (a:=0) (n:=256) (m:=284) (z:=42832) (w:=(-4425)) p1889x0_8 p1889x8_17
private theorem r1889 : Mixed 1889 1890 := rect_one (certify (K:=957) (blocks:=540) (s:=(-2997)) (t:=38407) (by decide +kernel) s1889x0_5 p1889x0_17 (by decide +kernel))
private theorem g1889 : Mixed 1890 1901 := from_sparse (skip_interval (n:=11) (w:=0x101202038200a02018103e02) (by decide +kernel))
private theorem s1901x0_1 : Sum (candidate 1901) 1 192 (-1689) := checked (by decide +kernel)
private theorem s1901x1_2 : Sum (candidate 1901) 193 192 816 := checked (by decide +kernel)
private theorem s1901x0_2 : Sum (candidate 1901) 1 384 (-873) := join (a:=1) (n:=192) (m:=192) (z:=(-1689)) (w:=816) s1901x0_1 s1901x1_2
private theorem s1901x2_3 : Sum (candidate 1901) 385 192 3417 := checked (by decide +kernel)
private theorem s1901x3_4 : Sum (candidate 1901) 577 192 (-1281) := checked (by decide +kernel)
private theorem s1901x4_5 : Sum (candidate 1901) 769 186 (-4413) := checked (by decide +kernel)
private theorem s1901x3_5 : Sum (candidate 1901) 577 378 (-5694) := join (a:=577) (n:=192) (m:=186) (z:=(-1281)) (w:=(-4413)) s1901x3_4 s1901x4_5
private theorem s1901x2_5 : Sum (candidate 1901) 385 570 (-2277) := join (a:=385) (n:=192) (m:=378) (z:=3417) (w:=(-5694)) s1901x2_3 s1901x3_5
private theorem s1901x0_5 : Sum (candidate 1901) 1 954 (-3150) := join (a:=1) (n:=384) (m:=570) (z:=(-873)) (w:=(-2277)) s1901x0_2 s1901x2_5
private theorem p1901x0_1 : Sum (page 1901) 0 32 484627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x1_2 : Sum (page 1901) 32 32 (-390531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x0_2 : Sum (page 1901) 0 64 94096 := join (a:=0) (n:=32) (m:=32) (z:=484627) (w:=(-390531)) p1901x0_1 p1901x1_2
private theorem p1901x2_3 : Sum (page 1901) 64 32 (-499002) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x3_4 : Sum (page 1901) 96 32 353882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x2_4 : Sum (page 1901) 64 64 (-145120) := join (a:=64) (n:=32) (m:=32) (z:=(-499002)) (w:=353882) p1901x2_3 p1901x3_4
private theorem p1901x0_4 : Sum (page 1901) 0 128 (-51024) := join (a:=0) (n:=64) (m:=64) (z:=94096) (w:=(-145120)) p1901x0_2 p1901x2_4
private theorem p1901x4_5 : Sum (page 1901) 128 32 52612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x5_6 : Sum (page 1901) 160 32 17016 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x4_6 : Sum (page 1901) 128 64 69628 := join (a:=128) (n:=32) (m:=32) (z:=52612) (w:=17016) p1901x4_5 p1901x5_6
private theorem p1901x6_7 : Sum (page 1901) 192 32 (-230509) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x7_8 : Sum (page 1901) 224 32 254471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x6_8 : Sum (page 1901) 192 64 23962 := join (a:=192) (n:=32) (m:=32) (z:=(-230509)) (w:=254471) p1901x6_7 p1901x7_8
private theorem p1901x4_8 : Sum (page 1901) 128 128 93590 := join (a:=128) (n:=64) (m:=64) (z:=69628) (w:=23962) p1901x4_6 p1901x6_8
private theorem p1901x0_8 : Sum (page 1901) 0 256 42566 := join (a:=0) (n:=128) (m:=128) (z:=(-51024)) (w:=93590) p1901x0_4 p1901x4_8
private theorem p1901x8_9 : Sum (page 1901) 256 32 206492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x9_10 : Sum (page 1901) 288 32 (-366497) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x8_10 : Sum (page 1901) 256 64 (-160005) := join (a:=256) (n:=32) (m:=32) (z:=206492) (w:=(-366497)) p1901x8_9 p1901x9_10
private theorem p1901x10_11 : Sum (page 1901) 320 32 (-118190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x11_12 : Sum (page 1901) 352 32 220290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x10_12 : Sum (page 1901) 320 64 102100 := join (a:=320) (n:=32) (m:=32) (z:=(-118190)) (w:=220290) p1901x10_11 p1901x11_12
private theorem p1901x8_12 : Sum (page 1901) 256 128 (-57905) := join (a:=256) (n:=64) (m:=64) (z:=(-160005)) (w:=102100) p1901x8_10 p1901x10_12
private theorem p1901x12_13 : Sum (page 1901) 384 32 168369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x13_14 : Sum (page 1901) 416 32 (-5153) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x12_14 : Sum (page 1901) 384 64 163216 := join (a:=384) (n:=32) (m:=32) (z:=168369) (w:=(-5153)) p1901x12_13 p1901x13_14
private theorem p1901x14_15 : Sum (page 1901) 448 32 (-117128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x15_16 : Sum (page 1901) 480 32 (-149189) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x16_17 : Sum (page 1901) 512 26 125407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1901x15_17 : Sum (page 1901) 480 58 (-23782) := join (a:=480) (n:=32) (m:=26) (z:=(-149189)) (w:=125407) p1901x15_16 p1901x16_17
private theorem p1901x14_17 : Sum (page 1901) 448 90 (-140910) := join (a:=448) (n:=32) (m:=58) (z:=(-117128)) (w:=(-23782)) p1901x14_15 p1901x15_17
private theorem p1901x12_17 : Sum (page 1901) 384 154 22306 := join (a:=384) (n:=64) (m:=90) (z:=163216) (w:=(-140910)) p1901x12_14 p1901x14_17
private theorem p1901x8_17 : Sum (page 1901) 256 282 (-35599) := join (a:=256) (n:=128) (m:=154) (z:=(-57905)) (w:=22306) p1901x8_12 p1901x12_17
private theorem p1901x0_17 : Sum (page 1901) 0 538 6967 := join (a:=0) (n:=256) (m:=282) (z:=42566) (w:=(-35599)) p1901x0_8 p1901x8_17
private theorem r1901 : Mixed 1901 1902 := rect_one (certify (K:=954) (blocks:=538) (s:=(-3150)) (t:=6967) (by decide +kernel) s1901x0_5 p1901x0_17 (by decide +kernel))
private theorem g1901 : Mixed 1902 1907 := from_sparse (skip_interval (n:=5) (w:=0x2018401602) (by decide +kernel))
private theorem s1907x0_1 : Sum (candidate 1907) 1 192 (-1666) := checked (by decide +kernel)
private theorem s1907x1_2 : Sum (candidate 1907) 193 192 919 := checked (by decide +kernel)
private theorem s1907x0_2 : Sum (candidate 1907) 1 384 (-747) := join (a:=1) (n:=192) (m:=192) (z:=(-1666)) (w:=919) s1907x0_1 s1907x1_2
private theorem s1907x2_3 : Sum (candidate 1907) 385 192 2965 := checked (by decide +kernel)
private theorem s1907x3_4 : Sum (candidate 1907) 577 192 (-448) := checked (by decide +kernel)
private theorem s1907x4_5 : Sum (candidate 1907) 769 185 (-4856) := checked (by decide +kernel)
private theorem s1907x3_5 : Sum (candidate 1907) 577 377 (-5304) := join (a:=577) (n:=192) (m:=185) (z:=(-448)) (w:=(-4856)) s1907x3_4 s1907x4_5
private theorem s1907x2_5 : Sum (candidate 1907) 385 569 (-2339) := join (a:=385) (n:=192) (m:=377) (z:=2965) (w:=(-5304)) s1907x2_3 s1907x3_5
private theorem s1907x0_5 : Sum (candidate 1907) 1 953 (-3086) := join (a:=1) (n:=384) (m:=569) (z:=(-747)) (w:=(-2339)) s1907x0_2 s1907x2_5
private theorem p1907x0_1 : Sum (page 1907) 0 32 483029 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x1_2 : Sum (page 1907) 32 32 (-389238) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x0_2 : Sum (page 1907) 0 64 93791 := join (a:=0) (n:=32) (m:=32) (z:=483029) (w:=(-389238)) p1907x0_1 p1907x1_2
private theorem p1907x2_3 : Sum (page 1907) 64 32 (-497367) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x3_4 : Sum (page 1907) 96 32 352843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x2_4 : Sum (page 1907) 64 64 (-144524) := join (a:=64) (n:=32) (m:=32) (z:=(-497367)) (w:=352843) p1907x2_3 p1907x3_4
private theorem p1907x0_4 : Sum (page 1907) 0 128 (-50733) := join (a:=0) (n:=64) (m:=64) (z:=93791) (w:=(-144524)) p1907x0_2 p1907x2_4
private theorem p1907x4_5 : Sum (page 1907) 128 32 52425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x5_6 : Sum (page 1907) 160 32 16980 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x4_6 : Sum (page 1907) 128 64 69405 := join (a:=128) (n:=32) (m:=32) (z:=52425) (w:=16980) p1907x4_5 p1907x5_6
private theorem p1907x6_7 : Sum (page 1907) 192 32 (-229828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x7_8 : Sum (page 1907) 224 32 253655 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x6_8 : Sum (page 1907) 192 64 23827 := join (a:=192) (n:=32) (m:=32) (z:=(-229828)) (w:=253655) p1907x6_7 p1907x7_8
private theorem p1907x4_8 : Sum (page 1907) 128 128 93232 := join (a:=128) (n:=64) (m:=64) (z:=69405) (w:=23827) p1907x4_6 p1907x6_8
private theorem p1907x0_8 : Sum (page 1907) 0 256 42499 := join (a:=0) (n:=128) (m:=128) (z:=(-50733)) (w:=93232) p1907x0_4 p1907x4_8
private theorem p1907x8_9 : Sum (page 1907) 256 32 205854 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x9_10 : Sum (page 1907) 288 32 (-365402) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x8_10 : Sum (page 1907) 256 64 (-159548) := join (a:=256) (n:=32) (m:=32) (z:=205854) (w:=(-365402)) p1907x8_9 p1907x9_10
private theorem p1907x10_11 : Sum (page 1907) 320 32 (-117853) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x11_12 : Sum (page 1907) 352 32 219642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x10_12 : Sum (page 1907) 320 64 101789 := join (a:=320) (n:=32) (m:=32) (z:=(-117853)) (w:=219642) p1907x10_11 p1907x11_12
private theorem p1907x8_12 : Sum (page 1907) 256 128 (-57759) := join (a:=256) (n:=64) (m:=64) (z:=(-159548)) (w:=101789) p1907x8_10 p1907x10_12
private theorem p1907x12_13 : Sum (page 1907) 384 32 167811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x13_14 : Sum (page 1907) 416 32 (-5164) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x12_14 : Sum (page 1907) 384 64 162647 := join (a:=384) (n:=32) (m:=32) (z:=167811) (w:=(-5164)) p1907x12_13 p1907x13_14
private theorem p1907x14_15 : Sum (page 1907) 448 32 (-116818) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x15_16 : Sum (page 1907) 480 32 (-148689) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x16_17 : Sum (page 1907) 512 25 107865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1907x15_17 : Sum (page 1907) 480 57 (-40824) := join (a:=480) (n:=32) (m:=25) (z:=(-148689)) (w:=107865) p1907x15_16 p1907x16_17
private theorem p1907x14_17 : Sum (page 1907) 448 89 (-157642) := join (a:=448) (n:=32) (m:=57) (z:=(-116818)) (w:=(-40824)) p1907x14_15 p1907x15_17
private theorem p1907x12_17 : Sum (page 1907) 384 153 5005 := join (a:=384) (n:=64) (m:=89) (z:=162647) (w:=(-157642)) p1907x12_14 p1907x14_17
private theorem p1907x8_17 : Sum (page 1907) 256 281 (-52754) := join (a:=256) (n:=128) (m:=153) (z:=(-57759)) (w:=5005) p1907x8_12 p1907x12_17
private theorem p1907x0_17 : Sum (page 1907) 0 537 (-10255) := join (a:=0) (n:=256) (m:=281) (z:=42499) (w:=(-52754)) p1907x0_8 p1907x8_17
private theorem r1907 : Mixed 1907 1908 := rect_one (certify (K:=953) (blocks:=537) (s:=(-3086)) (t:=(-10255)) (by decide +kernel) s1907x0_5 p1907x0_17 (by decide +kernel))
private theorem g1907 : Mixed 1908 1913 := from_sparse (skip_interval (n:=5) (w:=0x8018082e04) (by decide +kernel))
private theorem s1913x0_1 : Sum (candidate 1913) 1 192 (-2363) := checked (by decide +kernel)
private theorem s1913x1_2 : Sum (candidate 1913) 193 192 1268 := checked (by decide +kernel)
private theorem s1913x0_2 : Sum (candidate 1913) 1 384 (-1095) := join (a:=1) (n:=192) (m:=192) (z:=(-2363)) (w:=1268) s1913x0_1 s1913x1_2
private theorem s1913x2_3 : Sum (candidate 1913) 385 192 2781 := checked (by decide +kernel)
private theorem s1913x3_4 : Sum (candidate 1913) 577 192 387 := checked (by decide +kernel)
private theorem s1913x4_5 : Sum (candidate 1913) 769 184 (-5216) := checked (by decide +kernel)
private theorem s1913x3_5 : Sum (candidate 1913) 577 376 (-4829) := join (a:=577) (n:=192) (m:=184) (z:=387) (w:=(-5216)) s1913x3_4 s1913x4_5
private theorem s1913x2_5 : Sum (candidate 1913) 385 568 (-2048) := join (a:=385) (n:=192) (m:=376) (z:=2781) (w:=(-4829)) s1913x2_3 s1913x3_5
private theorem s1913x0_5 : Sum (candidate 1913) 1 952 (-3143) := join (a:=1) (n:=384) (m:=568) (z:=(-1095)) (w:=(-2048)) s1913x0_2 s1913x2_5
private theorem p1913x0_1 : Sum (page 1913) 0 32 481548 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x1_2 : Sum (page 1913) 32 32 (-388107) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x0_2 : Sum (page 1913) 0 64 93441 := join (a:=0) (n:=32) (m:=32) (z:=481548) (w:=(-388107)) p1913x0_1 p1913x1_2
private theorem p1913x2_3 : Sum (page 1913) 64 32 (-495820) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x3_4 : Sum (page 1913) 96 32 351766 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x2_4 : Sum (page 1913) 64 64 (-144054) := join (a:=64) (n:=32) (m:=32) (z:=(-495820)) (w:=351766) p1913x2_3 p1913x3_4
private theorem p1913x0_4 : Sum (page 1913) 0 128 (-50613) := join (a:=0) (n:=64) (m:=64) (z:=93441) (w:=(-144054)) p1913x0_2 p1913x2_4
private theorem p1913x4_5 : Sum (page 1913) 128 32 52290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x5_6 : Sum (page 1913) 160 32 16865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x4_6 : Sum (page 1913) 128 64 69155 := join (a:=128) (n:=32) (m:=32) (z:=52290) (w:=16865) p1913x4_5 p1913x5_6
private theorem p1913x6_7 : Sum (page 1913) 192 32 (-229071) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x7_8 : Sum (page 1913) 224 32 252875 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x6_8 : Sum (page 1913) 192 64 23804 := join (a:=192) (n:=32) (m:=32) (z:=(-229071)) (w:=252875) p1913x6_7 p1913x7_8
private theorem p1913x4_8 : Sum (page 1913) 128 128 92959 := join (a:=128) (n:=64) (m:=64) (z:=69155) (w:=23804) p1913x4_6 p1913x6_8
private theorem p1913x0_8 : Sum (page 1913) 0 256 42346 := join (a:=0) (n:=128) (m:=128) (z:=(-50613)) (w:=92959) p1913x0_4 p1913x4_8
private theorem p1913x8_9 : Sum (page 1913) 256 32 205191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x9_10 : Sum (page 1913) 288 32 (-364224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x8_10 : Sum (page 1913) 256 64 (-159033) := join (a:=256) (n:=32) (m:=32) (z:=205191) (w:=(-364224)) p1913x8_9 p1913x9_10
private theorem p1913x10_11 : Sum (page 1913) 320 32 (-117513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x11_12 : Sum (page 1913) 352 32 218886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x10_12 : Sum (page 1913) 320 64 101373 := join (a:=320) (n:=32) (m:=32) (z:=(-117513)) (w:=218886) p1913x10_11 p1913x11_12
private theorem p1913x8_12 : Sum (page 1913) 256 128 (-57660) := join (a:=256) (n:=64) (m:=64) (z:=(-159033)) (w:=101373) p1913x8_10 p1913x10_12
private theorem p1913x12_13 : Sum (page 1913) 384 32 167333 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x13_14 : Sum (page 1913) 416 32 (-5296) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x12_14 : Sum (page 1913) 384 64 162037 := join (a:=384) (n:=32) (m:=32) (z:=167333) (w:=(-5296)) p1913x12_13 p1913x13_14
private theorem p1913x14_15 : Sum (page 1913) 448 32 (-116326) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x15_16 : Sum (page 1913) 480 32 (-148176) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x16_17 : Sum (page 1913) 512 24 107595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1913x15_17 : Sum (page 1913) 480 56 (-40581) := join (a:=480) (n:=32) (m:=24) (z:=(-148176)) (w:=107595) p1913x15_16 p1913x16_17
private theorem p1913x14_17 : Sum (page 1913) 448 88 (-156907) := join (a:=448) (n:=32) (m:=56) (z:=(-116326)) (w:=(-40581)) p1913x14_15 p1913x15_17
private theorem p1913x12_17 : Sum (page 1913) 384 152 5130 := join (a:=384) (n:=64) (m:=88) (z:=162037) (w:=(-156907)) p1913x12_14 p1913x14_17
private theorem p1913x8_17 : Sum (page 1913) 256 280 (-52530) := join (a:=256) (n:=128) (m:=152) (z:=(-57660)) (w:=5130) p1913x8_12 p1913x12_17
private theorem p1913x0_17 : Sum (page 1913) 0 536 (-10184) := join (a:=0) (n:=256) (m:=280) (z:=42346) (w:=(-52530)) p1913x0_8 p1913x8_17
private theorem r1913 : Mixed 1913 1914 := rect_one (certify (K:=952) (blocks:=536) (s:=(-3143)) (t:=(-10184)) (by decide +kernel) s1913x0_5 p1913x0_17 (by decide +kernel))
private theorem g1913 : Mixed 1914 1931 := from_sparse (skip_interval (n:=17) (w:=0x20182052020c81006020883c26020d8100a02) (by decide +kernel))
private theorem s1931x0_1 : Sum (candidate 1931) 1 192 (-2037) := checked (by decide +kernel)
private theorem s1931x1_2 : Sum (candidate 1931) 193 192 1049 := checked (by decide +kernel)
private theorem s1931x0_2 : Sum (candidate 1931) 1 384 (-988) := join (a:=1) (n:=192) (m:=192) (z:=(-2037)) (w:=1049) s1931x0_1 s1931x1_2
private theorem s1931x2_3 : Sum (candidate 1931) 385 192 1739 := checked (by decide +kernel)
private theorem s1931x3_4 : Sum (candidate 1931) 577 192 2861 := checked (by decide +kernel)
private theorem s1931x4_5 : Sum (candidate 1931) 769 179 (-6681) := checked (by decide +kernel)
private theorem s1931x3_5 : Sum (candidate 1931) 577 371 (-3820) := join (a:=577) (n:=192) (m:=179) (z:=2861) (w:=(-6681)) s1931x3_4 s1931x4_5
private theorem s1931x2_5 : Sum (candidate 1931) 385 563 (-2081) := join (a:=385) (n:=192) (m:=371) (z:=1739) (w:=(-3820)) s1931x2_3 s1931x3_5
private theorem s1931x0_5 : Sum (candidate 1931) 1 947 (-3069) := join (a:=1) (n:=384) (m:=563) (z:=(-988)) (w:=(-2081)) s1931x0_2 s1931x2_5
private theorem p1931x0_1 : Sum (page 1931) 0 32 477036 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x1_2 : Sum (page 1931) 32 32 (-384454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x0_2 : Sum (page 1931) 0 64 92582 := join (a:=0) (n:=32) (m:=32) (z:=477036) (w:=(-384454)) p1931x0_1 p1931x1_2
private theorem p1931x2_3 : Sum (page 1931) 64 32 (-491242) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x3_4 : Sum (page 1931) 96 32 348311 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x2_4 : Sum (page 1931) 64 64 (-142931) := join (a:=64) (n:=32) (m:=32) (z:=(-491242)) (w:=348311) p1931x2_3 p1931x3_4
private theorem p1931x0_4 : Sum (page 1931) 0 128 (-50349) := join (a:=0) (n:=64) (m:=64) (z:=92582) (w:=(-142931)) p1931x0_2 p1931x2_4
private theorem p1931x4_5 : Sum (page 1931) 128 32 51821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x5_6 : Sum (page 1931) 160 32 16770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x4_6 : Sum (page 1931) 128 64 68591 := join (a:=128) (n:=32) (m:=32) (z:=51821) (w:=16770) p1931x4_5 p1931x5_6
private theorem p1931x6_7 : Sum (page 1931) 192 32 (-226875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x7_8 : Sum (page 1931) 224 32 250445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x6_8 : Sum (page 1931) 192 64 23570 := join (a:=192) (n:=32) (m:=32) (z:=(-226875)) (w:=250445) p1931x6_7 p1931x7_8
private theorem p1931x4_8 : Sum (page 1931) 128 128 92161 := join (a:=128) (n:=64) (m:=64) (z:=68591) (w:=23570) p1931x4_6 p1931x6_8
private theorem p1931x0_8 : Sum (page 1931) 0 256 41812 := join (a:=0) (n:=128) (m:=128) (z:=(-50349)) (w:=92161) p1931x0_4 p1931x4_8
private theorem p1931x8_9 : Sum (page 1931) 256 32 203309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x9_10 : Sum (page 1931) 288 32 (-360790) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x8_10 : Sum (page 1931) 256 64 (-157481) := join (a:=256) (n:=32) (m:=32) (z:=203309) (w:=(-360790)) p1931x8_9 p1931x9_10
private theorem p1931x10_11 : Sum (page 1931) 320 32 (-116380) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x11_12 : Sum (page 1931) 352 32 216843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x10_12 : Sum (page 1931) 320 64 100463 := join (a:=320) (n:=32) (m:=32) (z:=(-116380)) (w:=216843) p1931x10_11 p1931x11_12
private theorem p1931x8_12 : Sum (page 1931) 256 128 (-57018) := join (a:=256) (n:=64) (m:=64) (z:=(-157481)) (w:=100463) p1931x8_10 p1931x10_12
private theorem p1931x12_13 : Sum (page 1931) 384 32 165845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x13_14 : Sum (page 1931) 416 32 (-5185) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x12_14 : Sum (page 1931) 384 64 160660 := join (a:=384) (n:=32) (m:=32) (z:=165845) (w:=(-5185)) p1931x12_13 p1931x13_14
private theorem p1931x14_15 : Sum (page 1931) 448 32 (-115255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x15_16 : Sum (page 1931) 480 32 (-146859) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x16_17 : Sum (page 1931) 512 22 129200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1931x15_17 : Sum (page 1931) 480 54 (-17659) := join (a:=480) (n:=32) (m:=22) (z:=(-146859)) (w:=129200) p1931x15_16 p1931x16_17
private theorem p1931x14_17 : Sum (page 1931) 448 86 (-132914) := join (a:=448) (n:=32) (m:=54) (z:=(-115255)) (w:=(-17659)) p1931x14_15 p1931x15_17
private theorem p1931x12_17 : Sum (page 1931) 384 150 27746 := join (a:=384) (n:=64) (m:=86) (z:=160660) (w:=(-132914)) p1931x12_14 p1931x14_17
private theorem p1931x8_17 : Sum (page 1931) 256 278 (-29272) := join (a:=256) (n:=128) (m:=150) (z:=(-57018)) (w:=27746) p1931x8_12 p1931x12_17
private theorem p1931x0_17 : Sum (page 1931) 0 534 12540 := join (a:=0) (n:=256) (m:=278) (z:=41812) (w:=(-29272)) p1931x0_8 p1931x8_17
private theorem r1931 : Mixed 1931 1932 := rect_one (certify (K:=947) (blocks:=534) (s:=(-3069)) (t:=12540) (by decide +kernel) s1931x0_5 p1931x0_17 (by decide +kernel))
private theorem g1931 : Mixed 1932 1933 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s1933x0_1 : Sum (candidate 1933) 1 192 (-2125) := checked (by decide +kernel)
private theorem s1933x1_2 : Sum (candidate 1933) 193 192 1237 := checked (by decide +kernel)
private theorem s1933x0_2 : Sum (candidate 1933) 1 384 (-888) := join (a:=1) (n:=192) (m:=192) (z:=(-2125)) (w:=1237) s1933x0_1 s1933x1_2
private theorem s1933x2_3 : Sum (candidate 1933) 385 192 1487 := checked (by decide +kernel)
private theorem s1933x3_4 : Sum (candidate 1933) 577 192 3328 := checked (by decide +kernel)
private theorem s1933x4_5 : Sum (candidate 1933) 769 178 (-6801) := checked (by decide +kernel)
private theorem s1933x3_5 : Sum (candidate 1933) 577 370 (-3473) := join (a:=577) (n:=192) (m:=178) (z:=3328) (w:=(-6801)) s1933x3_4 s1933x4_5
private theorem s1933x2_5 : Sum (candidate 1933) 385 562 (-1986) := join (a:=385) (n:=192) (m:=370) (z:=1487) (w:=(-3473)) s1933x2_3 s1933x3_5
private theorem s1933x0_5 : Sum (candidate 1933) 1 946 (-2874) := join (a:=1) (n:=384) (m:=562) (z:=(-888)) (w:=(-1986)) s1933x0_2 s1933x2_5
private theorem p1933x0_1 : Sum (page 1933) 0 32 476547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x1_2 : Sum (page 1933) 32 32 (-383959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x0_2 : Sum (page 1933) 0 64 92588 := join (a:=0) (n:=32) (m:=32) (z:=476547) (w:=(-383959)) p1933x0_1 p1933x1_2
private theorem p1933x2_3 : Sum (page 1933) 64 32 (-490759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x3_4 : Sum (page 1933) 96 32 347987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x2_4 : Sum (page 1933) 64 64 (-142772) := join (a:=64) (n:=32) (m:=32) (z:=(-490759)) (w:=347987) p1933x2_3 p1933x3_4
private theorem p1933x0_4 : Sum (page 1933) 0 128 (-50184) := join (a:=0) (n:=64) (m:=64) (z:=92588) (w:=(-142772)) p1933x0_2 p1933x2_4
private theorem p1933x4_5 : Sum (page 1933) 128 32 51751 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x5_6 : Sum (page 1933) 160 32 16800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x4_6 : Sum (page 1933) 128 64 68551 := join (a:=128) (n:=32) (m:=32) (z:=51751) (w:=16800) p1933x4_5 p1933x5_6
private theorem p1933x6_7 : Sum (page 1933) 192 32 (-226708) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x7_8 : Sum (page 1933) 224 32 250172 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x6_8 : Sum (page 1933) 192 64 23464 := join (a:=192) (n:=32) (m:=32) (z:=(-226708)) (w:=250172) p1933x6_7 p1933x7_8
private theorem p1933x4_8 : Sum (page 1933) 128 128 92015 := join (a:=128) (n:=64) (m:=64) (z:=68551) (w:=23464) p1933x4_6 p1933x6_8
private theorem p1933x0_8 : Sum (page 1933) 0 256 41831 := join (a:=0) (n:=128) (m:=128) (z:=(-50184)) (w:=92015) p1933x0_4 p1933x4_8
private theorem p1933x8_9 : Sum (page 1933) 256 32 203136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x9_10 : Sum (page 1933) 288 32 (-360492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x8_10 : Sum (page 1933) 256 64 (-157356) := join (a:=256) (n:=32) (m:=32) (z:=203136) (w:=(-360492)) p1933x8_9 p1933x9_10
private theorem p1933x10_11 : Sum (page 1933) 320 32 (-116311) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x11_12 : Sum (page 1933) 352 32 216638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x10_12 : Sum (page 1933) 320 64 100327 := join (a:=320) (n:=32) (m:=32) (z:=(-116311)) (w:=216638) p1933x10_11 p1933x11_12
private theorem p1933x8_12 : Sum (page 1933) 256 128 (-57029) := join (a:=256) (n:=64) (m:=64) (z:=(-157356)) (w:=100327) p1933x8_10 p1933x10_12
private theorem p1933x12_13 : Sum (page 1933) 384 32 165579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x13_14 : Sum (page 1933) 416 32 (-5216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x12_14 : Sum (page 1933) 384 64 160363 := join (a:=384) (n:=32) (m:=32) (z:=165579) (w:=(-5216)) p1933x12_13 p1933x13_14
private theorem p1933x14_15 : Sum (page 1933) 448 32 (-115145) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x15_16 : Sum (page 1933) 480 32 (-146747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x16_17 : Sum (page 1933) 512 22 129062 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1933x15_17 : Sum (page 1933) 480 54 (-17685) := join (a:=480) (n:=32) (m:=22) (z:=(-146747)) (w:=129062) p1933x15_16 p1933x16_17
private theorem p1933x14_17 : Sum (page 1933) 448 86 (-132830) := join (a:=448) (n:=32) (m:=54) (z:=(-115145)) (w:=(-17685)) p1933x14_15 p1933x15_17
private theorem p1933x12_17 : Sum (page 1933) 384 150 27533 := join (a:=384) (n:=64) (m:=86) (z:=160363) (w:=(-132830)) p1933x12_14 p1933x14_17
private theorem p1933x8_17 : Sum (page 1933) 256 278 (-29496) := join (a:=256) (n:=128) (m:=150) (z:=(-57029)) (w:=27533) p1933x8_12 p1933x12_17
private theorem p1933x0_17 : Sum (page 1933) 0 534 12335 := join (a:=0) (n:=256) (m:=278) (z:=41831) (w:=(-29496)) p1933x0_8 p1933x8_17
private theorem r1933 : Mixed 1933 1934 := rect_one (certify (K:=946) (blocks:=534) (s:=(-2874)) (t:=12335) (by decide +kernel) s1933x0_5 p1933x0_17 (by decide +kernel))
private theorem g1933 : Mixed 1934 1949 := from_sparse (skip_interval (n:=15) (w:=0x100602028203a02018100e02068401202) (by decide +kernel))
private theorem s1949x0_1 : Sum (candidate 1949) 1 192 (-1770) := checked (by decide +kernel)
private theorem s1949x1_2 : Sum (candidate 1949) 193 192 304 := checked (by decide +kernel)
private theorem s1949x0_2 : Sum (candidate 1949) 1 384 (-1466) := join (a:=1) (n:=192) (m:=192) (z:=(-1770)) (w:=304) s1949x0_1 s1949x1_2
private theorem s1949x2_3 : Sum (candidate 1949) 385 192 670 := checked (by decide +kernel)
private theorem s1949x3_4 : Sum (candidate 1949) 577 192 5617 := checked (by decide +kernel)
private theorem s1949x4_5 : Sum (candidate 1949) 769 175 (-8092) := checked (by decide +kernel)
private theorem s1949x3_5 : Sum (candidate 1949) 577 367 (-2475) := join (a:=577) (n:=192) (m:=175) (z:=5617) (w:=(-8092)) s1949x3_4 s1949x4_5
private theorem s1949x2_5 : Sum (candidate 1949) 385 559 (-1805) := join (a:=385) (n:=192) (m:=367) (z:=670) (w:=(-2475)) s1949x2_3 s1949x3_5
private theorem s1949x0_5 : Sum (candidate 1949) 1 943 (-3271) := join (a:=1) (n:=384) (m:=559) (z:=(-1466)) (w:=(-1805)) s1949x0_2 s1949x2_5
private theorem p1949x0_1 : Sum (page 1949) 0 32 472637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x1_2 : Sum (page 1949) 32 32 (-380875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x0_2 : Sum (page 1949) 0 64 91762 := join (a:=0) (n:=32) (m:=32) (z:=472637) (w:=(-380875)) p1949x0_1 p1949x1_2
private theorem p1949x2_3 : Sum (page 1949) 64 32 (-486682) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x3_4 : Sum (page 1949) 96 32 345211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x2_4 : Sum (page 1949) 64 64 (-141471) := join (a:=64) (n:=32) (m:=32) (z:=(-486682)) (w:=345211) p1949x2_3 p1949x3_4
private theorem p1949x0_4 : Sum (page 1949) 0 128 (-49709) := join (a:=0) (n:=64) (m:=64) (z:=91762) (w:=(-141471)) p1949x0_2 p1949x2_4
private theorem p1949x4_5 : Sum (page 1949) 128 32 51330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x5_6 : Sum (page 1949) 160 32 16593 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x4_6 : Sum (page 1949) 128 64 67923 := join (a:=128) (n:=32) (m:=32) (z:=51330) (w:=16593) p1949x4_5 p1949x5_6
private theorem p1949x6_7 : Sum (page 1949) 192 32 (-224822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x7_8 : Sum (page 1949) 224 32 248182 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x6_8 : Sum (page 1949) 192 64 23360 := join (a:=192) (n:=32) (m:=32) (z:=(-224822)) (w:=248182) p1949x6_7 p1949x7_8
private theorem p1949x4_8 : Sum (page 1949) 128 128 91283 := join (a:=128) (n:=64) (m:=64) (z:=67923) (w:=23360) p1949x4_6 p1949x6_8
private theorem p1949x0_8 : Sum (page 1949) 0 256 41574 := join (a:=0) (n:=128) (m:=128) (z:=(-49709)) (w:=91283) p1949x0_4 p1949x4_8
private theorem p1949x8_9 : Sum (page 1949) 256 32 201407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x9_10 : Sum (page 1949) 288 32 (-357506) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x8_10 : Sum (page 1949) 256 64 (-156099) := join (a:=256) (n:=32) (m:=32) (z:=201407) (w:=(-357506)) p1949x8_9 p1949x9_10
private theorem p1949x10_11 : Sum (page 1949) 320 32 (-115311) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x11_12 : Sum (page 1949) 352 32 214818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x10_12 : Sum (page 1949) 320 64 99507 := join (a:=320) (n:=32) (m:=32) (z:=(-115311)) (w:=214818) p1949x10_11 p1949x11_12
private theorem p1949x8_12 : Sum (page 1949) 256 128 (-56592) := join (a:=256) (n:=64) (m:=64) (z:=(-156099)) (w:=99507) p1949x8_10 p1949x10_12
private theorem p1949x12_13 : Sum (page 1949) 384 32 164293 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x13_14 : Sum (page 1949) 416 32 (-5073) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x12_14 : Sum (page 1949) 384 64 159220 := join (a:=384) (n:=32) (m:=32) (z:=164293) (w:=(-5073)) p1949x12_13 p1949x13_14
private theorem p1949x14_15 : Sum (page 1949) 448 32 (-114165) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x15_16 : Sum (page 1949) 480 32 (-145473) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x16_17 : Sum (page 1949) 512 19 71558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1949x15_17 : Sum (page 1949) 480 51 (-73915) := join (a:=480) (n:=32) (m:=19) (z:=(-145473)) (w:=71558) p1949x15_16 p1949x16_17
private theorem p1949x14_17 : Sum (page 1949) 448 83 (-188080) := join (a:=448) (n:=32) (m:=51) (z:=(-114165)) (w:=(-73915)) p1949x14_15 p1949x15_17
private theorem p1949x12_17 : Sum (page 1949) 384 147 (-28860) := join (a:=384) (n:=64) (m:=83) (z:=159220) (w:=(-188080)) p1949x12_14 p1949x14_17
private theorem p1949x8_17 : Sum (page 1949) 256 275 (-85452) := join (a:=256) (n:=128) (m:=147) (z:=(-56592)) (w:=(-28860)) p1949x8_12 p1949x12_17
private theorem p1949x0_17 : Sum (page 1949) 0 531 (-43878) := join (a:=0) (n:=256) (m:=275) (z:=41574) (w:=(-85452)) p1949x0_8 p1949x8_17
private theorem r1949 : Mixed 1949 1950 := rect_one (certify (K:=943) (blocks:=531) (s:=(-3271)) (t:=(-43878)) (by decide +kernel) s1949x0_5 p1949x0_17 (by decide +kernel))
private theorem g1949 : Mixed 1950 1951 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s1951x0_1 : Sum (candidate 1951) 1 192 (-2037) := checked (by decide +kernel)
private theorem s1951x1_2 : Sum (candidate 1951) 193 192 848 := checked (by decide +kernel)
private theorem s1951x0_2 : Sum (candidate 1951) 1 384 (-1189) := join (a:=1) (n:=192) (m:=192) (z:=(-2037)) (w:=848) s1951x0_1 s1951x1_2
private theorem s1951x2_3 : Sum (candidate 1951) 385 192 554 := checked (by decide +kernel)
private theorem s1951x3_4 : Sum (candidate 1951) 577 192 5725 := checked (by decide +kernel)
private theorem s1951x4_5 : Sum (candidate 1951) 769 174 (-8218) := checked (by decide +kernel)
private theorem s1951x3_5 : Sum (candidate 1951) 577 366 (-2493) := join (a:=577) (n:=192) (m:=174) (z:=5725) (w:=(-8218)) s1951x3_4 s1951x4_5
private theorem s1951x2_5 : Sum (candidate 1951) 385 558 (-1939) := join (a:=385) (n:=192) (m:=366) (z:=554) (w:=(-2493)) s1951x2_3 s1951x3_5
private theorem s1951x0_5 : Sum (candidate 1951) 1 942 (-3128) := join (a:=1) (n:=384) (m:=558) (z:=(-1189)) (w:=(-1939)) s1951x0_2 s1951x2_5
private theorem p1951x0_1 : Sum (page 1951) 0 32 472169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x1_2 : Sum (page 1951) 32 32 (-380552) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x0_2 : Sum (page 1951) 0 64 91617 := join (a:=0) (n:=32) (m:=32) (z:=472169) (w:=(-380552)) p1951x0_1 p1951x1_2
private theorem p1951x2_3 : Sum (page 1951) 64 32 (-486169) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x3_4 : Sum (page 1951) 96 32 344791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x2_4 : Sum (page 1951) 64 64 (-141378) := join (a:=64) (n:=32) (m:=32) (z:=(-486169)) (w:=344791) p1951x2_3 p1951x3_4
private theorem p1951x0_4 : Sum (page 1951) 0 128 (-49761) := join (a:=0) (n:=64) (m:=64) (z:=91617) (w:=(-141378)) p1951x0_2 p1951x2_4
private theorem p1951x4_5 : Sum (page 1951) 128 32 51168 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x5_6 : Sum (page 1951) 160 32 16575 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x4_6 : Sum (page 1951) 128 64 67743 := join (a:=128) (n:=32) (m:=32) (z:=51168) (w:=16575) p1951x4_5 p1951x5_6
private theorem p1951x6_7 : Sum (page 1951) 192 32 (-224631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x7_8 : Sum (page 1951) 224 32 247937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x6_8 : Sum (page 1951) 192 64 23306 := join (a:=192) (n:=32) (m:=32) (z:=(-224631)) (w:=247937) p1951x6_7 p1951x7_8
private theorem p1951x4_8 : Sum (page 1951) 128 128 91049 := join (a:=128) (n:=64) (m:=64) (z:=67743) (w:=23306) p1951x4_6 p1951x6_8
private theorem p1951x0_8 : Sum (page 1951) 0 256 41288 := join (a:=0) (n:=128) (m:=128) (z:=(-49761)) (w:=91049) p1951x0_4 p1951x4_8
private theorem p1951x8_9 : Sum (page 1951) 256 32 201153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x9_10 : Sum (page 1951) 288 32 (-357086) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x8_10 : Sum (page 1951) 256 64 (-155933) := join (a:=256) (n:=32) (m:=32) (z:=201153) (w:=(-357086)) p1951x8_9 p1951x9_10
private theorem p1951x10_11 : Sum (page 1951) 320 32 (-115145) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x11_12 : Sum (page 1951) 352 32 214713 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x10_12 : Sum (page 1951) 320 64 99568 := join (a:=320) (n:=32) (m:=32) (z:=(-115145)) (w:=214713) p1951x10_11 p1951x11_12
private theorem p1951x8_12 : Sum (page 1951) 256 128 (-56365) := join (a:=256) (n:=64) (m:=64) (z:=(-155933)) (w:=99568) p1951x8_10 p1951x10_12
private theorem p1951x12_13 : Sum (page 1951) 384 32 164066 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x13_14 : Sum (page 1951) 416 32 (-5083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x12_14 : Sum (page 1951) 384 64 158983 := join (a:=384) (n:=32) (m:=32) (z:=164066) (w:=(-5083)) p1951x12_13 p1951x13_14
private theorem p1951x14_15 : Sum (page 1951) 448 32 (-114045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x15_16 : Sum (page 1951) 480 32 (-145336) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x16_17 : Sum (page 1951) 512 19 71504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1951x15_17 : Sum (page 1951) 480 51 (-73832) := join (a:=480) (n:=32) (m:=19) (z:=(-145336)) (w:=71504) p1951x15_16 p1951x16_17
private theorem p1951x14_17 : Sum (page 1951) 448 83 (-187877) := join (a:=448) (n:=32) (m:=51) (z:=(-114045)) (w:=(-73832)) p1951x14_15 p1951x15_17
private theorem p1951x12_17 : Sum (page 1951) 384 147 (-28894) := join (a:=384) (n:=64) (m:=83) (z:=158983) (w:=(-187877)) p1951x12_14 p1951x14_17
private theorem p1951x8_17 : Sum (page 1951) 256 275 (-85259) := join (a:=256) (n:=128) (m:=147) (z:=(-56365)) (w:=(-28894)) p1951x8_12 p1951x12_17
private theorem p1951x0_17 : Sum (page 1951) 0 531 (-43971) := join (a:=0) (n:=256) (m:=275) (z:=41288) (w:=(-85259)) p1951x0_8 p1951x8_17
private theorem r1951 : Mixed 1951 1952 := rect_one (certify (K:=942) (blocks:=531) (s:=(-3128)) (t:=(-43971)) (by decide +kernel) s1951x0_5 p1951x0_17 (by decide +kernel))
private theorem g1951 : Mixed 1952 1973 := from_sparse (skip_interval (n:=21) (w:=0x40d8081610038080604068084a08018082604028081220) (by decide +kernel))
private theorem s1973x0_1 : Sum (candidate 1973) 1 192 (-2131) := checked (by decide +kernel)
private theorem s1973x1_2 : Sum (candidate 1973) 193 192 390 := checked (by decide +kernel)
private theorem s1973x0_2 : Sum (candidate 1973) 1 384 (-1741) := join (a:=1) (n:=192) (m:=192) (z:=(-2131)) (w:=390) s1973x0_1 s1973x1_2
private theorem s1973x2_3 : Sum (candidate 1973) 385 192 268 := checked (by decide +kernel)
private theorem s1973x3_4 : Sum (candidate 1973) 577 192 8190 := checked (by decide +kernel)
private theorem s1973x4_5 : Sum (candidate 1973) 769 169 (-10122) := checked (by decide +kernel)
private theorem s1973x3_5 : Sum (candidate 1973) 577 361 (-1932) := join (a:=577) (n:=192) (m:=169) (z:=8190) (w:=(-10122)) s1973x3_4 s1973x4_5
private theorem s1973x2_5 : Sum (candidate 1973) 385 553 (-1664) := join (a:=385) (n:=192) (m:=361) (z:=268) (w:=(-1932)) s1973x2_3 s1973x3_5
private theorem s1973x0_5 : Sum (candidate 1973) 1 937 (-3405) := join (a:=1) (n:=384) (m:=553) (z:=(-1741)) (w:=(-1664)) s1973x0_2 s1973x2_5
private theorem p1973x0_1 : Sum (page 1973) 0 32 466898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x1_2 : Sum (page 1973) 32 32 (-376241) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x0_2 : Sum (page 1973) 0 64 90657 := join (a:=0) (n:=32) (m:=32) (z:=466898) (w:=(-376241)) p1973x0_1 p1973x1_2
private theorem p1973x2_3 : Sum (page 1973) 64 32 (-480728) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x3_4 : Sum (page 1973) 96 32 340976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x2_4 : Sum (page 1973) 64 64 (-139752) := join (a:=64) (n:=32) (m:=32) (z:=(-480728)) (w:=340976) p1973x2_3 p1973x3_4
private theorem p1973x0_4 : Sum (page 1973) 0 128 (-49095) := join (a:=0) (n:=64) (m:=64) (z:=90657) (w:=(-139752)) p1973x0_2 p1973x2_4
private theorem p1973x4_5 : Sum (page 1973) 128 32 50635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x5_6 : Sum (page 1973) 160 32 16502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x4_6 : Sum (page 1973) 128 64 67137 := join (a:=128) (n:=32) (m:=32) (z:=50635) (w:=16502) p1973x4_5 p1973x5_6
private theorem p1973x6_7 : Sum (page 1973) 192 32 (-222071) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x7_8 : Sum (page 1973) 224 32 245060 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x6_8 : Sum (page 1973) 192 64 22989 := join (a:=192) (n:=32) (m:=32) (z:=(-222071)) (w:=245060) p1973x6_7 p1973x7_8
private theorem p1973x4_8 : Sum (page 1973) 128 128 90126 := join (a:=128) (n:=64) (m:=64) (z:=67137) (w:=22989) p1973x4_6 p1973x6_8
private theorem p1973x0_8 : Sum (page 1973) 0 256 41031 := join (a:=0) (n:=128) (m:=128) (z:=(-49095)) (w:=90126) p1973x0_4 p1973x4_8
private theorem p1973x8_9 : Sum (page 1973) 256 32 199003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x9_10 : Sum (page 1973) 288 32 (-353066) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x8_10 : Sum (page 1973) 256 64 (-154063) := join (a:=256) (n:=32) (m:=32) (z:=199003) (w:=(-353066)) p1973x8_9 p1973x9_10
private theorem p1973x10_11 : Sum (page 1973) 320 32 (-113870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x11_12 : Sum (page 1973) 352 32 212235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x10_12 : Sum (page 1973) 320 64 98365 := join (a:=320) (n:=32) (m:=32) (z:=(-113870)) (w:=212235) p1973x10_11 p1973x11_12
private theorem p1973x8_12 : Sum (page 1973) 256 128 (-55698) := join (a:=256) (n:=64) (m:=64) (z:=(-154063)) (w:=98365) p1973x8_10 p1973x10_12
private theorem p1973x12_13 : Sum (page 1973) 384 32 162232 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x13_14 : Sum (page 1973) 416 32 (-5079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x12_14 : Sum (page 1973) 384 64 157153 := join (a:=384) (n:=32) (m:=32) (z:=162232) (w:=(-5079)) p1973x12_13 p1973x13_14
private theorem p1973x14_15 : Sum (page 1973) 448 32 (-112839) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x15_16 : Sum (page 1973) 480 32 (-143778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x16_17 : Sum (page 1973) 512 16 64128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1973x15_17 : Sum (page 1973) 480 48 (-79650) := join (a:=480) (n:=32) (m:=16) (z:=(-143778)) (w:=64128) p1973x15_16 p1973x16_17
private theorem p1973x14_17 : Sum (page 1973) 448 80 (-192489) := join (a:=448) (n:=32) (m:=48) (z:=(-112839)) (w:=(-79650)) p1973x14_15 p1973x15_17
private theorem p1973x12_17 : Sum (page 1973) 384 144 (-35336) := join (a:=384) (n:=64) (m:=80) (z:=157153) (w:=(-192489)) p1973x12_14 p1973x14_17
private theorem p1973x8_17 : Sum (page 1973) 256 272 (-91034) := join (a:=256) (n:=128) (m:=144) (z:=(-55698)) (w:=(-35336)) p1973x8_12 p1973x12_17
private theorem p1973x0_17 : Sum (page 1973) 0 528 (-50003) := join (a:=0) (n:=256) (m:=272) (z:=41031) (w:=(-91034)) p1973x0_8 p1973x8_17
private theorem r1973 : Mixed 1973 1974 := rect_one (certify (K:=937) (blocks:=528) (s:=(-3405)) (t:=(-50003)) (by decide +kernel) s1973x0_5 p1973x0_17 (by decide +kernel))
private theorem g1973 : Mixed 1974 1979 := from_sparse (skip_interval (n:=5) (w:=0x2018203202) (by decide +kernel))
private theorem s1979x0_1 : Sum (candidate 1979) 1 192 (-1317) := checked (by decide +kernel)
private theorem s1979x1_2 : Sum (candidate 1979) 193 192 (-242) := checked (by decide +kernel)
private theorem s1979x0_2 : Sum (candidate 1979) 1 384 (-1559) := join (a:=1) (n:=192) (m:=192) (z:=(-1317)) (w:=(-242)) s1979x0_1 s1979x1_2
private theorem s1979x2_3 : Sum (candidate 1979) 385 192 (-105) := checked (by decide +kernel)
private theorem s1979x3_4 : Sum (candidate 1979) 577 192 8876 := checked (by decide +kernel)
private theorem s1979x4_5 : Sum (candidate 1979) 769 168 (-10440) := checked (by decide +kernel)
private theorem s1979x3_5 : Sum (candidate 1979) 577 360 (-1564) := join (a:=577) (n:=192) (m:=168) (z:=8876) (w:=(-10440)) s1979x3_4 s1979x4_5
private theorem s1979x2_5 : Sum (candidate 1979) 385 552 (-1669) := join (a:=385) (n:=192) (m:=360) (z:=(-105)) (w:=(-1564)) s1979x2_3 s1979x3_5
private theorem s1979x0_5 : Sum (candidate 1979) 1 936 (-3228) := join (a:=1) (n:=384) (m:=552) (z:=(-1559)) (w:=(-1669)) s1979x0_2 s1979x2_5
private theorem p1979x0_1 : Sum (page 1979) 0 32 465485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x1_2 : Sum (page 1979) 32 32 (-375132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x0_2 : Sum (page 1979) 0 64 90353 := join (a:=0) (n:=32) (m:=32) (z:=465485) (w:=(-375132)) p1979x0_1 p1979x1_2
private theorem p1979x2_3 : Sum (page 1979) 64 32 (-479285) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x3_4 : Sum (page 1979) 96 32 339880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x2_4 : Sum (page 1979) 64 64 (-139405) := join (a:=64) (n:=32) (m:=32) (z:=(-479285)) (w:=339880) p1979x2_3 p1979x3_4
private theorem p1979x0_4 : Sum (page 1979) 0 128 (-49052) := join (a:=0) (n:=64) (m:=64) (z:=90353) (w:=(-139405)) p1979x0_2 p1979x2_4
private theorem p1979x4_5 : Sum (page 1979) 128 32 50537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x5_6 : Sum (page 1979) 160 32 16303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x4_6 : Sum (page 1979) 128 64 66840 := join (a:=128) (n:=32) (m:=32) (z:=50537) (w:=16303) p1979x4_5 p1979x5_6
private theorem p1979x6_7 : Sum (page 1979) 192 32 (-221426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x7_8 : Sum (page 1979) 224 32 244390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x6_8 : Sum (page 1979) 192 64 22964 := join (a:=192) (n:=32) (m:=32) (z:=(-221426)) (w:=244390) p1979x6_7 p1979x7_8
private theorem p1979x4_8 : Sum (page 1979) 128 128 89804 := join (a:=128) (n:=64) (m:=64) (z:=66840) (w:=22964) p1979x4_6 p1979x6_8
private theorem p1979x0_8 : Sum (page 1979) 0 256 40752 := join (a:=0) (n:=128) (m:=128) (z:=(-49052)) (w:=89804) p1979x0_4 p1979x4_8
private theorem p1979x8_9 : Sum (page 1979) 256 32 198283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x9_10 : Sum (page 1979) 288 32 (-351993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x8_10 : Sum (page 1979) 256 64 (-153710) := join (a:=256) (n:=32) (m:=32) (z:=198283) (w:=(-351993)) p1979x8_9 p1979x9_10
private theorem p1979x10_11 : Sum (page 1979) 320 32 (-113623) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x11_12 : Sum (page 1979) 352 32 211564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x10_12 : Sum (page 1979) 320 64 97941 := join (a:=320) (n:=32) (m:=32) (z:=(-113623)) (w:=211564) p1979x10_11 p1979x11_12
private theorem p1979x8_12 : Sum (page 1979) 256 128 (-55769) := join (a:=256) (n:=64) (m:=64) (z:=(-153710)) (w:=97941) p1979x8_10 p1979x10_12
private theorem p1979x12_13 : Sum (page 1979) 384 32 161729 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x13_14 : Sum (page 1979) 416 32 (-4960) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x12_14 : Sum (page 1979) 384 64 156769 := join (a:=384) (n:=32) (m:=32) (z:=161729) (w:=(-4960)) p1979x12_13 p1979x13_14
private theorem p1979x14_15 : Sum (page 1979) 448 32 (-112476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x15_16 : Sum (page 1979) 480 32 (-143290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x16_17 : Sum (page 1979) 512 15 77931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1979x15_17 : Sum (page 1979) 480 47 (-65359) := join (a:=480) (n:=32) (m:=15) (z:=(-143290)) (w:=77931) p1979x15_16 p1979x16_17
private theorem p1979x14_17 : Sum (page 1979) 448 79 (-177835) := join (a:=448) (n:=32) (m:=47) (z:=(-112476)) (w:=(-65359)) p1979x14_15 p1979x15_17
private theorem p1979x12_17 : Sum (page 1979) 384 143 (-21066) := join (a:=384) (n:=64) (m:=79) (z:=156769) (w:=(-177835)) p1979x12_14 p1979x14_17
private theorem p1979x8_17 : Sum (page 1979) 256 271 (-76835) := join (a:=256) (n:=128) (m:=143) (z:=(-55769)) (w:=(-21066)) p1979x8_12 p1979x12_17
private theorem p1979x0_17 : Sum (page 1979) 0 527 (-36083) := join (a:=0) (n:=256) (m:=271) (z:=40752) (w:=(-76835)) p1979x0_8 p1979x8_17
private theorem r1979 : Mixed 1979 1980 := rect_one (certify (K:=936) (blocks:=527) (s:=(-3228)) (t:=(-36083)) (by decide +kernel) s1979x0_5 p1979x0_17 (by decide +kernel))
private theorem g1979 : Mixed 1980 1987 := from_sparse (skip_interval (n:=7) (w:=0x80a1f018080e04) (by decide +kernel))
private theorem s1987x0_1 : Sum (candidate 1987) 1 192 (-1380) := checked (by decide +kernel)
private theorem s1987x1_2 : Sum (candidate 1987) 193 192 (-768) := checked (by decide +kernel)
private theorem s1987x0_2 : Sum (candidate 1987) 1 384 (-2148) := join (a:=1) (n:=192) (m:=192) (z:=(-1380)) (w:=(-768)) s1987x0_1 s1987x1_2
private theorem s1987x2_3 : Sum (candidate 1987) 385 192 141 := checked (by decide +kernel)
private theorem s1987x3_4 : Sum (candidate 1987) 577 192 9747 := checked (by decide +kernel)
private theorem s1987x4_5 : Sum (candidate 1987) 769 166 (-10926) := checked (by decide +kernel)
private theorem s1987x3_5 : Sum (candidate 1987) 577 358 (-1179) := join (a:=577) (n:=192) (m:=166) (z:=9747) (w:=(-10926)) s1987x3_4 s1987x4_5
private theorem s1987x2_5 : Sum (candidate 1987) 385 550 (-1038) := join (a:=385) (n:=192) (m:=358) (z:=141) (w:=(-1179)) s1987x2_3 s1987x3_5
private theorem s1987x0_5 : Sum (candidate 1987) 1 934 (-3186) := join (a:=1) (n:=384) (m:=550) (z:=(-2148)) (w:=(-1038)) s1987x0_2 s1987x2_5
private theorem p1987x0_1 : Sum (page 1987) 0 32 463637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x1_2 : Sum (page 1987) 32 32 (-373669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x0_2 : Sum (page 1987) 0 64 89968 := join (a:=0) (n:=32) (m:=32) (z:=463637) (w:=(-373669)) p1987x0_1 p1987x1_2
private theorem p1987x2_3 : Sum (page 1987) 64 32 (-477350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x3_4 : Sum (page 1987) 96 32 338558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x2_4 : Sum (page 1987) 64 64 (-138792) := join (a:=64) (n:=32) (m:=32) (z:=(-477350)) (w:=338558) p1987x2_3 p1987x3_4
private theorem p1987x0_4 : Sum (page 1987) 0 128 (-48824) := join (a:=0) (n:=64) (m:=64) (z:=89968) (w:=(-138792)) p1987x0_2 p1987x2_4
private theorem p1987x4_5 : Sum (page 1987) 128 32 50217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x5_6 : Sum (page 1987) 160 32 16290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x4_6 : Sum (page 1987) 128 64 66507 := join (a:=128) (n:=32) (m:=32) (z:=50217) (w:=16290) p1987x4_5 p1987x5_6
private theorem p1987x6_7 : Sum (page 1987) 192 32 (-220541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x7_8 : Sum (page 1987) 224 32 243456 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x6_8 : Sum (page 1987) 192 64 22915 := join (a:=192) (n:=32) (m:=32) (z:=(-220541)) (w:=243456) p1987x6_7 p1987x7_8
private theorem p1987x4_8 : Sum (page 1987) 128 128 89422 := join (a:=128) (n:=64) (m:=64) (z:=66507) (w:=22915) p1987x4_6 p1987x6_8
private theorem p1987x0_8 : Sum (page 1987) 0 256 40598 := join (a:=0) (n:=128) (m:=128) (z:=(-48824)) (w:=89422) p1987x0_4 p1987x4_8
private theorem p1987x8_9 : Sum (page 1987) 256 32 197455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x9_10 : Sum (page 1987) 288 32 (-350647) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x8_10 : Sum (page 1987) 256 64 (-153192) := join (a:=256) (n:=32) (m:=32) (z:=197455) (w:=(-350647)) p1987x8_9 p1987x9_10
private theorem p1987x10_11 : Sum (page 1987) 320 32 (-113154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x11_12 : Sum (page 1987) 352 32 210769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x10_12 : Sum (page 1987) 320 64 97615 := join (a:=320) (n:=32) (m:=32) (z:=(-113154)) (w:=210769) p1987x10_11 p1987x11_12
private theorem p1987x8_12 : Sum (page 1987) 256 128 (-55577) := join (a:=256) (n:=64) (m:=64) (z:=(-153192)) (w:=97615) p1987x8_10 p1987x10_12
private theorem p1987x12_13 : Sum (page 1987) 384 32 161094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x13_14 : Sum (page 1987) 416 32 (-5065) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x12_14 : Sum (page 1987) 384 64 156029 := join (a:=384) (n:=32) (m:=32) (z:=161094) (w:=(-5065)) p1987x12_13 p1987x13_14
private theorem p1987x14_15 : Sum (page 1987) 448 32 (-112025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x15_16 : Sum (page 1987) 480 32 (-142727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x16_17 : Sum (page 1987) 512 14 37499 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1987x15_17 : Sum (page 1987) 480 46 (-105228) := join (a:=480) (n:=32) (m:=14) (z:=(-142727)) (w:=37499) p1987x15_16 p1987x16_17
private theorem p1987x14_17 : Sum (page 1987) 448 78 (-217253) := join (a:=448) (n:=32) (m:=46) (z:=(-112025)) (w:=(-105228)) p1987x14_15 p1987x15_17
private theorem p1987x12_17 : Sum (page 1987) 384 142 (-61224) := join (a:=384) (n:=64) (m:=78) (z:=156029) (w:=(-217253)) p1987x12_14 p1987x14_17
private theorem p1987x8_17 : Sum (page 1987) 256 270 (-116801) := join (a:=256) (n:=128) (m:=142) (z:=(-55577)) (w:=(-61224)) p1987x8_12 p1987x12_17
private theorem p1987x0_17 : Sum (page 1987) 0 526 (-76203) := join (a:=0) (n:=256) (m:=270) (z:=40598) (w:=(-116801)) p1987x0_8 p1987x8_17
private theorem r1987 : Mixed 1987 1988 := rect_one (certify (K:=934) (blocks:=526) (s:=(-3186)) (t:=(-76203)) (by decide +kernel) s1987x0_5 p1987x0_17 (by decide +kernel))
private theorem g1987 : Mixed 1988 1993 := from_sparse (skip_interval (n:=5) (w:=0x8058081204) (by decide +kernel))
private theorem s1993x0_1 : Sum (candidate 1993) 1 192 (-827) := checked (by decide +kernel)
private theorem s1993x1_2 : Sum (candidate 1993) 193 192 (-862) := checked (by decide +kernel)
private theorem s1993x0_2 : Sum (candidate 1993) 1 384 (-1689) := join (a:=1) (n:=192) (m:=192) (z:=(-827)) (w:=(-862)) s1993x0_1 s1993x1_2
private theorem s1993x2_3 : Sum (candidate 1993) 385 192 (-362) := checked (by decide +kernel)
private theorem s1993x3_4 : Sum (candidate 1993) 577 192 9957 := checked (by decide +kernel)
private theorem s1993x4_5 : Sum (candidate 1993) 769 165 (-11578) := checked (by decide +kernel)
private theorem s1993x3_5 : Sum (candidate 1993) 577 357 (-1621) := join (a:=577) (n:=192) (m:=165) (z:=9957) (w:=(-11578)) s1993x3_4 s1993x4_5
private theorem s1993x2_5 : Sum (candidate 1993) 385 549 (-1983) := join (a:=385) (n:=192) (m:=357) (z:=(-362)) (w:=(-1621)) s1993x2_3 s1993x3_5
private theorem s1993x0_5 : Sum (candidate 1993) 1 933 (-3672) := join (a:=1) (n:=384) (m:=549) (z:=(-1689)) (w:=(-1983)) s1993x0_2 s1993x2_5
private theorem p1993x0_1 : Sum (page 1993) 0 32 462238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x1_2 : Sum (page 1993) 32 32 (-372530) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x0_2 : Sum (page 1993) 0 64 89708 := join (a:=0) (n:=32) (m:=32) (z:=462238) (w:=(-372530)) p1993x0_1 p1993x1_2
private theorem p1993x2_3 : Sum (page 1993) 64 32 (-475968) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x3_4 : Sum (page 1993) 96 32 337599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x2_4 : Sum (page 1993) 64 64 (-138369) := join (a:=64) (n:=32) (m:=32) (z:=(-475968)) (w:=337599) p1993x2_3 p1993x3_4
private theorem p1993x0_4 : Sum (page 1993) 0 128 (-48661) := join (a:=0) (n:=64) (m:=64) (z:=89708) (w:=(-138369)) p1993x0_2 p1993x2_4
private theorem p1993x4_5 : Sum (page 1993) 128 32 50148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x5_6 : Sum (page 1993) 160 32 16261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x4_6 : Sum (page 1993) 128 64 66409 := join (a:=128) (n:=32) (m:=32) (z:=50148) (w:=16261) p1993x4_5 p1993x5_6
private theorem p1993x6_7 : Sum (page 1993) 192 32 (-219809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x7_8 : Sum (page 1993) 224 32 242608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x6_8 : Sum (page 1993) 192 64 22799 := join (a:=192) (n:=32) (m:=32) (z:=(-219809)) (w:=242608) p1993x6_7 p1993x7_8
private theorem p1993x4_8 : Sum (page 1993) 128 128 89208 := join (a:=128) (n:=64) (m:=64) (z:=66409) (w:=22799) p1993x4_6 p1993x6_8
private theorem p1993x0_8 : Sum (page 1993) 0 256 40547 := join (a:=0) (n:=128) (m:=128) (z:=(-48661)) (w:=89208) p1993x0_4 p1993x4_8
private theorem p1993x8_9 : Sum (page 1993) 256 32 196964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x9_10 : Sum (page 1993) 288 32 (-349611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x8_10 : Sum (page 1993) 256 64 (-152647) := join (a:=256) (n:=32) (m:=32) (z:=196964) (w:=(-349611)) p1993x8_9 p1993x9_10
private theorem p1993x10_11 : Sum (page 1993) 320 32 (-112746) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x11_12 : Sum (page 1993) 352 32 210120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x10_12 : Sum (page 1993) 320 64 97374 := join (a:=320) (n:=32) (m:=32) (z:=(-112746)) (w:=210120) p1993x10_11 p1993x11_12
private theorem p1993x8_12 : Sum (page 1993) 256 128 (-55273) := join (a:=256) (n:=64) (m:=64) (z:=(-152647)) (w:=97374) p1993x8_10 p1993x10_12
private theorem p1993x12_13 : Sum (page 1993) 384 32 160648 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x13_14 : Sum (page 1993) 416 32 (-4953) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x12_14 : Sum (page 1993) 384 64 155695 := join (a:=384) (n:=32) (m:=32) (z:=160648) (w:=(-4953)) p1993x12_13 p1993x13_14
private theorem p1993x14_15 : Sum (page 1993) 448 32 (-111667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x15_16 : Sum (page 1993) 480 32 (-142295) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x16_17 : Sum (page 1993) 512 13 35495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1993x15_17 : Sum (page 1993) 480 45 (-106800) := join (a:=480) (n:=32) (m:=13) (z:=(-142295)) (w:=35495) p1993x15_16 p1993x16_17
private theorem p1993x14_17 : Sum (page 1993) 448 77 (-218467) := join (a:=448) (n:=32) (m:=45) (z:=(-111667)) (w:=(-106800)) p1993x14_15 p1993x15_17
private theorem p1993x12_17 : Sum (page 1993) 384 141 (-62772) := join (a:=384) (n:=64) (m:=77) (z:=155695) (w:=(-218467)) p1993x12_14 p1993x14_17
private theorem p1993x8_17 : Sum (page 1993) 256 269 (-118045) := join (a:=256) (n:=128) (m:=141) (z:=(-55273)) (w:=(-62772)) p1993x8_12 p1993x12_17
private theorem p1993x0_17 : Sum (page 1993) 0 525 (-77498) := join (a:=0) (n:=256) (m:=269) (z:=40547) (w:=(-118045)) p1993x0_8 p1993x8_17
private theorem r1993 : Mixed 1993 1994 := rect_one (certify (K:=933) (blocks:=525) (s:=(-3672)) (t:=(-77498)) (by decide +kernel) s1993x0_5 p1993x0_17 (by decide +kernel))
private theorem g1993 : Mixed 1994 1997 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s1997x0_1 : Sum (candidate 1997) 1 192 (-1392) := checked (by decide +kernel)
private theorem s1997x1_2 : Sum (candidate 1997) 193 192 (-906) := checked (by decide +kernel)
private theorem s1997x0_2 : Sum (candidate 1997) 1 384 (-2298) := join (a:=1) (n:=192) (m:=192) (z:=(-1392)) (w:=(-906)) s1997x0_1 s1997x1_2
private theorem s1997x2_3 : Sum (candidate 1997) 385 192 (-82) := checked (by decide +kernel)
private theorem s1997x3_4 : Sum (candidate 1997) 577 192 10407 := checked (by decide +kernel)
private theorem s1997x4_5 : Sum (candidate 1997) 769 163 (-11664) := checked (by decide +kernel)
private theorem s1997x3_5 : Sum (candidate 1997) 577 355 (-1257) := join (a:=577) (n:=192) (m:=163) (z:=10407) (w:=(-11664)) s1997x3_4 s1997x4_5
private theorem s1997x2_5 : Sum (candidate 1997) 385 547 (-1339) := join (a:=385) (n:=192) (m:=355) (z:=(-82)) (w:=(-1257)) s1997x2_3 s1997x3_5
private theorem s1997x0_5 : Sum (candidate 1997) 1 931 (-3637) := join (a:=1) (n:=384) (m:=547) (z:=(-2298)) (w:=(-1339)) s1997x0_2 s1997x2_5
private theorem p1997x0_1 : Sum (page 1997) 0 32 461303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x1_2 : Sum (page 1997) 32 32 (-371693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x0_2 : Sum (page 1997) 0 64 89610 := join (a:=0) (n:=32) (m:=32) (z:=461303) (w:=(-371693)) p1997x0_1 p1997x1_2
private theorem p1997x2_3 : Sum (page 1997) 64 32 (-475024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x3_4 : Sum (page 1997) 96 32 336881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x2_4 : Sum (page 1997) 64 64 (-138143) := join (a:=64) (n:=32) (m:=32) (z:=(-475024)) (w:=336881) p1997x2_3 p1997x3_4
private theorem p1997x0_4 : Sum (page 1997) 0 128 (-48533) := join (a:=0) (n:=64) (m:=64) (z:=89610) (w:=(-138143)) p1997x0_2 p1997x2_4
private theorem p1997x4_5 : Sum (page 1997) 128 32 50086 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x5_6 : Sum (page 1997) 160 32 16277 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x4_6 : Sum (page 1997) 128 64 66363 := join (a:=128) (n:=32) (m:=32) (z:=50086) (w:=16277) p1997x4_5 p1997x5_6
private theorem p1997x6_7 : Sum (page 1997) 192 32 (-219454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x7_8 : Sum (page 1997) 224 32 242123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x6_8 : Sum (page 1997) 192 64 22669 := join (a:=192) (n:=32) (m:=32) (z:=(-219454)) (w:=242123) p1997x6_7 p1997x7_8
private theorem p1997x4_8 : Sum (page 1997) 128 128 89032 := join (a:=128) (n:=64) (m:=64) (z:=66363) (w:=22669) p1997x4_6 p1997x6_8
private theorem p1997x0_8 : Sum (page 1997) 0 256 40499 := join (a:=0) (n:=128) (m:=128) (z:=(-48533)) (w:=89032) p1997x0_4 p1997x4_8
private theorem p1997x8_9 : Sum (page 1997) 256 32 196543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x9_10 : Sum (page 1997) 288 32 (-348937) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x8_10 : Sum (page 1997) 256 64 (-152394) := join (a:=256) (n:=32) (m:=32) (z:=196543) (w:=(-348937)) p1997x8_9 p1997x9_10
private theorem p1997x10_11 : Sum (page 1997) 320 32 (-112511) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x11_12 : Sum (page 1997) 352 32 209693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x10_12 : Sum (page 1997) 320 64 97182 := join (a:=320) (n:=32) (m:=32) (z:=(-112511)) (w:=209693) p1997x10_11 p1997x11_12
private theorem p1997x8_12 : Sum (page 1997) 256 128 (-55212) := join (a:=256) (n:=64) (m:=64) (z:=(-152394)) (w:=97182) p1997x8_10 p1997x10_12
private theorem p1997x12_13 : Sum (page 1997) 384 32 160327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x13_14 : Sum (page 1997) 416 32 (-4947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x12_14 : Sum (page 1997) 384 64 155380 := join (a:=384) (n:=32) (m:=32) (z:=160327) (w:=(-4947)) p1997x12_13 p1997x13_14
private theorem p1997x14_15 : Sum (page 1997) 448 32 (-111507) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x15_16 : Sum (page 1997) 480 32 (-141951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x16_17 : Sum (page 1997) 512 13 35432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1997x15_17 : Sum (page 1997) 480 45 (-106519) := join (a:=480) (n:=32) (m:=13) (z:=(-141951)) (w:=35432) p1997x15_16 p1997x16_17
private theorem p1997x14_17 : Sum (page 1997) 448 77 (-218026) := join (a:=448) (n:=32) (m:=45) (z:=(-111507)) (w:=(-106519)) p1997x14_15 p1997x15_17
private theorem p1997x12_17 : Sum (page 1997) 384 141 (-62646) := join (a:=384) (n:=64) (m:=77) (z:=155380) (w:=(-218026)) p1997x12_14 p1997x14_17
private theorem p1997x8_17 : Sum (page 1997) 256 269 (-117858) := join (a:=256) (n:=128) (m:=141) (z:=(-55212)) (w:=(-62646)) p1997x8_12 p1997x12_17
private theorem p1997x0_17 : Sum (page 1997) 0 525 (-77359) := join (a:=0) (n:=256) (m:=269) (z:=40499) (w:=(-117858)) p1997x0_8 p1997x8_17
private theorem r1997 : Mixed 1997 1998 := rect_one (certify (K:=931) (blocks:=525) (s:=(-3637)) (t:=(-77359)) (by decide +kernel) s1997x0_5 p1997x0_17 (by decide +kernel))
private theorem g1997 : Mixed 1998 1999 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s1999x0_1 : Sum (candidate 1999) 1 192 (-1077) := checked (by decide +kernel)
private theorem s1999x1_2 : Sum (candidate 1999) 193 192 (-851) := checked (by decide +kernel)
private theorem s1999x0_2 : Sum (candidate 1999) 1 384 (-1928) := join (a:=1) (n:=192) (m:=192) (z:=(-1077)) (w:=(-851)) s1999x0_1 s1999x1_2
private theorem s1999x2_3 : Sum (candidate 1999) 385 192 (-278) := checked (by decide +kernel)
private theorem s1999x3_4 : Sum (candidate 1999) 577 192 10368 := checked (by decide +kernel)
private theorem s1999x4_5 : Sum (candidate 1999) 769 162 (-11750) := checked (by decide +kernel)
private theorem s1999x3_5 : Sum (candidate 1999) 577 354 (-1382) := join (a:=577) (n:=192) (m:=162) (z:=10368) (w:=(-11750)) s1999x3_4 s1999x4_5
private theorem s1999x2_5 : Sum (candidate 1999) 385 546 (-1660) := join (a:=385) (n:=192) (m:=354) (z:=(-278)) (w:=(-1382)) s1999x2_3 s1999x3_5
private theorem s1999x0_5 : Sum (candidate 1999) 1 930 (-3588) := join (a:=1) (n:=384) (m:=546) (z:=(-1928)) (w:=(-1660)) s1999x0_2 s1999x2_5
private theorem p1999x0_1 : Sum (page 1999) 0 32 460850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x1_2 : Sum (page 1999) 32 32 (-371364) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x0_2 : Sum (page 1999) 0 64 89486 := join (a:=0) (n:=32) (m:=32) (z:=460850) (w:=(-371364)) p1999x0_1 p1999x1_2
private theorem p1999x2_3 : Sum (page 1999) 64 32 (-474539) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x3_4 : Sum (page 1999) 96 32 336489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x2_4 : Sum (page 1999) 64 64 (-138050) := join (a:=64) (n:=32) (m:=32) (z:=(-474539)) (w:=336489) p1999x2_3 p1999x3_4
private theorem p1999x0_4 : Sum (page 1999) 0 128 (-48564) := join (a:=0) (n:=64) (m:=64) (z:=89486) (w:=(-138050)) p1999x0_2 p1999x2_4
private theorem p1999x4_5 : Sum (page 1999) 128 32 50026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x5_6 : Sum (page 1999) 160 32 16239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x4_6 : Sum (page 1999) 128 64 66265 := join (a:=128) (n:=32) (m:=32) (z:=50026) (w:=16239) p1999x4_5 p1999x5_6
private theorem p1999x6_7 : Sum (page 1999) 192 32 (-219199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x7_8 : Sum (page 1999) 224 32 241994 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x6_8 : Sum (page 1999) 192 64 22795 := join (a:=192) (n:=32) (m:=32) (z:=(-219199)) (w:=241994) p1999x6_7 p1999x7_8
private theorem p1999x4_8 : Sum (page 1999) 128 128 89060 := join (a:=128) (n:=64) (m:=64) (z:=66265) (w:=22795) p1999x4_6 p1999x6_8
private theorem p1999x0_8 : Sum (page 1999) 0 256 40496 := join (a:=0) (n:=128) (m:=128) (z:=(-48564)) (w:=89060) p1999x0_4 p1999x4_8
private theorem p1999x8_9 : Sum (page 1999) 256 32 196388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x9_10 : Sum (page 1999) 288 32 (-348572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x8_10 : Sum (page 1999) 256 64 (-152184) := join (a:=256) (n:=32) (m:=32) (z:=196388) (w:=(-348572)) p1999x8_9 p1999x9_10
private theorem p1999x10_11 : Sum (page 1999) 320 32 (-112399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x11_12 : Sum (page 1999) 352 32 209476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x10_12 : Sum (page 1999) 320 64 97077 := join (a:=320) (n:=32) (m:=32) (z:=(-112399)) (w:=209476) p1999x10_11 p1999x11_12
private theorem p1999x8_12 : Sum (page 1999) 256 128 (-55107) := join (a:=256) (n:=64) (m:=64) (z:=(-152184)) (w:=97077) p1999x8_10 p1999x10_12
private theorem p1999x12_13 : Sum (page 1999) 384 32 160071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x13_14 : Sum (page 1999) 416 32 (-4987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x12_14 : Sum (page 1999) 384 64 155084 := join (a:=384) (n:=32) (m:=32) (z:=160071) (w:=(-4987)) p1999x12_13 p1999x13_14
private theorem p1999x14_15 : Sum (page 1999) 448 32 (-111399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x15_16 : Sum (page 1999) 480 32 (-141810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x16_17 : Sum (page 1999) 512 13 35415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1999x15_17 : Sum (page 1999) 480 45 (-106395) := join (a:=480) (n:=32) (m:=13) (z:=(-141810)) (w:=35415) p1999x15_16 p1999x16_17
private theorem p1999x14_17 : Sum (page 1999) 448 77 (-217794) := join (a:=448) (n:=32) (m:=45) (z:=(-111399)) (w:=(-106395)) p1999x14_15 p1999x15_17
private theorem p1999x12_17 : Sum (page 1999) 384 141 (-62710) := join (a:=384) (n:=64) (m:=77) (z:=155084) (w:=(-217794)) p1999x12_14 p1999x14_17
private theorem p1999x8_17 : Sum (page 1999) 256 269 (-117817) := join (a:=256) (n:=128) (m:=141) (z:=(-55107)) (w:=(-62710)) p1999x8_12 p1999x12_17
private theorem p1999x0_17 : Sum (page 1999) 0 525 (-77321) := join (a:=0) (n:=256) (m:=269) (z:=40496) (w:=(-117817)) p1999x0_8 p1999x8_17
private theorem r1999 : Mixed 1999 2000 := rect_one (certify (K:=930) (blocks:=525) (s:=(-3588)) (t:=(-77321)) (by decide +kernel) s1999x0_5 p1999x0_17 (by decide +kernel))
private theorem g1999 : Mixed 2000 2003 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s2003x0_1 : Sum (candidate 2003) 1 192 (-920) := checked (by decide +kernel)
private theorem s2003x1_2 : Sum (candidate 2003) 193 192 (-1124) := checked (by decide +kernel)
private theorem s2003x0_2 : Sum (candidate 2003) 1 384 (-2044) := join (a:=1) (n:=192) (m:=192) (z:=(-920)) (w:=(-1124)) s2003x0_1 s2003x1_2
private theorem s2003x2_3 : Sum (candidate 2003) 385 192 (-485) := checked (by decide +kernel)
private theorem s2003x3_4 : Sum (candidate 2003) 577 192 10865 := checked (by decide +kernel)
private theorem s2003x4_5 : Sum (candidate 2003) 769 162 (-12184) := checked (by decide +kernel)
private theorem s2003x3_5 : Sum (candidate 2003) 577 354 (-1319) := join (a:=577) (n:=192) (m:=162) (z:=10865) (w:=(-12184)) s2003x3_4 s2003x4_5
private theorem s2003x2_5 : Sum (candidate 2003) 385 546 (-1804) := join (a:=385) (n:=192) (m:=354) (z:=(-485)) (w:=(-1319)) s2003x2_3 s2003x3_5
private theorem s2003x0_5 : Sum (candidate 2003) 1 930 (-3848) := join (a:=1) (n:=384) (m:=546) (z:=(-2044)) (w:=(-1804)) s2003x0_2 s2003x2_5
private theorem p2003x0_1 : Sum (page 2003) 0 32 459915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x1_2 : Sum (page 2003) 32 32 (-370583) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x0_2 : Sum (page 2003) 0 64 89332 := join (a:=0) (n:=32) (m:=32) (z:=459915) (w:=(-370583)) p2003x0_1 p2003x1_2
private theorem p2003x2_3 : Sum (page 2003) 64 32 (-473449) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x3_4 : Sum (page 2003) 96 32 335857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x2_4 : Sum (page 2003) 64 64 (-137592) := join (a:=64) (n:=32) (m:=32) (z:=(-473449)) (w:=335857) p2003x2_3 p2003x3_4
private theorem p2003x0_4 : Sum (page 2003) 0 128 (-48260) := join (a:=0) (n:=64) (m:=64) (z:=89332) (w:=(-137592)) p2003x0_2 p2003x2_4
private theorem p2003x4_5 : Sum (page 2003) 128 32 49870 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x5_6 : Sum (page 2003) 160 32 16256 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x4_6 : Sum (page 2003) 128 64 66126 := join (a:=128) (n:=32) (m:=32) (z:=49870) (w:=16256) p2003x4_5 p2003x5_6
private theorem p2003x6_7 : Sum (page 2003) 192 32 (-218690) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x7_8 : Sum (page 2003) 224 32 241427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x6_8 : Sum (page 2003) 192 64 22737 := join (a:=192) (n:=32) (m:=32) (z:=(-218690)) (w:=241427) p2003x6_7 p2003x7_8
private theorem p2003x4_8 : Sum (page 2003) 128 128 88863 := join (a:=128) (n:=64) (m:=64) (z:=66126) (w:=22737) p2003x4_6 p2003x6_8
private theorem p2003x0_8 : Sum (page 2003) 0 256 40603 := join (a:=0) (n:=128) (m:=128) (z:=(-48260)) (w:=88863) p2003x0_4 p2003x4_8
private theorem p2003x8_9 : Sum (page 2003) 256 32 195960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x9_10 : Sum (page 2003) 288 32 (-347855) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x8_10 : Sum (page 2003) 256 64 (-151895) := join (a:=256) (n:=32) (m:=32) (z:=195960) (w:=(-347855)) p2003x8_9 p2003x9_10
private theorem p2003x10_11 : Sum (page 2003) 320 32 (-112253) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x11_12 : Sum (page 2003) 352 32 209092 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x10_12 : Sum (page 2003) 320 64 96839 := join (a:=320) (n:=32) (m:=32) (z:=(-112253)) (w:=209092) p2003x10_11 p2003x11_12
private theorem p2003x8_12 : Sum (page 2003) 256 128 (-55056) := join (a:=256) (n:=64) (m:=64) (z:=(-151895)) (w:=96839) p2003x8_10 p2003x10_12
private theorem p2003x12_13 : Sum (page 2003) 384 32 159813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x13_14 : Sum (page 2003) 416 32 (-5009) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x12_14 : Sum (page 2003) 384 64 154804 := join (a:=384) (n:=32) (m:=32) (z:=159813) (w:=(-5009)) p2003x12_13 p2003x13_14
private theorem p2003x14_15 : Sum (page 2003) 448 32 (-111168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x15_16 : Sum (page 2003) 480 32 (-141561) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x16_17 : Sum (page 2003) 512 12 55777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2003x15_17 : Sum (page 2003) 480 44 (-85784) := join (a:=480) (n:=32) (m:=12) (z:=(-141561)) (w:=55777) p2003x15_16 p2003x16_17
private theorem p2003x14_17 : Sum (page 2003) 448 76 (-196952) := join (a:=448) (n:=32) (m:=44) (z:=(-111168)) (w:=(-85784)) p2003x14_15 p2003x15_17
private theorem p2003x12_17 : Sum (page 2003) 384 140 (-42148) := join (a:=384) (n:=64) (m:=76) (z:=154804) (w:=(-196952)) p2003x12_14 p2003x14_17
private theorem p2003x8_17 : Sum (page 2003) 256 268 (-97204) := join (a:=256) (n:=128) (m:=140) (z:=(-55056)) (w:=(-42148)) p2003x8_12 p2003x12_17
private theorem p2003x0_17 : Sum (page 2003) 0 524 (-56601) := join (a:=0) (n:=256) (m:=268) (z:=40603) (w:=(-97204)) p2003x0_8 p2003x8_17
private theorem r2003 : Mixed 2003 2004 := rect_one (certify (K:=930) (blocks:=524) (s:=(-3848)) (t:=(-56601)) (by decide +kernel) s2003x0_5 p2003x0_17 (by decide +kernel))
private theorem g2003 : Mixed 2004 2011 := from_sparse (skip_interval (n:=7) (w:=0x85208048080a04) (by decide +kernel))
private theorem s2011x0_1 : Sum (candidate 2011) 1 192 (-921) := checked (by decide +kernel)
private theorem s2011x1_2 : Sum (candidate 2011) 193 192 (-1520) := checked (by decide +kernel)
private theorem s2011x0_2 : Sum (candidate 2011) 1 384 (-2441) := join (a:=1) (n:=192) (m:=192) (z:=(-921)) (w:=(-1520)) s2011x0_1 s2011x1_2
private theorem s2011x2_3 : Sum (candidate 2011) 385 192 (-416) := checked (by decide +kernel)
private theorem s2011x3_4 : Sum (candidate 2011) 577 192 11508 := checked (by decide +kernel)
private theorem s2011x4_5 : Sum (candidate 2011) 769 160 (-12451) := checked (by decide +kernel)
private theorem s2011x3_5 : Sum (candidate 2011) 577 352 (-943) := join (a:=577) (n:=192) (m:=160) (z:=11508) (w:=(-12451)) s2011x3_4 s2011x4_5
private theorem s2011x2_5 : Sum (candidate 2011) 385 544 (-1359) := join (a:=385) (n:=192) (m:=352) (z:=(-416)) (w:=(-943)) s2011x2_3 s2011x3_5
private theorem s2011x0_5 : Sum (candidate 2011) 1 928 (-3800) := join (a:=1) (n:=384) (m:=544) (z:=(-2441)) (w:=(-1359)) s2011x0_2 s2011x2_5
private theorem p2011x0_1 : Sum (page 2011) 0 32 458115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x1_2 : Sum (page 2011) 32 32 (-369128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x0_2 : Sum (page 2011) 0 64 88987 := join (a:=0) (n:=32) (m:=32) (z:=458115) (w:=(-369128)) p2011x0_1 p2011x1_2
private theorem p2011x2_3 : Sum (page 2011) 64 32 (-471728) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x3_4 : Sum (page 2011) 96 32 334408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x2_4 : Sum (page 2011) 64 64 (-137320) := join (a:=64) (n:=32) (m:=32) (z:=(-471728)) (w:=334408) p2011x2_3 p2011x3_4
private theorem p2011x0_4 : Sum (page 2011) 0 128 (-48333) := join (a:=0) (n:=64) (m:=64) (z:=88987) (w:=(-137320)) p2011x0_2 p2011x2_4
private theorem p2011x4_5 : Sum (page 2011) 128 32 49710 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x5_6 : Sum (page 2011) 160 32 16162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x4_6 : Sum (page 2011) 128 64 65872 := join (a:=128) (n:=32) (m:=32) (z:=49710) (w:=16162) p2011x4_5 p2011x5_6
private theorem p2011x6_7 : Sum (page 2011) 192 32 (-217819) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x7_8 : Sum (page 2011) 224 32 240520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x6_8 : Sum (page 2011) 192 64 22701 := join (a:=192) (n:=32) (m:=32) (z:=(-217819)) (w:=240520) p2011x6_7 p2011x7_8
private theorem p2011x4_8 : Sum (page 2011) 128 128 88573 := join (a:=128) (n:=64) (m:=64) (z:=65872) (w:=22701) p2011x4_6 p2011x6_8
private theorem p2011x0_8 : Sum (page 2011) 0 256 40240 := join (a:=0) (n:=128) (m:=128) (z:=(-48333)) (w:=88573) p2011x0_4 p2011x4_8
private theorem p2011x8_9 : Sum (page 2011) 256 32 195123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x9_10 : Sum (page 2011) 288 32 (-346434) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x8_10 : Sum (page 2011) 256 64 (-151311) := join (a:=256) (n:=32) (m:=32) (z:=195123) (w:=(-346434)) p2011x8_9 p2011x9_10
private theorem p2011x10_11 : Sum (page 2011) 320 32 (-111779) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x11_12 : Sum (page 2011) 352 32 208250 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x10_12 : Sum (page 2011) 320 64 96471 := join (a:=320) (n:=32) (m:=32) (z:=(-111779)) (w:=208250) p2011x10_11 p2011x11_12
private theorem p2011x8_12 : Sum (page 2011) 256 128 (-54840) := join (a:=256) (n:=64) (m:=64) (z:=(-151311)) (w:=96471) p2011x8_10 p2011x10_12
private theorem p2011x12_13 : Sum (page 2011) 384 32 159215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x13_14 : Sum (page 2011) 416 32 (-4929) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x12_14 : Sum (page 2011) 384 64 154286 := join (a:=384) (n:=32) (m:=32) (z:=159215) (w:=(-4929)) p2011x12_13 p2011x13_14
private theorem p2011x14_15 : Sum (page 2011) 448 32 (-110734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x15_16 : Sum (page 2011) 480 32 (-141017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x16_17 : Sum (page 2011) 512 11 62042 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2011x15_17 : Sum (page 2011) 480 43 (-78975) := join (a:=480) (n:=32) (m:=11) (z:=(-141017)) (w:=62042) p2011x15_16 p2011x16_17
private theorem p2011x14_17 : Sum (page 2011) 448 75 (-189709) := join (a:=448) (n:=32) (m:=43) (z:=(-110734)) (w:=(-78975)) p2011x14_15 p2011x15_17
private theorem p2011x12_17 : Sum (page 2011) 384 139 (-35423) := join (a:=384) (n:=64) (m:=75) (z:=154286) (w:=(-189709)) p2011x12_14 p2011x14_17
private theorem p2011x8_17 : Sum (page 2011) 256 267 (-90263) := join (a:=256) (n:=128) (m:=139) (z:=(-54840)) (w:=(-35423)) p2011x8_12 p2011x12_17
private theorem p2011x0_17 : Sum (page 2011) 0 523 (-50023) := join (a:=0) (n:=256) (m:=267) (z:=40240) (w:=(-90263)) p2011x0_8 p2011x8_17
private theorem r2011 : Mixed 2011 2012 := rect_one (certify (K:=928) (blocks:=523) (s:=(-3800)) (t:=(-50023)) (by decide +kernel) s2011x0_5 p2011x0_17 (by decide +kernel))
private theorem g2011 : Mixed 2012 2017 := from_sparse (skip_interval (n:=5) (w:=0x20028080604) (by decide +kernel))
private theorem s2017x0_1 : Sum (candidate 2017) 1 192 (-755) := checked (by decide +kernel)
private theorem s2017x1_2 : Sum (candidate 2017) 193 192 (-1509) := checked (by decide +kernel)
private theorem s2017x0_2 : Sum (candidate 2017) 1 384 (-2264) := join (a:=1) (n:=192) (m:=192) (z:=(-755)) (w:=(-1509)) s2017x0_1 s2017x1_2
private theorem s2017x2_3 : Sum (candidate 2017) 385 192 (-526) := checked (by decide +kernel)
private theorem s2017x3_4 : Sum (candidate 2017) 577 192 11866 := checked (by decide +kernel)
private theorem s2017x4_5 : Sum (candidate 2017) 769 159 (-12851) := checked (by decide +kernel)
private theorem s2017x3_5 : Sum (candidate 2017) 577 351 (-985) := join (a:=577) (n:=192) (m:=159) (z:=11866) (w:=(-12851)) s2017x3_4 s2017x4_5
private theorem s2017x2_5 : Sum (candidate 2017) 385 543 (-1511) := join (a:=385) (n:=192) (m:=351) (z:=(-526)) (w:=(-985)) s2017x2_3 s2017x3_5
private theorem s2017x0_5 : Sum (candidate 2017) 1 927 (-3775) := join (a:=1) (n:=384) (m:=543) (z:=(-2264)) (w:=(-1511)) s2017x0_2 s2017x2_5
private theorem p2017x0_1 : Sum (page 2017) 0 32 456703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x1_2 : Sum (page 2017) 32 32 (-368040) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x0_2 : Sum (page 2017) 0 64 88663 := join (a:=0) (n:=32) (m:=32) (z:=456703) (w:=(-368040)) p2017x0_1 p2017x1_2
private theorem p2017x2_3 : Sum (page 2017) 64 32 (-470275) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x3_4 : Sum (page 2017) 96 32 333563 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x2_4 : Sum (page 2017) 64 64 (-136712) := join (a:=64) (n:=32) (m:=32) (z:=(-470275)) (w:=333563) p2017x2_3 p2017x3_4
private theorem p2017x0_4 : Sum (page 2017) 0 128 (-48049) := join (a:=0) (n:=64) (m:=64) (z:=88663) (w:=(-136712)) p2017x0_2 p2017x2_4
private theorem p2017x4_5 : Sum (page 2017) 128 32 49549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x5_6 : Sum (page 2017) 160 32 16074 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x4_6 : Sum (page 2017) 128 64 65623 := join (a:=128) (n:=32) (m:=32) (z:=49549) (w:=16074) p2017x4_5 p2017x5_6
private theorem p2017x6_7 : Sum (page 2017) 192 32 (-217258) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x7_8 : Sum (page 2017) 224 32 239824 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x6_8 : Sum (page 2017) 192 64 22566 := join (a:=192) (n:=32) (m:=32) (z:=(-217258)) (w:=239824) p2017x6_7 p2017x7_8
private theorem p2017x4_8 : Sum (page 2017) 128 128 88189 := join (a:=128) (n:=64) (m:=64) (z:=65623) (w:=22566) p2017x4_6 p2017x6_8
private theorem p2017x0_8 : Sum (page 2017) 0 256 40140 := join (a:=0) (n:=128) (m:=128) (z:=(-48049)) (w:=88189) p2017x0_4 p2017x4_8
private theorem p2017x8_9 : Sum (page 2017) 256 32 194634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x9_10 : Sum (page 2017) 288 32 (-345496) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x8_10 : Sum (page 2017) 256 64 (-150862) := join (a:=256) (n:=32) (m:=32) (z:=194634) (w:=(-345496)) p2017x8_9 p2017x9_10
private theorem p2017x10_11 : Sum (page 2017) 320 32 (-111408) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x11_12 : Sum (page 2017) 352 32 207557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x10_12 : Sum (page 2017) 320 64 96149 := join (a:=320) (n:=32) (m:=32) (z:=(-111408)) (w:=207557) p2017x10_11 p2017x11_12
private theorem p2017x8_12 : Sum (page 2017) 256 128 (-54713) := join (a:=256) (n:=64) (m:=64) (z:=(-150862)) (w:=96149) p2017x8_10 p2017x10_12
private theorem p2017x12_13 : Sum (page 2017) 384 32 158626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x13_14 : Sum (page 2017) 416 32 (-4930) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x12_14 : Sum (page 2017) 384 64 153696 := join (a:=384) (n:=32) (m:=32) (z:=158626) (w:=(-4930)) p2017x12_13 p2017x13_14
private theorem p2017x14_15 : Sum (page 2017) 448 32 (-110402) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x15_16 : Sum (page 2017) 480 32 (-140617) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x16_17 : Sum (page 2017) 512 10 9994 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2017x15_17 : Sum (page 2017) 480 42 (-130623) := join (a:=480) (n:=32) (m:=10) (z:=(-140617)) (w:=9994) p2017x15_16 p2017x16_17
private theorem p2017x14_17 : Sum (page 2017) 448 74 (-241025) := join (a:=448) (n:=32) (m:=42) (z:=(-110402)) (w:=(-130623)) p2017x14_15 p2017x15_17
private theorem p2017x12_17 : Sum (page 2017) 384 138 (-87329) := join (a:=384) (n:=64) (m:=74) (z:=153696) (w:=(-241025)) p2017x12_14 p2017x14_17
private theorem p2017x8_17 : Sum (page 2017) 256 266 (-142042) := join (a:=256) (n:=128) (m:=138) (z:=(-54713)) (w:=(-87329)) p2017x8_12 p2017x12_17
private theorem p2017x0_17 : Sum (page 2017) 0 522 (-101902) := join (a:=0) (n:=256) (m:=266) (z:=40140) (w:=(-142042)) p2017x0_8 p2017x8_17
private theorem r2017 : Mixed 2017 2018 := rect_one (certify (K:=927) (blocks:=522) (s:=(-3775)) (t:=(-101902)) (by decide +kernel) s2017x0_5 p2017x0_17 (by decide +kernel))
private theorem g2017 : Mixed 2018 2027 := from_sparse (skip_interval (n:=9) (w:=0x20c8200e02158100602) (by decide +kernel))
private theorem h0_1 : Mixed 1663 1664 := r1663
private theorem h1_2 : Mixed 1664 1667 := g1663
private theorem h2_3 : Mixed 1667 1668 := r1667
private theorem h1_3 : Mixed 1664 1668 := mixed_join (b:=1667) h1_2 h2_3
private theorem h0_3 : Mixed 1663 1668 := mixed_join (b:=1664) h0_1 h1_3
private theorem h3_4 : Mixed 1668 1669 := g1667
private theorem h4_5 : Mixed 1669 1670 := r1669
private theorem h5_6 : Mixed 1670 1681 := g1669
private theorem h4_6 : Mixed 1669 1681 := mixed_join (b:=1670) h4_5 h5_6
private theorem h3_6 : Mixed 1668 1681 := mixed_join (b:=1669) h3_4 h4_6
private theorem h0_6 : Mixed 1663 1681 := mixed_join (b:=1668) h0_3 h3_6
private theorem h6_7 : Mixed 1681 1682 := r1681
private theorem h7_8 : Mixed 1682 1693 := g1681
private theorem h8_9 : Mixed 1693 1694 := r1693
private theorem h7_9 : Mixed 1682 1694 := mixed_join (b:=1693) h7_8 h8_9
private theorem h6_9 : Mixed 1681 1694 := mixed_join (b:=1682) h6_7 h7_9
private theorem h9_10 : Mixed 1694 1697 := g1693
private theorem h10_11 : Mixed 1697 1698 := r1697
private theorem h11_12 : Mixed 1698 1699 := g1697
private theorem h10_12 : Mixed 1697 1699 := mixed_join (b:=1698) h10_11 h11_12
private theorem h9_12 : Mixed 1694 1699 := mixed_join (b:=1697) h9_10 h10_12
private theorem h6_12 : Mixed 1681 1699 := mixed_join (b:=1694) h6_9 h9_12
private theorem h0_12 : Mixed 1663 1699 := mixed_join (b:=1681) h0_6 h6_12
private theorem h12_13 : Mixed 1699 1700 := r1699
private theorem h13_14 : Mixed 1700 1709 := g1699
private theorem h14_15 : Mixed 1709 1710 := r1709
private theorem h13_15 : Mixed 1700 1710 := mixed_join (b:=1709) h13_14 h14_15
private theorem h12_15 : Mixed 1699 1710 := mixed_join (b:=1700) h12_13 h13_15
private theorem h15_16 : Mixed 1710 1721 := g1709
private theorem h16_17 : Mixed 1721 1722 := r1721
private theorem h17_18 : Mixed 1722 1723 := g1721
private theorem h16_18 : Mixed 1721 1723 := mixed_join (b:=1722) h16_17 h17_18
private theorem h15_18 : Mixed 1710 1723 := mixed_join (b:=1721) h15_16 h16_18
private theorem h12_18 : Mixed 1699 1723 := mixed_join (b:=1710) h12_15 h15_18
private theorem h18_19 : Mixed 1723 1724 := r1723
private theorem h19_20 : Mixed 1724 1733 := g1723
private theorem h20_21 : Mixed 1733 1734 := r1733
private theorem h19_21 : Mixed 1724 1734 := mixed_join (b:=1733) h19_20 h20_21
private theorem h18_21 : Mixed 1723 1734 := mixed_join (b:=1724) h18_19 h19_21
private theorem h21_22 : Mixed 1734 1741 := g1733
private theorem h22_23 : Mixed 1741 1742 := r1741
private theorem h23_24 : Mixed 1742 1747 := g1741
private theorem h22_24 : Mixed 1741 1747 := mixed_join (b:=1742) h22_23 h23_24
private theorem h21_24 : Mixed 1734 1747 := mixed_join (b:=1741) h21_22 h22_24
private theorem h18_24 : Mixed 1723 1747 := mixed_join (b:=1734) h18_21 h21_24
private theorem h12_24 : Mixed 1699 1747 := mixed_join (b:=1723) h12_18 h18_24
private theorem h0_24 : Mixed 1663 1747 := mixed_join (b:=1699) h0_12 h12_24
private theorem h24_25 : Mixed 1747 1748 := r1747
private theorem h25_26 : Mixed 1748 1753 := g1747
private theorem h26_27 : Mixed 1753 1754 := r1753
private theorem h25_27 : Mixed 1748 1754 := mixed_join (b:=1753) h25_26 h26_27
private theorem h24_27 : Mixed 1747 1754 := mixed_join (b:=1748) h24_25 h25_27
private theorem h27_28 : Mixed 1754 1759 := g1753
private theorem h28_29 : Mixed 1759 1760 := r1759
private theorem h29_30 : Mixed 1760 1777 := g1759
private theorem h28_30 : Mixed 1759 1777 := mixed_join (b:=1760) h28_29 h29_30
private theorem h27_30 : Mixed 1754 1777 := mixed_join (b:=1759) h27_28 h28_30
private theorem h24_30 : Mixed 1747 1777 := mixed_join (b:=1754) h24_27 h27_30
private theorem h30_31 : Mixed 1777 1778 := r1777
private theorem h31_32 : Mixed 1778 1783 := g1777
private theorem h32_33 : Mixed 1783 1784 := r1783
private theorem h31_33 : Mixed 1778 1784 := mixed_join (b:=1783) h31_32 h32_33
private theorem h30_33 : Mixed 1777 1784 := mixed_join (b:=1778) h30_31 h31_33
private theorem h33_34 : Mixed 1784 1787 := g1783
private theorem h34_35 : Mixed 1787 1788 := r1787
private theorem h35_36 : Mixed 1788 1789 := g1787
private theorem h34_36 : Mixed 1787 1789 := mixed_join (b:=1788) h34_35 h35_36
private theorem h33_36 : Mixed 1784 1789 := mixed_join (b:=1787) h33_34 h34_36
private theorem h30_36 : Mixed 1777 1789 := mixed_join (b:=1784) h30_33 h33_36
private theorem h24_36 : Mixed 1747 1789 := mixed_join (b:=1777) h24_30 h30_36
private theorem h36_37 : Mixed 1789 1790 := r1789
private theorem h37_38 : Mixed 1790 1801 := g1789
private theorem h38_39 : Mixed 1801 1802 := r1801
private theorem h37_39 : Mixed 1790 1802 := mixed_join (b:=1801) h37_38 h38_39
private theorem h36_39 : Mixed 1789 1802 := mixed_join (b:=1790) h36_37 h37_39
private theorem h39_40 : Mixed 1802 1811 := g1801
private theorem h40_41 : Mixed 1811 1812 := r1811
private theorem h41_42 : Mixed 1812 1823 := g1811
private theorem h40_42 : Mixed 1811 1823 := mixed_join (b:=1812) h40_41 h41_42
private theorem h39_42 : Mixed 1802 1823 := mixed_join (b:=1811) h39_40 h40_42
private theorem h36_42 : Mixed 1789 1823 := mixed_join (b:=1802) h36_39 h39_42
private theorem h42_43 : Mixed 1823 1824 := r1823
private theorem h43_44 : Mixed 1824 1831 := g1823
private theorem h44_45 : Mixed 1831 1832 := r1831
private theorem h43_45 : Mixed 1824 1832 := mixed_join (b:=1831) h43_44 h44_45
private theorem h42_45 : Mixed 1823 1832 := mixed_join (b:=1824) h42_43 h43_45
private theorem h45_46 : Mixed 1832 1847 := g1831
private theorem h46_47 : Mixed 1847 1848 := r1847
private theorem h47_48 : Mixed 1848 1849 := g1847
private theorem h46_48 : Mixed 1847 1849 := mixed_join (b:=1848) h46_47 h47_48
private theorem h45_48 : Mixed 1832 1849 := mixed_join (b:=1847) h45_46 h46_48
private theorem h42_48 : Mixed 1823 1849 := mixed_join (b:=1832) h42_45 h45_48
private theorem h36_48 : Mixed 1789 1849 := mixed_join (b:=1823) h36_42 h42_48
private theorem h24_48 : Mixed 1747 1849 := mixed_join (b:=1789) h24_36 h36_48
private theorem h0_48 : Mixed 1663 1849 := mixed_join (b:=1747) h0_24 h24_48
private theorem h48_49 : Mixed 1849 1850 := r1849
private theorem h49_50 : Mixed 1850 1861 := g1849
private theorem h50_51 : Mixed 1861 1862 := r1861
private theorem h49_51 : Mixed 1850 1862 := mixed_join (b:=1861) h49_50 h50_51
private theorem h48_51 : Mixed 1849 1862 := mixed_join (b:=1850) h48_49 h49_51
private theorem h51_52 : Mixed 1862 1867 := g1861
private theorem h52_53 : Mixed 1867 1868 := r1867
private theorem h53_54 : Mixed 1868 1871 := g1867
private theorem h52_54 : Mixed 1867 1871 := mixed_join (b:=1868) h52_53 h53_54
private theorem h51_54 : Mixed 1862 1871 := mixed_join (b:=1867) h51_52 h52_54
private theorem h48_54 : Mixed 1849 1871 := mixed_join (b:=1862) h48_51 h51_54
private theorem h54_55 : Mixed 1871 1872 := r1871
private theorem h55_56 : Mixed 1872 1873 := g1871
private theorem h56_57 : Mixed 1873 1874 := r1873
private theorem h55_57 : Mixed 1872 1874 := mixed_join (b:=1873) h55_56 h56_57
private theorem h54_57 : Mixed 1871 1874 := mixed_join (b:=1872) h54_55 h55_57
private theorem h57_58 : Mixed 1874 1877 := g1873
private theorem h58_59 : Mixed 1877 1878 := r1877
private theorem h59_60 : Mixed 1878 1879 := g1877
private theorem h58_60 : Mixed 1877 1879 := mixed_join (b:=1878) h58_59 h59_60
private theorem h57_60 : Mixed 1874 1879 := mixed_join (b:=1877) h57_58 h58_60
private theorem h54_60 : Mixed 1871 1879 := mixed_join (b:=1874) h54_57 h57_60
private theorem h48_60 : Mixed 1849 1879 := mixed_join (b:=1871) h48_54 h54_60
private theorem h60_61 : Mixed 1879 1880 := r1879
private theorem h61_62 : Mixed 1880 1889 := g1879
private theorem h62_63 : Mixed 1889 1890 := r1889
private theorem h61_63 : Mixed 1880 1890 := mixed_join (b:=1889) h61_62 h62_63
private theorem h60_63 : Mixed 1879 1890 := mixed_join (b:=1880) h60_61 h61_63
private theorem h63_64 : Mixed 1890 1901 := g1889
private theorem h64_65 : Mixed 1901 1902 := r1901
private theorem h65_66 : Mixed 1902 1907 := g1901
private theorem h64_66 : Mixed 1901 1907 := mixed_join (b:=1902) h64_65 h65_66
private theorem h63_66 : Mixed 1890 1907 := mixed_join (b:=1901) h63_64 h64_66
private theorem h60_66 : Mixed 1879 1907 := mixed_join (b:=1890) h60_63 h63_66
private theorem h66_67 : Mixed 1907 1908 := r1907
private theorem h67_68 : Mixed 1908 1913 := g1907
private theorem h68_69 : Mixed 1913 1914 := r1913
private theorem h67_69 : Mixed 1908 1914 := mixed_join (b:=1913) h67_68 h68_69
private theorem h66_69 : Mixed 1907 1914 := mixed_join (b:=1908) h66_67 h67_69
private theorem h69_70 : Mixed 1914 1931 := g1913
private theorem h70_71 : Mixed 1931 1932 := r1931
private theorem h71_72 : Mixed 1932 1933 := g1931
private theorem h70_72 : Mixed 1931 1933 := mixed_join (b:=1932) h70_71 h71_72
private theorem h69_72 : Mixed 1914 1933 := mixed_join (b:=1931) h69_70 h70_72
private theorem h66_72 : Mixed 1907 1933 := mixed_join (b:=1914) h66_69 h69_72
private theorem h60_72 : Mixed 1879 1933 := mixed_join (b:=1907) h60_66 h66_72
private theorem h48_72 : Mixed 1849 1933 := mixed_join (b:=1879) h48_60 h60_72
private theorem h72_73 : Mixed 1933 1934 := r1933
private theorem h73_74 : Mixed 1934 1949 := g1933
private theorem h74_75 : Mixed 1949 1950 := r1949
private theorem h73_75 : Mixed 1934 1950 := mixed_join (b:=1949) h73_74 h74_75
private theorem h72_75 : Mixed 1933 1950 := mixed_join (b:=1934) h72_73 h73_75
private theorem h75_76 : Mixed 1950 1951 := g1949
private theorem h76_77 : Mixed 1951 1952 := r1951
private theorem h77_78 : Mixed 1952 1973 := g1951
private theorem h76_78 : Mixed 1951 1973 := mixed_join (b:=1952) h76_77 h77_78
private theorem h75_78 : Mixed 1950 1973 := mixed_join (b:=1951) h75_76 h76_78
private theorem h72_78 : Mixed 1933 1973 := mixed_join (b:=1950) h72_75 h75_78
private theorem h78_79 : Mixed 1973 1974 := r1973
private theorem h79_80 : Mixed 1974 1979 := g1973
private theorem h80_81 : Mixed 1979 1980 := r1979
private theorem h79_81 : Mixed 1974 1980 := mixed_join (b:=1979) h79_80 h80_81
private theorem h78_81 : Mixed 1973 1980 := mixed_join (b:=1974) h78_79 h79_81
private theorem h81_82 : Mixed 1980 1987 := g1979
private theorem h82_83 : Mixed 1987 1988 := r1987
private theorem h83_84 : Mixed 1988 1993 := g1987
private theorem h82_84 : Mixed 1987 1993 := mixed_join (b:=1988) h82_83 h83_84
private theorem h81_84 : Mixed 1980 1993 := mixed_join (b:=1987) h81_82 h82_84
private theorem h78_84 : Mixed 1973 1993 := mixed_join (b:=1980) h78_81 h81_84
private theorem h72_84 : Mixed 1933 1993 := mixed_join (b:=1973) h72_78 h78_84
private theorem h84_85 : Mixed 1993 1994 := r1993
private theorem h85_86 : Mixed 1994 1997 := g1993
private theorem h86_87 : Mixed 1997 1998 := r1997
private theorem h85_87 : Mixed 1994 1998 := mixed_join (b:=1997) h85_86 h86_87
private theorem h84_87 : Mixed 1993 1998 := mixed_join (b:=1994) h84_85 h85_87
private theorem h87_88 : Mixed 1998 1999 := g1997
private theorem h88_89 : Mixed 1999 2000 := r1999
private theorem h89_90 : Mixed 2000 2003 := g1999
private theorem h88_90 : Mixed 1999 2003 := mixed_join (b:=2000) h88_89 h89_90
private theorem h87_90 : Mixed 1998 2003 := mixed_join (b:=1999) h87_88 h88_90
private theorem h84_90 : Mixed 1993 2003 := mixed_join (b:=1998) h84_87 h87_90
private theorem h90_91 : Mixed 2003 2004 := r2003
private theorem h91_92 : Mixed 2004 2011 := g2003
private theorem h92_93 : Mixed 2011 2012 := r2011
private theorem h91_93 : Mixed 2004 2012 := mixed_join (b:=2011) h91_92 h92_93
private theorem h90_93 : Mixed 2003 2012 := mixed_join (b:=2004) h90_91 h91_93
private theorem h93_94 : Mixed 2012 2017 := g2011
private theorem h94_95 : Mixed 2017 2018 := r2017
private theorem h95_96 : Mixed 2018 2027 := g2017
private theorem h94_96 : Mixed 2017 2027 := mixed_join (b:=2018) h94_95 h95_96
private theorem h93_96 : Mixed 2012 2027 := mixed_join (b:=2017) h93_94 h94_96
private theorem h90_96 : Mixed 2003 2027 := mixed_join (b:=2012) h90_93 h93_96
private theorem h84_96 : Mixed 1993 2027 := mixed_join (b:=2003) h84_90 h90_96
private theorem h72_96 : Mixed 1933 2027 := mixed_join (b:=1993) h72_84 h84_96
private theorem h48_96 : Mixed 1849 2027 := mixed_join (b:=1933) h48_72 h72_96
private theorem h0_96 : Mixed 1663 2027 := mixed_join (b:=1849) h0_48 h48_96
public theorem rows : Mixed 1663 2027 := h0_96
end ButheNumeric.Rect.RectGroup006
