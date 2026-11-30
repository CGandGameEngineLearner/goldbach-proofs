module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup001
private theorem s151x0_1 : Sum (candidate 151) 1 192 24753 := checked (by decide +kernel)
private theorem s151x1_2 : Sum (candidate 151) 193 192 (-44463) := checked (by decide +kernel)
private theorem s151x0_2 : Sum (candidate 151) 1 384 (-19710) := join (a:=1) (n:=192) (m:=192) (z:=24753) (w:=(-44463)) s151x0_1 s151x1_2
private theorem s151x2_3 : Sum (candidate 151) 385 192 (-10940) := checked (by decide +kernel)
private theorem s151x3_4 : Sum (candidate 151) 577 192 30474 := checked (by decide +kernel)
private theorem s151x2_4 : Sum (candidate 151) 385 384 19534 := join (a:=385) (n:=192) (m:=192) (z:=(-10940)) (w:=30474) s151x2_3 s151x3_4
private theorem s151x0_4 : Sum (candidate 151) 1 768 (-176) := join (a:=1) (n:=384) (m:=384) (z:=(-19710)) (w:=19534) s151x0_2 s151x2_4
private theorem s151x4_5 : Sum (candidate 151) 769 192 (-44167) := checked (by decide +kernel)
private theorem s151x5_6 : Sum (candidate 151) 961 192 84723 := checked (by decide +kernel)
private theorem s151x4_6 : Sum (candidate 151) 769 384 40556 := join (a:=769) (n:=192) (m:=192) (z:=(-44167)) (w:=84723) s151x4_5 s151x5_6
private theorem s151x6_7 : Sum (candidate 151) 1153 192 (-82117) := checked (by decide +kernel)
private theorem s151x7_8 : Sum (candidate 151) 1345 192 33153 := checked (by decide +kernel)
private theorem s151x6_8 : Sum (candidate 151) 1153 384 (-48964) := join (a:=1153) (n:=192) (m:=192) (z:=(-82117)) (w:=33153) s151x6_7 s151x7_8
private theorem s151x4_8 : Sum (candidate 151) 769 768 (-8408) := join (a:=769) (n:=384) (m:=384) (z:=40556) (w:=(-48964)) s151x4_6 s151x6_8
private theorem s151x0_8 : Sum (candidate 151) 1 1536 (-8584) := join (a:=1) (n:=768) (m:=768) (z:=(-176)) (w:=(-8408)) s151x0_4 s151x4_8
private theorem s151x8_9 : Sum (candidate 151) 1537 192 34417 := checked (by decide +kernel)
private theorem s151x9_10 : Sum (candidate 151) 1729 192 (-1098) := checked (by decide +kernel)
private theorem s151x8_10 : Sum (candidate 151) 1537 384 33319 := join (a:=1537) (n:=192) (m:=192) (z:=34417) (w:=(-1098)) s151x8_9 s151x9_10
private theorem s151x10_11 : Sum (candidate 151) 1921 192 (-76995) := checked (by decide +kernel)
private theorem s151x11_12 : Sum (candidate 151) 2113 192 21564 := checked (by decide +kernel)
private theorem s151x10_12 : Sum (candidate 151) 1921 384 (-55431) := join (a:=1921) (n:=192) (m:=192) (z:=(-76995)) (w:=21564) s151x10_11 s151x11_12
private theorem s151x8_12 : Sum (candidate 151) 1537 768 (-22112) := join (a:=1537) (n:=384) (m:=384) (z:=33319) (w:=(-55431)) s151x8_10 s151x10_12
private theorem s151x12_13 : Sum (candidate 151) 2305 192 6190 := checked (by decide +kernel)
private theorem s151x13_14 : Sum (candidate 151) 2497 192 54118 := checked (by decide +kernel)
private theorem s151x12_14 : Sum (candidate 151) 2305 384 60308 := join (a:=2305) (n:=192) (m:=192) (z:=6190) (w:=54118) s151x12_13 s151x13_14
private theorem s151x14_15 : Sum (candidate 151) 2689 192 33758 := checked (by decide +kernel)
private theorem s151x15_16 : Sum (candidate 151) 2881 192 (-44836) := checked (by decide +kernel)
private theorem s151x16_17 : Sum (candidate 151) 3073 192 (-69320) := checked (by decide +kernel)
private theorem s151x15_17 : Sum (candidate 151) 2881 384 (-114156) := join (a:=2881) (n:=192) (m:=192) (z:=(-44836)) (w:=(-69320)) s151x15_16 s151x16_17
private theorem s151x14_17 : Sum (candidate 151) 2689 576 (-80398) := join (a:=2689) (n:=192) (m:=384) (z:=33758) (w:=(-114156)) s151x14_15 s151x15_17
private theorem s151x12_17 : Sum (candidate 151) 2305 960 (-20090) := join (a:=2305) (n:=384) (m:=576) (z:=60308) (w:=(-80398)) s151x12_14 s151x14_17
private theorem s151x8_17 : Sum (candidate 151) 1537 1728 (-42202) := join (a:=1537) (n:=768) (m:=960) (z:=(-22112)) (w:=(-20090)) s151x8_12 s151x12_17
private theorem s151x0_17 : Sum (candidate 151) 1 3264 (-50786) := join (a:=1) (n:=1536) (m:=1728) (z:=(-8584)) (w:=(-42202)) s151x0_8 s151x8_17
private theorem s151x17_18 : Sum (candidate 151) 3265 192 (-47496) := checked (by decide +kernel)
private theorem s151x18_19 : Sum (candidate 151) 3457 192 36498 := checked (by decide +kernel)
private theorem s151x17_19 : Sum (candidate 151) 3265 384 (-10998) := join (a:=3265) (n:=192) (m:=192) (z:=(-47496)) (w:=36498) s151x17_18 s151x18_19
private theorem s151x19_20 : Sum (candidate 151) 3649 192 73884 := checked (by decide +kernel)
private theorem s151x20_21 : Sum (candidate 151) 3841 192 28231 := checked (by decide +kernel)
private theorem s151x19_21 : Sum (candidate 151) 3649 384 102115 := join (a:=3649) (n:=192) (m:=192) (z:=73884) (w:=28231) s151x19_20 s151x20_21
private theorem s151x17_21 : Sum (candidate 151) 3265 768 91117 := join (a:=3265) (n:=384) (m:=384) (z:=(-10998)) (w:=102115) s151x17_19 s151x19_21
private theorem s151x21_22 : Sum (candidate 151) 4033 192 23580 := checked (by decide +kernel)
private theorem s151x22_23 : Sum (candidate 151) 4225 192 (-37234) := checked (by decide +kernel)
private theorem s151x21_23 : Sum (candidate 151) 4033 384 (-13654) := join (a:=4033) (n:=192) (m:=192) (z:=23580) (w:=(-37234)) s151x21_22 s151x22_23
private theorem s151x23_24 : Sum (candidate 151) 4417 192 (-20916) := checked (by decide +kernel)
private theorem s151x24_25 : Sum (candidate 151) 4609 192 (-15997) := checked (by decide +kernel)
private theorem s151x25_26 : Sum (candidate 151) 4801 192 (-6820) := checked (by decide +kernel)
private theorem s151x24_26 : Sum (candidate 151) 4609 384 (-22817) := join (a:=4609) (n:=192) (m:=192) (z:=(-15997)) (w:=(-6820)) s151x24_25 s151x25_26
private theorem s151x23_26 : Sum (candidate 151) 4417 576 (-43733) := join (a:=4417) (n:=192) (m:=384) (z:=(-20916)) (w:=(-22817)) s151x23_24 s151x24_26
private theorem s151x21_26 : Sum (candidate 151) 4033 960 (-57387) := join (a:=4033) (n:=384) (m:=576) (z:=(-13654)) (w:=(-43733)) s151x21_23 s151x23_26
private theorem s151x17_26 : Sum (candidate 151) 3265 1728 33730 := join (a:=3265) (n:=768) (m:=960) (z:=91117) (w:=(-57387)) s151x17_21 s151x21_26
private theorem s151x26_27 : Sum (candidate 151) 4993 192 (-25295) := checked (by decide +kernel)
private theorem s151x27_28 : Sum (candidate 151) 5185 192 (-11852) := checked (by decide +kernel)
private theorem s151x26_28 : Sum (candidate 151) 4993 384 (-37147) := join (a:=4993) (n:=192) (m:=192) (z:=(-25295)) (w:=(-11852)) s151x26_27 s151x27_28
private theorem s151x28_29 : Sum (candidate 151) 5377 192 (-18273) := checked (by decide +kernel)
private theorem s151x29_30 : Sum (candidate 151) 5569 192 (-4945) := checked (by decide +kernel)
private theorem s151x28_30 : Sum (candidate 151) 5377 384 (-23218) := join (a:=5377) (n:=192) (m:=192) (z:=(-18273)) (w:=(-4945)) s151x28_29 s151x29_30
private theorem s151x26_30 : Sum (candidate 151) 4993 768 (-60365) := join (a:=4993) (n:=384) (m:=384) (z:=(-37147)) (w:=(-23218)) s151x26_28 s151x28_30
private theorem s151x30_31 : Sum (candidate 151) 5761 192 3174 := checked (by decide +kernel)
private theorem s151x31_32 : Sum (candidate 151) 5953 192 39966 := checked (by decide +kernel)
private theorem s151x30_32 : Sum (candidate 151) 5761 384 43140 := join (a:=5761) (n:=192) (m:=192) (z:=3174) (w:=39966) s151x30_31 s151x31_32
private theorem s151x32_33 : Sum (candidate 151) 6145 192 66379 := checked (by decide +kernel)
private theorem s151x33_34 : Sum (candidate 151) 6337 192 26687 := checked (by decide +kernel)
private theorem s151x34_35 : Sum (candidate 151) 6529 98 17350 := checked (by decide +kernel)
private theorem s151x33_35 : Sum (candidate 151) 6337 290 44037 := join (a:=6337) (n:=192) (m:=98) (z:=26687) (w:=17350) s151x33_34 s151x34_35
private theorem s151x32_35 : Sum (candidate 151) 6145 482 110416 := join (a:=6145) (n:=192) (m:=290) (z:=66379) (w:=44037) s151x32_33 s151x33_35
private theorem s151x30_35 : Sum (candidate 151) 5761 866 153556 := join (a:=5761) (n:=384) (m:=482) (z:=43140) (w:=110416) s151x30_32 s151x32_35
private theorem s151x26_35 : Sum (candidate 151) 4993 1634 93191 := join (a:=4993) (n:=768) (m:=866) (z:=(-60365)) (w:=153556) s151x26_30 s151x30_35
private theorem s151x17_35 : Sum (candidate 151) 3265 3362 126921 := join (a:=3265) (n:=1728) (m:=1634) (z:=33730) (w:=93191) s151x17_26 s151x26_35
private theorem s151x0_35 : Sum (candidate 151) 1 6626 76135 := join (a:=1) (n:=3264) (m:=3362) (z:=(-50786)) (w:=126921) s151x0_17 s151x17_35
private theorem p151x0_1 : Sum (page 151) 0 32 6100852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x1_2 : Sum (page 151) 32 32 (-4916209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x2_3 : Sum (page 151) 64 32 (-6282154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x1_3 : Sum (page 151) 32 64 (-11198363) := join (a:=32) (n:=32) (m:=32) (z:=(-4916209)) (w:=(-6282154)) p151x1_2 p151x2_3
private theorem p151x0_3 : Sum (page 151) 0 96 (-5097511) := join (a:=0) (n:=32) (m:=64) (z:=6100852) (w:=(-11198363)) p151x0_1 p151x1_3
private theorem p151x3_4 : Sum (page 151) 96 32 4455631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x4_5 : Sum (page 151) 128 32 662079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x3_5 : Sum (page 151) 96 64 5117710 := join (a:=96) (n:=32) (m:=32) (z:=4455631) (w:=662079) p151x3_4 p151x4_5
private theorem p151x5_6 : Sum (page 151) 160 32 214560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x6_7 : Sum (page 151) 192 32 (-2902363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x5_7 : Sum (page 151) 160 64 (-2687803) := join (a:=160) (n:=32) (m:=32) (z:=214560) (w:=(-2902363)) p151x5_6 p151x6_7
private theorem p151x3_7 : Sum (page 151) 96 128 2429907 := join (a:=96) (n:=64) (m:=64) (z:=5117710) (w:=(-2687803)) p151x3_5 p151x5_7
private theorem p151x0_7 : Sum (page 151) 0 224 (-2667604) := join (a:=0) (n:=96) (m:=128) (z:=(-5097511)) (w:=2429907) p151x0_3 p151x3_7
private theorem p151x7_8 : Sum (page 151) 224 32 3203705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x8_9 : Sum (page 151) 256 32 2600046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x7_9 : Sum (page 151) 224 64 5803751 := join (a:=224) (n:=32) (m:=32) (z:=3203705) (w:=2600046) p151x7_8 p151x8_9
private theorem p151x9_10 : Sum (page 151) 288 32 (-4615600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x10_11 : Sum (page 151) 320 32 (-1488876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x9_11 : Sum (page 151) 288 64 (-6104476) := join (a:=288) (n:=32) (m:=32) (z:=(-4615600)) (w:=(-1488876)) p151x9_10 p151x10_11
private theorem p151x7_11 : Sum (page 151) 224 128 (-300725) := join (a:=224) (n:=64) (m:=64) (z:=5803751) (w:=(-6104476)) p151x7_9 p151x9_11
private theorem p151x11_12 : Sum (page 151) 352 32 2774059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x12_13 : Sum (page 151) 384 32 2120756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x11_13 : Sum (page 151) 352 64 4894815 := join (a:=352) (n:=32) (m:=32) (z:=2774059) (w:=2120756) p151x11_12 p151x12_13
private theorem p151x13_14 : Sum (page 151) 416 32 (-65931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x14_15 : Sum (page 151) 448 32 (-1474957) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x13_15 : Sum (page 151) 416 64 (-1540888) := join (a:=416) (n:=32) (m:=32) (z:=(-65931)) (w:=(-1474957)) p151x13_14 p151x14_15
private theorem p151x11_15 : Sum (page 151) 352 128 3353927 := join (a:=352) (n:=64) (m:=64) (z:=4894815) (w:=(-1540888)) p151x11_13 p151x13_15
private theorem p151x7_15 : Sum (page 151) 224 256 3053202 := join (a:=224) (n:=128) (m:=128) (z:=(-300725)) (w:=3353927) p151x7_11 p151x11_15
private theorem p151x0_15 : Sum (page 151) 0 480 385598 := join (a:=0) (n:=224) (m:=256) (z:=(-2667604)) (w:=3053202) p151x0_7 p151x7_15
private theorem p151x15_16 : Sum (page 151) 480 32 (-1878817) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x16_17 : Sum (page 151) 512 32 1605878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x15_17 : Sum (page 151) 480 64 (-272939) := join (a:=480) (n:=32) (m:=32) (z:=(-1878817)) (w:=1605878) p151x15_16 p151x16_17
private theorem p151x17_18 : Sum (page 151) 544 32 (-1925778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x18_19 : Sum (page 151) 576 32 (-37893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x17_19 : Sum (page 151) 544 64 (-1963671) := join (a:=544) (n:=32) (m:=32) (z:=(-1925778)) (w:=(-37893)) p151x17_18 p151x18_19
private theorem p151x15_19 : Sum (page 151) 480 128 (-2236610) := join (a:=480) (n:=64) (m:=64) (z:=(-272939)) (w:=(-1963671)) p151x15_17 p151x17_19
private theorem p151x19_20 : Sum (page 151) 608 32 3218183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x20_21 : Sum (page 151) 640 32 281099 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x19_21 : Sum (page 151) 608 64 3499282 := join (a:=608) (n:=32) (m:=32) (z:=3218183) (w:=281099) p151x19_20 p151x20_21
private theorem p151x21_22 : Sum (page 151) 672 32 (-401293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x22_23 : Sum (page 151) 704 32 (-216589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x21_23 : Sum (page 151) 672 64 (-617882) := join (a:=672) (n:=32) (m:=32) (z:=(-401293)) (w:=(-216589)) p151x21_22 p151x22_23
private theorem p151x19_23 : Sum (page 151) 608 128 2881400 := join (a:=608) (n:=64) (m:=64) (z:=3499282) (w:=(-617882)) p151x19_21 p151x21_23
private theorem p151x15_23 : Sum (page 151) 480 256 644790 := join (a:=480) (n:=128) (m:=128) (z:=(-2236610)) (w:=2881400) p151x15_19 p151x19_23
private theorem p151x23_24 : Sum (page 151) 736 32 (-660913) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x24_25 : Sum (page 151) 768 32 (-937962) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x23_25 : Sum (page 151) 736 64 (-1598875) := join (a:=736) (n:=32) (m:=32) (z:=(-660913)) (w:=(-937962)) p151x23_24 p151x24_25
private theorem p151x25_26 : Sum (page 151) 800 32 (-673267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x26_27 : Sum (page 151) 832 32 370220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x25_27 : Sum (page 151) 800 64 (-303047) := join (a:=800) (n:=32) (m:=32) (z:=(-673267)) (w:=370220) p151x25_26 p151x26_27
private theorem p151x23_27 : Sum (page 151) 736 128 (-1901922) := join (a:=736) (n:=64) (m:=64) (z:=(-1598875)) (w:=(-303047)) p151x23_25 p151x25_27
private theorem p151x27_28 : Sum (page 151) 864 32 (-562345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x28_29 : Sum (page 151) 896 32 419355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x27_29 : Sum (page 151) 864 64 (-142990) := join (a:=864) (n:=32) (m:=32) (z:=(-562345)) (w:=419355) p151x27_28 p151x28_29
private theorem p151x29_30 : Sum (page 151) 928 32 1937648 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x30_31 : Sum (page 151) 960 16 511470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p151x29_31 : Sum (page 151) 928 48 2449118 := join (a:=928) (n:=32) (m:=16) (z:=1937648) (w:=511470) p151x29_30 p151x30_31
private theorem p151x27_31 : Sum (page 151) 864 112 2306128 := join (a:=864) (n:=64) (m:=48) (z:=(-142990)) (w:=2449118) p151x27_29 p151x29_31
private theorem p151x23_31 : Sum (page 151) 736 240 404206 := join (a:=736) (n:=128) (m:=112) (z:=(-1901922)) (w:=2306128) p151x23_27 p151x27_31
private theorem p151x15_31 : Sum (page 151) 480 496 1048996 := join (a:=480) (n:=256) (m:=240) (z:=644790) (w:=404206) p151x15_23 p151x23_31
private theorem p151x0_31 : Sum (page 151) 0 976 1434594 := join (a:=0) (n:=480) (m:=496) (z:=385598) (w:=1048996) p151x0_15 p151x15_31
private theorem r151 : Mixed 151 152 := rect_one (certify (K:=6626) (blocks:=976) (s:=76135) (t:=1434594) (by decide +kernel) s151x0_35 p151x0_31 (by decide +kernel))
private theorem g151 : Mixed 152 157 := from_sparse (skip_interval (n:=5) (w:=0x4028081208) (by decide +kernel))
private theorem s157x0_1 : Sum (candidate 157) 1 192 16423 := checked (by decide +kernel)
private theorem s157x1_2 : Sum (candidate 157) 193 192 (-34353) := checked (by decide +kernel)
private theorem s157x0_2 : Sum (candidate 157) 1 384 (-17930) := join (a:=1) (n:=192) (m:=192) (z:=16423) (w:=(-34353)) s157x0_1 s157x1_2
private theorem s157x2_3 : Sum (candidate 157) 385 192 (-13127) := checked (by decide +kernel)
private theorem s157x3_4 : Sum (candidate 157) 577 192 32243 := checked (by decide +kernel)
private theorem s157x2_4 : Sum (candidate 157) 385 384 19116 := join (a:=385) (n:=192) (m:=192) (z:=(-13127)) (w:=32243) s157x2_3 s157x3_4
private theorem s157x0_4 : Sum (candidate 157) 1 768 1186 := join (a:=1) (n:=384) (m:=384) (z:=(-17930)) (w:=19116) s157x0_2 s157x2_4
private theorem s157x4_5 : Sum (candidate 157) 769 192 (-26170) := checked (by decide +kernel)
private theorem s157x5_6 : Sum (candidate 157) 961 192 66584 := checked (by decide +kernel)
private theorem s157x4_6 : Sum (candidate 157) 769 384 40414 := join (a:=769) (n:=192) (m:=192) (z:=(-26170)) (w:=66584) s157x4_5 s157x5_6
private theorem s157x6_7 : Sum (candidate 157) 1153 192 (-91377) := checked (by decide +kernel)
private theorem s157x7_8 : Sum (candidate 157) 1345 192 56473 := checked (by decide +kernel)
private theorem s157x6_8 : Sum (candidate 157) 1153 384 (-34904) := join (a:=1153) (n:=192) (m:=192) (z:=(-91377)) (w:=56473) s157x6_7 s157x7_8
private theorem s157x4_8 : Sum (candidate 157) 769 768 5510 := join (a:=769) (n:=384) (m:=384) (z:=40414) (w:=(-34904)) s157x4_6 s157x6_8
private theorem s157x0_8 : Sum (candidate 157) 1 1536 6696 := join (a:=1) (n:=768) (m:=768) (z:=1186) (w:=5510) s157x0_4 s157x4_8
private theorem s157x8_9 : Sum (candidate 157) 1537 192 20288 := checked (by decide +kernel)
private theorem s157x9_10 : Sum (candidate 157) 1729 192 (-28793) := checked (by decide +kernel)
private theorem s157x8_10 : Sum (candidate 157) 1537 384 (-8505) := join (a:=1537) (n:=192) (m:=192) (z:=20288) (w:=(-28793)) s157x8_9 s157x9_10
private theorem s157x10_11 : Sum (candidate 157) 1921 192 (-28856) := checked (by decide +kernel)
private theorem s157x11_12 : Sum (candidate 157) 2113 192 1905 := checked (by decide +kernel)
private theorem s157x10_12 : Sum (candidate 157) 1921 384 (-26951) := join (a:=1921) (n:=192) (m:=192) (z:=(-28856)) (w:=1905) s157x10_11 s157x11_12
private theorem s157x8_12 : Sum (candidate 157) 1537 768 (-35456) := join (a:=1537) (n:=384) (m:=384) (z:=(-8505)) (w:=(-26951)) s157x8_10 s157x10_12
private theorem s157x12_13 : Sum (candidate 157) 2305 192 26525 := checked (by decide +kernel)
private theorem s157x13_14 : Sum (candidate 157) 2497 192 62726 := checked (by decide +kernel)
private theorem s157x12_14 : Sum (candidate 157) 2305 384 89251 := join (a:=2305) (n:=192) (m:=192) (z:=26525) (w:=62726) s157x12_13 s157x13_14
private theorem s157x14_15 : Sum (candidate 157) 2689 192 (-18449) := checked (by decide +kernel)
private theorem s157x15_16 : Sum (candidate 157) 2881 192 (-69786) := checked (by decide +kernel)
private theorem s157x16_17 : Sum (candidate 157) 3073 192 (-54887) := checked (by decide +kernel)
private theorem s157x15_17 : Sum (candidate 157) 2881 384 (-124673) := join (a:=2881) (n:=192) (m:=192) (z:=(-69786)) (w:=(-54887)) s157x15_16 s157x16_17
private theorem s157x14_17 : Sum (candidate 157) 2689 576 (-143122) := join (a:=2689) (n:=192) (m:=384) (z:=(-18449)) (w:=(-124673)) s157x14_15 s157x15_17
private theorem s157x12_17 : Sum (candidate 157) 2305 960 (-53871) := join (a:=2305) (n:=384) (m:=576) (z:=89251) (w:=(-143122)) s157x12_14 s157x14_17
private theorem s157x8_17 : Sum (candidate 157) 1537 1728 (-89327) := join (a:=1537) (n:=768) (m:=960) (z:=(-35456)) (w:=(-53871)) s157x8_12 s157x12_17
private theorem s157x0_17 : Sum (candidate 157) 1 3264 (-82631) := join (a:=1) (n:=1536) (m:=1728) (z:=6696) (w:=(-89327)) s157x0_8 s157x8_17
private theorem s157x17_18 : Sum (candidate 157) 3265 192 5931 := checked (by decide +kernel)
private theorem s157x18_19 : Sum (candidate 157) 3457 192 74927 := checked (by decide +kernel)
private theorem s157x17_19 : Sum (candidate 157) 3265 384 80858 := join (a:=3265) (n:=192) (m:=192) (z:=5931) (w:=74927) s157x17_18 s157x18_19
private theorem s157x19_20 : Sum (candidate 157) 3649 192 33063 := checked (by decide +kernel)
private theorem s157x20_21 : Sum (candidate 157) 3841 192 29710 := checked (by decide +kernel)
private theorem s157x19_21 : Sum (candidate 157) 3649 384 62773 := join (a:=3649) (n:=192) (m:=192) (z:=33063) (w:=29710) s157x19_20 s157x20_21
private theorem s157x17_21 : Sum (candidate 157) 3265 768 143631 := join (a:=3265) (n:=384) (m:=384) (z:=80858) (w:=62773) s157x17_19 s157x19_21
private theorem s157x21_22 : Sum (candidate 157) 4033 192 (-28158) := checked (by decide +kernel)
private theorem s157x22_23 : Sum (candidate 157) 4225 192 (-26013) := checked (by decide +kernel)
private theorem s157x21_23 : Sum (candidate 157) 4033 384 (-54171) := join (a:=4033) (n:=192) (m:=192) (z:=(-28158)) (w:=(-26013)) s157x21_22 s157x22_23
private theorem s157x23_24 : Sum (candidate 157) 4417 192 (-15800) := checked (by decide +kernel)
private theorem s157x24_25 : Sum (candidate 157) 4609 192 (-7420) := checked (by decide +kernel)
private theorem s157x23_25 : Sum (candidate 157) 4417 384 (-23220) := join (a:=4417) (n:=192) (m:=192) (z:=(-15800)) (w:=(-7420)) s157x23_24 s157x24_25
private theorem s157x21_25 : Sum (candidate 157) 4033 768 (-77391) := join (a:=4033) (n:=384) (m:=384) (z:=(-54171)) (w:=(-23220)) s157x21_23 s157x23_25
private theorem s157x17_25 : Sum (candidate 157) 3265 1536 66240 := join (a:=3265) (n:=768) (m:=768) (z:=143631) (w:=(-77391)) s157x17_21 s157x21_25
private theorem s157x25_26 : Sum (candidate 157) 4801 192 (-25101) := checked (by decide +kernel)
private theorem s157x26_27 : Sum (candidate 157) 4993 192 (-11656) := checked (by decide +kernel)
private theorem s157x25_27 : Sum (candidate 157) 4801 384 (-36757) := join (a:=4801) (n:=192) (m:=192) (z:=(-25101)) (w:=(-11656)) s157x25_26 s157x26_27
private theorem s157x27_28 : Sum (candidate 157) 5185 192 (-19838) := checked (by decide +kernel)
private theorem s157x28_29 : Sum (candidate 157) 5377 192 (-392) := checked (by decide +kernel)
private theorem s157x27_29 : Sum (candidate 157) 5185 384 (-20230) := join (a:=5185) (n:=192) (m:=192) (z:=(-19838)) (w:=(-392)) s157x27_28 s157x28_29
private theorem s157x25_29 : Sum (candidate 157) 4801 768 (-56987) := join (a:=4801) (n:=384) (m:=384) (z:=(-36757)) (w:=(-20230)) s157x25_27 s157x27_29
private theorem s157x29_30 : Sum (candidate 157) 5569 192 5706 := checked (by decide +kernel)
private theorem s157x30_31 : Sum (candidate 157) 5761 192 49460 := checked (by decide +kernel)
private theorem s157x29_31 : Sum (candidate 157) 5569 384 55166 := join (a:=5569) (n:=192) (m:=192) (z:=5706) (w:=49460) s157x29_30 s157x30_31
private theorem s157x31_32 : Sum (candidate 157) 5953 192 60589 := checked (by decide +kernel)
private theorem s157x32_33 : Sum (candidate 157) 6145 192 23268 := checked (by decide +kernel)
private theorem s157x33_34 : Sum (candidate 157) 6337 37 7646 := checked (by decide +kernel)
private theorem s157x32_34 : Sum (candidate 157) 6145 229 30914 := join (a:=6145) (n:=192) (m:=37) (z:=23268) (w:=7646) s157x32_33 s157x33_34
private theorem s157x31_34 : Sum (candidate 157) 5953 421 91503 := join (a:=5953) (n:=192) (m:=229) (z:=60589) (w:=30914) s157x31_32 s157x32_34
private theorem s157x29_34 : Sum (candidate 157) 5569 805 146669 := join (a:=5569) (n:=384) (m:=421) (z:=55166) (w:=91503) s157x29_31 s157x31_34
private theorem s157x25_34 : Sum (candidate 157) 4801 1573 89682 := join (a:=4801) (n:=768) (m:=805) (z:=(-56987)) (w:=146669) s157x25_29 s157x29_34
private theorem s157x17_34 : Sum (candidate 157) 3265 3109 155922 := join (a:=3265) (n:=1536) (m:=1573) (z:=66240) (w:=89682) s157x17_25 s157x25_34
private theorem s157x0_34 : Sum (candidate 157) 1 6373 73291 := join (a:=1) (n:=3264) (m:=3109) (z:=(-82631)) (w:=155922) s157x0_17 s157x17_34
private theorem p157x0_1 : Sum (page 157) 0 32 5867699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x1_2 : Sum (page 157) 32 32 (-4728351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x2_3 : Sum (page 157) 64 32 (-6042019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x1_3 : Sum (page 157) 32 64 (-10770370) := join (a:=32) (n:=32) (m:=32) (z:=(-4728351)) (w:=(-6042019)) p157x1_2 p157x2_3
private theorem p157x0_3 : Sum (page 157) 0 96 (-4902671) := join (a:=0) (n:=32) (m:=64) (z:=5867699) (w:=(-10770370)) p157x0_1 p157x1_3
private theorem p157x3_4 : Sum (page 157) 96 32 4285381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x4_5 : Sum (page 157) 128 32 636709 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x3_5 : Sum (page 157) 96 64 4922090 := join (a:=96) (n:=32) (m:=32) (z:=4285381) (w:=636709) p157x3_4 p157x4_5
private theorem p157x5_6 : Sum (page 157) 160 32 206332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x6_7 : Sum (page 157) 192 32 (-2791451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x5_7 : Sum (page 157) 160 64 (-2585119) := join (a:=160) (n:=32) (m:=32) (z:=206332) (w:=(-2791451)) p157x5_6 p157x6_7
private theorem p157x3_7 : Sum (page 157) 96 128 2336971 := join (a:=96) (n:=64) (m:=64) (z:=4922090) (w:=(-2585119)) p157x3_5 p157x5_7
private theorem p157x0_7 : Sum (page 157) 0 224 (-2565700) := join (a:=0) (n:=96) (m:=128) (z:=(-4902671)) (w:=2336971) p157x0_3 p157x3_7
private theorem p157x7_8 : Sum (page 157) 224 32 3081276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x8_9 : Sum (page 157) 256 32 2500637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x7_9 : Sum (page 157) 224 64 5581913 := join (a:=224) (n:=32) (m:=32) (z:=3081276) (w:=2500637) p157x7_8 p157x8_9
private theorem p157x9_10 : Sum (page 157) 288 32 (-4439147) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x10_11 : Sum (page 157) 320 32 (-1431954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x9_11 : Sum (page 157) 288 64 (-5871101) := join (a:=288) (n:=32) (m:=32) (z:=(-4439147)) (w:=(-1431954)) p157x9_10 p157x10_11
private theorem p157x7_11 : Sum (page 157) 224 128 (-289188) := join (a:=224) (n:=64) (m:=64) (z:=5581913) (w:=(-5871101)) p157x7_9 p157x9_11
private theorem p157x11_12 : Sum (page 157) 352 32 2668050 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x12_13 : Sum (page 157) 384 32 2039739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x11_13 : Sum (page 157) 352 64 4707789 := join (a:=352) (n:=32) (m:=32) (z:=2668050) (w:=2039739) p157x11_12 p157x12_13
private theorem p157x13_14 : Sum (page 157) 416 32 (-63361) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x14_15 : Sum (page 157) 448 32 (-1418551) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x13_15 : Sum (page 157) 416 64 (-1481912) := join (a:=416) (n:=32) (m:=32) (z:=(-63361)) (w:=(-1418551)) p157x13_14 p157x14_15
private theorem p157x11_15 : Sum (page 157) 352 128 3225877 := join (a:=352) (n:=64) (m:=64) (z:=4707789) (w:=(-1481912)) p157x11_13 p157x13_15
private theorem p157x7_15 : Sum (page 157) 224 256 2936689 := join (a:=224) (n:=128) (m:=128) (z:=(-289188)) (w:=3225877) p157x7_11 p157x11_15
private theorem p157x0_15 : Sum (page 157) 0 480 370989 := join (a:=0) (n:=224) (m:=256) (z:=(-2565700)) (w:=2936689) p157x0_7 p157x7_15
private theorem p157x15_16 : Sum (page 157) 480 32 (-1807001) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x16_17 : Sum (page 157) 512 32 1544412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x15_17 : Sum (page 157) 480 64 (-262589) := join (a:=480) (n:=32) (m:=32) (z:=(-1807001)) (w:=1544412) p157x15_16 p157x16_17
private theorem p157x17_18 : Sum (page 157) 544 32 (-1852161) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x18_19 : Sum (page 157) 576 32 (-36582) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x17_19 : Sum (page 157) 544 64 (-1888743) := join (a:=544) (n:=32) (m:=32) (z:=(-1852161)) (w:=(-36582)) p157x17_18 p157x18_19
private theorem p157x15_19 : Sum (page 157) 480 128 (-2151332) := join (a:=480) (n:=64) (m:=64) (z:=(-262589)) (w:=(-1888743)) p157x15_17 p157x17_19
private theorem p157x19_20 : Sum (page 157) 608 32 3095254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x20_21 : Sum (page 157) 640 32 270383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x19_21 : Sum (page 157) 608 64 3365637 := join (a:=608) (n:=32) (m:=32) (z:=3095254) (w:=270383) p157x19_20 p157x20_21
private theorem p157x21_22 : Sum (page 157) 672 32 (-386091) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x22_23 : Sum (page 157) 704 32 (-208193) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x21_23 : Sum (page 157) 672 64 (-594284) := join (a:=672) (n:=32) (m:=32) (z:=(-386091)) (w:=(-208193)) p157x21_22 p157x22_23
private theorem p157x19_23 : Sum (page 157) 608 128 2771353 := join (a:=608) (n:=64) (m:=64) (z:=3365637) (w:=(-594284)) p157x19_21 p157x21_23
private theorem p157x15_23 : Sum (page 157) 480 256 620021 := join (a:=480) (n:=128) (m:=128) (z:=(-2151332)) (w:=2771353) p157x15_19 p157x19_23
private theorem p157x23_24 : Sum (page 157) 736 32 (-635681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x24_25 : Sum (page 157) 768 32 (-902125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x23_25 : Sum (page 157) 736 64 (-1537806) := join (a:=736) (n:=32) (m:=32) (z:=(-635681)) (w:=(-902125)) p157x23_24 p157x24_25
private theorem p157x25_26 : Sum (page 157) 800 32 (-647532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x26_27 : Sum (page 157) 832 32 356062 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x25_27 : Sum (page 157) 800 64 (-291470) := join (a:=800) (n:=32) (m:=32) (z:=(-647532)) (w:=356062) p157x25_26 p157x26_27
private theorem p157x23_27 : Sum (page 157) 736 128 (-1829276) := join (a:=736) (n:=64) (m:=64) (z:=(-1537806)) (w:=(-291470)) p157x23_25 p157x25_27
private theorem p157x27_28 : Sum (page 157) 864 32 (-540798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x28_29 : Sum (page 157) 896 32 403279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x27_29 : Sum (page 157) 864 64 (-137519) := join (a:=864) (n:=32) (m:=32) (z:=(-540798)) (w:=403279) p157x27_28 p157x28_29
private theorem p157x29_30 : Sum (page 157) 928 32 1863633 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x30_31 : Sum (page 157) 960 16 491906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p157x29_31 : Sum (page 157) 928 48 2355539 := join (a:=928) (n:=32) (m:=16) (z:=1863633) (w:=491906) p157x29_30 p157x30_31
private theorem p157x27_31 : Sum (page 157) 864 112 2218020 := join (a:=864) (n:=64) (m:=48) (z:=(-137519)) (w:=2355539) p157x27_29 p157x29_31
private theorem p157x23_31 : Sum (page 157) 736 240 388744 := join (a:=736) (n:=128) (m:=112) (z:=(-1829276)) (w:=2218020) p157x23_27 p157x27_31
private theorem p157x15_31 : Sum (page 157) 480 496 1008765 := join (a:=480) (n:=256) (m:=240) (z:=620021) (w:=388744) p157x15_23 p157x23_31
private theorem p157x0_31 : Sum (page 157) 0 976 1379754 := join (a:=0) (n:=480) (m:=496) (z:=370989) (w:=1008765) p157x0_15 p157x15_31
private theorem r157 : Mixed 157 158 := rect_one (certify (K:=6373) (blocks:=976) (s:=73291) (t:=1379754) (by decide +kernel) s157x0_34 p157x0_31 (by decide +kernel))
private theorem g157 : Mixed 158 163 := from_sparse (skip_interval (n:=5) (w:=0x2038140602) (by decide +kernel))
private theorem s163x0_1 : Sum (candidate 163) 1 192 6618 := checked (by decide +kernel)
private theorem s163x1_2 : Sum (candidate 163) 193 192 (-13103) := checked (by decide +kernel)
private theorem s163x0_2 : Sum (candidate 163) 1 384 (-6485) := join (a:=1) (n:=192) (m:=192) (z:=6618) (w:=(-13103)) s163x0_1 s163x1_2
private theorem s163x2_3 : Sum (candidate 163) 385 192 (-14794) := checked (by decide +kernel)
private theorem s163x3_4 : Sum (candidate 163) 577 192 23089 := checked (by decide +kernel)
private theorem s163x2_4 : Sum (candidate 163) 385 384 8295 := join (a:=385) (n:=192) (m:=192) (z:=(-14794)) (w:=23089) s163x2_3 s163x3_4
private theorem s163x0_4 : Sum (candidate 163) 1 768 1810 := join (a:=1) (n:=384) (m:=384) (z:=(-6485)) (w:=8295) s163x0_2 s163x2_4
private theorem s163x4_5 : Sum (candidate 163) 769 192 4237 := checked (by decide +kernel)
private theorem s163x5_6 : Sum (candidate 163) 961 192 9231 := checked (by decide +kernel)
private theorem s163x4_6 : Sum (candidate 163) 769 384 13468 := join (a:=769) (n:=192) (m:=192) (z:=4237) (w:=9231) s163x4_5 s163x5_6
private theorem s163x6_7 : Sum (candidate 163) 1153 192 (-55427) := checked (by decide +kernel)
private theorem s163x7_8 : Sum (candidate 163) 1345 192 56841 := checked (by decide +kernel)
private theorem s163x6_8 : Sum (candidate 163) 1153 384 1414 := join (a:=1153) (n:=192) (m:=192) (z:=(-55427)) (w:=56841) s163x6_7 s163x7_8
private theorem s163x4_8 : Sum (candidate 163) 769 768 14882 := join (a:=769) (n:=384) (m:=384) (z:=13468) (w:=1414) s163x4_6 s163x6_8
private theorem s163x0_8 : Sum (candidate 163) 1 1536 16692 := join (a:=1) (n:=768) (m:=768) (z:=1810) (w:=14882) s163x0_4 s163x4_8
private theorem s163x8_9 : Sum (candidate 163) 1537 192 17398 := checked (by decide +kernel)
private theorem s163x9_10 : Sum (candidate 163) 1729 192 (-76427) := checked (by decide +kernel)
private theorem s163x8_10 : Sum (candidate 163) 1537 384 (-59029) := join (a:=1537) (n:=192) (m:=192) (z:=17398) (w:=(-76427)) s163x8_9 s163x9_10
private theorem s163x10_11 : Sum (candidate 163) 1921 192 16309 := checked (by decide +kernel)
private theorem s163x11_12 : Sum (candidate 163) 2113 192 2839 := checked (by decide +kernel)
private theorem s163x10_12 : Sum (candidate 163) 1921 384 19148 := join (a:=1921) (n:=192) (m:=192) (z:=16309) (w:=2839) s163x10_11 s163x11_12
private theorem s163x8_12 : Sum (candidate 163) 1537 768 (-39881) := join (a:=1537) (n:=384) (m:=384) (z:=(-59029)) (w:=19148) s163x8_10 s163x10_12
private theorem s163x12_13 : Sum (candidate 163) 2305 192 52600 := checked (by decide +kernel)
private theorem s163x13_14 : Sum (candidate 163) 2497 192 25490 := checked (by decide +kernel)
private theorem s163x12_14 : Sum (candidate 163) 2305 384 78090 := join (a:=2305) (n:=192) (m:=192) (z:=52600) (w:=25490) s163x12_13 s163x13_14
private theorem s163x14_15 : Sum (candidate 163) 2689 192 (-51632) := checked (by decide +kernel)
private theorem s163x15_16 : Sum (candidate 163) 2881 192 (-65083) := checked (by decide +kernel)
private theorem s163x14_16 : Sum (candidate 163) 2689 384 (-116715) := join (a:=2689) (n:=192) (m:=192) (z:=(-51632)) (w:=(-65083)) s163x14_15 s163x15_16
private theorem s163x12_16 : Sum (candidate 163) 2305 768 (-38625) := join (a:=2305) (n:=384) (m:=384) (z:=78090) (w:=(-116715)) s163x12_14 s163x14_16
private theorem s163x8_16 : Sum (candidate 163) 1537 1536 (-78506) := join (a:=1537) (n:=768) (m:=768) (z:=(-39881)) (w:=(-38625)) s163x8_12 s163x12_16
private theorem s163x0_16 : Sum (candidate 163) 1 3072 (-61814) := join (a:=1) (n:=1536) (m:=1536) (z:=16692) (w:=(-78506)) s163x0_8 s163x8_16
private theorem s163x16_17 : Sum (candidate 163) 3073 192 (-26753) := checked (by decide +kernel)
private theorem s163x17_18 : Sum (candidate 163) 3265 192 65701 := checked (by decide +kernel)
private theorem s163x16_18 : Sum (candidate 163) 3073 384 38948 := join (a:=3073) (n:=192) (m:=192) (z:=(-26753)) (w:=65701) s163x16_17 s163x17_18
private theorem s163x18_19 : Sum (candidate 163) 3457 192 46390 := checked (by decide +kernel)
private theorem s163x19_20 : Sum (candidate 163) 3649 192 29936 := checked (by decide +kernel)
private theorem s163x18_20 : Sum (candidate 163) 3457 384 76326 := join (a:=3457) (n:=192) (m:=192) (z:=46390) (w:=29936) s163x18_19 s163x19_20
private theorem s163x16_20 : Sum (candidate 163) 3073 768 115274 := join (a:=3073) (n:=384) (m:=384) (z:=38948) (w:=76326) s163x16_18 s163x18_20
private theorem s163x20_21 : Sum (candidate 163) 3841 192 (-10011) := checked (by decide +kernel)
private theorem s163x21_22 : Sum (candidate 163) 4033 192 (-35433) := checked (by decide +kernel)
private theorem s163x20_22 : Sum (candidate 163) 3841 384 (-45444) := join (a:=3841) (n:=192) (m:=192) (z:=(-10011)) (w:=(-35433)) s163x20_21 s163x21_22
private theorem s163x22_23 : Sum (candidate 163) 4225 192 (-13998) := checked (by decide +kernel)
private theorem s163x23_24 : Sum (candidate 163) 4417 192 (-8537) := checked (by decide +kernel)
private theorem s163x22_24 : Sum (candidate 163) 4225 384 (-22535) := join (a:=4225) (n:=192) (m:=192) (z:=(-13998)) (w:=(-8537)) s163x22_23 s163x23_24
private theorem s163x20_24 : Sum (candidate 163) 3841 768 (-67979) := join (a:=3841) (n:=384) (m:=384) (z:=(-45444)) (w:=(-22535)) s163x20_22 s163x22_24
private theorem s163x16_24 : Sum (candidate 163) 3073 1536 47295 := join (a:=3073) (n:=768) (m:=768) (z:=115274) (w:=(-67979)) s163x16_20 s163x20_24
private theorem s163x24_25 : Sum (candidate 163) 4609 192 (-24290) := checked (by decide +kernel)
private theorem s163x25_26 : Sum (candidate 163) 4801 192 (-12087) := checked (by decide +kernel)
private theorem s163x24_26 : Sum (candidate 163) 4609 384 (-36377) := join (a:=4609) (n:=192) (m:=192) (z:=(-24290)) (w:=(-12087)) s163x24_25 s163x25_26
private theorem s163x26_27 : Sum (candidate 163) 4993 192 (-20157) := checked (by decide +kernel)
private theorem s163x27_28 : Sum (candidate 163) 5185 192 547 := checked (by decide +kernel)
private theorem s163x26_28 : Sum (candidate 163) 4993 384 (-19610) := join (a:=4993) (n:=192) (m:=192) (z:=(-20157)) (w:=547) s163x26_27 s163x27_28
private theorem s163x24_28 : Sum (candidate 163) 4609 768 (-55987) := join (a:=4609) (n:=384) (m:=384) (z:=(-36377)) (w:=(-19610)) s163x24_26 s163x26_28
private theorem s163x28_29 : Sum (candidate 163) 5377 192 9252 := checked (by decide +kernel)
private theorem s163x29_30 : Sum (candidate 163) 5569 192 54689 := checked (by decide +kernel)
private theorem s163x28_30 : Sum (candidate 163) 5377 384 63941 := join (a:=5377) (n:=192) (m:=192) (z:=9252) (w:=54689) s163x28_29 s163x29_30
private theorem s163x30_31 : Sum (candidate 163) 5761 192 52027 := checked (by decide +kernel)
private theorem s163x31_32 : Sum (candidate 163) 5953 186 25291 := checked (by decide +kernel)
private theorem s163x30_32 : Sum (candidate 163) 5761 378 77318 := join (a:=5761) (n:=192) (m:=186) (z:=52027) (w:=25291) s163x30_31 s163x31_32
private theorem s163x28_32 : Sum (candidate 163) 5377 762 141259 := join (a:=5377) (n:=384) (m:=378) (z:=63941) (w:=77318) s163x28_30 s163x30_32
private theorem s163x24_32 : Sum (candidate 163) 4609 1530 85272 := join (a:=4609) (n:=768) (m:=762) (z:=(-55987)) (w:=141259) s163x24_28 s163x28_32
private theorem s163x16_32 : Sum (candidate 163) 3073 3066 132567 := join (a:=3073) (n:=1536) (m:=1530) (z:=47295) (w:=85272) s163x16_24 s163x24_32
private theorem s163x0_32 : Sum (candidate 163) 1 6138 70753 := join (a:=1) (n:=3072) (m:=3066) (z:=(-61814)) (w:=132567) s163x0_16 s163x16_32
private theorem p163x0_1 : Sum (page 163) 0 32 5651735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x1_2 : Sum (page 163) 32 32 (-4554304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x2_3 : Sum (page 163) 64 32 (-5819632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x1_3 : Sum (page 163) 32 64 (-10373936) := join (a:=32) (n:=32) (m:=32) (z:=(-4554304)) (w:=(-5819632)) p163x1_2 p163x2_3
private theorem p163x0_3 : Sum (page 163) 0 96 (-4722201) := join (a:=0) (n:=32) (m:=64) (z:=5651735) (w:=(-10373936)) p163x0_1 p163x1_3
private theorem p163x3_4 : Sum (page 163) 96 32 4127637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x4_5 : Sum (page 163) 128 32 613365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x3_5 : Sum (page 163) 96 64 4741002 := join (a:=96) (n:=32) (m:=32) (z:=4127637) (w:=613365) p163x3_4 p163x4_5
private theorem p163x5_6 : Sum (page 163) 160 32 198780 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x6_7 : Sum (page 163) 192 32 (-2688673) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x5_7 : Sum (page 163) 160 64 (-2489893) := join (a:=160) (n:=32) (m:=32) (z:=198780) (w:=(-2688673)) p163x5_6 p163x6_7
private theorem p163x3_7 : Sum (page 163) 96 128 2251109 := join (a:=96) (n:=64) (m:=64) (z:=4741002) (w:=(-2489893)) p163x3_5 p163x5_7
private theorem p163x0_7 : Sum (page 163) 0 224 (-2471092) := join (a:=0) (n:=96) (m:=128) (z:=(-4722201)) (w:=2251109) p163x0_3 p163x3_7
private theorem p163x7_8 : Sum (page 163) 224 32 2967839 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x8_9 : Sum (page 163) 256 32 2408615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x7_9 : Sum (page 163) 224 64 5376454 := join (a:=224) (n:=32) (m:=32) (z:=2967839) (w:=2408615) p163x7_8 p163x8_9
private theorem p163x9_10 : Sum (page 163) 288 32 (-4275760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x10_11 : Sum (page 163) 320 32 (-1379257) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x9_11 : Sum (page 163) 288 64 (-5655017) := join (a:=288) (n:=32) (m:=32) (z:=(-4275760)) (w:=(-1379257)) p163x9_10 p163x10_11
private theorem p163x7_11 : Sum (page 163) 224 128 (-278563) := join (a:=224) (n:=64) (m:=64) (z:=5376454) (w:=(-5655017)) p163x7_9 p163x9_11
private theorem p163x11_12 : Sum (page 163) 352 32 2569884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x12_13 : Sum (page 163) 384 32 1964607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x11_13 : Sum (page 163) 352 64 4534491 := join (a:=352) (n:=32) (m:=32) (z:=2569884) (w:=1964607) p163x11_12 p163x12_13
private theorem p163x13_14 : Sum (page 163) 416 32 (-61082) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x14_15 : Sum (page 163) 448 32 (-1366366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x13_15 : Sum (page 163) 416 64 (-1427448) := join (a:=416) (n:=32) (m:=32) (z:=(-61082)) (w:=(-1366366)) p163x13_14 p163x14_15
private theorem p163x11_15 : Sum (page 163) 352 128 3107043 := join (a:=352) (n:=64) (m:=64) (z:=4534491) (w:=(-1427448)) p163x11_13 p163x13_15
private theorem p163x7_15 : Sum (page 163) 224 256 2828480 := join (a:=224) (n:=128) (m:=128) (z:=(-278563)) (w:=3107043) p163x7_11 p163x11_15
private theorem p163x0_15 : Sum (page 163) 0 480 357388 := join (a:=0) (n:=224) (m:=256) (z:=(-2471092)) (w:=2828480) p163x0_7 p163x7_15
private theorem p163x15_16 : Sum (page 163) 480 32 (-1740475) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x16_17 : Sum (page 163) 512 32 1487633 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x15_17 : Sum (page 163) 480 64 (-252842) := join (a:=480) (n:=32) (m:=32) (z:=(-1740475)) (w:=1487633) p163x15_16 p163x16_17
private theorem p163x17_18 : Sum (page 163) 544 32 (-1784058) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x18_19 : Sum (page 163) 576 32 (-35198) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x17_19 : Sum (page 163) 544 64 (-1819256) := join (a:=544) (n:=32) (m:=32) (z:=(-1784058)) (w:=(-35198)) p163x17_18 p163x18_19
private theorem p163x15_19 : Sum (page 163) 480 128 (-2072098) := join (a:=480) (n:=64) (m:=64) (z:=(-252842)) (w:=(-1819256)) p163x15_17 p163x17_19
private theorem p163x19_20 : Sum (page 163) 608 32 2981194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x20_21 : Sum (page 163) 640 32 260433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x19_21 : Sum (page 163) 608 64 3241627 := join (a:=608) (n:=32) (m:=32) (z:=2981194) (w:=260433) p163x19_20 p163x20_21
private theorem p163x21_22 : Sum (page 163) 672 32 (-371859) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x22_23 : Sum (page 163) 704 32 (-200601) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x21_23 : Sum (page 163) 672 64 (-572460) := join (a:=672) (n:=32) (m:=32) (z:=(-371859)) (w:=(-200601)) p163x21_22 p163x22_23
private theorem p163x19_23 : Sum (page 163) 608 128 2669167 := join (a:=608) (n:=64) (m:=64) (z:=3241627) (w:=(-572460)) p163x19_21 p163x21_23
private theorem p163x15_23 : Sum (page 163) 480 256 597069 := join (a:=480) (n:=128) (m:=128) (z:=(-2072098)) (w:=2669167) p163x15_19 p163x19_23
private theorem p163x23_24 : Sum (page 163) 736 32 (-612313) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x24_25 : Sum (page 163) 768 32 (-868812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x23_25 : Sum (page 163) 736 64 (-1481125) := join (a:=736) (n:=32) (m:=32) (z:=(-612313)) (w:=(-868812)) p163x23_24 p163x24_25
private theorem p163x25_26 : Sum (page 163) 800 32 (-623749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x26_27 : Sum (page 163) 832 32 342868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x25_27 : Sum (page 163) 800 64 (-280881) := join (a:=800) (n:=32) (m:=32) (z:=(-623749)) (w:=342868) p163x25_26 p163x26_27
private theorem p163x23_27 : Sum (page 163) 736 128 (-1762006) := join (a:=736) (n:=64) (m:=64) (z:=(-1481125)) (w:=(-280881)) p163x23_25 p163x25_27
private theorem p163x27_28 : Sum (page 163) 864 32 (-520907) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x28_29 : Sum (page 163) 896 32 388405 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x27_29 : Sum (page 163) 864 64 (-132502) := join (a:=864) (n:=32) (m:=32) (z:=(-520907)) (w:=388405) p163x27_28 p163x28_29
private theorem p163x29_30 : Sum (page 163) 928 32 1794912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x30_31 : Sum (page 163) 960 16 473851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p163x29_31 : Sum (page 163) 928 48 2268763 := join (a:=928) (n:=32) (m:=16) (z:=1794912) (w:=473851) p163x29_30 p163x30_31
private theorem p163x27_31 : Sum (page 163) 864 112 2136261 := join (a:=864) (n:=64) (m:=48) (z:=(-132502)) (w:=2268763) p163x27_29 p163x29_31
private theorem p163x23_31 : Sum (page 163) 736 240 374255 := join (a:=736) (n:=128) (m:=112) (z:=(-1762006)) (w:=2136261) p163x23_27 p163x27_31
private theorem p163x15_31 : Sum (page 163) 480 496 971324 := join (a:=480) (n:=256) (m:=240) (z:=597069) (w:=374255) p163x15_23 p163x23_31
private theorem p163x0_31 : Sum (page 163) 0 976 1328712 := join (a:=0) (n:=480) (m:=496) (z:=357388) (w:=971324) p163x0_15 p163x15_31
private theorem r163 : Mixed 163 164 := rect_one (certify (K:=6138) (blocks:=976) (s:=70753) (t:=1328712) (by decide +kernel) s163x0_32 p163x0_31 (by decide +kernel))
private theorem g163 : Mixed 164 167 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s167x0_1 : Sum (candidate 167) 1 192 (-127) := checked (by decide +kernel)
private theorem s167x1_2 : Sum (candidate 167) 193 192 (-1819) := checked (by decide +kernel)
private theorem s167x0_2 : Sum (candidate 167) 1 384 (-1946) := join (a:=1) (n:=192) (m:=192) (z:=(-127)) (w:=(-1819)) s167x0_1 s167x1_2
private theorem s167x2_3 : Sum (candidate 167) 385 192 (-8880) := checked (by decide +kernel)
private theorem s167x3_4 : Sum (candidate 167) 577 192 8835 := checked (by decide +kernel)
private theorem s167x2_4 : Sum (candidate 167) 385 384 (-45) := join (a:=385) (n:=192) (m:=192) (z:=(-8880)) (w:=8835) s167x2_3 s167x3_4
private theorem s167x0_4 : Sum (candidate 167) 1 768 (-1991) := join (a:=1) (n:=384) (m:=384) (z:=(-1946)) (w:=(-45)) s167x0_2 s167x2_4
private theorem s167x4_5 : Sum (candidate 167) 769 192 14034 := checked (by decide +kernel)
private theorem s167x5_6 : Sum (candidate 167) 961 192 (-15215) := checked (by decide +kernel)
private theorem s167x4_6 : Sum (candidate 167) 769 384 (-1181) := join (a:=769) (n:=192) (m:=192) (z:=14034) (w:=(-15215)) s167x4_5 s167x5_6
private theorem s167x6_7 : Sum (candidate 167) 1153 192 (-25807) := checked (by decide +kernel)
private theorem s167x7_8 : Sum (candidate 167) 1345 192 48687 := checked (by decide +kernel)
private theorem s167x6_8 : Sum (candidate 167) 1153 384 22880 := join (a:=1153) (n:=192) (m:=192) (z:=(-25807)) (w:=48687) s167x6_7 s167x7_8
private theorem s167x4_8 : Sum (candidate 167) 769 768 21699 := join (a:=769) (n:=384) (m:=384) (z:=(-1181)) (w:=22880) s167x4_6 s167x6_8
private theorem s167x0_8 : Sum (candidate 167) 1 1536 19708 := join (a:=1) (n:=768) (m:=768) (z:=(-1991)) (w:=21699) s167x0_4 s167x4_8
private theorem s167x8_9 : Sum (candidate 167) 1537 192 6965 := checked (by decide +kernel)
private theorem s167x9_10 : Sum (candidate 167) 1729 192 (-73031) := checked (by decide +kernel)
private theorem s167x8_10 : Sum (candidate 167) 1537 384 (-66066) := join (a:=1537) (n:=192) (m:=192) (z:=6965) (w:=(-73031)) s167x8_9 s167x9_10
private theorem s167x10_11 : Sum (candidate 167) 1921 192 13085 := checked (by decide +kernel)
private theorem s167x11_12 : Sum (candidate 167) 2113 192 20506 := checked (by decide +kernel)
private theorem s167x10_12 : Sum (candidate 167) 1921 384 33591 := join (a:=1921) (n:=192) (m:=192) (z:=13085) (w:=20506) s167x10_11 s167x11_12
private theorem s167x8_12 : Sum (candidate 167) 1537 768 (-32475) := join (a:=1537) (n:=384) (m:=384) (z:=(-66066)) (w:=33591) s167x8_10 s167x10_12
private theorem s167x12_13 : Sum (candidate 167) 2305 192 60333 := checked (by decide +kernel)
private theorem s167x13_14 : Sum (candidate 167) 2497 192 (-5648) := checked (by decide +kernel)
private theorem s167x12_14 : Sum (candidate 167) 2305 384 54685 := join (a:=2305) (n:=192) (m:=192) (z:=60333) (w:=(-5648)) s167x12_13 s167x13_14
private theorem s167x14_15 : Sum (candidate 167) 2689 192 (-65221) := checked (by decide +kernel)
private theorem s167x15_16 : Sum (candidate 167) 2881 192 (-54785) := checked (by decide +kernel)
private theorem s167x14_16 : Sum (candidate 167) 2689 384 (-120006) := join (a:=2689) (n:=192) (m:=192) (z:=(-65221)) (w:=(-54785)) s167x14_15 s167x15_16
private theorem s167x12_16 : Sum (candidate 167) 2305 768 (-65321) := join (a:=2305) (n:=384) (m:=384) (z:=54685) (w:=(-120006)) s167x12_14 s167x14_16
private theorem s167x8_16 : Sum (candidate 167) 1537 1536 (-97796) := join (a:=1537) (n:=768) (m:=768) (z:=(-32475)) (w:=(-65321)) s167x8_12 s167x12_16
private theorem s167x0_16 : Sum (candidate 167) 1 3072 (-78088) := join (a:=1) (n:=1536) (m:=1536) (z:=19708) (w:=(-97796)) s167x0_8 s167x8_16
private theorem s167x16_17 : Sum (candidate 167) 3073 192 11206 := checked (by decide +kernel)
private theorem s167x17_18 : Sum (candidate 167) 3265 192 74446 := checked (by decide +kernel)
private theorem s167x16_18 : Sum (candidate 167) 3073 384 85652 := join (a:=3073) (n:=192) (m:=192) (z:=11206) (w:=74446) s167x16_17 s167x17_18
private theorem s167x18_19 : Sum (candidate 167) 3457 192 29608 := checked (by decide +kernel)
private theorem s167x19_20 : Sum (candidate 167) 3649 192 20544 := checked (by decide +kernel)
private theorem s167x18_20 : Sum (candidate 167) 3457 384 50152 := join (a:=3457) (n:=192) (m:=192) (z:=29608) (w:=20544) s167x18_19 s167x19_20
private theorem s167x16_20 : Sum (candidate 167) 3073 768 135804 := join (a:=3073) (n:=384) (m:=384) (z:=85652) (w:=50152) s167x16_18 s167x18_20
private theorem s167x20_21 : Sum (candidate 167) 3841 192 (-43138) := checked (by decide +kernel)
private theorem s167x21_22 : Sum (candidate 167) 4033 192 (-8678) := checked (by decide +kernel)
private theorem s167x20_22 : Sum (candidate 167) 3841 384 (-51816) := join (a:=3841) (n:=192) (m:=192) (z:=(-43138)) (w:=(-8678)) s167x20_21 s167x21_22
private theorem s167x22_23 : Sum (candidate 167) 4225 192 (-16013) := checked (by decide +kernel)
private theorem s167x23_24 : Sum (candidate 167) 4417 192 (-15133) := checked (by decide +kernel)
private theorem s167x22_24 : Sum (candidate 167) 4225 384 (-31146) := join (a:=4225) (n:=192) (m:=192) (z:=(-16013)) (w:=(-15133)) s167x22_23 s167x23_24
private theorem s167x20_24 : Sum (candidate 167) 3841 768 (-82962) := join (a:=3841) (n:=384) (m:=384) (z:=(-51816)) (w:=(-31146)) s167x20_22 s167x22_24
private theorem s167x16_24 : Sum (candidate 167) 3073 1536 52842 := join (a:=3073) (n:=768) (m:=768) (z:=135804) (w:=(-82962)) s167x16_20 s167x20_24
private theorem s167x24_25 : Sum (candidate 167) 4609 192 (-25316) := checked (by decide +kernel)
private theorem s167x25_26 : Sum (candidate 167) 4801 192 (-8116) := checked (by decide +kernel)
private theorem s167x24_26 : Sum (candidate 167) 4609 384 (-33432) := join (a:=4609) (n:=192) (m:=192) (z:=(-25316)) (w:=(-8116)) s167x24_25 s167x25_26
private theorem s167x26_27 : Sum (candidate 167) 4993 192 (-12679) := checked (by decide +kernel)
private theorem s167x27_28 : Sum (candidate 167) 5185 192 4382 := checked (by decide +kernel)
private theorem s167x26_28 : Sum (candidate 167) 4993 384 (-8297) := join (a:=4993) (n:=192) (m:=192) (z:=(-12679)) (w:=4382) s167x26_27 s167x27_28
private theorem s167x24_28 : Sum (candidate 167) 4609 768 (-41729) := join (a:=4609) (n:=384) (m:=384) (z:=(-33432)) (w:=(-8297)) s167x24_26 s167x26_28
private theorem s167x28_29 : Sum (candidate 167) 5377 192 40471 := checked (by decide +kernel)
private theorem s167x29_30 : Sum (candidate 167) 5569 192 63278 := checked (by decide +kernel)
private theorem s167x28_30 : Sum (candidate 167) 5377 384 103749 := join (a:=5377) (n:=192) (m:=192) (z:=40471) (w:=63278) s167x28_29 s167x29_30
private theorem s167x30_31 : Sum (candidate 167) 5761 192 24382 := checked (by decide +kernel)
private theorem s167x31_32 : Sum (candidate 167) 5953 39 7945 := checked (by decide +kernel)
private theorem s167x30_32 : Sum (candidate 167) 5761 231 32327 := join (a:=5761) (n:=192) (m:=39) (z:=24382) (w:=7945) s167x30_31 s167x31_32
private theorem s167x28_32 : Sum (candidate 167) 5377 615 136076 := join (a:=5377) (n:=384) (m:=231) (z:=103749) (w:=32327) s167x28_30 s167x30_32
private theorem s167x24_32 : Sum (candidate 167) 4609 1383 94347 := join (a:=4609) (n:=768) (m:=615) (z:=(-41729)) (w:=136076) s167x24_28 s167x28_32
private theorem s167x16_32 : Sum (candidate 167) 3073 2919 147189 := join (a:=3073) (n:=1536) (m:=1383) (z:=52842) (w:=94347) s167x16_24 s167x24_32
private theorem s167x0_32 : Sum (candidate 167) 1 5991 69101 := join (a:=1) (n:=3072) (m:=2919) (z:=(-78088)) (w:=147189) s167x0_16 s167x16_32
private theorem p167x0_1 : Sum (page 167) 0 32 5516373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x1_2 : Sum (page 167) 32 32 (-4445281) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x2_3 : Sum (page 167) 64 32 (-5680265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x1_3 : Sum (page 167) 32 64 (-10125546) := join (a:=32) (n:=32) (m:=32) (z:=(-4445281)) (w:=(-5680265)) p167x1_2 p167x2_3
private theorem p167x0_3 : Sum (page 167) 0 96 (-4609173) := join (a:=0) (n:=32) (m:=64) (z:=5516373) (w:=(-10125546)) p167x0_1 p167x1_3
private theorem p167x3_4 : Sum (page 167) 96 32 4028781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x4_5 : Sum (page 167) 128 32 598599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x3_5 : Sum (page 167) 96 64 4627380 := join (a:=96) (n:=32) (m:=32) (z:=4028781) (w:=598599) p167x3_4 p167x4_5
private theorem p167x5_6 : Sum (page 167) 160 32 194108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x6_7 : Sum (page 167) 192 32 (-2624354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x5_7 : Sum (page 167) 160 64 (-2430246) := join (a:=160) (n:=32) (m:=32) (z:=194108) (w:=(-2624354)) p167x5_6 p167x6_7
private theorem p167x3_7 : Sum (page 167) 96 128 2197134 := join (a:=96) (n:=64) (m:=64) (z:=4627380) (w:=(-2430246)) p167x3_5 p167x5_7
private theorem p167x0_7 : Sum (page 167) 0 224 (-2412039) := join (a:=0) (n:=96) (m:=128) (z:=(-4609173)) (w:=2197134) p167x0_3 p167x3_7
private theorem p167x7_8 : Sum (page 167) 224 32 2896731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x8_9 : Sum (page 167) 256 32 2350875 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x7_9 : Sum (page 167) 224 64 5247606 := join (a:=224) (n:=32) (m:=32) (z:=2896731) (w:=2350875) p167x7_8 p167x8_9
private theorem p167x9_10 : Sum (page 167) 288 32 (-4173427) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x10_11 : Sum (page 167) 320 32 (-1346188) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x9_11 : Sum (page 167) 288 64 (-5519615) := join (a:=288) (n:=32) (m:=32) (z:=(-4173427)) (w:=(-1346188)) p167x9_10 p167x10_11
private theorem p167x7_11 : Sum (page 167) 224 128 (-272009) := join (a:=224) (n:=64) (m:=64) (z:=5247606) (w:=(-5519615)) p167x7_9 p167x9_11
private theorem p167x11_12 : Sum (page 167) 352 32 2508300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x12_13 : Sum (page 167) 384 32 1917624 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x11_13 : Sum (page 167) 352 64 4425924 := join (a:=352) (n:=32) (m:=32) (z:=2508300) (w:=1917624) p167x11_12 p167x12_13
private theorem p167x13_14 : Sum (page 167) 416 32 (-59559) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x14_15 : Sum (page 167) 448 32 (-1333613) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x13_15 : Sum (page 167) 416 64 (-1393172) := join (a:=416) (n:=32) (m:=32) (z:=(-59559)) (w:=(-1333613)) p167x13_14 p167x14_15
private theorem p167x11_15 : Sum (page 167) 352 128 3032752 := join (a:=352) (n:=64) (m:=64) (z:=4425924) (w:=(-1393172)) p167x11_13 p167x13_15
private theorem p167x7_15 : Sum (page 167) 224 256 2760743 := join (a:=224) (n:=128) (m:=128) (z:=(-272009)) (w:=3032752) p167x7_11 p167x11_15
private theorem p167x0_15 : Sum (page 167) 0 480 348704 := join (a:=0) (n:=224) (m:=256) (z:=(-2412039)) (w:=2760743) p167x0_7 p167x7_15
private theorem p167x15_16 : Sum (page 167) 480 32 (-1698745) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x16_17 : Sum (page 167) 512 32 1451952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x15_17 : Sum (page 167) 480 64 (-246793) := join (a:=480) (n:=32) (m:=32) (z:=(-1698745)) (w:=1451952) p167x15_16 p167x16_17
private theorem p167x17_18 : Sum (page 167) 544 32 (-1741308) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x18_19 : Sum (page 167) 576 32 (-34359) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x17_19 : Sum (page 167) 544 64 (-1775667) := join (a:=544) (n:=32) (m:=32) (z:=(-1741308)) (w:=(-34359)) p167x17_18 p167x18_19
private theorem p167x15_19 : Sum (page 167) 480 128 (-2022460) := join (a:=480) (n:=64) (m:=64) (z:=(-246793)) (w:=(-1775667)) p167x15_17 p167x17_19
private theorem p167x19_20 : Sum (page 167) 608 32 2909834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x20_21 : Sum (page 167) 640 32 254213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x19_21 : Sum (page 167) 608 64 3164047 := join (a:=608) (n:=32) (m:=32) (z:=2909834) (w:=254213) p167x19_20 p167x20_21
private theorem p167x21_22 : Sum (page 167) 672 32 (-362977) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x22_23 : Sum (page 167) 704 32 (-195777) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x21_23 : Sum (page 167) 672 64 (-558754) := join (a:=672) (n:=32) (m:=32) (z:=(-362977)) (w:=(-195777)) p167x21_22 p167x22_23
private theorem p167x19_23 : Sum (page 167) 608 128 2605293 := join (a:=608) (n:=64) (m:=64) (z:=3164047) (w:=(-558754)) p167x19_21 p167x21_23
private theorem p167x15_23 : Sum (page 167) 480 256 582833 := join (a:=480) (n:=128) (m:=128) (z:=(-2022460)) (w:=2605293) p167x15_19 p167x19_23
private theorem p167x23_24 : Sum (page 167) 736 32 (-597677) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x24_25 : Sum (page 167) 768 32 (-848104) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x23_25 : Sum (page 167) 736 64 (-1445781) := join (a:=736) (n:=32) (m:=32) (z:=(-597677)) (w:=(-848104)) p167x23_24 p167x24_25
private theorem p167x25_26 : Sum (page 167) 800 32 (-608726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x26_27 : Sum (page 167) 832 32 334754 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x25_27 : Sum (page 167) 800 64 (-273972) := join (a:=800) (n:=32) (m:=32) (z:=(-608726)) (w:=334754) p167x25_26 p167x26_27
private theorem p167x23_27 : Sum (page 167) 736 128 (-1719753) := join (a:=736) (n:=64) (m:=64) (z:=(-1445781)) (w:=(-273972)) p167x23_25 p167x25_27
private theorem p167x27_28 : Sum (page 167) 864 32 (-508456) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x28_29 : Sum (page 167) 896 32 379087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x27_29 : Sum (page 167) 864 64 (-129369) := join (a:=864) (n:=32) (m:=32) (z:=(-508456)) (w:=379087) p167x27_28 p167x28_29
private theorem p167x29_30 : Sum (page 167) 928 32 1751974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x30_31 : Sum (page 167) 960 16 462459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p167x29_31 : Sum (page 167) 928 48 2214433 := join (a:=928) (n:=32) (m:=16) (z:=1751974) (w:=462459) p167x29_30 p167x30_31
private theorem p167x27_31 : Sum (page 167) 864 112 2085064 := join (a:=864) (n:=64) (m:=48) (z:=(-129369)) (w:=2214433) p167x27_29 p167x29_31
private theorem p167x23_31 : Sum (page 167) 736 240 365311 := join (a:=736) (n:=128) (m:=112) (z:=(-1719753)) (w:=2085064) p167x23_27 p167x27_31
private theorem p167x15_31 : Sum (page 167) 480 496 948144 := join (a:=480) (n:=256) (m:=240) (z:=582833) (w:=365311) p167x15_23 p167x23_31
private theorem p167x0_31 : Sum (page 167) 0 976 1296848 := join (a:=0) (n:=480) (m:=496) (z:=348704) (w:=948144) p167x0_15 p167x15_31
private theorem r167 : Mixed 167 168 := rect_one (certify (K:=5991) (blocks:=976) (s:=69101) (t:=1296848) (by decide +kernel) s167x0_32 p167x0_31 (by decide +kernel))
private theorem g167 : Mixed 168 169 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s169x0_1 : Sum (candidate 169) 1 192 (-1947) := checked (by decide +kernel)
private theorem s169x1_2 : Sum (candidate 169) 193 192 4779 := checked (by decide +kernel)
private theorem s169x2_3 : Sum (candidate 169) 385 192 (-5487) := checked (by decide +kernel)
private theorem s169x1_3 : Sum (candidate 169) 193 384 (-708) := join (a:=193) (n:=192) (m:=192) (z:=4779) (w:=(-5487)) s169x1_2 s169x2_3
private theorem s169x0_3 : Sum (candidate 169) 1 576 (-2655) := join (a:=1) (n:=192) (m:=384) (z:=(-1947)) (w:=(-708)) s169x0_1 s169x1_3
private theorem s169x3_4 : Sum (candidate 169) 577 192 (-343) := checked (by decide +kernel)
private theorem s169x4_5 : Sum (candidate 169) 769 192 18037 := checked (by decide +kernel)
private theorem s169x3_5 : Sum (candidate 169) 577 384 17694 := join (a:=577) (n:=192) (m:=192) (z:=(-343)) (w:=18037) s169x3_4 s169x4_5
private theorem s169x5_6 : Sum (candidate 169) 961 192 (-23041) := checked (by decide +kernel)
private theorem s169x6_7 : Sum (candidate 169) 1153 192 (-14299) := checked (by decide +kernel)
private theorem s169x5_7 : Sum (candidate 169) 961 384 (-37340) := join (a:=961) (n:=192) (m:=192) (z:=(-23041)) (w:=(-14299)) s169x5_6 s169x6_7
private theorem s169x3_7 : Sum (candidate 169) 577 768 (-19646) := join (a:=577) (n:=384) (m:=384) (z:=17694) (w:=(-37340)) s169x3_5 s169x5_7
private theorem s169x0_7 : Sum (candidate 169) 1 1344 (-22301) := join (a:=1) (n:=576) (m:=768) (z:=(-2655)) (w:=(-19646)) s169x0_3 s169x3_7
private theorem s169x7_8 : Sum (candidate 169) 1345 192 44996 := checked (by decide +kernel)
private theorem s169x8_9 : Sum (candidate 169) 1537 192 (-5960) := checked (by decide +kernel)
private theorem s169x7_9 : Sum (candidate 169) 1345 384 39036 := join (a:=1345) (n:=192) (m:=192) (z:=44996) (w:=(-5960)) s169x7_8 s169x8_9
private theorem s169x9_10 : Sum (candidate 169) 1729 192 (-58891) := checked (by decide +kernel)
private theorem s169x10_11 : Sum (candidate 169) 1921 192 10425 := checked (by decide +kernel)
private theorem s169x9_11 : Sum (candidate 169) 1729 384 (-48466) := join (a:=1729) (n:=192) (m:=192) (z:=(-58891)) (w:=10425) s169x9_10 s169x10_11
private theorem s169x7_11 : Sum (candidate 169) 1345 768 (-9430) := join (a:=1345) (n:=384) (m:=384) (z:=39036) (w:=(-48466)) s169x7_9 s169x9_11
private theorem s169x11_12 : Sum (candidate 169) 2113 192 24813 := checked (by decide +kernel)
private theorem s169x12_13 : Sum (candidate 169) 2305 192 62710 := checked (by decide +kernel)
private theorem s169x11_13 : Sum (candidate 169) 2113 384 87523 := join (a:=2113) (n:=192) (m:=192) (z:=24813) (w:=62710) s169x11_12 s169x12_13
private theorem s169x13_14 : Sum (candidate 169) 2497 192 (-19668) := checked (by decide +kernel)
private theorem s169x14_15 : Sum (candidate 169) 2689 192 (-69555) := checked (by decide +kernel)
private theorem s169x13_15 : Sum (candidate 169) 2497 384 (-89223) := join (a:=2497) (n:=192) (m:=192) (z:=(-19668)) (w:=(-69555)) s169x13_14 s169x14_15
private theorem s169x11_15 : Sum (candidate 169) 2113 768 (-1700) := join (a:=2113) (n:=384) (m:=384) (z:=87523) (w:=(-89223)) s169x11_13 s169x13_15
private theorem s169x7_15 : Sum (candidate 169) 1345 1536 (-11130) := join (a:=1345) (n:=768) (m:=768) (z:=(-9430)) (w:=(-1700)) s169x7_11 s169x11_15
private theorem s169x0_15 : Sum (candidate 169) 1 2880 (-33431) := join (a:=1) (n:=1344) (m:=1536) (z:=(-22301)) (w:=(-11130)) s169x0_7 s169x7_15
private theorem s169x15_16 : Sum (candidate 169) 2881 192 (-51880) := checked (by decide +kernel)
private theorem s169x16_17 : Sum (candidate 169) 3073 192 31985 := checked (by decide +kernel)
private theorem s169x15_17 : Sum (candidate 169) 2881 384 (-19895) := join (a:=2881) (n:=192) (m:=192) (z:=(-51880)) (w:=31985) s169x15_16 s169x16_17
private theorem s169x17_18 : Sum (candidate 169) 3265 192 67555 := checked (by decide +kernel)
private theorem s169x18_19 : Sum (candidate 169) 3457 192 28090 := checked (by decide +kernel)
private theorem s169x17_19 : Sum (candidate 169) 3265 384 95645 := join (a:=3265) (n:=192) (m:=192) (z:=67555) (w:=28090) s169x17_18 s169x18_19
private theorem s169x15_19 : Sum (candidate 169) 2881 768 75750 := join (a:=2881) (n:=384) (m:=384) (z:=(-19895)) (w:=95645) s169x15_17 s169x17_19
private theorem s169x19_20 : Sum (candidate 169) 3649 192 9983 := checked (by decide +kernel)
private theorem s169x20_21 : Sum (candidate 169) 3841 192 (-41516) := checked (by decide +kernel)
private theorem s169x19_21 : Sum (candidate 169) 3649 384 (-31533) := join (a:=3649) (n:=192) (m:=192) (z:=9983) (w:=(-41516)) s169x19_20 s169x20_21
private theorem s169x21_22 : Sum (candidate 169) 4033 192 (-12029) := checked (by decide +kernel)
private theorem s169x22_23 : Sum (candidate 169) 4225 192 (-12123) := checked (by decide +kernel)
private theorem s169x21_23 : Sum (candidate 169) 4033 384 (-24152) := join (a:=4033) (n:=192) (m:=192) (z:=(-12029)) (w:=(-12123)) s169x21_22 s169x22_23
private theorem s169x19_23 : Sum (candidate 169) 3649 768 (-55685) := join (a:=3649) (n:=384) (m:=384) (z:=(-31533)) (w:=(-24152)) s169x19_21 s169x21_23
private theorem s169x15_23 : Sum (candidate 169) 2881 1536 20065 := join (a:=2881) (n:=768) (m:=768) (z:=75750) (w:=(-55685)) s169x15_19 s169x19_23
private theorem s169x23_24 : Sum (candidate 169) 4417 192 (-20585) := checked (by decide +kernel)
private theorem s169x24_25 : Sum (candidate 169) 4609 192 (-14023) := checked (by decide +kernel)
private theorem s169x23_25 : Sum (candidate 169) 4417 384 (-34608) := join (a:=4417) (n:=192) (m:=192) (z:=(-20585)) (w:=(-14023)) s169x23_24 s169x24_25
private theorem s169x25_26 : Sum (candidate 169) 4801 192 (-19309) := checked (by decide +kernel)
private theorem s169x26_27 : Sum (candidate 169) 4993 192 (-816) := checked (by decide +kernel)
private theorem s169x25_27 : Sum (candidate 169) 4801 384 (-20125) := join (a:=4801) (n:=192) (m:=192) (z:=(-19309)) (w:=(-816)) s169x25_26 s169x26_27
private theorem s169x23_27 : Sum (candidate 169) 4417 768 (-54733) := join (a:=4417) (n:=384) (m:=384) (z:=(-34608)) (w:=(-20125)) s169x23_25 s169x25_27
private theorem s169x27_28 : Sum (candidate 169) 5185 192 10091 := checked (by decide +kernel)
private theorem s169x28_29 : Sum (candidate 169) 5377 192 56503 := checked (by decide +kernel)
private theorem s169x27_29 : Sum (candidate 169) 5185 384 66594 := join (a:=5185) (n:=192) (m:=192) (z:=10091) (w:=56503) s169x27_28 s169x28_29
private theorem s169x29_30 : Sum (candidate 169) 5569 192 46680 := checked (by decide +kernel)
private theorem s169x30_31 : Sum (candidate 169) 5761 160 23057 := checked (by decide +kernel)
private theorem s169x29_31 : Sum (candidate 169) 5569 352 69737 := join (a:=5569) (n:=192) (m:=160) (z:=46680) (w:=23057) s169x29_30 s169x30_31
private theorem s169x27_31 : Sum (candidate 169) 5185 736 136331 := join (a:=5185) (n:=384) (m:=352) (z:=66594) (w:=69737) s169x27_29 s169x29_31
private theorem s169x23_31 : Sum (candidate 169) 4417 1504 81598 := join (a:=4417) (n:=768) (m:=736) (z:=(-54733)) (w:=136331) s169x23_27 s169x27_31
private theorem s169x15_31 : Sum (candidate 169) 2881 3040 101663 := join (a:=2881) (n:=1536) (m:=1504) (z:=20065) (w:=81598) s169x15_23 s169x23_31
private theorem s169x0_31 : Sum (candidate 169) 1 5920 68232 := join (a:=1) (n:=2880) (m:=3040) (z:=(-33431)) (w:=101663) s169x0_15 s169x15_31
private theorem p169x0_1 : Sum (page 169) 0 32 5451098 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x1_2 : Sum (page 169) 32 32 (-4392621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x2_3 : Sum (page 169) 64 32 (-5613033) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x1_3 : Sum (page 169) 32 64 (-10005654) := join (a:=32) (n:=32) (m:=32) (z:=(-4392621)) (w:=(-5613033)) p169x1_2 p169x2_3
private theorem p169x0_3 : Sum (page 169) 0 96 (-4554556) := join (a:=0) (n:=32) (m:=64) (z:=5451098) (w:=(-10005654)) p169x0_1 p169x1_3
private theorem p169x3_4 : Sum (page 169) 96 32 3981113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x4_5 : Sum (page 169) 128 32 591573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x3_5 : Sum (page 169) 96 64 4572686 := join (a:=96) (n:=32) (m:=32) (z:=3981113) (w:=591573) p169x3_4 p169x4_5
private theorem p169x5_6 : Sum (page 169) 160 32 191714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x6_7 : Sum (page 169) 192 32 (-2593233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x5_7 : Sum (page 169) 160 64 (-2401519) := join (a:=160) (n:=32) (m:=32) (z:=191714) (w:=(-2593233)) p169x5_6 p169x6_7
private theorem p169x3_7 : Sum (page 169) 96 128 2171167 := join (a:=96) (n:=64) (m:=64) (z:=4572686) (w:=(-2401519)) p169x3_5 p169x5_7
private theorem p169x0_7 : Sum (page 169) 0 224 (-2383389) := join (a:=0) (n:=96) (m:=128) (z:=(-4554556)) (w:=2171167) p169x0_3 p169x3_7
private theorem p169x7_8 : Sum (page 169) 224 32 2862488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x8_9 : Sum (page 169) 256 32 2323080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x7_9 : Sum (page 169) 224 64 5185568 := join (a:=224) (n:=32) (m:=32) (z:=2862488) (w:=2323080) p169x7_8 p169x8_9
private theorem p169x9_10 : Sum (page 169) 288 32 (-4124008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x10_11 : Sum (page 169) 320 32 (-1330336) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x9_11 : Sum (page 169) 288 64 (-5454344) := join (a:=288) (n:=32) (m:=32) (z:=(-4124008)) (w:=(-1330336)) p169x9_10 p169x10_11
private theorem p169x7_11 : Sum (page 169) 224 128 (-268776) := join (a:=224) (n:=64) (m:=64) (z:=5185568) (w:=(-5454344)) p169x7_9 p169x9_11
private theorem p169x11_12 : Sum (page 169) 352 32 2478578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x12_13 : Sum (page 169) 384 32 1894792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x11_13 : Sum (page 169) 352 64 4373370 := join (a:=352) (n:=32) (m:=32) (z:=2478578) (w:=1894792) p169x11_12 p169x12_13
private theorem p169x13_14 : Sum (page 169) 416 32 (-58940) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x14_15 : Sum (page 169) 448 32 (-1317875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x13_15 : Sum (page 169) 416 64 (-1376815) := join (a:=416) (n:=32) (m:=32) (z:=(-58940)) (w:=(-1317875)) p169x13_14 p169x14_15
private theorem p169x11_15 : Sum (page 169) 352 128 2996555 := join (a:=352) (n:=64) (m:=64) (z:=4373370) (w:=(-1376815)) p169x11_13 p169x13_15
private theorem p169x7_15 : Sum (page 169) 224 256 2727779 := join (a:=224) (n:=128) (m:=128) (z:=(-268776)) (w:=2996555) p169x7_11 p169x11_15
private theorem p169x0_15 : Sum (page 169) 0 480 344390 := join (a:=0) (n:=224) (m:=256) (z:=(-2383389)) (w:=2727779) p169x0_7 p169x7_15
private theorem p169x15_16 : Sum (page 169) 480 32 (-1678690) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x16_17 : Sum (page 169) 512 32 1434732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x15_17 : Sum (page 169) 480 64 (-243958) := join (a:=480) (n:=32) (m:=32) (z:=(-1678690)) (w:=1434732) p169x15_16 p169x16_17
private theorem p169x17_18 : Sum (page 169) 544 32 (-1720722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x18_19 : Sum (page 169) 576 32 (-33951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x17_19 : Sum (page 169) 544 64 (-1754673) := join (a:=544) (n:=32) (m:=32) (z:=(-1720722)) (w:=(-33951)) p169x17_18 p169x18_19
private theorem p169x15_19 : Sum (page 169) 480 128 (-1998631) := join (a:=480) (n:=64) (m:=64) (z:=(-243958)) (w:=(-1754673)) p169x15_17 p169x17_19
private theorem p169x19_20 : Sum (page 169) 608 32 2875399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x20_21 : Sum (page 169) 640 32 251171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x19_21 : Sum (page 169) 608 64 3126570 := join (a:=608) (n:=32) (m:=32) (z:=2875399) (w:=251171) p169x19_20 p169x20_21
private theorem p169x21_22 : Sum (page 169) 672 32 (-358631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x22_23 : Sum (page 169) 704 32 (-193468) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x21_23 : Sum (page 169) 672 64 (-552099) := join (a:=672) (n:=32) (m:=32) (z:=(-358631)) (w:=(-193468)) p169x21_22 p169x22_23
private theorem p169x19_23 : Sum (page 169) 608 128 2574471 := join (a:=608) (n:=64) (m:=64) (z:=3126570) (w:=(-552099)) p169x19_21 p169x21_23
private theorem p169x15_23 : Sum (page 169) 480 256 575840 := join (a:=480) (n:=128) (m:=128) (z:=(-1998631)) (w:=2574471) p169x15_19 p169x19_23
private theorem p169x23_24 : Sum (page 169) 736 32 (-590488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x24_25 : Sum (page 169) 768 32 (-837963) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x23_25 : Sum (page 169) 736 64 (-1428451) := join (a:=736) (n:=32) (m:=32) (z:=(-590488)) (w:=(-837963)) p169x23_24 p169x24_25
private theorem p169x25_26 : Sum (page 169) 800 32 (-601483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x26_27 : Sum (page 169) 832 32 330705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x25_27 : Sum (page 169) 800 64 (-270778) := join (a:=800) (n:=32) (m:=32) (z:=(-601483)) (w:=330705) p169x25_26 p169x26_27
private theorem p169x23_27 : Sum (page 169) 736 128 (-1699229) := join (a:=736) (n:=64) (m:=64) (z:=(-1428451)) (w:=(-270778)) p169x23_25 p169x25_27
private theorem p169x27_28 : Sum (page 169) 864 32 (-502344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x28_29 : Sum (page 169) 896 32 374663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x27_29 : Sum (page 169) 864 64 (-127681) := join (a:=864) (n:=32) (m:=32) (z:=(-502344)) (w:=374663) p169x27_28 p169x28_29
private theorem p169x29_30 : Sum (page 169) 928 32 1731213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x30_31 : Sum (page 169) 960 16 456996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p169x29_31 : Sum (page 169) 928 48 2188209 := join (a:=928) (n:=32) (m:=16) (z:=1731213) (w:=456996) p169x29_30 p169x30_31
private theorem p169x27_31 : Sum (page 169) 864 112 2060528 := join (a:=864) (n:=64) (m:=48) (z:=(-127681)) (w:=2188209) p169x27_29 p169x29_31
private theorem p169x23_31 : Sum (page 169) 736 240 361299 := join (a:=736) (n:=128) (m:=112) (z:=(-1699229)) (w:=2060528) p169x23_27 p169x27_31
private theorem p169x15_31 : Sum (page 169) 480 496 937139 := join (a:=480) (n:=256) (m:=240) (z:=575840) (w:=361299) p169x15_23 p169x23_31
private theorem p169x0_31 : Sum (page 169) 0 976 1281529 := join (a:=0) (n:=480) (m:=496) (z:=344390) (w:=937139) p169x0_15 p169x15_31
private theorem r169 : Mixed 169 170 := rect_one (certify (K:=5920) (blocks:=976) (s:=68232) (t:=1281529) (by decide +kernel) s169x0_31 p169x0_31 (by decide +kernel))
private theorem g169 : Mixed 170 173 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s173x0_1 : Sum (candidate 173) 1 192 (-12005) := checked (by decide +kernel)
private theorem s173x1_2 : Sum (candidate 173) 193 192 17106 := checked (by decide +kernel)
private theorem s173x2_3 : Sum (candidate 173) 385 192 5149 := checked (by decide +kernel)
private theorem s173x1_3 : Sum (candidate 173) 193 384 22255 := join (a:=193) (n:=192) (m:=192) (z:=17106) (w:=5149) s173x1_2 s173x2_3
private theorem s173x0_3 : Sum (candidate 173) 1 576 10250 := join (a:=1) (n:=192) (m:=384) (z:=(-12005)) (w:=22255) s173x0_1 s173x1_3
private theorem s173x3_4 : Sum (candidate 173) 577 192 (-16616) := checked (by decide +kernel)
private theorem s173x4_5 : Sum (candidate 173) 769 192 25379 := checked (by decide +kernel)
private theorem s173x3_5 : Sum (candidate 173) 577 384 8763 := join (a:=577) (n:=192) (m:=192) (z:=(-16616)) (w:=25379) s173x3_4 s173x4_5
private theorem s173x5_6 : Sum (candidate 173) 961 192 (-41218) := checked (by decide +kernel)
private theorem s173x6_7 : Sum (candidate 173) 1153 192 16660 := checked (by decide +kernel)
private theorem s173x5_7 : Sum (candidate 173) 961 384 (-24558) := join (a:=961) (n:=192) (m:=192) (z:=(-41218)) (w:=16660) s173x5_6 s173x6_7
private theorem s173x3_7 : Sum (candidate 173) 577 768 (-15795) := join (a:=577) (n:=384) (m:=384) (z:=8763) (w:=(-24558)) s173x3_5 s173x5_7
private theorem s173x0_7 : Sum (candidate 173) 1 1344 (-5545) := join (a:=1) (n:=576) (m:=768) (z:=10250) (w:=(-15795)) s173x0_3 s173x3_7
private theorem s173x7_8 : Sum (candidate 173) 1345 192 32498 := checked (by decide +kernel)
private theorem s173x8_9 : Sum (candidate 173) 1537 192 (-22440) := checked (by decide +kernel)
private theorem s173x7_9 : Sum (candidate 173) 1345 384 10058 := join (a:=1345) (n:=192) (m:=192) (z:=32498) (w:=(-22440)) s173x7_8 s173x8_9
private theorem s173x9_10 : Sum (candidate 173) 1729 192 (-31388) := checked (by decide +kernel)
private theorem s173x10_11 : Sum (candidate 173) 1921 192 3360 := checked (by decide +kernel)
private theorem s173x9_11 : Sum (candidate 173) 1729 384 (-28028) := join (a:=1729) (n:=192) (m:=192) (z:=(-31388)) (w:=3360) s173x9_10 s173x10_11
private theorem s173x7_11 : Sum (candidate 173) 1345 768 (-17970) := join (a:=1345) (n:=384) (m:=384) (z:=10058) (w:=(-28028)) s173x7_9 s173x9_11
private theorem s173x11_12 : Sum (candidate 173) 2113 192 36167 := checked (by decide +kernel)
private theorem s173x12_13 : Sum (candidate 173) 2305 192 46928 := checked (by decide +kernel)
private theorem s173x11_13 : Sum (candidate 173) 2113 384 83095 := join (a:=2113) (n:=192) (m:=192) (z:=36167) (w:=46928) s173x11_12 s173x12_13
private theorem s173x13_14 : Sum (candidate 173) 2497 192 (-45524) := checked (by decide +kernel)
private theorem s173x14_15 : Sum (candidate 173) 2689 192 (-68242) := checked (by decide +kernel)
private theorem s173x13_15 : Sum (candidate 173) 2497 384 (-113766) := join (a:=2497) (n:=192) (m:=192) (z:=(-45524)) (w:=(-68242)) s173x13_14 s173x14_15
private theorem s173x11_15 : Sum (candidate 173) 2113 768 (-30671) := join (a:=2113) (n:=384) (m:=384) (z:=83095) (w:=(-113766)) s173x11_13 s173x13_15
private theorem s173x7_15 : Sum (candidate 173) 1345 1536 (-48641) := join (a:=1345) (n:=768) (m:=768) (z:=(-17970)) (w:=(-30671)) s173x7_11 s173x11_15
private theorem s173x0_15 : Sum (candidate 173) 1 2880 (-54186) := join (a:=1) (n:=1344) (m:=1536) (z:=(-5545)) (w:=(-48641)) s173x0_7 s173x7_15
private theorem s173x15_16 : Sum (candidate 173) 2881 192 (-29447) := checked (by decide +kernel)
private theorem s173x16_17 : Sum (candidate 173) 3073 192 65678 := checked (by decide +kernel)
private theorem s173x15_17 : Sum (candidate 173) 2881 384 36231 := join (a:=2881) (n:=192) (m:=192) (z:=(-29447)) (w:=65678) s173x15_16 s173x16_17
private theorem s173x17_18 : Sum (candidate 173) 3265 192 42148 := checked (by decide +kernel)
private theorem s173x18_19 : Sum (candidate 173) 3457 192 30427 := checked (by decide +kernel)
private theorem s173x17_19 : Sum (candidate 173) 3265 384 72575 := join (a:=3265) (n:=192) (m:=192) (z:=42148) (w:=30427) s173x17_18 s173x18_19
private theorem s173x15_19 : Sum (candidate 173) 2881 768 108806 := join (a:=2881) (n:=384) (m:=384) (z:=36231) (w:=72575) s173x15_17 s173x17_19
private theorem s173x19_20 : Sum (candidate 173) 3649 192 (-26699) := checked (by decide +kernel)
private theorem s173x20_21 : Sum (candidate 173) 3841 192 (-23322) := checked (by decide +kernel)
private theorem s173x19_21 : Sum (candidate 173) 3649 384 (-50021) := join (a:=3649) (n:=192) (m:=192) (z:=(-26699)) (w:=(-23322)) s173x19_20 s173x20_21
private theorem s173x21_22 : Sum (candidate 173) 4033 192 (-14525) := checked (by decide +kernel)
private theorem s173x22_23 : Sum (candidate 173) 4225 192 (-11300) := checked (by decide +kernel)
private theorem s173x21_23 : Sum (candidate 173) 4033 384 (-25825) := join (a:=4033) (n:=192) (m:=192) (z:=(-14525)) (w:=(-11300)) s173x21_22 s173x22_23
private theorem s173x19_23 : Sum (candidate 173) 3649 768 (-75846) := join (a:=3649) (n:=384) (m:=384) (z:=(-50021)) (w:=(-25825)) s173x19_21 s173x21_23
private theorem s173x15_23 : Sum (candidate 173) 2881 1536 32960 := join (a:=2881) (n:=768) (m:=768) (z:=108806) (w:=(-75846)) s173x15_19 s173x19_23
private theorem s173x23_24 : Sum (candidate 173) 4417 192 (-27111) := checked (by decide +kernel)
private theorem s173x24_25 : Sum (candidate 173) 4609 192 (-6128) := checked (by decide +kernel)
private theorem s173x23_25 : Sum (candidate 173) 4417 384 (-33239) := join (a:=4417) (n:=192) (m:=192) (z:=(-27111)) (w:=(-6128)) s173x23_24 s173x24_25
private theorem s173x25_26 : Sum (candidate 173) 4801 192 (-15492) := checked (by decide +kernel)
private theorem s173x26_27 : Sum (candidate 173) 4993 192 5124 := checked (by decide +kernel)
private theorem s173x25_27 : Sum (candidate 173) 4801 384 (-10368) := join (a:=4801) (n:=192) (m:=192) (z:=(-15492)) (w:=5124) s173x25_26 s173x26_27
private theorem s173x23_27 : Sum (candidate 173) 4417 768 (-43607) := join (a:=4417) (n:=384) (m:=384) (z:=(-33239)) (w:=(-10368)) s173x23_25 s173x25_27
private theorem s173x27_28 : Sum (candidate 173) 5185 192 39567 := checked (by decide +kernel)
private theorem s173x28_29 : Sum (candidate 173) 5377 192 62387 := checked (by decide +kernel)
private theorem s173x27_29 : Sum (candidate 173) 5185 384 101954 := join (a:=5185) (n:=192) (m:=192) (z:=39567) (w:=62387) s173x27_28 s173x28_29
private theorem s173x29_30 : Sum (candidate 173) 5569 192 24392 := checked (by decide +kernel)
private theorem s173x30_31 : Sum (candidate 173) 5761 23 4990 := checked (by decide +kernel)
private theorem s173x29_31 : Sum (candidate 173) 5569 215 29382 := join (a:=5569) (n:=192) (m:=23) (z:=24392) (w:=4990) s173x29_30 s173x30_31
private theorem s173x27_31 : Sum (candidate 173) 5185 599 131336 := join (a:=5185) (n:=384) (m:=215) (z:=101954) (w:=29382) s173x27_29 s173x29_31
private theorem s173x23_31 : Sum (candidate 173) 4417 1367 87729 := join (a:=4417) (n:=768) (m:=599) (z:=(-43607)) (w:=131336) s173x23_27 s173x27_31
private theorem s173x15_31 : Sum (candidate 173) 2881 2903 120689 := join (a:=2881) (n:=1536) (m:=1367) (z:=32960) (w:=87729) s173x15_23 s173x23_31
private theorem s173x0_31 : Sum (candidate 173) 1 5783 66503 := join (a:=1) (n:=2880) (m:=2903) (z:=(-54186)) (w:=120689) s173x0_15 s173x15_31
private theorem p173x0_1 : Sum (page 173) 0 32 5324996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x1_2 : Sum (page 173) 32 32 (-4290980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x2_3 : Sum (page 173) 64 32 (-5483237) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x1_3 : Sum (page 173) 32 64 (-9774217) := join (a:=32) (n:=32) (m:=32) (z:=(-4290980)) (w:=(-5483237)) p173x1_2 p173x2_3
private theorem p173x0_3 : Sum (page 173) 0 96 (-4449221) := join (a:=0) (n:=32) (m:=64) (z:=5324996) (w:=(-9774217)) p173x0_1 p173x1_3
private theorem p173x3_4 : Sum (page 173) 96 32 3889099 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x4_5 : Sum (page 173) 128 32 577810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x3_5 : Sum (page 173) 96 64 4466909 := join (a:=96) (n:=32) (m:=32) (z:=3889099) (w:=577810) p173x3_4 p173x4_5
private theorem p173x5_6 : Sum (page 173) 160 32 187240 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x6_7 : Sum (page 173) 192 32 (-2533280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x5_7 : Sum (page 173) 160 64 (-2346040) := join (a:=160) (n:=32) (m:=32) (z:=187240) (w:=(-2533280)) p173x5_6 p173x6_7
private theorem p173x3_7 : Sum (page 173) 96 128 2120869 := join (a:=96) (n:=64) (m:=64) (z:=4466909) (w:=(-2346040)) p173x3_5 p173x5_7
private theorem p173x0_7 : Sum (page 173) 0 224 (-2328352) := join (a:=0) (n:=96) (m:=128) (z:=(-4449221)) (w:=2120869) p173x0_3 p173x3_7
private theorem p173x7_8 : Sum (page 173) 224 32 2796239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x8_9 : Sum (page 173) 256 32 2269386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x7_9 : Sum (page 173) 224 64 5065625 := join (a:=224) (n:=32) (m:=32) (z:=2796239) (w:=2269386) p173x7_8 p173x8_9
private theorem p173x9_10 : Sum (page 173) 288 32 (-4028682) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x10_11 : Sum (page 173) 320 32 (-1299635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x9_11 : Sum (page 173) 288 64 (-5328317) := join (a:=288) (n:=32) (m:=32) (z:=(-4028682)) (w:=(-1299635)) p173x9_10 p173x10_11
private theorem p173x7_11 : Sum (page 173) 224 128 (-262692) := join (a:=224) (n:=64) (m:=64) (z:=5065625) (w:=(-5328317)) p173x7_9 p173x9_11
private theorem p173x11_12 : Sum (page 173) 352 32 2421266 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x12_13 : Sum (page 173) 384 32 1851068 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x11_13 : Sum (page 173) 352 64 4272334 := join (a:=352) (n:=32) (m:=32) (z:=2421266) (w:=1851068) p173x11_12 p173x12_13
private theorem p173x13_14 : Sum (page 173) 416 32 (-57581) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x14_15 : Sum (page 173) 448 32 (-1287338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x13_15 : Sum (page 173) 416 64 (-1344919) := join (a:=416) (n:=32) (m:=32) (z:=(-57581)) (w:=(-1287338)) p173x13_14 p173x14_15
private theorem p173x11_15 : Sum (page 173) 352 128 2927415 := join (a:=352) (n:=64) (m:=64) (z:=4272334) (w:=(-1344919)) p173x11_13 p173x13_15
private theorem p173x7_15 : Sum (page 173) 224 256 2664723 := join (a:=224) (n:=128) (m:=128) (z:=(-262692)) (w:=2927415) p173x7_11 p173x11_15
private theorem p173x0_15 : Sum (page 173) 0 480 336371 := join (a:=0) (n:=224) (m:=256) (z:=(-2328352)) (w:=2664723) p173x0_7 p173x7_15
private theorem p173x15_16 : Sum (page 173) 480 32 (-1639759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x16_17 : Sum (page 173) 512 32 1401530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x15_17 : Sum (page 173) 480 64 (-238229) := join (a:=480) (n:=32) (m:=32) (z:=(-1639759)) (w:=1401530) p173x15_16 p173x16_17
private theorem p173x17_18 : Sum (page 173) 544 32 (-1680870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x18_19 : Sum (page 173) 576 32 (-33108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x17_19 : Sum (page 173) 544 64 (-1713978) := join (a:=544) (n:=32) (m:=32) (z:=(-1680870)) (w:=(-33108)) p173x17_18 p173x18_19
private theorem p173x15_19 : Sum (page 173) 480 128 (-1952207) := join (a:=480) (n:=64) (m:=64) (z:=(-238229)) (w:=(-1713978)) p173x15_17 p173x17_19
private theorem p173x19_20 : Sum (page 173) 608 32 2808919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x20_21 : Sum (page 173) 640 32 245340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x19_21 : Sum (page 173) 608 64 3054259 := join (a:=608) (n:=32) (m:=32) (z:=2808919) (w:=245340) p173x19_20 p173x20_21
private theorem p173x21_22 : Sum (page 173) 672 32 (-350326) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x22_23 : Sum (page 173) 704 32 (-188963) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x21_23 : Sum (page 173) 672 64 (-539289) := join (a:=672) (n:=32) (m:=32) (z:=(-350326)) (w:=(-188963)) p173x21_22 p173x22_23
private theorem p173x19_23 : Sum (page 173) 608 128 2514970 := join (a:=608) (n:=64) (m:=64) (z:=3054259) (w:=(-539289)) p173x19_21 p173x21_23
private theorem p173x15_23 : Sum (page 173) 480 256 562763 := join (a:=480) (n:=128) (m:=128) (z:=(-1952207)) (w:=2514970) p173x15_19 p173x19_23
private theorem p173x23_24 : Sum (page 173) 736 32 (-576849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x24_25 : Sum (page 173) 768 32 (-818666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x23_25 : Sum (page 173) 736 64 (-1395515) := join (a:=736) (n:=32) (m:=32) (z:=(-576849)) (w:=(-818666)) p173x23_24 p173x24_25
private theorem p173x25_26 : Sum (page 173) 800 32 (-587643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x26_27 : Sum (page 173) 832 32 323104 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x25_27 : Sum (page 173) 800 64 (-264539) := join (a:=800) (n:=32) (m:=32) (z:=(-587643)) (w:=323104) p173x25_26 p173x26_27
private theorem p173x23_27 : Sum (page 173) 736 128 (-1660054) := join (a:=736) (n:=64) (m:=64) (z:=(-1395515)) (w:=(-264539)) p173x23_25 p173x25_27
private theorem p173x27_28 : Sum (page 173) 864 32 (-490730) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x28_29 : Sum (page 173) 896 32 365989 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x27_29 : Sum (page 173) 864 64 (-124741) := join (a:=864) (n:=32) (m:=32) (z:=(-490730)) (w:=365989) p173x27_28 p173x28_29
private theorem p173x29_30 : Sum (page 173) 928 32 1691223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x30_31 : Sum (page 173) 960 16 446460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p173x29_31 : Sum (page 173) 928 48 2137683 := join (a:=928) (n:=32) (m:=16) (z:=1691223) (w:=446460) p173x29_30 p173x30_31
private theorem p173x27_31 : Sum (page 173) 864 112 2012942 := join (a:=864) (n:=64) (m:=48) (z:=(-124741)) (w:=2137683) p173x27_29 p173x29_31
private theorem p173x23_31 : Sum (page 173) 736 240 352888 := join (a:=736) (n:=128) (m:=112) (z:=(-1660054)) (w:=2012942) p173x23_27 p173x27_31
private theorem p173x15_31 : Sum (page 173) 480 496 915651 := join (a:=480) (n:=256) (m:=240) (z:=562763) (w:=352888) p173x15_23 p173x23_31
private theorem p173x0_31 : Sum (page 173) 0 976 1252022 := join (a:=0) (n:=480) (m:=496) (z:=336371) (w:=915651) p173x0_15 p173x15_31
private theorem r173 : Mixed 173 174 := rect_one (certify (K:=5783) (blocks:=976) (s:=66503) (t:=1252022) (by decide +kernel) s173x0_31 p173x0_31 (by decide +kernel))
private theorem g173 : Mixed 174 179 := from_sparse (skip_interval (n:=5) (w:=0x20182c0e02) (by decide +kernel))
private theorem s179x0_1 : Sum (candidate 179) 1 192 (-11127) := checked (by decide +kernel)
private theorem s179x1_2 : Sum (candidate 179) 193 192 24990 := checked (by decide +kernel)
private theorem s179x2_3 : Sum (candidate 179) 385 192 9354 := checked (by decide +kernel)
private theorem s179x1_3 : Sum (candidate 179) 193 384 34344 := join (a:=193) (n:=192) (m:=192) (z:=24990) (w:=9354) s179x1_2 s179x2_3
private theorem s179x0_3 : Sum (candidate 179) 1 576 23217 := join (a:=1) (n:=192) (m:=384) (z:=(-11127)) (w:=34344) s179x0_1 s179x1_3
private theorem s179x3_4 : Sum (candidate 179) 577 192 (-40962) := checked (by decide +kernel)
private theorem s179x4_5 : Sum (candidate 179) 769 192 46900 := checked (by decide +kernel)
private theorem s179x3_5 : Sum (candidate 179) 577 384 5938 := join (a:=577) (n:=192) (m:=192) (z:=(-40962)) (w:=46900) s179x3_4 s179x4_5
private theorem s179x5_6 : Sum (candidate 179) 961 192 (-69241) := checked (by decide +kernel)
private theorem s179x6_7 : Sum (candidate 179) 1153 192 45706 := checked (by decide +kernel)
private theorem s179x5_7 : Sum (candidate 179) 961 384 (-23535) := join (a:=961) (n:=192) (m:=192) (z:=(-69241)) (w:=45706) s179x5_6 s179x6_7
private theorem s179x3_7 : Sum (candidate 179) 577 768 (-17597) := join (a:=577) (n:=384) (m:=384) (z:=5938) (w:=(-23535)) s179x3_5 s179x5_7
private theorem s179x0_7 : Sum (candidate 179) 1 1344 5620 := join (a:=1) (n:=576) (m:=768) (z:=23217) (w:=(-17597)) s179x0_3 s179x3_7
private theorem s179x7_8 : Sum (candidate 179) 1345 192 20778 := checked (by decide +kernel)
private theorem s179x8_9 : Sum (candidate 179) 1537 192 (-53812) := checked (by decide +kernel)
private theorem s179x7_9 : Sum (candidate 179) 1345 384 (-33034) := join (a:=1345) (n:=192) (m:=192) (z:=20778) (w:=(-53812)) s179x7_8 s179x8_9
private theorem s179x9_10 : Sum (candidate 179) 1729 192 4490 := checked (by decide +kernel)
private theorem s179x10_11 : Sum (candidate 179) 1921 192 3875 := checked (by decide +kernel)
private theorem s179x9_11 : Sum (candidate 179) 1729 384 8365 := join (a:=1729) (n:=192) (m:=192) (z:=4490) (w:=3875) s179x9_10 s179x10_11
private theorem s179x7_11 : Sum (candidate 179) 1345 768 (-24669) := join (a:=1345) (n:=384) (m:=384) (z:=(-33034)) (w:=8365) s179x7_9 s179x9_11
private theorem s179x11_12 : Sum (candidate 179) 2113 192 56518 := checked (by decide +kernel)
private theorem s179x12_13 : Sum (candidate 179) 2305 192 3011 := checked (by decide +kernel)
private theorem s179x11_13 : Sum (candidate 179) 2113 384 59529 := join (a:=2113) (n:=192) (m:=192) (z:=56518) (w:=3011) s179x11_12 s179x12_13
private theorem s179x13_14 : Sum (candidate 179) 2497 192 (-62464) := checked (by decide +kernel)
private theorem s179x14_15 : Sum (candidate 179) 2689 192 (-53723) := checked (by decide +kernel)
private theorem s179x13_15 : Sum (candidate 179) 2497 384 (-116187) := join (a:=2497) (n:=192) (m:=192) (z:=(-62464)) (w:=(-53723)) s179x13_14 s179x14_15
private theorem s179x11_15 : Sum (candidate 179) 2113 768 (-56658) := join (a:=2113) (n:=384) (m:=384) (z:=59529) (w:=(-116187)) s179x11_13 s179x13_15
private theorem s179x7_15 : Sum (candidate 179) 1345 1536 (-81327) := join (a:=1345) (n:=768) (m:=768) (z:=(-24669)) (w:=(-56658)) s179x7_11 s179x11_15
private theorem s179x0_15 : Sum (candidate 179) 1 2880 (-75707) := join (a:=1) (n:=1344) (m:=1536) (z:=5620) (w:=(-81327)) s179x0_7 s179x7_15
private theorem s179x15_16 : Sum (candidate 179) 2881 192 22103 := checked (by decide +kernel)
private theorem s179x16_17 : Sum (candidate 179) 3073 192 67249 := checked (by decide +kernel)
private theorem s179x17_18 : Sum (candidate 179) 3265 192 28658 := checked (by decide +kernel)
private theorem s179x16_18 : Sum (candidate 179) 3073 384 95907 := join (a:=3073) (n:=192) (m:=192) (z:=67249) (w:=28658) s179x16_17 s179x17_18
private theorem s179x15_18 : Sum (candidate 179) 2881 576 118010 := join (a:=2881) (n:=192) (m:=384) (z:=22103) (w:=95907) s179x15_16 s179x16_18
private theorem s179x18_19 : Sum (candidate 179) 3457 192 3267 := checked (by decide +kernel)
private theorem s179x19_20 : Sum (candidate 179) 3649 192 (-38016) := checked (by decide +kernel)
private theorem s179x18_20 : Sum (candidate 179) 3457 384 (-34749) := join (a:=3457) (n:=192) (m:=192) (z:=3267) (w:=(-38016)) s179x18_19 s179x19_20
private theorem s179x20_21 : Sum (candidate 179) 3841 192 (-14270) := checked (by decide +kernel)
private theorem s179x21_22 : Sum (candidate 179) 4033 192 (-9283) := checked (by decide +kernel)
private theorem s179x20_22 : Sum (candidate 179) 3841 384 (-23553) := join (a:=3841) (n:=192) (m:=192) (z:=(-14270)) (w:=(-9283)) s179x20_21 s179x21_22
private theorem s179x18_22 : Sum (candidate 179) 3457 768 (-58302) := join (a:=3457) (n:=384) (m:=384) (z:=(-34749)) (w:=(-23553)) s179x18_20 s179x20_22
private theorem s179x15_22 : Sum (candidate 179) 2881 1344 59708 := join (a:=2881) (n:=576) (m:=768) (z:=118010) (w:=(-58302)) s179x15_18 s179x18_22
private theorem s179x22_23 : Sum (candidate 179) 4225 192 (-26660) := checked (by decide +kernel)
private theorem s179x23_24 : Sum (candidate 179) 4417 192 (-8558) := checked (by decide +kernel)
private theorem s179x22_24 : Sum (candidate 179) 4225 384 (-35218) := join (a:=4225) (n:=192) (m:=192) (z:=(-26660)) (w:=(-8558)) s179x22_23 s179x23_24
private theorem s179x24_25 : Sum (candidate 179) 4609 192 (-16686) := checked (by decide +kernel)
private theorem s179x25_26 : Sum (candidate 179) 4801 192 5682 := checked (by decide +kernel)
private theorem s179x24_26 : Sum (candidate 179) 4609 384 (-11004) := join (a:=4609) (n:=192) (m:=192) (z:=(-16686)) (w:=5682) s179x24_25 s179x25_26
private theorem s179x22_26 : Sum (candidate 179) 4225 768 (-46222) := join (a:=4225) (n:=384) (m:=384) (z:=(-35218)) (w:=(-11004)) s179x22_24 s179x24_26
private theorem s179x26_27 : Sum (candidate 179) 4993 192 33898 := checked (by decide +kernel)
private theorem s179x27_28 : Sum (candidate 179) 5185 192 63206 := checked (by decide +kernel)
private theorem s179x26_28 : Sum (candidate 179) 4993 384 97104 := join (a:=4993) (n:=192) (m:=192) (z:=33898) (w:=63206) s179x26_27 s179x27_28
private theorem s179x28_29 : Sum (candidate 179) 5377 192 24966 := checked (by decide +kernel)
private theorem s179x29_30 : Sum (candidate 179) 5569 21 4537 := checked (by decide +kernel)
private theorem s179x28_30 : Sum (candidate 179) 5377 213 29503 := join (a:=5377) (n:=192) (m:=21) (z:=24966) (w:=4537) s179x28_29 s179x29_30
private theorem s179x26_30 : Sum (candidate 179) 4993 597 126607 := join (a:=4993) (n:=384) (m:=213) (z:=97104) (w:=29503) s179x26_28 s179x28_30
private theorem s179x22_30 : Sum (candidate 179) 4225 1365 80385 := join (a:=4225) (n:=768) (m:=597) (z:=(-46222)) (w:=126607) s179x22_26 s179x26_30
private theorem s179x15_30 : Sum (candidate 179) 2881 2709 140093 := join (a:=2881) (n:=1344) (m:=1365) (z:=59708) (w:=80385) s179x15_22 s179x22_30
private theorem s179x0_30 : Sum (candidate 179) 1 5589 64386 := join (a:=1) (n:=2880) (m:=2709) (z:=(-75707)) (w:=140093) s179x0_15 s179x15_30
private theorem p179x0_1 : Sum (page 179) 0 32 5146481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x1_2 : Sum (page 179) 32 32 (-4147212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x2_3 : Sum (page 179) 64 32 (-5299395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x1_3 : Sum (page 179) 32 64 (-9446607) := join (a:=32) (n:=32) (m:=32) (z:=(-4147212)) (w:=(-5299395)) p179x1_2 p179x2_3
private theorem p179x0_3 : Sum (page 179) 0 96 (-4300126) := join (a:=0) (n:=32) (m:=64) (z:=5146481) (w:=(-9446607)) p179x0_1 p179x1_3
private theorem p179x3_4 : Sum (page 179) 96 32 3758706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x4_5 : Sum (page 179) 128 32 558509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x3_5 : Sum (page 179) 96 64 4317215 := join (a:=96) (n:=32) (m:=32) (z:=3758706) (w:=558509) p179x3_4 p179x4_5
private theorem p179x5_6 : Sum (page 179) 160 32 181056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x6_7 : Sum (page 179) 192 32 (-2448370) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x5_7 : Sum (page 179) 160 64 (-2267314) := join (a:=160) (n:=32) (m:=32) (z:=181056) (w:=(-2448370)) p179x5_6 p179x6_7
private theorem p179x3_7 : Sum (page 179) 96 128 2049901 := join (a:=96) (n:=64) (m:=64) (z:=4317215) (w:=(-2267314)) p179x3_5 p179x5_7
private theorem p179x0_7 : Sum (page 179) 0 224 (-2250225) := join (a:=0) (n:=96) (m:=128) (z:=(-4300126)) (w:=2049901) p179x0_3 p179x3_7
private theorem p179x7_8 : Sum (page 179) 224 32 2702573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x8_9 : Sum (page 179) 256 32 2193269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x7_9 : Sum (page 179) 224 64 4895842 := join (a:=224) (n:=32) (m:=32) (z:=2702573) (w:=2193269) p179x7_8 p179x8_9
private theorem p179x9_10 : Sum (page 179) 288 32 (-3893571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x10_11 : Sum (page 179) 320 32 (-1255911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x9_11 : Sum (page 179) 288 64 (-5149482) := join (a:=288) (n:=32) (m:=32) (z:=(-3893571)) (w:=(-1255911)) p179x9_10 p179x10_11
private theorem p179x7_11 : Sum (page 179) 224 128 (-253640) := join (a:=224) (n:=64) (m:=64) (z:=4895842) (w:=(-5149482)) p179x7_9 p179x9_11
private theorem p179x11_12 : Sum (page 179) 352 32 2340150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x12_13 : Sum (page 179) 384 32 1788957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x11_13 : Sum (page 179) 352 64 4129107 := join (a:=352) (n:=32) (m:=32) (z:=2340150) (w:=1788957) p179x11_12 p179x12_13
private theorem p179x13_14 : Sum (page 179) 416 32 (-55637) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x14_15 : Sum (page 179) 448 32 (-1244247) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x13_15 : Sum (page 179) 416 64 (-1299884) := join (a:=416) (n:=32) (m:=32) (z:=(-55637)) (w:=(-1244247)) p179x13_14 p179x14_15
private theorem p179x11_15 : Sum (page 179) 352 128 2829223 := join (a:=352) (n:=64) (m:=64) (z:=4129107) (w:=(-1299884)) p179x11_13 p179x13_15
private theorem p179x7_15 : Sum (page 179) 224 256 2575583 := join (a:=224) (n:=128) (m:=128) (z:=(-253640)) (w:=2829223) p179x7_11 p179x11_15
private theorem p179x0_15 : Sum (page 179) 0 480 325358 := join (a:=0) (n:=224) (m:=256) (z:=(-2250225)) (w:=2575583) p179x0_7 p179x7_15
private theorem p179x15_16 : Sum (page 179) 480 32 (-1584873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x16_17 : Sum (page 179) 512 32 1354615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x15_17 : Sum (page 179) 480 64 (-230258) := join (a:=480) (n:=32) (m:=32) (z:=(-1584873)) (w:=1354615) p179x15_16 p179x16_17
private theorem p179x17_18 : Sum (page 179) 544 32 (-1624553) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x18_19 : Sum (page 179) 576 32 (-32038) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x17_19 : Sum (page 179) 544 64 (-1656591) := join (a:=544) (n:=32) (m:=32) (z:=(-1624553)) (w:=(-32038)) p179x17_18 p179x18_19
private theorem p179x15_19 : Sum (page 179) 480 128 (-1886849) := join (a:=480) (n:=64) (m:=64) (z:=(-230258)) (w:=(-1656591)) p179x15_17 p179x17_19
private theorem p179x19_20 : Sum (page 179) 608 32 2714695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x20_21 : Sum (page 179) 640 32 237063 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x19_21 : Sum (page 179) 608 64 2951758 := join (a:=608) (n:=32) (m:=32) (z:=2714695) (w:=237063) p179x19_20 p179x20_21
private theorem p179x21_22 : Sum (page 179) 672 32 (-338611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x22_23 : Sum (page 179) 704 32 (-182624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x21_23 : Sum (page 179) 672 64 (-521235) := join (a:=672) (n:=32) (m:=32) (z:=(-338611)) (w:=(-182624)) p179x21_22 p179x22_23
private theorem p179x19_23 : Sum (page 179) 608 128 2430523 := join (a:=608) (n:=64) (m:=64) (z:=2951758) (w:=(-521235)) p179x19_21 p179x21_23
private theorem p179x15_23 : Sum (page 179) 480 256 543674 := join (a:=480) (n:=128) (m:=128) (z:=(-1886849)) (w:=2430523) p179x15_19 p179x19_23
private theorem p179x23_24 : Sum (page 179) 736 32 (-557508) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x24_25 : Sum (page 179) 768 32 (-791200) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x23_25 : Sum (page 179) 736 64 (-1348708) := join (a:=736) (n:=32) (m:=32) (z:=(-557508)) (w:=(-791200)) p179x23_24 p179x24_25
private theorem p179x25_26 : Sum (page 179) 800 32 (-567974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x26_27 : Sum (page 179) 832 32 312244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x25_27 : Sum (page 179) 800 64 (-255730) := join (a:=800) (n:=32) (m:=32) (z:=(-567974)) (w:=312244) p179x25_26 p179x26_27
private theorem p179x23_27 : Sum (page 179) 736 128 (-1604438) := join (a:=736) (n:=64) (m:=64) (z:=(-1348708)) (w:=(-255730)) p179x23_25 p179x25_27
private theorem p179x27_28 : Sum (page 179) 864 32 (-474322) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x28_29 : Sum (page 179) 896 32 353727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x27_29 : Sum (page 179) 864 64 (-120595) := join (a:=864) (n:=32) (m:=32) (z:=(-474322)) (w:=353727) p179x27_28 p179x28_29
private theorem p179x29_30 : Sum (page 179) 928 32 1634496 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x30_31 : Sum (page 179) 960 16 431412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p179x29_31 : Sum (page 179) 928 48 2065908 := join (a:=928) (n:=32) (m:=16) (z:=1634496) (w:=431412) p179x29_30 p179x30_31
private theorem p179x27_31 : Sum (page 179) 864 112 1945313 := join (a:=864) (n:=64) (m:=48) (z:=(-120595)) (w:=2065908) p179x27_29 p179x29_31
private theorem p179x23_31 : Sum (page 179) 736 240 340875 := join (a:=736) (n:=128) (m:=112) (z:=(-1604438)) (w:=1945313) p179x23_27 p179x27_31
private theorem p179x15_31 : Sum (page 179) 480 496 884549 := join (a:=480) (n:=256) (m:=240) (z:=543674) (w:=340875) p179x15_23 p179x23_31
private theorem p179x0_31 : Sum (page 179) 0 976 1209907 := join (a:=0) (n:=480) (m:=496) (z:=325358) (w:=884549) p179x0_15 p179x15_31
private theorem r179 : Mixed 179 180 := rect_one (certify (K:=5589) (blocks:=976) (s:=64386) (t:=1209907) (by decide +kernel) s179x0_30 p179x0_31 (by decide +kernel))
private theorem g179 : Mixed 180 181 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s181x0_1 : Sum (candidate 181) 1 192 (-13350) := checked (by decide +kernel)
private theorem s181x1_2 : Sum (candidate 181) 193 192 26752 := checked (by decide +kernel)
private theorem s181x2_3 : Sum (candidate 181) 385 192 9156 := checked (by decide +kernel)
private theorem s181x1_3 : Sum (candidate 181) 193 384 35908 := join (a:=193) (n:=192) (m:=192) (z:=26752) (w:=9156) s181x1_2 s181x2_3
private theorem s181x0_3 : Sum (candidate 181) 1 576 22558 := join (a:=1) (n:=192) (m:=384) (z:=(-13350)) (w:=35908) s181x0_1 s181x1_3
private theorem s181x3_4 : Sum (candidate 181) 577 192 (-46117) := checked (by decide +kernel)
private theorem s181x4_5 : Sum (candidate 181) 769 192 56540 := checked (by decide +kernel)
private theorem s181x3_5 : Sum (candidate 181) 577 384 10423 := join (a:=577) (n:=192) (m:=192) (z:=(-46117)) (w:=56540) s181x3_4 s181x4_5
private theorem s181x5_6 : Sum (candidate 181) 961 192 (-75212) := checked (by decide +kernel)
private theorem s181x6_7 : Sum (candidate 181) 1153 192 50310 := checked (by decide +kernel)
private theorem s181x5_7 : Sum (candidate 181) 961 384 (-24902) := join (a:=961) (n:=192) (m:=192) (z:=(-75212)) (w:=50310) s181x5_6 s181x6_7
private theorem s181x3_7 : Sum (candidate 181) 577 768 (-14479) := join (a:=577) (n:=384) (m:=384) (z:=10423) (w:=(-24902)) s181x3_5 s181x5_7
private theorem s181x0_7 : Sum (candidate 181) 1 1344 8079 := join (a:=1) (n:=576) (m:=768) (z:=22558) (w:=(-14479)) s181x0_3 s181x3_7
private theorem s181x7_8 : Sum (candidate 181) 1345 192 18411 := checked (by decide +kernel)
private theorem s181x8_9 : Sum (candidate 181) 1537 192 (-64695) := checked (by decide +kernel)
private theorem s181x9_10 : Sum (candidate 181) 1729 192 12987 := checked (by decide +kernel)
private theorem s181x8_10 : Sum (candidate 181) 1537 384 (-51708) := join (a:=1537) (n:=192) (m:=192) (z:=(-64695)) (w:=12987) s181x8_9 s181x9_10
private theorem s181x7_10 : Sum (candidate 181) 1345 576 (-33297) := join (a:=1345) (n:=192) (m:=384) (z:=18411) (w:=(-51708)) s181x7_8 s181x8_10
private theorem s181x10_11 : Sum (candidate 181) 1921 192 10002 := checked (by decide +kernel)
private theorem s181x11_12 : Sum (candidate 181) 2113 192 58922 := checked (by decide +kernel)
private theorem s181x10_12 : Sum (candidate 181) 1921 384 68924 := join (a:=1921) (n:=192) (m:=192) (z:=10002) (w:=58922) s181x10_11 s181x11_12
private theorem s181x12_13 : Sum (candidate 181) 2305 192 (-6875) := checked (by decide +kernel)
private theorem s181x13_14 : Sum (candidate 181) 2497 192 (-67882) := checked (by decide +kernel)
private theorem s181x12_14 : Sum (candidate 181) 2305 384 (-74757) := join (a:=2305) (n:=192) (m:=192) (z:=(-6875)) (w:=(-67882)) s181x12_13 s181x13_14
private theorem s181x10_14 : Sum (candidate 181) 1921 768 (-5833) := join (a:=1921) (n:=384) (m:=384) (z:=68924) (w:=(-74757)) s181x10_12 s181x12_14
private theorem s181x7_14 : Sum (candidate 181) 1345 1344 (-39130) := join (a:=1345) (n:=576) (m:=768) (z:=(-33297)) (w:=(-5833)) s181x7_10 s181x10_14
private theorem s181x0_14 : Sum (candidate 181) 1 2688 (-31051) := join (a:=1) (n:=1344) (m:=1344) (z:=8079) (w:=(-39130)) s181x0_7 s181x7_14
private theorem s181x14_15 : Sum (candidate 181) 2689 192 (-50619) := checked (by decide +kernel)
private theorem s181x15_16 : Sum (candidate 181) 2881 192 41502 := checked (by decide +kernel)
private theorem s181x16_17 : Sum (candidate 181) 3073 192 57436 := checked (by decide +kernel)
private theorem s181x15_17 : Sum (candidate 181) 2881 384 98938 := join (a:=2881) (n:=192) (m:=192) (z:=41502) (w:=57436) s181x15_16 s181x16_17
private theorem s181x14_17 : Sum (candidate 181) 2689 576 48319 := join (a:=2689) (n:=192) (m:=384) (z:=(-50619)) (w:=98938) s181x14_15 s181x15_17
private theorem s181x17_18 : Sum (candidate 181) 3265 192 30429 := checked (by decide +kernel)
private theorem s181x18_19 : Sum (candidate 181) 3457 192 (-14137) := checked (by decide +kernel)
private theorem s181x17_19 : Sum (candidate 181) 3265 384 16292 := join (a:=3265) (n:=192) (m:=192) (z:=30429) (w:=(-14137)) s181x17_18 s181x18_19
private theorem s181x19_20 : Sum (candidate 181) 3649 192 (-28591) := checked (by decide +kernel)
private theorem s181x20_21 : Sum (candidate 181) 3841 192 (-14573) := checked (by decide +kernel)
private theorem s181x19_21 : Sum (candidate 181) 3649 384 (-43164) := join (a:=3649) (n:=192) (m:=192) (z:=(-28591)) (w:=(-14573)) s181x19_20 s181x20_21
private theorem s181x17_21 : Sum (candidate 181) 3265 768 (-26872) := join (a:=3265) (n:=384) (m:=384) (z:=16292) (w:=(-43164)) s181x17_19 s181x19_21
private theorem s181x14_21 : Sum (candidate 181) 2689 1344 21447 := join (a:=2689) (n:=576) (m:=768) (z:=48319) (w:=(-26872)) s181x14_17 s181x17_21
private theorem s181x21_22 : Sum (candidate 181) 4033 192 (-11144) := checked (by decide +kernel)
private theorem s181x22_23 : Sum (candidate 181) 4225 192 (-26034) := checked (by decide +kernel)
private theorem s181x21_23 : Sum (candidate 181) 4033 384 (-37178) := join (a:=4033) (n:=192) (m:=192) (z:=(-11144)) (w:=(-26034)) s181x21_22 s181x22_23
private theorem s181x23_24 : Sum (candidate 181) 4417 192 (-8039) := checked (by decide +kernel)
private theorem s181x24_25 : Sum (candidate 181) 4609 192 (-10113) := checked (by decide +kernel)
private theorem s181x23_25 : Sum (candidate 181) 4417 384 (-18152) := join (a:=4417) (n:=192) (m:=192) (z:=(-8039)) (w:=(-10113)) s181x23_24 s181x24_25
private theorem s181x21_25 : Sum (candidate 181) 4033 768 (-55330) := join (a:=4033) (n:=384) (m:=384) (z:=(-37178)) (w:=(-18152)) s181x21_23 s181x23_25
private theorem s181x25_26 : Sum (candidate 181) 4801 192 5540 := checked (by decide +kernel)
private theorem s181x26_27 : Sum (candidate 181) 4993 192 51904 := checked (by decide +kernel)
private theorem s181x25_27 : Sum (candidate 181) 4801 384 57444 := join (a:=4801) (n:=192) (m:=192) (z:=5540) (w:=51904) s181x25_26 s181x26_27
private theorem s181x27_28 : Sum (candidate 181) 5185 192 49311 := checked (by decide +kernel)
private theorem s181x28_29 : Sum (candidate 181) 5377 152 21815 := checked (by decide +kernel)
private theorem s181x27_29 : Sum (candidate 181) 5185 344 71126 := join (a:=5185) (n:=192) (m:=152) (z:=49311) (w:=21815) s181x27_28 s181x28_29
private theorem s181x25_29 : Sum (candidate 181) 4801 728 128570 := join (a:=4801) (n:=384) (m:=344) (z:=57444) (w:=71126) s181x25_27 s181x27_29
private theorem s181x21_29 : Sum (candidate 181) 4033 1496 73240 := join (a:=4033) (n:=768) (m:=728) (z:=(-55330)) (w:=128570) s181x21_25 s181x25_29
private theorem s181x14_29 : Sum (candidate 181) 2689 2840 94687 := join (a:=2689) (n:=1344) (m:=1496) (z:=21447) (w:=73240) s181x14_21 s181x21_29
private theorem s181x0_29 : Sum (candidate 181) 1 5528 63636 := join (a:=1) (n:=2688) (m:=2840) (z:=(-31051)) (w:=94687) s181x0_14 s181x14_29
private theorem p181x0_1 : Sum (page 181) 0 32 5089644 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x1_2 : Sum (page 181) 32 32 (-4101376) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x2_3 : Sum (page 181) 64 32 (-5240867) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x1_3 : Sum (page 181) 32 64 (-9342243) := join (a:=32) (n:=32) (m:=32) (z:=(-4101376)) (w:=(-5240867)) p181x1_2 p181x2_3
private theorem p181x0_3 : Sum (page 181) 0 96 (-4252599) := join (a:=0) (n:=32) (m:=64) (z:=5089644) (w:=(-9342243)) p181x0_1 p181x1_3
private theorem p181x3_4 : Sum (page 181) 96 32 3717177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x4_5 : Sum (page 181) 128 32 552360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x3_5 : Sum (page 181) 96 64 4269537 := join (a:=96) (n:=32) (m:=32) (z:=3717177) (w:=552360) p181x3_4 p181x4_5
private theorem p181x5_6 : Sum (page 181) 160 32 179060 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x6_7 : Sum (page 181) 192 32 (-2421267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x5_7 : Sum (page 181) 160 64 (-2242207) := join (a:=160) (n:=32) (m:=32) (z:=179060) (w:=(-2421267)) p181x5_6 p181x6_7
private theorem p181x3_7 : Sum (page 181) 96 128 2027330 := join (a:=96) (n:=64) (m:=64) (z:=4269537) (w:=(-2242207)) p181x3_5 p181x5_7
private theorem p181x0_7 : Sum (page 181) 0 224 (-2225269) := join (a:=0) (n:=96) (m:=128) (z:=(-4252599)) (w:=2027330) p181x0_3 p181x3_7
private theorem p181x7_8 : Sum (page 181) 224 32 2672696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x8_9 : Sum (page 181) 256 32 2169027 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x7_9 : Sum (page 181) 224 64 4841723 := join (a:=224) (n:=32) (m:=32) (z:=2672696) (w:=2169027) p181x7_8 p181x8_9
private theorem p181x9_10 : Sum (page 181) 288 32 (-3850574) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x10_11 : Sum (page 181) 320 32 (-1242108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x9_11 : Sum (page 181) 288 64 (-5092682) := join (a:=288) (n:=32) (m:=32) (z:=(-3850574)) (w:=(-1242108)) p181x9_10 p181x10_11
private theorem p181x7_11 : Sum (page 181) 224 128 (-250959) := join (a:=224) (n:=64) (m:=64) (z:=4841723) (w:=(-5092682)) p181x7_9 p181x9_11
private theorem p181x11_12 : Sum (page 181) 352 32 2314282 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x12_13 : Sum (page 181) 384 32 1769200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x11_13 : Sum (page 181) 352 64 4083482 := join (a:=352) (n:=32) (m:=32) (z:=2314282) (w:=1769200) p181x11_12 p181x12_13
private theorem p181x13_14 : Sum (page 181) 416 32 (-55018) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x14_15 : Sum (page 181) 448 32 (-1230489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x13_15 : Sum (page 181) 416 64 (-1285507) := join (a:=416) (n:=32) (m:=32) (z:=(-55018)) (w:=(-1230489)) p181x13_14 p181x14_15
private theorem p181x11_15 : Sum (page 181) 352 128 2797975 := join (a:=352) (n:=64) (m:=64) (z:=4083482) (w:=(-1285507)) p181x11_13 p181x13_15
private theorem p181x7_15 : Sum (page 181) 224 256 2547016 := join (a:=224) (n:=128) (m:=128) (z:=(-250959)) (w:=2797975) p181x7_11 p181x11_15
private theorem p181x0_15 : Sum (page 181) 0 480 321747 := join (a:=0) (n:=224) (m:=256) (z:=(-2225269)) (w:=2547016) p181x0_7 p181x7_15
private theorem p181x15_16 : Sum (page 181) 480 32 (-1567407) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x16_17 : Sum (page 181) 512 32 1339641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x15_17 : Sum (page 181) 480 64 (-227766) := join (a:=480) (n:=32) (m:=32) (z:=(-1567407)) (w:=1339641) p181x15_16 p181x16_17
private theorem p181x17_18 : Sum (page 181) 544 32 (-1606583) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x18_19 : Sum (page 181) 576 32 (-31637) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x17_19 : Sum (page 181) 544 64 (-1638220) := join (a:=544) (n:=32) (m:=32) (z:=(-1606583)) (w:=(-31637)) p181x17_18 p181x18_19
private theorem p181x15_19 : Sum (page 181) 480 128 (-1865986) := join (a:=480) (n:=64) (m:=64) (z:=(-227766)) (w:=(-1638220)) p181x15_17 p181x17_19
private theorem p181x19_20 : Sum (page 181) 608 32 2684744 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x20_21 : Sum (page 181) 640 32 234556 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x19_21 : Sum (page 181) 608 64 2919300 := join (a:=608) (n:=32) (m:=32) (z:=2684744) (w:=234556) p181x19_20 p181x20_21
private theorem p181x21_22 : Sum (page 181) 672 32 (-334914) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x22_23 : Sum (page 181) 704 32 (-180705) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x21_23 : Sum (page 181) 672 64 (-515619) := join (a:=672) (n:=32) (m:=32) (z:=(-334914)) (w:=(-180705)) p181x21_22 p181x22_23
private theorem p181x19_23 : Sum (page 181) 608 128 2403681 := join (a:=608) (n:=64) (m:=64) (z:=2919300) (w:=(-515619)) p181x19_21 p181x21_23
private theorem p181x15_23 : Sum (page 181) 480 256 537695 := join (a:=480) (n:=128) (m:=128) (z:=(-1865986)) (w:=2403681) p181x15_19 p181x19_23
private theorem p181x23_24 : Sum (page 181) 736 32 (-551344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x24_25 : Sum (page 181) 768 32 (-782427) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x23_25 : Sum (page 181) 736 64 (-1333771) := join (a:=736) (n:=32) (m:=32) (z:=(-551344)) (w:=(-782427)) p181x23_24 p181x24_25
private theorem p181x25_26 : Sum (page 181) 800 32 (-561662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x26_27 : Sum (page 181) 832 32 308863 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x25_27 : Sum (page 181) 800 64 (-252799) := join (a:=800) (n:=32) (m:=32) (z:=(-561662)) (w:=308863) p181x25_26 p181x26_27
private theorem p181x23_27 : Sum (page 181) 736 128 (-1586570) := join (a:=736) (n:=64) (m:=64) (z:=(-1333771)) (w:=(-252799)) p181x23_25 p181x25_27
private theorem p181x27_28 : Sum (page 181) 864 32 (-469025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x28_29 : Sum (page 181) 896 32 349755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x27_29 : Sum (page 181) 864 64 (-119270) := join (a:=864) (n:=32) (m:=32) (z:=(-469025)) (w:=349755) p181x27_28 p181x28_29
private theorem p181x29_30 : Sum (page 181) 928 32 1616477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x30_31 : Sum (page 181) 960 16 426670 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p181x29_31 : Sum (page 181) 928 48 2043147 := join (a:=928) (n:=32) (m:=16) (z:=1616477) (w:=426670) p181x29_30 p181x30_31
private theorem p181x27_31 : Sum (page 181) 864 112 1923877 := join (a:=864) (n:=64) (m:=48) (z:=(-119270)) (w:=2043147) p181x27_29 p181x29_31
private theorem p181x23_31 : Sum (page 181) 736 240 337307 := join (a:=736) (n:=128) (m:=112) (z:=(-1586570)) (w:=1923877) p181x23_27 p181x27_31
private theorem p181x15_31 : Sum (page 181) 480 496 875002 := join (a:=480) (n:=256) (m:=240) (z:=537695) (w:=337307) p181x15_23 p181x23_31
private theorem p181x0_31 : Sum (page 181) 0 976 1196749 := join (a:=0) (n:=480) (m:=496) (z:=321747) (w:=875002) p181x0_15 p181x15_31
private theorem r181 : Mixed 181 182 := rect_one (certify (K:=5528) (blocks:=976) (s:=63636) (t:=1196749) (by decide +kernel) s181x0_29 p181x0_31 (by decide +kernel))
private theorem g181 : Mixed 182 191 := from_sparse (skip_interval (n:=9) (w:=0x2038101602028200602) (by decide +kernel))
private theorem s191x0_1 : Sum (candidate 191) 1 192 (-12116) := checked (by decide +kernel)
private theorem s191x1_2 : Sum (candidate 191) 193 192 31389 := checked (by decide +kernel)
private theorem s191x2_3 : Sum (candidate 191) 385 192 (-3714) := checked (by decide +kernel)
private theorem s191x1_3 : Sum (candidate 191) 193 384 27675 := join (a:=193) (n:=192) (m:=192) (z:=31389) (w:=(-3714)) s191x1_2 s191x2_3
private theorem s191x0_3 : Sum (candidate 191) 1 576 15559 := join (a:=1) (n:=192) (m:=384) (z:=(-12116)) (w:=27675) s191x0_1 s191x1_3
private theorem s191x3_4 : Sum (candidate 191) 577 192 (-46852) := checked (by decide +kernel)
private theorem s191x4_5 : Sum (candidate 191) 769 192 58333 := checked (by decide +kernel)
private theorem s191x3_5 : Sum (candidate 191) 577 384 11481 := join (a:=577) (n:=192) (m:=192) (z:=(-46852)) (w:=58333) s191x3_4 s191x4_5
private theorem s191x5_6 : Sum (candidate 191) 961 192 (-58592) := checked (by decide +kernel)
private theorem s191x6_7 : Sum (candidate 191) 1153 192 48977 := checked (by decide +kernel)
private theorem s191x5_7 : Sum (candidate 191) 961 384 (-9615) := join (a:=961) (n:=192) (m:=192) (z:=(-58592)) (w:=48977) s191x5_6 s191x6_7
private theorem s191x3_7 : Sum (candidate 191) 577 768 1866 := join (a:=577) (n:=384) (m:=384) (z:=11481) (w:=(-9615)) s191x3_5 s191x5_7
private theorem s191x0_7 : Sum (candidate 191) 1 1344 17425 := join (a:=1) (n:=576) (m:=768) (z:=15559) (w:=1866) s191x0_3 s191x3_7
private theorem s191x7_8 : Sum (candidate 191) 1345 192 (-5169) := checked (by decide +kernel)
private theorem s191x8_9 : Sum (candidate 191) 1537 192 (-39905) := checked (by decide +kernel)
private theorem s191x9_10 : Sum (candidate 191) 1729 192 5817 := checked (by decide +kernel)
private theorem s191x8_10 : Sum (candidate 191) 1537 384 (-34088) := join (a:=1537) (n:=192) (m:=192) (z:=(-39905)) (w:=5817) s191x8_9 s191x9_10
private theorem s191x7_10 : Sum (candidate 191) 1345 576 (-39257) := join (a:=1345) (n:=192) (m:=384) (z:=(-5169)) (w:=(-34088)) s191x7_8 s191x8_10
private theorem s191x10_11 : Sum (candidate 191) 1921 192 40923 := checked (by decide +kernel)
private theorem s191x11_12 : Sum (candidate 191) 2113 192 24702 := checked (by decide +kernel)
private theorem s191x10_12 : Sum (candidate 191) 1921 384 65625 := join (a:=1921) (n:=192) (m:=192) (z:=40923) (w:=24702) s191x10_11 s191x11_12
private theorem s191x12_13 : Sum (candidate 191) 2305 192 (-57377) := checked (by decide +kernel)
private theorem s191x13_14 : Sum (candidate 191) 2497 192 (-56007) := checked (by decide +kernel)
private theorem s191x12_14 : Sum (candidate 191) 2305 384 (-113384) := join (a:=2305) (n:=192) (m:=192) (z:=(-57377)) (w:=(-56007)) s191x12_13 s191x13_14
private theorem s191x10_14 : Sum (candidate 191) 1921 768 (-47759) := join (a:=1921) (n:=384) (m:=384) (z:=65625) (w:=(-113384)) s191x10_12 s191x12_14
private theorem s191x7_14 : Sum (candidate 191) 1345 1344 (-87016) := join (a:=1345) (n:=576) (m:=768) (z:=(-39257)) (w:=(-47759)) s191x7_10 s191x10_14
private theorem s191x0_14 : Sum (candidate 191) 1 2688 (-69591) := join (a:=1) (n:=1344) (m:=1344) (z:=17425) (w:=(-87016)) s191x0_7 s191x7_14
private theorem s191x14_15 : Sum (candidate 191) 2689 192 19094 := checked (by decide +kernel)
private theorem s191x15_16 : Sum (candidate 191) 2881 192 63564 := checked (by decide +kernel)
private theorem s191x16_17 : Sum (candidate 191) 3073 192 30027 := checked (by decide +kernel)
private theorem s191x15_17 : Sum (candidate 191) 2881 384 93591 := join (a:=2881) (n:=192) (m:=192) (z:=63564) (w:=30027) s191x15_16 s191x16_17
private theorem s191x14_17 : Sum (candidate 191) 2689 576 112685 := join (a:=2689) (n:=192) (m:=384) (z:=19094) (w:=93591) s191x14_15 s191x15_17
private theorem s191x17_18 : Sum (candidate 191) 3265 192 (-11103) := checked (by decide +kernel)
private theorem s191x18_19 : Sum (candidate 191) 3457 192 (-28015) := checked (by decide +kernel)
private theorem s191x17_19 : Sum (candidate 191) 3265 384 (-39118) := join (a:=3265) (n:=192) (m:=192) (z:=(-11103)) (w:=(-28015)) s191x17_18 s191x18_19
private theorem s191x19_20 : Sum (candidate 191) 3649 192 (-13213) := checked (by decide +kernel)
private theorem s191x20_21 : Sum (candidate 191) 3841 192 (-13687) := checked (by decide +kernel)
private theorem s191x19_21 : Sum (candidate 191) 3649 384 (-26900) := join (a:=3649) (n:=192) (m:=192) (z:=(-13213)) (w:=(-13687)) s191x19_20 s191x20_21
private theorem s191x17_21 : Sum (candidate 191) 3265 768 (-66018) := join (a:=3265) (n:=384) (m:=384) (z:=(-39118)) (w:=(-26900)) s191x17_19 s191x19_21
private theorem s191x14_21 : Sum (candidate 191) 2689 1344 46667 := join (a:=2689) (n:=576) (m:=768) (z:=112685) (w:=(-66018)) s191x14_17 s191x17_21
private theorem s191x21_22 : Sum (candidate 191) 4033 192 (-20695) := checked (by decide +kernel)
private theorem s191x22_23 : Sum (candidate 191) 4225 192 (-16203) := checked (by decide +kernel)
private theorem s191x23_24 : Sum (candidate 191) 4417 192 (-1559) := checked (by decide +kernel)
private theorem s191x22_24 : Sum (candidate 191) 4225 384 (-17762) := join (a:=4225) (n:=192) (m:=192) (z:=(-16203)) (w:=(-1559)) s191x22_23 s191x23_24
private theorem s191x21_24 : Sum (candidate 191) 4033 576 (-38457) := join (a:=4033) (n:=192) (m:=384) (z:=(-20695)) (w:=(-17762)) s191x21_22 s191x22_24
private theorem s191x24_25 : Sum (candidate 191) 4609 192 17886 := checked (by decide +kernel)
private theorem s191x25_26 : Sum (candidate 191) 4801 192 64117 := checked (by decide +kernel)
private theorem s191x24_26 : Sum (candidate 191) 4609 384 82003 := join (a:=4609) (n:=192) (m:=192) (z:=17886) (w:=64117) s191x24_25 s191x25_26
private theorem s191x26_27 : Sum (candidate 191) 4993 192 29656 := checked (by decide +kernel)
private theorem s191x27_28 : Sum (candidate 191) 5185 54 9703 := checked (by decide +kernel)
private theorem s191x26_28 : Sum (candidate 191) 4993 246 39359 := join (a:=4993) (n:=192) (m:=54) (z:=29656) (w:=9703) s191x26_27 s191x27_28
private theorem s191x24_28 : Sum (candidate 191) 4609 630 121362 := join (a:=4609) (n:=384) (m:=246) (z:=82003) (w:=39359) s191x24_26 s191x26_28
private theorem s191x21_28 : Sum (candidate 191) 4033 1206 82905 := join (a:=4033) (n:=576) (m:=630) (z:=(-38457)) (w:=121362) s191x21_24 s191x24_28
private theorem s191x14_28 : Sum (candidate 191) 2689 2550 129572 := join (a:=2689) (n:=1344) (m:=1206) (z:=46667) (w:=82905) s191x14_21 s191x21_28
private theorem s191x0_28 : Sum (candidate 191) 1 5238 59981 := join (a:=1) (n:=2688) (m:=2550) (z:=(-69591)) (w:=129572) s191x0_14 s191x14_28
private theorem p191x0_1 : Sum (page 191) 0 32 4823165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x1_2 : Sum (page 191) 32 32 (-3886637) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x2_3 : Sum (page 191) 64 32 (-4966493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x1_3 : Sum (page 191) 32 64 (-8853130) := join (a:=32) (n:=32) (m:=32) (z:=(-3886637)) (w:=(-4966493)) p191x1_2 p191x2_3
private theorem p191x0_3 : Sum (page 191) 0 96 (-4029965) := join (a:=0) (n:=32) (m:=64) (z:=4823165) (w:=(-8853130)) p191x0_1 p191x1_3
private theorem p191x3_4 : Sum (page 191) 96 32 3522462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x4_5 : Sum (page 191) 128 32 523435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x3_5 : Sum (page 191) 96 64 4045897 := join (a:=96) (n:=32) (m:=32) (z:=3522462) (w:=523435) p191x3_4 p191x4_5
private theorem p191x5_6 : Sum (page 191) 160 32 169608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x6_7 : Sum (page 191) 192 32 (-2294519) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x5_7 : Sum (page 191) 160 64 (-2124911) := join (a:=160) (n:=32) (m:=32) (z:=169608) (w:=(-2294519)) p191x5_6 p191x6_7
private theorem p191x3_7 : Sum (page 191) 96 128 1920986 := join (a:=96) (n:=64) (m:=64) (z:=4045897) (w:=(-2124911)) p191x3_5 p191x5_7
private theorem p191x0_7 : Sum (page 191) 0 224 (-2108979) := join (a:=0) (n:=96) (m:=128) (z:=(-4029965)) (w:=1920986) p191x0_3 p191x3_7
private theorem p191x7_8 : Sum (page 191) 224 32 2532795 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x8_9 : Sum (page 191) 256 32 2055515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x7_9 : Sum (page 191) 224 64 4588310 := join (a:=224) (n:=32) (m:=32) (z:=2532795) (w:=2055515) p191x7_8 p191x8_9
private theorem p191x9_10 : Sum (page 191) 288 32 (-3648942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x10_11 : Sum (page 191) 320 32 (-1177074) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x9_11 : Sum (page 191) 288 64 (-4826016) := join (a:=288) (n:=32) (m:=32) (z:=(-3648942)) (w:=(-1177074)) p191x9_10 p191x10_11
private theorem p191x7_11 : Sum (page 191) 224 128 (-237706) := join (a:=224) (n:=64) (m:=64) (z:=4588310) (w:=(-4826016)) p191x7_9 p191x9_11
private theorem p191x11_12 : Sum (page 191) 352 32 2193142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x12_13 : Sum (page 191) 384 32 1676616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x11_13 : Sum (page 191) 352 64 3869758 := join (a:=352) (n:=32) (m:=32) (z:=2193142) (w:=1676616) p191x11_12 p191x12_13
private theorem p191x13_14 : Sum (page 191) 416 32 (-52113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x14_15 : Sum (page 191) 448 32 (-1166083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x13_15 : Sum (page 191) 416 64 (-1218196) := join (a:=416) (n:=32) (m:=32) (z:=(-52113)) (w:=(-1166083)) p191x13_14 p191x14_15
private theorem p191x11_15 : Sum (page 191) 352 128 2651562 := join (a:=352) (n:=64) (m:=64) (z:=3869758) (w:=(-1218196)) p191x11_13 p191x13_15
private theorem p191x7_15 : Sum (page 191) 224 256 2413856 := join (a:=224) (n:=128) (m:=128) (z:=(-237706)) (w:=2651562) p191x7_11 p191x11_15
private theorem p191x0_15 : Sum (page 191) 0 480 304877 := join (a:=0) (n:=224) (m:=256) (z:=(-2108979)) (w:=2413856) p191x0_7 p191x7_15
private theorem p191x15_16 : Sum (page 191) 480 32 (-1485254) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x16_17 : Sum (page 191) 512 32 1269560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x15_17 : Sum (page 191) 480 64 (-215694) := join (a:=480) (n:=32) (m:=32) (z:=(-1485254)) (w:=1269560) p191x15_16 p191x16_17
private theorem p191x17_18 : Sum (page 191) 544 32 (-1522483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x18_19 : Sum (page 191) 576 32 (-30046) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x17_19 : Sum (page 191) 544 64 (-1552529) := join (a:=544) (n:=32) (m:=32) (z:=(-1522483)) (w:=(-30046)) p191x17_18 p191x18_19
private theorem p191x15_19 : Sum (page 191) 480 128 (-1768223) := join (a:=480) (n:=64) (m:=64) (z:=(-215694)) (w:=(-1552529)) p191x15_17 p191x17_19
private theorem p191x19_20 : Sum (page 191) 608 32 2544165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x20_21 : Sum (page 191) 640 32 222280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x19_21 : Sum (page 191) 608 64 2766445 := join (a:=608) (n:=32) (m:=32) (z:=2544165) (w:=222280) p191x19_20 p191x20_21
private theorem p191x21_22 : Sum (page 191) 672 32 (-317337) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x22_23 : Sum (page 191) 704 32 (-171200) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x21_23 : Sum (page 191) 672 64 (-488537) := join (a:=672) (n:=32) (m:=32) (z:=(-317337)) (w:=(-171200)) p191x21_22 p191x22_23
private theorem p191x19_23 : Sum (page 191) 608 128 2277908 := join (a:=608) (n:=64) (m:=64) (z:=2766445) (w:=(-488537)) p191x19_21 p191x21_23
private theorem p191x15_23 : Sum (page 191) 480 256 509685 := join (a:=480) (n:=128) (m:=128) (z:=(-1768223)) (w:=2277908) p191x15_19 p191x19_23
private theorem p191x23_24 : Sum (page 191) 736 32 (-522430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x24_25 : Sum (page 191) 768 32 (-741500) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x23_25 : Sum (page 191) 736 64 (-1263930) := join (a:=736) (n:=32) (m:=32) (z:=(-522430)) (w:=(-741500)) p191x23_24 p191x24_25
private theorem p191x25_26 : Sum (page 191) 800 32 (-532284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x26_27 : Sum (page 191) 832 32 292641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x25_27 : Sum (page 191) 800 64 (-239643) := join (a:=800) (n:=32) (m:=32) (z:=(-532284)) (w:=292641) p191x25_26 p191x26_27
private theorem p191x23_27 : Sum (page 191) 736 128 (-1503573) := join (a:=736) (n:=64) (m:=64) (z:=(-1263930)) (w:=(-239643)) p191x23_25 p191x25_27
private theorem p191x27_28 : Sum (page 191) 864 32 (-444419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x28_29 : Sum (page 191) 896 32 331480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x27_29 : Sum (page 191) 864 64 (-112939) := join (a:=864) (n:=32) (m:=32) (z:=(-444419)) (w:=331480) p191x27_28 p191x28_29
private theorem p191x29_30 : Sum (page 191) 928 32 1531868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x30_31 : Sum (page 191) 960 16 404366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p191x29_31 : Sum (page 191) 928 48 1936234 := join (a:=928) (n:=32) (m:=16) (z:=1531868) (w:=404366) p191x29_30 p191x30_31
private theorem p191x27_31 : Sum (page 191) 864 112 1823295 := join (a:=864) (n:=64) (m:=48) (z:=(-112939)) (w:=1936234) p191x27_29 p191x29_31
private theorem p191x23_31 : Sum (page 191) 736 240 319722 := join (a:=736) (n:=128) (m:=112) (z:=(-1503573)) (w:=1823295) p191x23_27 p191x27_31
private theorem p191x15_31 : Sum (page 191) 480 496 829407 := join (a:=480) (n:=256) (m:=240) (z:=509685) (w:=319722) p191x15_23 p191x23_31
private theorem p191x0_31 : Sum (page 191) 0 976 1134284 := join (a:=0) (n:=480) (m:=496) (z:=304877) (w:=829407) p191x0_15 p191x15_31
private theorem r191 : Mixed 191 192 := rect_one (certify (K:=5238) (blocks:=976) (s:=59981) (t:=1134284) (by decide +kernel) s191x0_28 p191x0_31 (by decide +kernel))
private theorem g191 : Mixed 192 193 := from_sparse (skip_interval (n:=1) (w:=0x3) (by decide +kernel))
private theorem s193x0_1 : Sum (candidate 193) 1 192 (-11095) := checked (by decide +kernel)
private theorem s193x1_2 : Sum (candidate 193) 193 192 30338 := checked (by decide +kernel)
private theorem s193x2_3 : Sum (candidate 193) 385 192 (-5843) := checked (by decide +kernel)
private theorem s193x1_3 : Sum (candidate 193) 193 384 24495 := join (a:=193) (n:=192) (m:=192) (z:=30338) (w:=(-5843)) s193x1_2 s193x2_3
private theorem s193x0_3 : Sum (candidate 193) 1 576 13400 := join (a:=1) (n:=192) (m:=384) (z:=(-11095)) (w:=24495) s193x0_1 s193x1_3
private theorem s193x3_4 : Sum (candidate 193) 577 192 (-40671) := checked (by decide +kernel)
private theorem s193x4_5 : Sum (candidate 193) 769 192 49113 := checked (by decide +kernel)
private theorem s193x5_6 : Sum (candidate 193) 961 192 (-49663) := checked (by decide +kernel)
private theorem s193x4_6 : Sum (candidate 193) 769 384 (-550) := join (a:=769) (n:=192) (m:=192) (z:=49113) (w:=(-49663)) s193x4_5 s193x5_6
private theorem s193x3_6 : Sum (candidate 193) 577 576 (-41221) := join (a:=577) (n:=192) (m:=384) (z:=(-40671)) (w:=(-550)) s193x3_4 s193x4_6
private theorem s193x0_6 : Sum (candidate 193) 1 1152 (-27821) := join (a:=1) (n:=576) (m:=576) (z:=13400) (w:=(-41221)) s193x0_3 s193x3_6
private theorem s193x6_7 : Sum (candidate 193) 1153 192 47219 := checked (by decide +kernel)
private theorem s193x7_8 : Sum (candidate 193) 1345 192 (-12500) := checked (by decide +kernel)
private theorem s193x8_9 : Sum (candidate 193) 1537 192 (-30824) := checked (by decide +kernel)
private theorem s193x7_9 : Sum (candidate 193) 1345 384 (-43324) := join (a:=1345) (n:=192) (m:=192) (z:=(-12500)) (w:=(-30824)) s193x7_8 s193x8_9
private theorem s193x6_9 : Sum (candidate 193) 1153 576 3895 := join (a:=1153) (n:=192) (m:=384) (z:=47219) (w:=(-43324)) s193x6_7 s193x7_9
private theorem s193x9_10 : Sum (candidate 193) 1729 192 1829 := checked (by decide +kernel)
private theorem s193x10_11 : Sum (candidate 193) 1921 192 48057 := checked (by decide +kernel)
private theorem s193x9_11 : Sum (candidate 193) 1729 384 49886 := join (a:=1729) (n:=192) (m:=192) (z:=1829) (w:=48057) s193x9_10 s193x10_11
private theorem s193x11_12 : Sum (candidate 193) 2113 192 12996 := checked (by decide +kernel)
private theorem s193x12_13 : Sum (candidate 193) 2305 192 (-60854) := checked (by decide +kernel)
private theorem s193x11_13 : Sum (candidate 193) 2113 384 (-47858) := join (a:=2113) (n:=192) (m:=192) (z:=12996) (w:=(-60854)) s193x11_12 s193x12_13
private theorem s193x9_13 : Sum (candidate 193) 1729 768 2028 := join (a:=1729) (n:=384) (m:=384) (z:=49886) (w:=(-47858)) s193x9_11 s193x11_13
private theorem s193x6_13 : Sum (candidate 193) 1153 1344 5923 := join (a:=1153) (n:=576) (m:=768) (z:=3895) (w:=2028) s193x6_9 s193x9_13
private theorem s193x0_13 : Sum (candidate 193) 1 2496 (-21898) := join (a:=1) (n:=1152) (m:=1344) (z:=(-27821)) (w:=5923) s193x0_6 s193x6_13
private theorem s193x13_14 : Sum (candidate 193) 2497 192 (-52873) := checked (by decide +kernel)
private theorem s193x14_15 : Sum (candidate 193) 2689 192 36493 := checked (by decide +kernel)
private theorem s193x15_16 : Sum (candidate 193) 2881 192 56516 := checked (by decide +kernel)
private theorem s193x14_16 : Sum (candidate 193) 2689 384 93009 := join (a:=2689) (n:=192) (m:=192) (z:=36493) (w:=56516) s193x14_15 s193x15_16
private theorem s193x13_16 : Sum (candidate 193) 2497 576 40136 := join (a:=2497) (n:=192) (m:=384) (z:=(-52873)) (w:=93009) s193x13_14 s193x14_16
private theorem s193x16_17 : Sum (candidate 193) 3073 192 29997 := checked (by decide +kernel)
private theorem s193x17_18 : Sum (candidate 193) 3265 192 (-27784) := checked (by decide +kernel)
private theorem s193x16_18 : Sum (candidate 193) 3073 384 2213 := join (a:=3073) (n:=192) (m:=192) (z:=29997) (w:=(-27784)) s193x16_17 s193x17_18
private theorem s193x18_19 : Sum (candidate 193) 3457 192 (-15591) := checked (by decide +kernel)
private theorem s193x19_20 : Sum (candidate 193) 3649 192 (-14299) := checked (by decide +kernel)
private theorem s193x18_20 : Sum (candidate 193) 3457 384 (-29890) := join (a:=3457) (n:=192) (m:=192) (z:=(-15591)) (w:=(-14299)) s193x18_19 s193x19_20
private theorem s193x16_20 : Sum (candidate 193) 3073 768 (-27677) := join (a:=3073) (n:=384) (m:=384) (z:=2213) (w:=(-29890)) s193x16_18 s193x18_20
private theorem s193x13_20 : Sum (candidate 193) 2497 1344 12459 := join (a:=2497) (n:=576) (m:=768) (z:=40136) (w:=(-27677)) s193x13_16 s193x16_20
private theorem s193x20_21 : Sum (candidate 193) 3841 192 (-20028) := checked (by decide +kernel)
private theorem s193x21_22 : Sum (candidate 193) 4033 192 (-14179) := checked (by decide +kernel)
private theorem s193x22_23 : Sum (candidate 193) 4225 192 (-17747) := checked (by decide +kernel)
private theorem s193x21_23 : Sum (candidate 193) 4033 384 (-31926) := join (a:=4033) (n:=192) (m:=192) (z:=(-14179)) (w:=(-17747)) s193x21_22 s193x22_23
private theorem s193x20_23 : Sum (candidate 193) 3841 576 (-51954) := join (a:=3841) (n:=192) (m:=384) (z:=(-20028)) (w:=(-31926)) s193x20_21 s193x21_23
private theorem s193x23_24 : Sum (candidate 193) 4417 192 2548 := checked (by decide +kernel)
private theorem s193x24_25 : Sum (candidate 193) 4609 192 29605 := checked (by decide +kernel)
private theorem s193x23_25 : Sum (candidate 193) 4417 384 32153 := join (a:=4417) (n:=192) (m:=192) (z:=2548) (w:=29605) s193x23_24 s193x24_25
private theorem s193x25_26 : Sum (candidate 193) 4801 192 62720 := checked (by decide +kernel)
private theorem s193x26_27 : Sum (candidate 193) 4993 192 26210 := checked (by decide +kernel)
private theorem s193x25_27 : Sum (candidate 193) 4801 384 88930 := join (a:=4801) (n:=192) (m:=192) (z:=62720) (w:=26210) s193x25_26 s193x26_27
private theorem s193x23_27 : Sum (candidate 193) 4417 768 121083 := join (a:=4417) (n:=384) (m:=384) (z:=32153) (w:=88930) s193x23_25 s193x25_27
private theorem s193x20_27 : Sum (candidate 193) 3841 1344 69129 := join (a:=3841) (n:=576) (m:=768) (z:=(-51954)) (w:=121083) s193x20_23 s193x23_27
private theorem s193x13_27 : Sum (candidate 193) 2497 2688 81588 := join (a:=2497) (n:=1344) (m:=1344) (z:=12459) (w:=69129) s193x13_20 s193x20_27
private theorem s193x0_27 : Sum (candidate 193) 1 5184 59690 := join (a:=1) (n:=2496) (m:=2688) (z:=(-21898)) (w:=81588) s193x0_13 s193x13_27
private theorem p193x0_1 : Sum (page 193) 0 32 4773203 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x1_2 : Sum (page 193) 32 32 (-3846365) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x2_3 : Sum (page 193) 64 32 (-4914978) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x1_3 : Sum (page 193) 32 64 (-8761343) := join (a:=32) (n:=32) (m:=32) (z:=(-3846365)) (w:=(-4914978)) p193x1_2 p193x2_3
private theorem p193x0_3 : Sum (page 193) 0 96 (-3988140) := join (a:=0) (n:=32) (m:=64) (z:=4773203) (w:=(-8761343)) p193x0_1 p193x1_3
private theorem p193x3_4 : Sum (page 193) 96 32 3485993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x4_5 : Sum (page 193) 128 32 517963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x3_5 : Sum (page 193) 96 64 4003956 := join (a:=96) (n:=32) (m:=32) (z:=3485993) (w:=517963) p193x3_4 p193x4_5
private theorem p193x5_6 : Sum (page 193) 160 32 167851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x6_7 : Sum (page 193) 192 32 (-2270735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x5_7 : Sum (page 193) 160 64 (-2102884) := join (a:=160) (n:=32) (m:=32) (z:=167851) (w:=(-2270735)) p193x5_6 p193x6_7
private theorem p193x3_7 : Sum (page 193) 96 128 1901072 := join (a:=96) (n:=64) (m:=64) (z:=4003956) (w:=(-2102884)) p193x3_5 p193x5_7
private theorem p193x0_7 : Sum (page 193) 0 224 (-2087068) := join (a:=0) (n:=96) (m:=128) (z:=(-3988140)) (w:=1901072) p193x0_3 p193x3_7
private theorem p193x7_8 : Sum (page 193) 224 32 2506512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x8_9 : Sum (page 193) 256 32 2034122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x7_9 : Sum (page 193) 224 64 4540634 := join (a:=224) (n:=32) (m:=32) (z:=2506512) (w:=2034122) p193x7_8 p193x8_9
private theorem p193x9_10 : Sum (page 193) 288 32 (-3611111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x10_11 : Sum (page 193) 320 32 (-1164866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x9_11 : Sum (page 193) 288 64 (-4775977) := join (a:=288) (n:=32) (m:=32) (z:=(-3611111)) (w:=(-1164866)) p193x9_10 p193x10_11
private theorem p193x7_11 : Sum (page 193) 224 128 (-235343) := join (a:=224) (n:=64) (m:=64) (z:=4540634) (w:=(-4775977)) p193x7_9 p193x9_11
private theorem p193x11_12 : Sum (page 193) 352 32 2170332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x12_13 : Sum (page 193) 384 32 1659177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x11_13 : Sum (page 193) 352 64 3829509 := join (a:=352) (n:=32) (m:=32) (z:=2170332) (w:=1659177) p193x11_12 p193x12_13
private theorem p193x13_14 : Sum (page 193) 416 32 (-51557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x14_15 : Sum (page 193) 448 32 (-1153943) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x13_15 : Sum (page 193) 416 64 (-1205500) := join (a:=416) (n:=32) (m:=32) (z:=(-51557)) (w:=(-1153943)) p193x13_14 p193x14_15
private theorem p193x11_15 : Sum (page 193) 352 128 2624009 := join (a:=352) (n:=64) (m:=64) (z:=3829509) (w:=(-1205500)) p193x11_13 p193x13_15
private theorem p193x7_15 : Sum (page 193) 224 256 2388666 := join (a:=224) (n:=128) (m:=128) (z:=(-235343)) (w:=2624009) p193x7_11 p193x11_15
private theorem p193x0_15 : Sum (page 193) 0 480 301598 := join (a:=0) (n:=224) (m:=256) (z:=(-2087068)) (w:=2388666) p193x0_7 p193x7_15
private theorem p193x15_16 : Sum (page 193) 480 32 (-1469875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x16_17 : Sum (page 193) 512 32 1256419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x15_17 : Sum (page 193) 480 64 (-213456) := join (a:=480) (n:=32) (m:=32) (z:=(-1469875)) (w:=1256419) p193x15_16 p193x16_17
private theorem p193x17_18 : Sum (page 193) 544 32 (-1506662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x18_19 : Sum (page 193) 576 32 (-29718) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x17_19 : Sum (page 193) 544 64 (-1536380) := join (a:=544) (n:=32) (m:=32) (z:=(-1506662)) (w:=(-29718)) p193x17_18 p193x18_19
private theorem p193x15_19 : Sum (page 193) 480 128 (-1749836) := join (a:=480) (n:=64) (m:=64) (z:=(-213456)) (w:=(-1536380)) p193x15_17 p193x17_19
private theorem p193x19_20 : Sum (page 193) 608 32 2517844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x20_21 : Sum (page 193) 640 32 219982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x19_21 : Sum (page 193) 608 64 2737826 := join (a:=608) (n:=32) (m:=32) (z:=2517844) (w:=219982) p193x19_20 p193x20_21
private theorem p193x21_22 : Sum (page 193) 672 32 (-314070) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x22_23 : Sum (page 193) 704 32 (-169478) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x21_23 : Sum (page 193) 672 64 (-483548) := join (a:=672) (n:=32) (m:=32) (z:=(-314070)) (w:=(-169478)) p193x21_22 p193x22_23
private theorem p193x19_23 : Sum (page 193) 608 128 2254278 := join (a:=608) (n:=64) (m:=64) (z:=2737826) (w:=(-483548)) p193x19_21 p193x21_23
private theorem p193x15_23 : Sum (page 193) 480 256 504442 := join (a:=480) (n:=128) (m:=128) (z:=(-1749836)) (w:=2254278) p193x15_19 p193x19_23
private theorem p193x23_24 : Sum (page 193) 736 32 (-517055) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x24_25 : Sum (page 193) 768 32 (-733786) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x23_25 : Sum (page 193) 736 64 (-1250841) := join (a:=736) (n:=32) (m:=32) (z:=(-517055)) (w:=(-733786)) p193x23_24 p193x24_25
private theorem p193x25_26 : Sum (page 193) 800 32 (-526657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x26_27 : Sum (page 193) 832 32 289604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x25_27 : Sum (page 193) 800 64 (-237053) := join (a:=800) (n:=32) (m:=32) (z:=(-526657)) (w:=289604) p193x25_26 p193x26_27
private theorem p193x23_27 : Sum (page 193) 736 128 (-1487894) := join (a:=736) (n:=64) (m:=64) (z:=(-1250841)) (w:=(-237053)) p193x23_25 p193x25_27
private theorem p193x27_28 : Sum (page 193) 864 32 (-439910) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x28_29 : Sum (page 193) 896 32 327980 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x27_29 : Sum (page 193) 864 64 (-111930) := join (a:=864) (n:=32) (m:=32) (z:=(-439910)) (w:=327980) p193x27_28 p193x28_29
private theorem p193x29_30 : Sum (page 193) 928 32 1515917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x30_31 : Sum (page 193) 960 16 400130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p193x29_31 : Sum (page 193) 928 48 1916047 := join (a:=928) (n:=32) (m:=16) (z:=1515917) (w:=400130) p193x29_30 p193x30_31
private theorem p193x27_31 : Sum (page 193) 864 112 1804117 := join (a:=864) (n:=64) (m:=48) (z:=(-111930)) (w:=1916047) p193x27_29 p193x29_31
private theorem p193x23_31 : Sum (page 193) 736 240 316223 := join (a:=736) (n:=128) (m:=112) (z:=(-1487894)) (w:=1804117) p193x23_27 p193x27_31
private theorem p193x15_31 : Sum (page 193) 480 496 820665 := join (a:=480) (n:=256) (m:=240) (z:=504442) (w:=316223) p193x15_23 p193x23_31
private theorem p193x0_31 : Sum (page 193) 0 976 1122263 := join (a:=0) (n:=480) (m:=496) (z:=301598) (w:=820665) p193x0_15 p193x15_31
private theorem r193 : Mixed 193 194 := rect_one (certify (K:=5184) (blocks:=976) (s:=59690) (t:=1122263) (by decide +kernel) s193x0_27 p193x0_31 (by decide +kernel))
private theorem g193 : Mixed 194 197 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s197x0_1 : Sum (candidate 197) 1 192 (-10116) := checked (by decide +kernel)
private theorem s197x1_2 : Sum (candidate 197) 193 192 25958 := checked (by decide +kernel)
private theorem s197x2_3 : Sum (candidate 197) 385 192 (-9038) := checked (by decide +kernel)
private theorem s197x1_3 : Sum (candidate 197) 193 384 16920 := join (a:=193) (n:=192) (m:=192) (z:=25958) (w:=(-9038)) s197x1_2 s197x2_3
private theorem s197x0_3 : Sum (candidate 197) 1 576 6804 := join (a:=1) (n:=192) (m:=384) (z:=(-10116)) (w:=16920) s197x0_1 s197x1_3
private theorem s197x3_4 : Sum (candidate 197) 577 192 (-24862) := checked (by decide +kernel)
private theorem s197x4_5 : Sum (candidate 197) 769 192 25913 := checked (by decide +kernel)
private theorem s197x5_6 : Sum (candidate 197) 961 192 (-27611) := checked (by decide +kernel)
private theorem s197x4_6 : Sum (candidate 197) 769 384 (-1698) := join (a:=769) (n:=192) (m:=192) (z:=25913) (w:=(-27611)) s197x4_5 s197x5_6
private theorem s197x3_6 : Sum (candidate 197) 577 576 (-26560) := join (a:=577) (n:=192) (m:=384) (z:=(-24862)) (w:=(-1698)) s197x3_4 s197x4_6
private theorem s197x0_6 : Sum (candidate 197) 1 1152 (-19756) := join (a:=1) (n:=576) (m:=576) (z:=6804) (w:=(-26560)) s197x0_3 s197x3_6
private theorem s197x6_7 : Sum (candidate 197) 1153 192 42743 := checked (by decide +kernel)
private theorem s197x7_8 : Sum (candidate 197) 1345 192 (-27487) := checked (by decide +kernel)
private theorem s197x8_9 : Sum (candidate 197) 1537 192 (-16871) := checked (by decide +kernel)
private theorem s197x7_9 : Sum (candidate 197) 1345 384 (-44358) := join (a:=1345) (n:=192) (m:=192) (z:=(-27487)) (w:=(-16871)) s197x7_8 s197x8_9
private theorem s197x6_9 : Sum (candidate 197) 1153 576 (-1615) := join (a:=1153) (n:=192) (m:=384) (z:=42743) (w:=(-44358)) s197x6_7 s197x7_9
private theorem s197x9_10 : Sum (candidate 197) 1729 192 3872 := checked (by decide +kernel)
private theorem s197x10_11 : Sum (candidate 197) 1921 192 56633 := checked (by decide +kernel)
private theorem s197x9_11 : Sum (candidate 197) 1729 384 60505 := join (a:=1729) (n:=192) (m:=192) (z:=3872) (w:=56633) s197x9_10 s197x10_11
private theorem s197x11_12 : Sum (candidate 197) 2113 192 (-7586) := checked (by decide +kernel)
private theorem s197x12_13 : Sum (candidate 197) 2305 192 (-68295) := checked (by decide +kernel)
private theorem s197x11_13 : Sum (candidate 197) 2113 384 (-75881) := join (a:=2113) (n:=192) (m:=192) (z:=(-7586)) (w:=(-68295)) s197x11_12 s197x12_13
private theorem s197x9_13 : Sum (candidate 197) 1729 768 (-15376) := join (a:=1729) (n:=384) (m:=384) (z:=60505) (w:=(-75881)) s197x9_11 s197x11_13
private theorem s197x6_13 : Sum (candidate 197) 1153 1344 (-16991) := join (a:=1153) (n:=576) (m:=768) (z:=(-1615)) (w:=(-15376)) s197x6_9 s197x9_13
private theorem s197x0_13 : Sum (candidate 197) 1 2496 (-36747) := join (a:=1) (n:=1152) (m:=1344) (z:=(-19756)) (w:=(-16991)) s197x0_6 s197x6_13
private theorem s197x13_14 : Sum (candidate 197) 2497 192 (-37777) := checked (by decide +kernel)
private theorem s197x14_15 : Sum (candidate 197) 2689 192 64742 := checked (by decide +kernel)
private theorem s197x15_16 : Sum (candidate 197) 2881 192 37133 := checked (by decide +kernel)
private theorem s197x14_16 : Sum (candidate 197) 2689 384 101875 := join (a:=2689) (n:=192) (m:=192) (z:=64742) (w:=37133) s197x14_15 s197x15_16
private theorem s197x13_16 : Sum (candidate 197) 2497 576 64098 := join (a:=2497) (n:=192) (m:=384) (z:=(-37777)) (w:=101875) s197x13_14 s197x14_16
private theorem s197x16_17 : Sum (candidate 197) 3073 192 20707 := checked (by decide +kernel)
private theorem s197x17_18 : Sum (candidate 197) 3265 192 (-38647) := checked (by decide +kernel)
private theorem s197x16_18 : Sum (candidate 197) 3073 384 (-17940) := join (a:=3073) (n:=192) (m:=192) (z:=20707) (w:=(-38647)) s197x16_17 s197x17_18
private theorem s197x18_19 : Sum (candidate 197) 3457 192 (-13975) := checked (by decide +kernel)
private theorem s197x19_20 : Sum (candidate 197) 3649 192 (-10361) := checked (by decide +kernel)
private theorem s197x18_20 : Sum (candidate 197) 3457 384 (-24336) := join (a:=3457) (n:=192) (m:=192) (z:=(-13975)) (w:=(-10361)) s197x18_19 s197x19_20
private theorem s197x16_20 : Sum (candidate 197) 3073 768 (-42276) := join (a:=3073) (n:=384) (m:=384) (z:=(-17940)) (w:=(-24336)) s197x16_18 s197x18_20
private theorem s197x13_20 : Sum (candidate 197) 2497 1344 21822 := join (a:=2497) (n:=576) (m:=768) (z:=64098) (w:=(-42276)) s197x13_16 s197x16_20
private theorem s197x20_21 : Sum (candidate 197) 3841 192 (-26565) := checked (by decide +kernel)
private theorem s197x21_22 : Sum (candidate 197) 4033 192 (-7489) := checked (by decide +kernel)
private theorem s197x22_23 : Sum (candidate 197) 4225 192 (-10352) := checked (by decide +kernel)
private theorem s197x21_23 : Sum (candidate 197) 4033 384 (-17841) := join (a:=4033) (n:=192) (m:=192) (z:=(-7489)) (w:=(-10352)) s197x21_22 s197x22_23
private theorem s197x20_23 : Sum (candidate 197) 3841 576 (-44406) := join (a:=3841) (n:=192) (m:=384) (z:=(-26565)) (w:=(-17841)) s197x20_21 s197x21_23
private theorem s197x23_24 : Sum (candidate 197) 4417 192 8569 := checked (by decide +kernel)
private theorem s197x24_25 : Sum (candidate 197) 4609 192 57596 := checked (by decide +kernel)
private theorem s197x23_25 : Sum (candidate 197) 4417 384 66165 := join (a:=4417) (n:=192) (m:=192) (z:=8569) (w:=57596) s197x23_24 s197x24_25
private theorem s197x25_26 : Sum (candidate 197) 4801 192 36168 := checked (by decide +kernel)
private theorem s197x26_27 : Sum (candidate 197) 4993 87 15389 := checked (by decide +kernel)
private theorem s197x25_27 : Sum (candidate 197) 4801 279 51557 := join (a:=4801) (n:=192) (m:=87) (z:=36168) (w:=15389) s197x25_26 s197x26_27
private theorem s197x23_27 : Sum (candidate 197) 4417 663 117722 := join (a:=4417) (n:=384) (m:=279) (z:=66165) (w:=51557) s197x23_25 s197x25_27
private theorem s197x20_27 : Sum (candidate 197) 3841 1239 73316 := join (a:=3841) (n:=576) (m:=663) (z:=(-44406)) (w:=117722) s197x20_23 s197x23_27
private theorem s197x13_27 : Sum (candidate 197) 2497 2583 95138 := join (a:=2497) (n:=1344) (m:=1239) (z:=21822) (w:=73316) s197x13_20 s197x20_27
private theorem s197x0_27 : Sum (candidate 197) 1 5079 58391 := join (a:=1) (n:=2496) (m:=2583) (z:=(-36747)) (w:=95138) s197x0_13 s197x13_27
private theorem p197x0_1 : Sum (page 197) 0 32 4676250 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x1_2 : Sum (page 197) 32 32 (-3768287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x2_3 : Sum (page 197) 64 32 (-4815210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x1_3 : Sum (page 197) 32 64 (-8583497) := join (a:=32) (n:=32) (m:=32) (z:=(-3768287)) (w:=(-4815210)) p197x1_2 p197x2_3
private theorem p197x0_3 : Sum (page 197) 0 96 (-3907247) := join (a:=0) (n:=32) (m:=64) (z:=4676250) (w:=(-8583497)) p197x0_1 p197x1_3
private theorem p197x3_4 : Sum (page 197) 96 32 3415306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x4_5 : Sum (page 197) 128 32 507461 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x3_5 : Sum (page 197) 96 64 3922767 := join (a:=96) (n:=32) (m:=32) (z:=3415306) (w:=507461) p197x3_4 p197x4_5
private theorem p197x5_6 : Sum (page 197) 160 32 164423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x6_7 : Sum (page 197) 192 32 (-2224770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x5_7 : Sum (page 197) 160 64 (-2060347) := join (a:=160) (n:=32) (m:=32) (z:=164423) (w:=(-2224770)) p197x5_6 p197x6_7
private theorem p197x3_7 : Sum (page 197) 96 128 1862420 := join (a:=96) (n:=64) (m:=64) (z:=3922767) (w:=(-2060347)) p197x3_5 p197x5_7
private theorem p197x0_7 : Sum (page 197) 0 224 (-2044827) := join (a:=0) (n:=96) (m:=128) (z:=(-3907247)) (w:=1862420) p197x0_3 p197x3_7
private theorem p197x7_8 : Sum (page 197) 224 32 2455603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x8_9 : Sum (page 197) 256 32 1992933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x7_9 : Sum (page 197) 224 64 4448536 := join (a:=224) (n:=32) (m:=32) (z:=2455603) (w:=1992933) p197x7_8 p197x8_9
private theorem p197x9_10 : Sum (page 197) 288 32 (-3537826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x10_11 : Sum (page 197) 320 32 (-1141229) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x9_11 : Sum (page 197) 288 64 (-4679055) := join (a:=288) (n:=32) (m:=32) (z:=(-3537826)) (w:=(-1141229)) p197x9_10 p197x10_11
private theorem p197x7_11 : Sum (page 197) 224 128 (-230519) := join (a:=224) (n:=64) (m:=64) (z:=4448536) (w:=(-4679055)) p197x7_9 p197x9_11
private theorem p197x11_12 : Sum (page 197) 352 32 2126336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x12_13 : Sum (page 197) 384 32 1625586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x11_13 : Sum (page 197) 352 64 3751922 := join (a:=352) (n:=32) (m:=32) (z:=2126336) (w:=1625586) p197x11_12 p197x12_13
private theorem p197x13_14 : Sum (page 197) 416 32 (-50515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x14_15 : Sum (page 197) 448 32 (-1130519) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x13_15 : Sum (page 197) 416 64 (-1181034) := join (a:=416) (n:=32) (m:=32) (z:=(-50515)) (w:=(-1130519)) p197x13_14 p197x14_15
private theorem p197x11_15 : Sum (page 197) 352 128 2570888 := join (a:=352) (n:=64) (m:=64) (z:=3751922) (w:=(-1181034)) p197x11_13 p197x13_15
private theorem p197x7_15 : Sum (page 197) 224 256 2340369 := join (a:=224) (n:=128) (m:=128) (z:=(-230519)) (w:=2570888) p197x7_11 p197x11_15
private theorem p197x0_15 : Sum (page 197) 0 480 295542 := join (a:=0) (n:=224) (m:=256) (z:=(-2044827)) (w:=2340369) p197x0_7 p197x7_15
private theorem p197x15_16 : Sum (page 197) 480 32 (-1440098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x16_17 : Sum (page 197) 512 32 1230864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x15_17 : Sum (page 197) 480 64 (-209234) := join (a:=480) (n:=32) (m:=32) (z:=(-1440098)) (w:=1230864) p197x15_16 p197x16_17
private theorem p197x17_18 : Sum (page 197) 544 32 (-1476059) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x18_19 : Sum (page 197) 576 32 (-29084) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x17_19 : Sum (page 197) 544 64 (-1505143) := join (a:=544) (n:=32) (m:=32) (z:=(-1476059)) (w:=(-29084)) p197x17_18 p197x18_19
private theorem p197x15_19 : Sum (page 197) 480 128 (-1714377) := join (a:=480) (n:=64) (m:=64) (z:=(-209234)) (w:=(-1505143)) p197x15_17 p197x17_19
private theorem p197x19_20 : Sum (page 197) 608 32 2466711 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x20_21 : Sum (page 197) 640 32 215501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x19_21 : Sum (page 197) 608 64 2682212 := join (a:=608) (n:=32) (m:=32) (z:=2466711) (w:=215501) p197x19_20 p197x20_21
private theorem p197x21_22 : Sum (page 197) 672 32 (-307686) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x22_23 : Sum (page 197) 704 32 (-165973) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x21_23 : Sum (page 197) 672 64 (-473659) := join (a:=672) (n:=32) (m:=32) (z:=(-307686)) (w:=(-165973)) p197x21_22 p197x22_23
private theorem p197x19_23 : Sum (page 197) 608 128 2208553 := join (a:=608) (n:=64) (m:=64) (z:=2682212) (w:=(-473659)) p197x19_21 p197x21_23
private theorem p197x15_23 : Sum (page 197) 480 256 494176 := join (a:=480) (n:=128) (m:=128) (z:=(-1714377)) (w:=2208553) p197x15_19 p197x19_23
private theorem p197x23_24 : Sum (page 197) 736 32 (-506566) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x24_25 : Sum (page 197) 768 32 (-718911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x23_25 : Sum (page 197) 736 64 (-1225477) := join (a:=736) (n:=32) (m:=32) (z:=(-506566)) (w:=(-718911)) p197x23_24 p197x24_25
private theorem p197x25_26 : Sum (page 197) 800 32 (-516029) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x26_27 : Sum (page 197) 832 32 283721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x25_27 : Sum (page 197) 800 64 (-232308) := join (a:=800) (n:=32) (m:=32) (z:=(-516029)) (w:=283721) p197x25_26 p197x26_27
private theorem p197x23_27 : Sum (page 197) 736 128 (-1457785) := join (a:=736) (n:=64) (m:=64) (z:=(-1225477)) (w:=(-232308)) p197x23_25 p197x25_27
private theorem p197x27_28 : Sum (page 197) 864 32 (-430949) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x28_29 : Sum (page 197) 896 32 321340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x27_29 : Sum (page 197) 864 64 (-109609) := join (a:=864) (n:=32) (m:=32) (z:=(-430949)) (w:=321340) p197x27_28 p197x28_29
private theorem p197x29_30 : Sum (page 197) 928 32 1485254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x30_31 : Sum (page 197) 960 16 392044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p197x29_31 : Sum (page 197) 928 48 1877298 := join (a:=928) (n:=32) (m:=16) (z:=1485254) (w:=392044) p197x29_30 p197x30_31
private theorem p197x27_31 : Sum (page 197) 864 112 1767689 := join (a:=864) (n:=64) (m:=48) (z:=(-109609)) (w:=1877298) p197x27_29 p197x29_31
private theorem p197x23_31 : Sum (page 197) 736 240 309904 := join (a:=736) (n:=128) (m:=112) (z:=(-1457785)) (w:=1767689) p197x23_27 p197x27_31
private theorem p197x15_31 : Sum (page 197) 480 496 804080 := join (a:=480) (n:=256) (m:=240) (z:=494176) (w:=309904) p197x15_23 p197x23_31
private theorem p197x0_31 : Sum (page 197) 0 976 1099622 := join (a:=0) (n:=480) (m:=496) (z:=295542) (w:=804080) p197x0_15 p197x15_31
private theorem r197 : Mixed 197 198 := rect_one (certify (K:=5079) (blocks:=976) (s:=58391) (t:=1099622) (by decide +kernel) s197x0_27 p197x0_31 (by decide +kernel))
private theorem g197 : Mixed 198 199 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s199x0_1 : Sum (candidate 199) 1 192 (-5829) := checked (by decide +kernel)
private theorem s199x1_2 : Sum (candidate 199) 193 192 19523 := checked (by decide +kernel)
private theorem s199x2_3 : Sum (candidate 199) 385 192 (-11513) := checked (by decide +kernel)
private theorem s199x1_3 : Sum (candidate 199) 193 384 8010 := join (a:=193) (n:=192) (m:=192) (z:=19523) (w:=(-11513)) s199x1_2 s199x2_3
private theorem s199x0_3 : Sum (candidate 199) 1 576 2181 := join (a:=1) (n:=192) (m:=384) (z:=(-5829)) (w:=8010) s199x0_1 s199x1_3
private theorem s199x3_4 : Sum (candidate 199) 577 192 (-13598) := checked (by decide +kernel)
private theorem s199x4_5 : Sum (candidate 199) 769 192 12204 := checked (by decide +kernel)
private theorem s199x5_6 : Sum (candidate 199) 961 192 (-14402) := checked (by decide +kernel)
private theorem s199x4_6 : Sum (candidate 199) 769 384 (-2198) := join (a:=769) (n:=192) (m:=192) (z:=12204) (w:=(-14402)) s199x4_5 s199x5_6
private theorem s199x3_6 : Sum (candidate 199) 577 576 (-15796) := join (a:=577) (n:=192) (m:=384) (z:=(-13598)) (w:=(-2198)) s199x3_4 s199x4_6
private theorem s199x0_6 : Sum (candidate 199) 1 1152 (-13615) := join (a:=1) (n:=576) (m:=576) (z:=2181) (w:=(-15796)) s199x0_3 s199x3_6
private theorem s199x6_7 : Sum (candidate 199) 1153 192 35286 := checked (by decide +kernel)
private theorem s199x7_8 : Sum (candidate 199) 1345 192 (-35671) := checked (by decide +kernel)
private theorem s199x8_9 : Sum (candidate 199) 1537 192 (-7175) := checked (by decide +kernel)
private theorem s199x7_9 : Sum (candidate 199) 1345 384 (-42846) := join (a:=1345) (n:=192) (m:=192) (z:=(-35671)) (w:=(-7175)) s199x7_8 s199x8_9
private theorem s199x6_9 : Sum (candidate 199) 1153 576 (-7560) := join (a:=1153) (n:=192) (m:=384) (z:=35286) (w:=(-42846)) s199x6_7 s199x7_9
private theorem s199x9_10 : Sum (candidate 199) 1729 192 7582 := checked (by decide +kernel)
private theorem s199x10_11 : Sum (candidate 199) 1921 192 58954 := checked (by decide +kernel)
private theorem s199x9_11 : Sum (candidate 199) 1729 384 66536 := join (a:=1729) (n:=192) (m:=192) (z:=7582) (w:=58954) s199x9_10 s199x10_11
private theorem s199x11_12 : Sum (candidate 199) 2113 192 (-20775) := checked (by decide +kernel)
private theorem s199x12_13 : Sum (candidate 199) 2305 192 (-69201) := checked (by decide +kernel)
private theorem s199x11_13 : Sum (candidate 199) 2113 384 (-89976) := join (a:=2113) (n:=192) (m:=192) (z:=(-20775)) (w:=(-69201)) s199x11_12 s199x12_13
private theorem s199x9_13 : Sum (candidate 199) 1729 768 (-23440) := join (a:=1729) (n:=384) (m:=384) (z:=66536) (w:=(-89976)) s199x9_11 s199x11_13
private theorem s199x6_13 : Sum (candidate 199) 1153 1344 (-31000) := join (a:=1153) (n:=576) (m:=768) (z:=(-7560)) (w:=(-23440)) s199x6_9 s199x9_13
private theorem s199x0_13 : Sum (candidate 199) 1 2496 (-44615) := join (a:=1) (n:=1152) (m:=1344) (z:=(-13615)) (w:=(-31000)) s199x0_6 s199x6_13
private theorem s199x13_14 : Sum (candidate 199) 2497 192 (-25179) := checked (by decide +kernel)
private theorem s199x14_15 : Sum (candidate 199) 2689 192 69771 := checked (by decide +kernel)
private theorem s199x15_16 : Sum (candidate 199) 2881 192 32594 := checked (by decide +kernel)
private theorem s199x14_16 : Sum (candidate 199) 2689 384 102365 := join (a:=2689) (n:=192) (m:=192) (z:=69771) (w:=32594) s199x14_15 s199x15_16
private theorem s199x13_16 : Sum (candidate 199) 2497 576 77186 := join (a:=2497) (n:=192) (m:=384) (z:=(-25179)) (w:=102365) s199x13_14 s199x14_16
private theorem s199x16_17 : Sum (candidate 199) 3073 192 11801 := checked (by decide +kernel)
private theorem s199x17_18 : Sum (candidate 199) 3265 192 (-37449) := checked (by decide +kernel)
private theorem s199x16_18 : Sum (candidate 199) 3073 384 (-25648) := join (a:=3073) (n:=192) (m:=192) (z:=11801) (w:=(-37449)) s199x16_17 s199x17_18
private theorem s199x18_19 : Sum (candidate 199) 3457 192 (-14699) := checked (by decide +kernel)
private theorem s199x19_20 : Sum (candidate 199) 3649 192 (-10428) := checked (by decide +kernel)
private theorem s199x18_20 : Sum (candidate 199) 3457 384 (-25127) := join (a:=3457) (n:=192) (m:=192) (z:=(-14699)) (w:=(-10428)) s199x18_19 s199x19_20
private theorem s199x16_20 : Sum (candidate 199) 3073 768 (-50775) := join (a:=3073) (n:=384) (m:=384) (z:=(-25648)) (w:=(-25127)) s199x16_18 s199x18_20
private theorem s199x13_20 : Sum (candidate 199) 2497 1344 26411 := join (a:=2497) (n:=576) (m:=768) (z:=77186) (w:=(-50775)) s199x13_16 s199x16_20
private theorem s199x20_21 : Sum (candidate 199) 3841 192 (-23854) := checked (by decide +kernel)
private theorem s199x21_22 : Sum (candidate 199) 4033 192 (-12307) := checked (by decide +kernel)
private theorem s199x22_23 : Sum (candidate 199) 4225 192 (-3374) := checked (by decide +kernel)
private theorem s199x21_23 : Sum (candidate 199) 4033 384 (-15681) := join (a:=4033) (n:=192) (m:=192) (z:=(-12307)) (w:=(-3374)) s199x21_22 s199x22_23
private theorem s199x20_23 : Sum (candidate 199) 3841 576 (-39535) := join (a:=3841) (n:=192) (m:=384) (z:=(-23854)) (w:=(-15681)) s199x20_21 s199x21_23
private theorem s199x23_24 : Sum (candidate 199) 4417 192 17001 := checked (by decide +kernel)
private theorem s199x24_25 : Sum (candidate 199) 4609 192 63579 := checked (by decide +kernel)
private theorem s199x23_25 : Sum (candidate 199) 4417 384 80580 := join (a:=4417) (n:=192) (m:=192) (z:=17001) (w:=63579) s199x23_24 s199x24_25
private theorem s199x25_26 : Sum (candidate 199) 4801 192 28339 := checked (by decide +kernel)
private theorem s199x26_27 : Sum (candidate 199) 4993 36 7165 := checked (by decide +kernel)
private theorem s199x25_27 : Sum (candidate 199) 4801 228 35504 := join (a:=4801) (n:=192) (m:=36) (z:=28339) (w:=7165) s199x25_26 s199x26_27
private theorem s199x23_27 : Sum (candidate 199) 4417 612 116084 := join (a:=4417) (n:=384) (m:=228) (z:=80580) (w:=35504) s199x23_25 s199x25_27
private theorem s199x20_27 : Sum (candidate 199) 3841 1188 76549 := join (a:=3841) (n:=576) (m:=612) (z:=(-39535)) (w:=116084) s199x20_23 s199x23_27
private theorem s199x13_27 : Sum (candidate 199) 2497 2532 102960 := join (a:=2497) (n:=1344) (m:=1188) (z:=26411) (w:=76549) s199x13_20 s199x20_27
private theorem s199x0_27 : Sum (candidate 199) 1 5028 58345 := join (a:=1) (n:=2496) (m:=2532) (z:=(-44615)) (w:=102960) s199x0_13 s199x13_27
private theorem p199x0_1 : Sum (page 199) 0 32 4629269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x1_2 : Sum (page 199) 32 32 (-3730415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x2_3 : Sum (page 199) 64 32 (-4766779) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x1_3 : Sum (page 199) 32 64 (-8497194) := join (a:=32) (n:=32) (m:=32) (z:=(-3730415)) (w:=(-4766779)) p199x1_2 p199x2_3
private theorem p199x0_3 : Sum (page 199) 0 96 (-3867925) := join (a:=0) (n:=32) (m:=64) (z:=4629269) (w:=(-8497194)) p199x0_1 p199x1_3
private theorem p199x3_4 : Sum (page 199) 96 32 3380846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x4_5 : Sum (page 199) 128 32 502385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x3_5 : Sum (page 199) 96 64 3883231 := join (a:=96) (n:=32) (m:=32) (z:=3380846) (w:=502385) p199x3_4 p199x4_5
private theorem p199x5_6 : Sum (page 199) 160 32 162800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x6_7 : Sum (page 199) 192 32 (-2202190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x5_7 : Sum (page 199) 160 64 (-2039390) := join (a:=160) (n:=32) (m:=32) (z:=162800) (w:=(-2202190)) p199x5_6 p199x6_7
private theorem p199x3_7 : Sum (page 199) 96 128 1843841 := join (a:=96) (n:=64) (m:=64) (z:=3883231) (w:=(-2039390)) p199x3_5 p199x5_7
private theorem p199x0_7 : Sum (page 199) 0 224 (-2024084) := join (a:=0) (n:=96) (m:=128) (z:=(-3867925)) (w:=1843841) p199x0_3 p199x3_7
private theorem p199x7_8 : Sum (page 199) 224 32 2430925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x8_9 : Sum (page 199) 256 32 1972807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x7_9 : Sum (page 199) 224 64 4403732 := join (a:=224) (n:=32) (m:=32) (z:=2430925) (w:=1972807) p199x7_8 p199x8_9
private theorem p199x9_10 : Sum (page 199) 288 32 (-3502201) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x10_11 : Sum (page 199) 320 32 (-1129768) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x9_11 : Sum (page 199) 288 64 (-4631969) := join (a:=288) (n:=32) (m:=32) (z:=(-3502201)) (w:=(-1129768)) p199x9_10 p199x10_11
private theorem p199x7_11 : Sum (page 199) 224 128 (-228237) := join (a:=224) (n:=64) (m:=64) (z:=4403732) (w:=(-4631969)) p199x7_9 p199x9_11
private theorem p199x11_12 : Sum (page 199) 352 32 2104936 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x12_13 : Sum (page 199) 384 32 1609189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x11_13 : Sum (page 199) 352 64 3714125 := join (a:=352) (n:=32) (m:=32) (z:=2104936) (w:=1609189) p199x11_12 p199x12_13
private theorem p199x13_14 : Sum (page 199) 416 32 (-50066) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x14_15 : Sum (page 199) 448 32 (-1119101) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x13_15 : Sum (page 199) 416 64 (-1169167) := join (a:=416) (n:=32) (m:=32) (z:=(-50066)) (w:=(-1119101)) p199x13_14 p199x14_15
private theorem p199x11_15 : Sum (page 199) 352 128 2544958 := join (a:=352) (n:=64) (m:=64) (z:=3714125) (w:=(-1169167)) p199x11_13 p199x13_15
private theorem p199x7_15 : Sum (page 199) 224 256 2316721 := join (a:=224) (n:=128) (m:=128) (z:=(-228237)) (w:=2544958) p199x7_11 p199x11_15
private theorem p199x0_15 : Sum (page 199) 0 480 292637 := join (a:=0) (n:=224) (m:=256) (z:=(-2024084)) (w:=2316721) p199x0_7 p199x7_15
private theorem p199x15_16 : Sum (page 199) 480 32 (-1425575) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x16_17 : Sum (page 199) 512 32 1218415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x15_17 : Sum (page 199) 480 64 (-207160) := join (a:=480) (n:=32) (m:=32) (z:=(-1425575)) (w:=1218415) p199x15_16 p199x16_17
private theorem p199x17_18 : Sum (page 199) 544 32 (-1461201) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x18_19 : Sum (page 199) 576 32 (-28855) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x17_19 : Sum (page 199) 544 64 (-1490056) := join (a:=544) (n:=32) (m:=32) (z:=(-1461201)) (w:=(-28855)) p199x17_18 p199x18_19
private theorem p199x15_19 : Sum (page 199) 480 128 (-1697216) := join (a:=480) (n:=64) (m:=64) (z:=(-207160)) (w:=(-1490056)) p199x15_17 p199x17_19
private theorem p199x19_20 : Sum (page 199) 608 32 2441882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x20_21 : Sum (page 199) 640 32 213281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x19_21 : Sum (page 199) 608 64 2655163 := join (a:=608) (n:=32) (m:=32) (z:=2441882) (w:=213281) p199x19_20 p199x20_21
private theorem p199x21_22 : Sum (page 199) 672 32 (-304587) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x22_23 : Sum (page 199) 704 32 (-164363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x21_23 : Sum (page 199) 672 64 (-468950) := join (a:=672) (n:=32) (m:=32) (z:=(-304587)) (w:=(-164363)) p199x21_22 p199x22_23
private theorem p199x19_23 : Sum (page 199) 608 128 2186213 := join (a:=608) (n:=64) (m:=64) (z:=2655163) (w:=(-468950)) p199x19_21 p199x21_23
private theorem p199x15_23 : Sum (page 199) 480 256 488997 := join (a:=480) (n:=128) (m:=128) (z:=(-1697216)) (w:=2186213) p199x15_19 p199x19_23
private theorem p199x23_24 : Sum (page 199) 736 32 (-501512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x24_25 : Sum (page 199) 768 32 (-711632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x23_25 : Sum (page 199) 736 64 (-1213144) := join (a:=736) (n:=32) (m:=32) (z:=(-501512)) (w:=(-711632)) p199x23_24 p199x24_25
private theorem p199x25_26 : Sum (page 199) 800 32 (-510922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x26_27 : Sum (page 199) 832 32 280807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x25_27 : Sum (page 199) 800 64 (-230115) := join (a:=800) (n:=32) (m:=32) (z:=(-510922)) (w:=280807) p199x25_26 p199x26_27
private theorem p199x23_27 : Sum (page 199) 736 128 (-1443259) := join (a:=736) (n:=64) (m:=64) (z:=(-1213144)) (w:=(-230115)) p199x23_25 p199x25_27
private theorem p199x27_28 : Sum (page 199) 864 32 (-426643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x28_29 : Sum (page 199) 896 32 318126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x27_29 : Sum (page 199) 864 64 (-108517) := join (a:=864) (n:=32) (m:=32) (z:=(-426643)) (w:=318126) p199x27_28 p199x28_29
private theorem p199x29_30 : Sum (page 199) 928 32 1470161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x30_31 : Sum (page 199) 960 16 388021 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p199x29_31 : Sum (page 199) 928 48 1858182 := join (a:=928) (n:=32) (m:=16) (z:=1470161) (w:=388021) p199x29_30 p199x30_31
private theorem p199x27_31 : Sum (page 199) 864 112 1749665 := join (a:=864) (n:=64) (m:=48) (z:=(-108517)) (w:=1858182) p199x27_29 p199x29_31
private theorem p199x23_31 : Sum (page 199) 736 240 306406 := join (a:=736) (n:=128) (m:=112) (z:=(-1443259)) (w:=1749665) p199x23_27 p199x27_31
private theorem p199x15_31 : Sum (page 199) 480 496 795403 := join (a:=480) (n:=256) (m:=240) (z:=488997) (w:=306406) p199x15_23 p199x23_31
private theorem p199x0_31 : Sum (page 199) 0 976 1088040 := join (a:=0) (n:=480) (m:=496) (z:=292637) (w:=795403) p199x0_15 p199x15_31
private theorem r199 : Mixed 199 200 := rect_one (certify (K:=5028) (blocks:=976) (s:=58345) (t:=1088040) (by decide +kernel) s199x0_27 p199x0_31 (by decide +kernel))
private theorem g199 : Mixed 200 211 := from_sparse (skip_interval (n:=11) (w:=0x8160d048080a04038080608) (by decide +kernel))
private theorem s211x0_1 : Sum (candidate 211) 1 192 1940 := checked (by decide +kernel)
private theorem s211x1_2 : Sum (candidate 211) 193 192 (-9531) := checked (by decide +kernel)
private theorem s211x2_3 : Sum (candidate 211) 385 192 7834 := checked (by decide +kernel)
private theorem s211x1_3 : Sum (candidate 211) 193 384 (-1697) := join (a:=193) (n:=192) (m:=192) (z:=(-9531)) (w:=7834) s211x1_2 s211x2_3
private theorem s211x0_3 : Sum (candidate 211) 1 576 243 := join (a:=1) (n:=192) (m:=384) (z:=1940) (w:=(-1697)) s211x0_1 s211x1_3
private theorem s211x3_4 : Sum (candidate 211) 577 192 11992 := checked (by decide +kernel)
private theorem s211x4_5 : Sum (candidate 211) 769 192 (-40285) := checked (by decide +kernel)
private theorem s211x5_6 : Sum (candidate 211) 961 192 36228 := checked (by decide +kernel)
private theorem s211x4_6 : Sum (candidate 211) 769 384 (-4057) := join (a:=769) (n:=192) (m:=192) (z:=(-40285)) (w:=36228) s211x4_5 s211x5_6
private theorem s211x3_6 : Sum (candidate 211) 577 576 7935 := join (a:=577) (n:=192) (m:=384) (z:=11992) (w:=(-4057)) s211x3_4 s211x4_6
private theorem s211x0_6 : Sum (candidate 211) 1 1152 8178 := join (a:=1) (n:=576) (m:=576) (z:=243) (w:=7935) s211x0_3 s211x3_6
private theorem s211x6_7 : Sum (candidate 211) 1153 192 19132 := checked (by decide +kernel)
private theorem s211x7_8 : Sum (candidate 211) 1345 192 (-60763) := checked (by decide +kernel)
private theorem s211x8_9 : Sum (candidate 211) 1537 192 13896 := checked (by decide +kernel)
private theorem s211x7_9 : Sum (candidate 211) 1345 384 (-46867) := join (a:=1345) (n:=192) (m:=192) (z:=(-60763)) (w:=13896) s211x7_8 s211x8_9
private theorem s211x6_9 : Sum (candidate 211) 1153 576 (-27735) := join (a:=1153) (n:=192) (m:=384) (z:=19132) (w:=(-46867)) s211x6_7 s211x7_9
private theorem s211x9_10 : Sum (candidate 211) 1729 192 39886 := checked (by decide +kernel)
private theorem s211x10_11 : Sum (candidate 211) 1921 192 14729 := checked (by decide +kernel)
private theorem s211x11_12 : Sum (candidate 211) 2113 192 (-61011) := checked (by decide +kernel)
private theorem s211x10_12 : Sum (candidate 211) 1921 384 (-46282) := join (a:=1921) (n:=192) (m:=192) (z:=14729) (w:=(-61011)) s211x10_11 s211x11_12
private theorem s211x9_12 : Sum (candidate 211) 1729 576 (-6396) := join (a:=1729) (n:=192) (m:=384) (z:=39886) (w:=(-46282)) s211x9_10 s211x10_12
private theorem s211x6_12 : Sum (candidate 211) 1153 1152 (-34131) := join (a:=1153) (n:=576) (m:=576) (z:=(-27735)) (w:=(-6396)) s211x6_9 s211x9_12
private theorem s211x0_12 : Sum (candidate 211) 1 2304 (-25953) := join (a:=1) (n:=1152) (m:=1152) (z:=8178) (w:=(-34131)) s211x0_6 s211x6_12
private theorem s211x12_13 : Sum (candidate 211) 2305 192 (-44440) := checked (by decide +kernel)
private theorem s211x13_14 : Sum (candidate 211) 2497 192 60672 := checked (by decide +kernel)
private theorem s211x14_15 : Sum (candidate 211) 2689 192 37499 := checked (by decide +kernel)
private theorem s211x13_15 : Sum (candidate 211) 2497 384 98171 := join (a:=2497) (n:=192) (m:=192) (z:=60672) (w:=37499) s211x13_14 s211x14_15
private theorem s211x12_15 : Sum (candidate 211) 2305 576 53731 := join (a:=2305) (n:=192) (m:=384) (z:=(-44440)) (w:=98171) s211x12_13 s211x13_15
private theorem s211x15_16 : Sum (candidate 211) 2881 192 14285 := checked (by decide +kernel)
private theorem s211x16_17 : Sum (candidate 211) 3073 192 (-36139) := checked (by decide +kernel)
private theorem s211x17_18 : Sum (candidate 211) 3265 192 (-14210) := checked (by decide +kernel)
private theorem s211x16_18 : Sum (candidate 211) 3073 384 (-50349) := join (a:=3073) (n:=192) (m:=192) (z:=(-36139)) (w:=(-14210)) s211x16_17 s211x17_18
private theorem s211x15_18 : Sum (candidate 211) 2881 576 (-36064) := join (a:=2881) (n:=192) (m:=384) (z:=14285) (w:=(-50349)) s211x15_16 s211x16_18
private theorem s211x12_18 : Sum (candidate 211) 2305 1152 17667 := join (a:=2305) (n:=576) (m:=576) (z:=53731) (w:=(-36064)) s211x12_15 s211x15_18
private theorem s211x18_19 : Sum (candidate 211) 3457 192 (-11991) := checked (by decide +kernel)
private theorem s211x19_20 : Sum (candidate 211) 3649 192 (-17994) := checked (by decide +kernel)
private theorem s211x20_21 : Sum (candidate 211) 3841 192 (-18035) := checked (by decide +kernel)
private theorem s211x19_21 : Sum (candidate 211) 3649 384 (-36029) := join (a:=3649) (n:=192) (m:=192) (z:=(-17994)) (w:=(-18035)) s211x19_20 s211x20_21
private theorem s211x18_21 : Sum (candidate 211) 3457 576 (-48020) := join (a:=3457) (n:=192) (m:=384) (z:=(-11991)) (w:=(-36029)) s211x18_19 s211x19_21
private theorem s211x21_22 : Sum (candidate 211) 4033 192 2820 := checked (by decide +kernel)
private theorem s211x22_23 : Sum (candidate 211) 4225 192 35638 := checked (by decide +kernel)
private theorem s211x21_23 : Sum (candidate 211) 4033 384 38458 := join (a:=4033) (n:=192) (m:=192) (z:=2820) (w:=35638) s211x21_22 s211x22_23
private theorem s211x23_24 : Sum (candidate 211) 4417 192 53303 := checked (by decide +kernel)
private theorem s211x24_25 : Sum (candidate 211) 4609 134 19060 := checked (by decide +kernel)
private theorem s211x23_25 : Sum (candidate 211) 4417 326 72363 := join (a:=4417) (n:=192) (m:=134) (z:=53303) (w:=19060) s211x23_24 s211x24_25
private theorem s211x21_25 : Sum (candidate 211) 4033 710 110821 := join (a:=4033) (n:=384) (m:=326) (z:=38458) (w:=72363) s211x21_23 s211x23_25
private theorem s211x18_25 : Sum (candidate 211) 3457 1286 62801 := join (a:=3457) (n:=576) (m:=710) (z:=(-48020)) (w:=110821) s211x18_21 s211x21_25
private theorem s211x12_25 : Sum (candidate 211) 2305 2438 80468 := join (a:=2305) (n:=1152) (m:=1286) (z:=17667) (w:=62801) s211x12_18 s211x18_25
private theorem s211x0_25 : Sum (candidate 211) 1 4742 54515 := join (a:=1) (n:=2304) (m:=2438) (z:=(-25953)) (w:=80468) s211x0_12 s211x12_25
private theorem p211x0_1 : Sum (page 211) 0 32 4366000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x1_2 : Sum (page 211) 32 32 (-3518263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x2_3 : Sum (page 211) 64 32 (-4495693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x1_3 : Sum (page 211) 32 64 (-8013956) := join (a:=32) (n:=32) (m:=32) (z:=(-3518263)) (w:=(-4495693)) p211x1_2 p211x2_3
private theorem p211x0_3 : Sum (page 211) 0 96 (-3647956) := join (a:=0) (n:=32) (m:=64) (z:=4366000) (w:=(-8013956)) p211x0_1 p211x1_3
private theorem p211x3_4 : Sum (page 211) 96 32 3188632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x4_5 : Sum (page 211) 128 32 473792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x3_5 : Sum (page 211) 96 64 3662424 := join (a:=96) (n:=32) (m:=32) (z:=3188632) (w:=473792) p211x3_4 p211x4_5
private theorem p211x5_6 : Sum (page 211) 160 32 153536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x6_7 : Sum (page 211) 192 32 (-2077082) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x5_7 : Sum (page 211) 160 64 (-1923546) := join (a:=160) (n:=32) (m:=32) (z:=153536) (w:=(-2077082)) p211x5_6 p211x6_7
private theorem p211x3_7 : Sum (page 211) 96 128 1738878 := join (a:=96) (n:=64) (m:=64) (z:=3662424) (w:=(-1923546)) p211x3_5 p211x5_7
private theorem p211x0_7 : Sum (page 211) 0 224 (-1909078) := join (a:=0) (n:=96) (m:=128) (z:=(-3647956)) (w:=1738878) p211x0_3 p211x3_7
private theorem p211x7_8 : Sum (page 211) 224 32 2292701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x8_9 : Sum (page 211) 256 32 1860647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x7_9 : Sum (page 211) 224 64 4153348 := join (a:=224) (n:=32) (m:=32) (z:=2292701) (w:=1860647) p211x7_8 p211x8_9
private theorem p211x9_10 : Sum (page 211) 288 32 (-3303096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x10_11 : Sum (page 211) 320 32 (-1065414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x9_11 : Sum (page 211) 288 64 (-4368510) := join (a:=288) (n:=32) (m:=32) (z:=(-3303096)) (w:=(-1065414)) p211x9_10 p211x10_11
private theorem p211x7_11 : Sum (page 211) 224 128 (-215162) := join (a:=224) (n:=64) (m:=64) (z:=4153348) (w:=(-4368510)) p211x7_9 p211x9_11
private theorem p211x11_12 : Sum (page 211) 352 32 1985282 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x12_13 : Sum (page 211) 384 32 1517700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x11_13 : Sum (page 211) 352 64 3502982 := join (a:=352) (n:=32) (m:=32) (z:=1985282) (w:=1517700) p211x11_12 p211x12_13
private theorem p211x13_14 : Sum (page 211) 416 32 (-47164) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x14_15 : Sum (page 211) 448 32 (-1055526) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x13_15 : Sum (page 211) 416 64 (-1102690) := join (a:=416) (n:=32) (m:=32) (z:=(-47164)) (w:=(-1055526)) p211x13_14 p211x14_15
private theorem p211x11_15 : Sum (page 211) 352 128 2400292 := join (a:=352) (n:=64) (m:=64) (z:=3502982) (w:=(-1102690)) p211x11_13 p211x13_15
private theorem p211x7_15 : Sum (page 211) 224 256 2185130 := join (a:=224) (n:=128) (m:=128) (z:=(-215162)) (w:=2400292) p211x7_11 p211x11_15
private theorem p211x0_15 : Sum (page 211) 0 480 276052 := join (a:=0) (n:=224) (m:=256) (z:=(-1909078)) (w:=2185130) p211x0_7 p211x7_15
private theorem p211x15_16 : Sum (page 211) 480 32 (-1344459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x16_17 : Sum (page 211) 512 32 1149180 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x15_17 : Sum (page 211) 480 64 (-195279) := join (a:=480) (n:=32) (m:=32) (z:=(-1344459)) (w:=1149180) p211x15_16 p211x16_17
private theorem p211x17_18 : Sum (page 211) 544 32 (-1378141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x18_19 : Sum (page 211) 576 32 (-27209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x17_19 : Sum (page 211) 544 64 (-1405350) := join (a:=544) (n:=32) (m:=32) (z:=(-1378141)) (w:=(-27209)) p211x17_18 p211x18_19
private theorem p211x15_19 : Sum (page 211) 480 128 (-1600629) := join (a:=480) (n:=64) (m:=64) (z:=(-195279)) (w:=(-1405350)) p211x15_17 p211x17_19
private theorem p211x19_20 : Sum (page 211) 608 32 2303031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x20_21 : Sum (page 211) 640 32 201071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x19_21 : Sum (page 211) 608 64 2504102 := join (a:=608) (n:=32) (m:=32) (z:=2303031) (w:=201071) p211x19_20 p211x20_21
private theorem p211x21_22 : Sum (page 211) 672 32 (-287215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x22_23 : Sum (page 211) 704 32 (-154924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x21_23 : Sum (page 211) 672 64 (-442139) := join (a:=672) (n:=32) (m:=32) (z:=(-287215)) (w:=(-154924)) p211x21_22 p211x22_23
private theorem p211x19_23 : Sum (page 211) 608 128 2061963 := join (a:=608) (n:=64) (m:=64) (z:=2504102) (w:=(-442139)) p211x19_21 p211x21_23
private theorem p211x15_23 : Sum (page 211) 480 256 461334 := join (a:=480) (n:=128) (m:=128) (z:=(-1600629)) (w:=2061963) p211x15_19 p211x19_23
private theorem p211x23_24 : Sum (page 211) 736 32 (-472999) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x24_25 : Sum (page 211) 768 32 (-671247) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x23_25 : Sum (page 211) 736 64 (-1144246) := join (a:=736) (n:=32) (m:=32) (z:=(-472999)) (w:=(-671247)) p211x23_24 p211x24_25
private theorem p211x25_26 : Sum (page 211) 800 32 (-481751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x26_27 : Sum (page 211) 832 32 264954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x25_27 : Sum (page 211) 800 64 (-216797) := join (a:=800) (n:=32) (m:=32) (z:=(-481751)) (w:=264954) p211x25_26 p211x26_27
private theorem p211x23_27 : Sum (page 211) 736 128 (-1361043) := join (a:=736) (n:=64) (m:=64) (z:=(-1144246)) (w:=(-216797)) p211x23_25 p211x25_27
private theorem p211x27_28 : Sum (page 211) 864 32 (-402460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x28_29 : Sum (page 211) 896 32 300203 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x27_29 : Sum (page 211) 864 64 (-102257) := join (a:=864) (n:=32) (m:=32) (z:=(-402460)) (w:=300203) p211x27_28 p211x28_29
private theorem p211x29_30 : Sum (page 211) 928 32 1386580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x30_31 : Sum (page 211) 960 16 365996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p211x29_31 : Sum (page 211) 928 48 1752576 := join (a:=928) (n:=32) (m:=16) (z:=1386580) (w:=365996) p211x29_30 p211x30_31
private theorem p211x27_31 : Sum (page 211) 864 112 1650319 := join (a:=864) (n:=64) (m:=48) (z:=(-102257)) (w:=1752576) p211x27_29 p211x29_31
private theorem p211x23_31 : Sum (page 211) 736 240 289276 := join (a:=736) (n:=128) (m:=112) (z:=(-1361043)) (w:=1650319) p211x23_27 p211x27_31
private theorem p211x15_31 : Sum (page 211) 480 496 750610 := join (a:=480) (n:=256) (m:=240) (z:=461334) (w:=289276) p211x15_23 p211x23_31
private theorem p211x0_31 : Sum (page 211) 0 976 1026662 := join (a:=0) (n:=480) (m:=496) (z:=276052) (w:=750610) p211x0_15 p211x15_31
private theorem r211 : Mixed 211 212 := rect_one (certify (K:=4742) (blocks:=976) (s:=54515) (t:=1026662) (by decide +kernel) s211x0_25 p211x0_31 (by decide +kernel))
private theorem g211 : Mixed 212 223 := from_sparse (skip_interval (n:=11) (w:=0x81a04018080e08028080604) (by decide +kernel))
private theorem s223x0_1 : Sum (candidate 223) 1 192 4391 := checked (by decide +kernel)
private theorem s223x1_2 : Sum (candidate 223) 193 192 (-23241) := checked (by decide +kernel)
private theorem s223x2_3 : Sum (candidate 223) 385 192 18410 := checked (by decide +kernel)
private theorem s223x1_3 : Sum (candidate 223) 193 384 (-4831) := join (a:=193) (n:=192) (m:=192) (z:=(-23241)) (w:=18410) s223x1_2 s223x2_3
private theorem s223x0_3 : Sum (candidate 223) 1 576 (-440) := join (a:=1) (n:=192) (m:=384) (z:=4391) (w:=(-4831)) s223x0_1 s223x1_3
private theorem s223x3_4 : Sum (candidate 223) 577 192 22846 := checked (by decide +kernel)
private theorem s223x4_5 : Sum (candidate 223) 769 192 (-57033) := checked (by decide +kernel)
private theorem s223x5_6 : Sum (candidate 223) 961 192 49990 := checked (by decide +kernel)
private theorem s223x4_6 : Sum (candidate 223) 769 384 (-7043) := join (a:=769) (n:=192) (m:=192) (z:=(-57033)) (w:=49990) s223x4_5 s223x5_6
private theorem s223x3_6 : Sum (candidate 223) 577 576 15803 := join (a:=577) (n:=192) (m:=384) (z:=22846) (w:=(-7043)) s223x3_4 s223x4_6
private theorem s223x0_6 : Sum (candidate 223) 1 1152 15363 := join (a:=1) (n:=576) (m:=576) (z:=(-440)) (w:=15803) s223x0_3 s223x3_6
private theorem s223x6_7 : Sum (candidate 223) 1153 192 (-13302) := checked (by decide +kernel)
private theorem s223x7_8 : Sum (candidate 223) 1345 192 (-20487) := checked (by decide +kernel)
private theorem s223x8_9 : Sum (candidate 223) 1537 192 9524 := checked (by decide +kernel)
private theorem s223x7_9 : Sum (candidate 223) 1345 384 (-10963) := join (a:=1345) (n:=192) (m:=192) (z:=(-20487)) (w:=9524) s223x7_8 s223x8_9
private theorem s223x6_9 : Sum (candidate 223) 1153 576 (-24265) := join (a:=1153) (n:=192) (m:=384) (z:=(-13302)) (w:=(-10963)) s223x6_7 s223x7_9
private theorem s223x9_10 : Sum (candidate 223) 1729 192 55829 := checked (by decide +kernel)
private theorem s223x10_11 : Sum (candidate 223) 1921 192 (-47091) := checked (by decide +kernel)
private theorem s223x11_12 : Sum (candidate 223) 2113 192 (-59045) := checked (by decide +kernel)
private theorem s223x10_12 : Sum (candidate 223) 1921 384 (-106136) := join (a:=1921) (n:=192) (m:=192) (z:=(-47091)) (w:=(-59045)) s223x10_11 s223x11_12
private theorem s223x9_12 : Sum (candidate 223) 1729 576 (-50307) := join (a:=1729) (n:=192) (m:=384) (z:=55829) (w:=(-106136)) s223x9_10 s223x10_12
private theorem s223x6_12 : Sum (candidate 223) 1153 1152 (-74572) := join (a:=1153) (n:=576) (m:=576) (z:=(-24265)) (w:=(-50307)) s223x6_9 s223x9_12
private theorem s223x0_12 : Sum (candidate 223) 1 2304 (-59209) := join (a:=1) (n:=1152) (m:=1152) (z:=15363) (w:=(-74572)) s223x0_6 s223x6_12
private theorem s223x12_13 : Sum (candidate 223) 2305 192 28459 := checked (by decide +kernel)
private theorem s223x13_14 : Sum (candidate 223) 2497 192 50829 := checked (by decide +kernel)
private theorem s223x14_15 : Sum (candidate 223) 2689 192 22997 := checked (by decide +kernel)
private theorem s223x13_15 : Sum (candidate 223) 2497 384 73826 := join (a:=2497) (n:=192) (m:=192) (z:=50829) (w:=22997) s223x13_14 s223x14_15
private theorem s223x12_15 : Sum (candidate 223) 2305 576 102285 := join (a:=2305) (n:=192) (m:=384) (z:=28459) (w:=73826) s223x12_13 s223x13_15
private theorem s223x15_16 : Sum (candidate 223) 2881 192 (-35954) := checked (by decide +kernel)
private theorem s223x16_17 : Sum (candidate 223) 3073 192 (-14460) := checked (by decide +kernel)
private theorem s223x17_18 : Sum (candidate 223) 3265 192 (-12115) := checked (by decide +kernel)
private theorem s223x16_18 : Sum (candidate 223) 3073 384 (-26575) := join (a:=3073) (n:=192) (m:=192) (z:=(-14460)) (w:=(-12115)) s223x16_17 s223x17_18
private theorem s223x15_18 : Sum (candidate 223) 2881 576 (-62529) := join (a:=2881) (n:=192) (m:=384) (z:=(-35954)) (w:=(-26575)) s223x15_16 s223x16_18
private theorem s223x12_18 : Sum (candidate 223) 2305 1152 39756 := join (a:=2305) (n:=576) (m:=576) (z:=102285) (w:=(-62529)) s223x12_15 s223x15_18
private theorem s223x18_19 : Sum (candidate 223) 3457 192 (-17517) := checked (by decide +kernel)
private theorem s223x19_20 : Sum (candidate 223) 3649 192 (-16731) := checked (by decide +kernel)
private theorem s223x20_21 : Sum (candidate 223) 3841 192 3691 := checked (by decide +kernel)
private theorem s223x19_21 : Sum (candidate 223) 3649 384 (-13040) := join (a:=3649) (n:=192) (m:=192) (z:=(-16731)) (w:=3691) s223x19_20 s223x20_21
private theorem s223x18_21 : Sum (candidate 223) 3457 576 (-30557) := join (a:=3457) (n:=192) (m:=384) (z:=(-17517)) (w:=(-13040)) s223x18_19 s223x19_21
private theorem s223x21_22 : Sum (candidate 223) 4033 192 50660 := checked (by decide +kernel)
private theorem s223x22_23 : Sum (candidate 223) 4225 192 38621 := checked (by decide +kernel)
private theorem s223x23_24 : Sum (candidate 223) 4417 70 12440 := checked (by decide +kernel)
private theorem s223x22_24 : Sum (candidate 223) 4225 262 51061 := join (a:=4225) (n:=192) (m:=70) (z:=38621) (w:=12440) s223x22_23 s223x23_24
private theorem s223x21_24 : Sum (candidate 223) 4033 454 101721 := join (a:=4033) (n:=192) (m:=262) (z:=50660) (w:=51061) s223x21_22 s223x22_24
private theorem s223x18_24 : Sum (candidate 223) 3457 1030 71164 := join (a:=3457) (n:=576) (m:=454) (z:=(-30557)) (w:=101721) s223x18_21 s223x21_24
private theorem s223x12_24 : Sum (candidate 223) 2305 2182 110920 := join (a:=2305) (n:=1152) (m:=1030) (z:=39756) (w:=71164) s223x12_18 s223x18_24
private theorem s223x0_24 : Sum (candidate 223) 1 4486 51711 := join (a:=1) (n:=2304) (m:=2182) (z:=(-59209)) (w:=110920) s223x0_12 s223x12_24
private theorem p223x0_1 : Sum (page 223) 0 32 4131048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x1_2 : Sum (page 223) 32 32 (-3328923) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x2_3 : Sum (page 223) 64 32 (-4253794) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x1_3 : Sum (page 223) 32 64 (-7582717) := join (a:=32) (n:=32) (m:=32) (z:=(-3328923)) (w:=(-4253794)) p223x1_2 p223x2_3
private theorem p223x0_3 : Sum (page 223) 0 96 (-3451669) := join (a:=0) (n:=32) (m:=64) (z:=4131048) (w:=(-7582717)) p223x0_1 p223x1_3
private theorem p223x3_4 : Sum (page 223) 96 32 3017042 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x4_5 : Sum (page 223) 128 32 448358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x3_5 : Sum (page 223) 96 64 3465400 := join (a:=96) (n:=32) (m:=32) (z:=3017042) (w:=448358) p223x3_4 p223x4_5
private theorem p223x5_6 : Sum (page 223) 160 32 145314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x6_7 : Sum (page 223) 192 32 (-1965271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x5_7 : Sum (page 223) 160 64 (-1819957) := join (a:=160) (n:=32) (m:=32) (z:=145314) (w:=(-1965271)) p223x5_6 p223x6_7
private theorem p223x3_7 : Sum (page 223) 96 128 1645443 := join (a:=96) (n:=64) (m:=64) (z:=3465400) (w:=(-1819957)) p223x3_5 p223x5_7
private theorem p223x0_7 : Sum (page 223) 0 224 (-1806226) := join (a:=0) (n:=96) (m:=128) (z:=(-3451669)) (w:=1645443) p223x0_3 p223x3_7
private theorem p223x7_8 : Sum (page 223) 224 32 2169268 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x8_9 : Sum (page 223) 256 32 1760506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x7_9 : Sum (page 223) 224 64 3929774 := join (a:=224) (n:=32) (m:=32) (z:=2169268) (w:=1760506) p223x7_8 p223x8_9
private theorem p223x9_10 : Sum (page 223) 288 32 (-3125303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x10_11 : Sum (page 223) 320 32 (-1008200) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x9_11 : Sum (page 223) 288 64 (-4133503) := join (a:=288) (n:=32) (m:=32) (z:=(-3125303)) (w:=(-1008200)) p223x9_10 p223x10_11
private theorem p223x7_11 : Sum (page 223) 224 128 (-203729) := join (a:=224) (n:=64) (m:=64) (z:=3929774) (w:=(-4133503)) p223x7_9 p223x9_11
private theorem p223x11_12 : Sum (page 223) 352 32 1878470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x12_13 : Sum (page 223) 384 32 1435977 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x11_13 : Sum (page 223) 352 64 3314447 := join (a:=352) (n:=32) (m:=32) (z:=1878470) (w:=1435977) p223x11_12 p223x12_13
private theorem p223x13_14 : Sum (page 223) 416 32 (-44684) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x14_15 : Sum (page 223) 448 32 (-998697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x13_15 : Sum (page 223) 416 64 (-1043381) := join (a:=416) (n:=32) (m:=32) (z:=(-44684)) (w:=(-998697)) p223x13_14 p223x14_15
private theorem p223x11_15 : Sum (page 223) 352 128 2271066 := join (a:=352) (n:=64) (m:=64) (z:=3314447) (w:=(-1043381)) p223x11_13 p223x13_15
private theorem p223x7_15 : Sum (page 223) 224 256 2067337 := join (a:=224) (n:=128) (m:=128) (z:=(-203729)) (w:=2271066) p223x7_11 p223x11_15
private theorem p223x0_15 : Sum (page 223) 0 480 261111 := join (a:=0) (n:=224) (m:=256) (z:=(-1806226)) (w:=2067337) p223x0_7 p223x7_15
private theorem p223x15_16 : Sum (page 223) 480 32 (-1272139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x16_17 : Sum (page 223) 512 32 1087335 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x15_17 : Sum (page 223) 480 64 (-184804) := join (a:=480) (n:=32) (m:=32) (z:=(-1272139)) (w:=1087335) p223x15_16 p223x16_17
private theorem p223x17_18 : Sum (page 223) 544 32 (-1303963) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x18_19 : Sum (page 223) 576 32 (-25692) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x17_19 : Sum (page 223) 544 64 (-1329655) := join (a:=544) (n:=32) (m:=32) (z:=(-1303963)) (w:=(-25692)) p223x17_18 p223x18_19
private theorem p223x15_19 : Sum (page 223) 480 128 (-1514459) := join (a:=480) (n:=64) (m:=64) (z:=(-184804)) (w:=(-1329655)) p223x15_17 p223x17_19
private theorem p223x19_20 : Sum (page 223) 608 32 2179036 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x20_21 : Sum (page 223) 640 32 190341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x19_21 : Sum (page 223) 608 64 2369377 := join (a:=608) (n:=32) (m:=32) (z:=2179036) (w:=190341) p223x19_20 p223x20_21
private theorem p223x21_22 : Sum (page 223) 672 32 (-271779) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x22_23 : Sum (page 223) 704 32 (-146618) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x21_23 : Sum (page 223) 672 64 (-418397) := join (a:=672) (n:=32) (m:=32) (z:=(-271779)) (w:=(-146618)) p223x21_22 p223x22_23
private theorem p223x19_23 : Sum (page 223) 608 128 1950980 := join (a:=608) (n:=64) (m:=64) (z:=2369377) (w:=(-418397)) p223x19_21 p223x21_23
private theorem p223x15_23 : Sum (page 223) 480 256 436521 := join (a:=480) (n:=128) (m:=128) (z:=(-1514459)) (w:=1950980) p223x15_19 p223x19_23
private theorem p223x23_24 : Sum (page 223) 736 32 (-447550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x24_25 : Sum (page 223) 768 32 (-635083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x23_25 : Sum (page 223) 736 64 (-1082633) := join (a:=736) (n:=32) (m:=32) (z:=(-447550)) (w:=(-635083)) p223x23_24 p223x24_25
private theorem p223x25_26 : Sum (page 223) 800 32 (-455868) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x26_27 : Sum (page 223) 832 32 250670 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x25_27 : Sum (page 223) 800 64 (-205198) := join (a:=800) (n:=32) (m:=32) (z:=(-455868)) (w:=250670) p223x25_26 p223x26_27
private theorem p223x23_27 : Sum (page 223) 736 128 (-1287831) := join (a:=736) (n:=64) (m:=64) (z:=(-1082633)) (w:=(-205198)) p223x23_25 p223x25_27
private theorem p223x27_28 : Sum (page 223) 864 32 (-380747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x28_29 : Sum (page 223) 896 32 283844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x27_29 : Sum (page 223) 864 64 (-96903) := join (a:=864) (n:=32) (m:=32) (z:=(-380747)) (w:=283844) p223x27_28 p223x28_29
private theorem p223x29_30 : Sum (page 223) 928 32 1311904 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x30_31 : Sum (page 223) 960 16 346296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p223x29_31 : Sum (page 223) 928 48 1658200 := join (a:=928) (n:=32) (m:=16) (z:=1311904) (w:=346296) p223x29_30 p223x30_31
private theorem p223x27_31 : Sum (page 223) 864 112 1561297 := join (a:=864) (n:=64) (m:=48) (z:=(-96903)) (w:=1658200) p223x27_29 p223x29_31
private theorem p223x23_31 : Sum (page 223) 736 240 273466 := join (a:=736) (n:=128) (m:=112) (z:=(-1287831)) (w:=1561297) p223x23_27 p223x27_31
private theorem p223x15_31 : Sum (page 223) 480 496 709987 := join (a:=480) (n:=256) (m:=240) (z:=436521) (w:=273466) p223x15_23 p223x23_31
private theorem p223x0_31 : Sum (page 223) 0 976 971098 := join (a:=0) (n:=480) (m:=496) (z:=261111) (w:=709987) p223x0_15 p223x15_31
private theorem r223 : Mixed 223 224 := rect_one (certify (K:=4486) (blocks:=976) (s:=51711) (t:=971098) (by decide +kernel) s223x0_24 p223x0_31 (by decide +kernel))
private theorem g223 : Mixed 224 227 := from_sparse (skip_interval (n:=3) (w:=0x81207) (by decide +kernel))
private theorem s227x0_1 : Sum (candidate 227) 1 192 6762 := checked (by decide +kernel)
private theorem s227x1_2 : Sum (candidate 227) 193 192 (-26916) := checked (by decide +kernel)
private theorem s227x0_2 : Sum (candidate 227) 1 384 (-20154) := join (a:=1) (n:=192) (m:=192) (z:=6762) (w:=(-26916)) s227x0_1 s227x1_2
private theorem s227x2_3 : Sum (candidate 227) 385 192 17490 := checked (by decide +kernel)
private theorem s227x3_4 : Sum (candidate 227) 577 192 30104 := checked (by decide +kernel)
private theorem s227x4_5 : Sum (candidate 227) 769 192 (-57800) := checked (by decide +kernel)
private theorem s227x3_5 : Sum (candidate 227) 577 384 (-27696) := join (a:=577) (n:=192) (m:=192) (z:=30104) (w:=(-57800)) s227x3_4 s227x4_5
private theorem s227x2_5 : Sum (candidate 227) 385 576 (-10206) := join (a:=385) (n:=192) (m:=384) (z:=17490) (w:=(-27696)) s227x2_3 s227x3_5
private theorem s227x0_5 : Sum (candidate 227) 1 960 (-30360) := join (a:=1) (n:=384) (m:=576) (z:=(-20154)) (w:=(-10206)) s227x0_2 s227x2_5
private theorem s227x5_6 : Sum (candidate 227) 961 192 47905 := checked (by decide +kernel)
private theorem s227x6_7 : Sum (candidate 227) 1153 192 (-28210) := checked (by decide +kernel)
private theorem s227x7_8 : Sum (candidate 227) 1345 192 (-10220) := checked (by decide +kernel)
private theorem s227x6_8 : Sum (candidate 227) 1153 384 (-38430) := join (a:=1153) (n:=192) (m:=192) (z:=(-28210)) (w:=(-10220)) s227x6_7 s227x7_8
private theorem s227x5_8 : Sum (candidate 227) 961 576 9475 := join (a:=961) (n:=192) (m:=384) (z:=47905) (w:=(-38430)) s227x5_6 s227x6_8
private theorem s227x8_9 : Sum (candidate 227) 1537 192 19978 := checked (by decide +kernel)
private theorem s227x9_10 : Sum (candidate 227) 1729 192 42498 := checked (by decide +kernel)
private theorem s227x10_11 : Sum (candidate 227) 1921 192 (-56798) := checked (by decide +kernel)
private theorem s227x9_11 : Sum (candidate 227) 1729 384 (-14300) := join (a:=1729) (n:=192) (m:=192) (z:=42498) (w:=(-56798)) s227x9_10 s227x10_11
private theorem s227x8_11 : Sum (candidate 227) 1537 576 5678 := join (a:=1537) (n:=192) (m:=384) (z:=19978) (w:=(-14300)) s227x8_9 s227x9_11
private theorem s227x5_11 : Sum (candidate 227) 961 1152 15153 := join (a:=961) (n:=576) (m:=576) (z:=9475) (w:=5678) s227x5_8 s227x8_11
private theorem s227x0_11 : Sum (candidate 227) 1 2112 (-15207) := join (a:=1) (n:=960) (m:=1152) (z:=(-30360)) (w:=15153) s227x0_5 s227x5_11
private theorem s227x11_12 : Sum (candidate 227) 2113 192 (-50517) := checked (by decide +kernel)
private theorem s227x12_13 : Sum (candidate 227) 2305 192 55652 := checked (by decide +kernel)
private theorem s227x13_14 : Sum (candidate 227) 2497 192 37726 := checked (by decide +kernel)
private theorem s227x12_14 : Sum (candidate 227) 2305 384 93378 := join (a:=2305) (n:=192) (m:=192) (z:=55652) (w:=37726) s227x12_13 s227x13_14
private theorem s227x11_14 : Sum (candidate 227) 2113 576 42861 := join (a:=2113) (n:=192) (m:=384) (z:=(-50517)) (w:=93378) s227x11_12 s227x12_14
private theorem s227x14_15 : Sum (candidate 227) 2689 192 7156 := checked (by decide +kernel)
private theorem s227x15_16 : Sum (candidate 227) 2881 192 (-31486) := checked (by decide +kernel)
private theorem s227x16_17 : Sum (candidate 227) 3073 192 (-11389) := checked (by decide +kernel)
private theorem s227x15_17 : Sum (candidate 227) 2881 384 (-42875) := join (a:=2881) (n:=192) (m:=192) (z:=(-31486)) (w:=(-11389)) s227x15_16 s227x16_17
private theorem s227x14_17 : Sum (candidate 227) 2689 576 (-35719) := join (a:=2689) (n:=192) (m:=384) (z:=7156) (w:=(-42875)) s227x14_15 s227x15_17
private theorem s227x11_17 : Sum (candidate 227) 2113 1152 7142 := join (a:=2113) (n:=576) (m:=576) (z:=42861) (w:=(-35719)) s227x11_14 s227x14_17
private theorem s227x17_18 : Sum (candidate 227) 3265 192 (-21135) := checked (by decide +kernel)
private theorem s227x18_19 : Sum (candidate 227) 3457 192 (-11917) := checked (by decide +kernel)
private theorem s227x19_20 : Sum (candidate 227) 3649 192 (-10041) := checked (by decide +kernel)
private theorem s227x18_20 : Sum (candidate 227) 3457 384 (-21958) := join (a:=3457) (n:=192) (m:=192) (z:=(-11917)) (w:=(-10041)) s227x18_19 s227x19_20
private theorem s227x17_20 : Sum (candidate 227) 3265 576 (-43093) := join (a:=3265) (n:=192) (m:=384) (z:=(-21135)) (w:=(-21958)) s227x17_18 s227x18_20
private theorem s227x20_21 : Sum (candidate 227) 3841 192 13021 := checked (by decide +kernel)
private theorem s227x21_22 : Sum (candidate 227) 4033 192 61749 := checked (by decide +kernel)
private theorem s227x22_23 : Sum (candidate 227) 4225 183 26927 := checked (by decide +kernel)
private theorem s227x21_23 : Sum (candidate 227) 4033 375 88676 := join (a:=4033) (n:=192) (m:=183) (z:=61749) (w:=26927) s227x21_22 s227x22_23
private theorem s227x20_23 : Sum (candidate 227) 3841 567 101697 := join (a:=3841) (n:=192) (m:=375) (z:=13021) (w:=88676) s227x20_21 s227x21_23
private theorem s227x17_23 : Sum (candidate 227) 3265 1143 58604 := join (a:=3265) (n:=576) (m:=567) (z:=(-43093)) (w:=101697) s227x17_20 s227x20_23
private theorem s227x11_23 : Sum (candidate 227) 2113 2295 65746 := join (a:=2113) (n:=1152) (m:=1143) (z:=7142) (w:=58604) s227x11_17 s227x17_23
private theorem s227x0_23 : Sum (candidate 227) 1 4407 50539 := join (a:=1) (n:=2112) (m:=2295) (z:=(-15207)) (w:=65746) s227x0_11 s227x11_23
private theorem p227x0_1 : Sum (page 227) 0 32 4058283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x1_2 : Sum (page 227) 32 32 (-3270317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x2_3 : Sum (page 227) 64 32 (-4178792) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x1_3 : Sum (page 227) 32 64 (-7449109) := join (a:=32) (n:=32) (m:=32) (z:=(-3270317)) (w:=(-4178792)) p227x1_2 p227x2_3
private theorem p227x0_3 : Sum (page 227) 0 96 (-3390826) := join (a:=0) (n:=32) (m:=64) (z:=4058283) (w:=(-7449109)) p227x0_1 p227x1_3
private theorem p227x3_4 : Sum (page 227) 96 32 2963874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x4_5 : Sum (page 227) 128 32 440406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x3_5 : Sum (page 227) 96 64 3404280 := join (a:=96) (n:=32) (m:=32) (z:=2963874) (w:=440406) p227x3_4 p227x4_5
private theorem p227x5_6 : Sum (page 227) 160 32 142706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x6_7 : Sum (page 227) 192 32 (-1930599) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x5_7 : Sum (page 227) 160 64 (-1787893) := join (a:=160) (n:=32) (m:=32) (z:=142706) (w:=(-1930599)) p227x5_6 p227x6_7
private theorem p227x3_7 : Sum (page 227) 96 128 1616387 := join (a:=96) (n:=64) (m:=64) (z:=3404280) (w:=(-1787893)) p227x3_5 p227x5_7
private theorem p227x0_7 : Sum (page 227) 0 224 (-1774439) := join (a:=0) (n:=96) (m:=128) (z:=(-3390826)) (w:=1616387) p227x0_3 p227x3_7
private theorem p227x7_8 : Sum (page 227) 224 32 2131070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x8_9 : Sum (page 227) 256 32 1729469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x7_9 : Sum (page 227) 224 64 3860539 := join (a:=224) (n:=32) (m:=32) (z:=2131070) (w:=1729469) p227x7_8 p227x8_9
private theorem p227x9_10 : Sum (page 227) 288 32 (-3070156) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x10_11 : Sum (page 227) 320 32 (-990399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x9_11 : Sum (page 227) 288 64 (-4060555) := join (a:=288) (n:=32) (m:=32) (z:=(-3070156)) (w:=(-990399)) p227x9_10 p227x10_11
private theorem p227x7_11 : Sum (page 227) 224 128 (-200016) := join (a:=224) (n:=64) (m:=64) (z:=3860539) (w:=(-4060555)) p227x7_9 p227x9_11
private theorem p227x11_12 : Sum (page 227) 352 32 1845328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x12_13 : Sum (page 227) 384 32 1410681 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x11_13 : Sum (page 227) 352 64 3256009 := join (a:=352) (n:=32) (m:=32) (z:=1845328) (w:=1410681) p227x11_12 p227x12_13
private theorem p227x13_14 : Sum (page 227) 416 32 (-43856) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x14_15 : Sum (page 227) 448 32 (-981057) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x13_15 : Sum (page 227) 416 64 (-1024913) := join (a:=416) (n:=32) (m:=32) (z:=(-43856)) (w:=(-981057)) p227x13_14 p227x14_15
private theorem p227x11_15 : Sum (page 227) 352 128 2231096 := join (a:=352) (n:=64) (m:=64) (z:=3256009) (w:=(-1024913)) p227x11_13 p227x13_15
private theorem p227x7_15 : Sum (page 227) 224 256 2031080 := join (a:=224) (n:=128) (m:=128) (z:=(-200016)) (w:=2231096) p227x7_11 p227x11_15
private theorem p227x0_15 : Sum (page 227) 0 480 256641 := join (a:=0) (n:=224) (m:=256) (z:=(-1774439)) (w:=2031080) p227x0_7 p227x7_15
private theorem p227x15_16 : Sum (page 227) 480 32 (-1249778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x16_17 : Sum (page 227) 512 32 1068225 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x15_17 : Sum (page 227) 480 64 (-181553) := join (a:=480) (n:=32) (m:=32) (z:=(-1249778)) (w:=1068225) p227x15_16 p227x16_17
private theorem p227x17_18 : Sum (page 227) 544 32 (-1281007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x18_19 : Sum (page 227) 576 32 (-25203) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x17_19 : Sum (page 227) 544 64 (-1306210) := join (a:=544) (n:=32) (m:=32) (z:=(-1281007)) (w:=(-25203)) p227x17_18 p227x18_19
private theorem p227x15_19 : Sum (page 227) 480 128 (-1487763) := join (a:=480) (n:=64) (m:=64) (z:=(-181553)) (w:=(-1306210)) p227x15_17 p227x17_19
private theorem p227x19_20 : Sum (page 227) 608 32 2140661 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x20_21 : Sum (page 227) 640 32 186943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x19_21 : Sum (page 227) 608 64 2327604 := join (a:=608) (n:=32) (m:=32) (z:=2140661) (w:=186943) p227x19_20 p227x20_21
private theorem p227x21_22 : Sum (page 227) 672 32 (-266955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x22_23 : Sum (page 227) 704 32 (-144049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x21_23 : Sum (page 227) 672 64 (-411004) := join (a:=672) (n:=32) (m:=32) (z:=(-266955)) (w:=(-144049)) p227x21_22 p227x22_23
private theorem p227x19_23 : Sum (page 227) 608 128 1916600 := join (a:=608) (n:=64) (m:=64) (z:=2327604) (w:=(-411004)) p227x19_21 p227x21_23
private theorem p227x15_23 : Sum (page 227) 480 256 428837 := join (a:=480) (n:=128) (m:=128) (z:=(-1487763)) (w:=1916600) p227x15_19 p227x19_23
private theorem p227x23_24 : Sum (page 227) 736 32 (-439595) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x24_25 : Sum (page 227) 768 32 (-623884) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x23_25 : Sum (page 227) 736 64 (-1063479) := join (a:=736) (n:=32) (m:=32) (z:=(-439595)) (w:=(-623884)) p227x23_24 p227x24_25
private theorem p227x25_26 : Sum (page 227) 800 32 (-447838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x26_27 : Sum (page 227) 832 32 246261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x25_27 : Sum (page 227) 800 64 (-201577) := join (a:=800) (n:=32) (m:=32) (z:=(-447838)) (w:=246261) p227x25_26 p227x26_27
private theorem p227x23_27 : Sum (page 227) 736 128 (-1265056) := join (a:=736) (n:=64) (m:=64) (z:=(-1063479)) (w:=(-201577)) p227x23_25 p227x25_27
private theorem p227x27_28 : Sum (page 227) 864 32 (-374064) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x28_29 : Sum (page 227) 896 32 278896 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x27_29 : Sum (page 227) 864 64 (-95168) := join (a:=864) (n:=32) (m:=32) (z:=(-374064)) (w:=278896) p227x27_28 p227x28_29
private theorem p227x29_30 : Sum (page 227) 928 32 1288775 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x30_31 : Sum (page 227) 960 16 340229 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p227x29_31 : Sum (page 227) 928 48 1629004 := join (a:=928) (n:=32) (m:=16) (z:=1288775) (w:=340229) p227x29_30 p227x30_31
private theorem p227x27_31 : Sum (page 227) 864 112 1533836 := join (a:=864) (n:=64) (m:=48) (z:=(-95168)) (w:=1629004) p227x27_29 p227x29_31
private theorem p227x23_31 : Sum (page 227) 736 240 268780 := join (a:=736) (n:=128) (m:=112) (z:=(-1265056)) (w:=1533836) p227x23_27 p227x27_31
private theorem p227x15_31 : Sum (page 227) 480 496 697617 := join (a:=480) (n:=256) (m:=240) (z:=428837) (w:=268780) p227x15_23 p227x23_31
private theorem p227x0_31 : Sum (page 227) 0 976 954258 := join (a:=0) (n:=480) (m:=496) (z:=256641) (w:=697617) p227x0_15 p227x15_31
private theorem r227 : Mixed 227 228 := rect_one (certify (K:=4407) (blocks:=976) (s:=50539) (t:=954258) (by decide +kernel) s227x0_23 p227x0_31 (by decide +kernel))
private theorem g227 : Mixed 228 229 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s229x0_1 : Sum (candidate 229) 1 192 6259 := checked (by decide +kernel)
private theorem s229x1_2 : Sum (candidate 229) 193 192 (-26683) := checked (by decide +kernel)
private theorem s229x0_2 : Sum (candidate 229) 1 384 (-20424) := join (a:=1) (n:=192) (m:=192) (z:=6259) (w:=(-26683)) s229x0_1 s229x1_2
private theorem s229x2_3 : Sum (candidate 229) 385 192 16215 := checked (by decide +kernel)
private theorem s229x3_4 : Sum (candidate 229) 577 192 33360 := checked (by decide +kernel)
private theorem s229x4_5 : Sum (candidate 229) 769 192 (-55699) := checked (by decide +kernel)
private theorem s229x3_5 : Sum (candidate 229) 577 384 (-22339) := join (a:=577) (n:=192) (m:=192) (z:=33360) (w:=(-55699)) s229x3_4 s229x4_5
private theorem s229x2_5 : Sum (candidate 229) 385 576 (-6124) := join (a:=385) (n:=192) (m:=384) (z:=16215) (w:=(-22339)) s229x2_3 s229x3_5
private theorem s229x0_5 : Sum (candidate 229) 1 960 (-26548) := join (a:=1) (n:=384) (m:=576) (z:=(-20424)) (w:=(-6124)) s229x0_2 s229x2_5
private theorem s229x5_6 : Sum (candidate 229) 961 192 45785 := checked (by decide +kernel)
private theorem s229x6_7 : Sum (candidate 229) 1153 192 (-36284) := checked (by decide +kernel)
private theorem s229x7_8 : Sum (candidate 229) 1345 192 (-6168) := checked (by decide +kernel)
private theorem s229x6_8 : Sum (candidate 229) 1153 384 (-42452) := join (a:=1153) (n:=192) (m:=192) (z:=(-36284)) (w:=(-6168)) s229x6_7 s229x7_8
private theorem s229x5_8 : Sum (candidate 229) 961 576 3333 := join (a:=961) (n:=192) (m:=384) (z:=45785) (w:=(-42452)) s229x5_6 s229x6_8
private theorem s229x8_9 : Sum (candidate 229) 1537 192 28866 := checked (by decide +kernel)
private theorem s229x9_10 : Sum (candidate 229) 1729 192 32185 := checked (by decide +kernel)
private theorem s229x10_11 : Sum (candidate 229) 1921 192 (-58142) := checked (by decide +kernel)
private theorem s229x9_11 : Sum (candidate 229) 1729 384 (-25957) := join (a:=1729) (n:=192) (m:=192) (z:=32185) (w:=(-58142)) s229x9_10 s229x10_11
private theorem s229x8_11 : Sum (candidate 229) 1537 576 2909 := join (a:=1537) (n:=192) (m:=384) (z:=28866) (w:=(-25957)) s229x8_9 s229x9_11
private theorem s229x5_11 : Sum (candidate 229) 961 1152 6242 := join (a:=961) (n:=576) (m:=576) (z:=3333) (w:=2909) s229x5_8 s229x8_11
private theorem s229x0_11 : Sum (candidate 229) 1 2112 (-20306) := join (a:=1) (n:=960) (m:=1152) (z:=(-26548)) (w:=6242) s229x0_5 s229x5_11
private theorem s229x11_12 : Sum (candidate 229) 2113 192 (-43688) := checked (by decide +kernel)
private theorem s229x12_13 : Sum (candidate 229) 2305 192 61956 := checked (by decide +kernel)
private theorem s229x13_14 : Sum (candidate 229) 2497 192 32980 := checked (by decide +kernel)
private theorem s229x12_14 : Sum (candidate 229) 2305 384 94936 := join (a:=2305) (n:=192) (m:=192) (z:=61956) (w:=32980) s229x12_13 s229x13_14
private theorem s229x11_14 : Sum (candidate 229) 2113 576 51248 := join (a:=2113) (n:=192) (m:=384) (z:=(-43688)) (w:=94936) s229x11_12 s229x12_14
private theorem s229x14_15 : Sum (candidate 229) 2689 192 (-2801) := checked (by decide +kernel)
private theorem s229x15_16 : Sum (candidate 229) 2881 192 (-23558) := checked (by decide +kernel)
private theorem s229x16_17 : Sum (candidate 229) 3073 192 (-14373) := checked (by decide +kernel)
private theorem s229x15_17 : Sum (candidate 229) 2881 384 (-37931) := join (a:=2881) (n:=192) (m:=192) (z:=(-23558)) (w:=(-14373)) s229x15_16 s229x16_17
private theorem s229x14_17 : Sum (candidate 229) 2689 576 (-40732) := join (a:=2689) (n:=192) (m:=384) (z:=(-2801)) (w:=(-37931)) s229x14_15 s229x15_17
private theorem s229x11_17 : Sum (candidate 229) 2113 1152 10516 := join (a:=2113) (n:=576) (m:=576) (z:=51248) (w:=(-40732)) s229x11_14 s229x14_17
private theorem s229x17_18 : Sum (candidate 229) 3265 192 (-23923) := checked (by decide +kernel)
private theorem s229x18_19 : Sum (candidate 229) 3457 192 (-10137) := checked (by decide +kernel)
private theorem s229x19_20 : Sum (candidate 229) 3649 192 (-6592) := checked (by decide +kernel)
private theorem s229x18_20 : Sum (candidate 229) 3457 384 (-16729) := join (a:=3457) (n:=192) (m:=192) (z:=(-10137)) (w:=(-6592)) s229x18_19 s229x19_20
private theorem s229x17_20 : Sum (candidate 229) 3265 576 (-40652) := join (a:=3265) (n:=192) (m:=384) (z:=(-23923)) (w:=(-16729)) s229x17_18 s229x18_20
private theorem s229x20_21 : Sum (candidate 229) 3841 192 22446 := checked (by decide +kernel)
private theorem s229x21_22 : Sum (candidate 229) 4033 192 59259 := checked (by decide +kernel)
private theorem s229x22_23 : Sum (candidate 229) 4225 145 19243 := checked (by decide +kernel)
private theorem s229x21_23 : Sum (candidate 229) 4033 337 78502 := join (a:=4033) (n:=192) (m:=145) (z:=59259) (w:=19243) s229x21_22 s229x22_23
private theorem s229x20_23 : Sum (candidate 229) 3841 529 100948 := join (a:=3841) (n:=192) (m:=337) (z:=22446) (w:=78502) s229x20_21 s229x21_23
private theorem s229x17_23 : Sum (candidate 229) 3265 1105 60296 := join (a:=3265) (n:=576) (m:=529) (z:=(-40652)) (w:=100948) s229x17_20 s229x20_23
private theorem s229x11_23 : Sum (candidate 229) 2113 2257 70812 := join (a:=2113) (n:=1152) (m:=1105) (z:=10516) (w:=60296) s229x11_17 s229x17_23
private theorem s229x0_23 : Sum (candidate 229) 1 4369 50506 := join (a:=1) (n:=2112) (m:=2257) (z:=(-20306)) (w:=70812) s229x0_11 s229x11_23
private theorem p229x0_1 : Sum (page 229) 0 32 4022823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x1_2 : Sum (page 229) 32 32 (-3241730) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x2_3 : Sum (page 229) 64 32 (-4142272) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x1_3 : Sum (page 229) 32 64 (-7384002) := join (a:=32) (n:=32) (m:=32) (z:=(-3241730)) (w:=(-4142272)) p229x1_2 p229x2_3
private theorem p229x0_3 : Sum (page 229) 0 96 (-3361179) := join (a:=0) (n:=32) (m:=64) (z:=4022823) (w:=(-7384002)) p229x0_1 p229x1_3
private theorem p229x3_4 : Sum (page 229) 96 32 2938012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x4_5 : Sum (page 229) 128 32 436499 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x3_5 : Sum (page 229) 96 64 3374511 := join (a:=96) (n:=32) (m:=32) (z:=2938012) (w:=436499) p229x3_4 p229x4_5
private theorem p229x5_6 : Sum (page 229) 160 32 141452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x6_7 : Sum (page 229) 192 32 (-1913819) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x5_7 : Sum (page 229) 160 64 (-1772367) := join (a:=160) (n:=32) (m:=32) (z:=141452) (w:=(-1913819)) p229x5_6 p229x6_7
private theorem p229x3_7 : Sum (page 229) 96 128 1602144 := join (a:=96) (n:=64) (m:=64) (z:=3374511) (w:=(-1772367)) p229x3_5 p229x5_7
private theorem p229x0_7 : Sum (page 229) 0 224 (-1759035) := join (a:=0) (n:=96) (m:=128) (z:=(-3361179)) (w:=1602144) p229x0_3 p229x3_7
private theorem p229x7_8 : Sum (page 229) 224 32 2112479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x8_9 : Sum (page 229) 256 32 1714423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x7_9 : Sum (page 229) 224 64 3826902 := join (a:=224) (n:=32) (m:=32) (z:=2112479) (w:=1714423) p229x7_8 p229x8_9
private theorem p229x9_10 : Sum (page 229) 288 32 (-3043477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x10_11 : Sum (page 229) 320 32 (-981788) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x9_11 : Sum (page 229) 288 64 (-4025265) := join (a:=288) (n:=32) (m:=32) (z:=(-3043477)) (w:=(-981788)) p229x9_10 p229x10_11
private theorem p229x7_11 : Sum (page 229) 224 128 (-198363) := join (a:=224) (n:=64) (m:=64) (z:=3826902) (w:=(-4025265)) p229x7_9 p229x9_11
private theorem p229x11_12 : Sum (page 229) 352 32 1829130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x12_13 : Sum (page 229) 384 32 1398352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x11_13 : Sum (page 229) 352 64 3227482 := join (a:=352) (n:=32) (m:=32) (z:=1829130) (w:=1398352) p229x11_12 p229x12_13
private theorem p229x13_14 : Sum (page 229) 416 32 (-43483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x14_15 : Sum (page 229) 448 32 (-972534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x13_15 : Sum (page 229) 416 64 (-1016017) := join (a:=416) (n:=32) (m:=32) (z:=(-43483)) (w:=(-972534)) p229x13_14 p229x14_15
private theorem p229x11_15 : Sum (page 229) 352 128 2211465 := join (a:=352) (n:=64) (m:=64) (z:=3227482) (w:=(-1016017)) p229x11_13 p229x13_15
private theorem p229x7_15 : Sum (page 229) 224 256 2013102 := join (a:=224) (n:=128) (m:=128) (z:=(-198363)) (w:=2211465) p229x7_11 p229x11_15
private theorem p229x0_15 : Sum (page 229) 0 480 254067 := join (a:=0) (n:=224) (m:=256) (z:=(-1759035)) (w:=2013102) p229x0_7 p229x7_15
private theorem p229x15_16 : Sum (page 229) 480 32 (-1238822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x16_17 : Sum (page 229) 512 32 1058871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x15_17 : Sum (page 229) 480 64 (-179951) := join (a:=480) (n:=32) (m:=32) (z:=(-1238822)) (w:=1058871) p229x15_16 p229x16_17
private theorem p229x17_18 : Sum (page 229) 544 32 (-1269747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x18_19 : Sum (page 229) 576 32 (-25071) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x17_19 : Sum (page 229) 544 64 (-1294818) := join (a:=544) (n:=32) (m:=32) (z:=(-1269747)) (w:=(-25071)) p229x17_18 p229x18_19
private theorem p229x15_19 : Sum (page 229) 480 128 (-1474769) := join (a:=480) (n:=64) (m:=64) (z:=(-179951)) (w:=(-1294818)) p229x15_17 p229x17_19
private theorem p229x19_20 : Sum (page 229) 608 32 2121956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x20_21 : Sum (page 229) 640 32 185372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x19_21 : Sum (page 229) 608 64 2307328 := join (a:=608) (n:=32) (m:=32) (z:=2121956) (w:=185372) p229x19_20 p229x20_21
private theorem p229x21_22 : Sum (page 229) 672 32 (-264620) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x22_23 : Sum (page 229) 704 32 (-142787) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x21_23 : Sum (page 229) 672 64 (-407407) := join (a:=672) (n:=32) (m:=32) (z:=(-264620)) (w:=(-142787)) p229x21_22 p229x22_23
private theorem p229x19_23 : Sum (page 229) 608 128 1899921 := join (a:=608) (n:=64) (m:=64) (z:=2307328) (w:=(-407407)) p229x19_21 p229x21_23
private theorem p229x15_23 : Sum (page 229) 480 256 425152 := join (a:=480) (n:=128) (m:=128) (z:=(-1474769)) (w:=1899921) p229x15_19 p229x19_23
private theorem p229x23_24 : Sum (page 229) 736 32 (-435823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x24_25 : Sum (page 229) 768 32 (-618393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x23_25 : Sum (page 229) 736 64 (-1054216) := join (a:=736) (n:=32) (m:=32) (z:=(-435823)) (w:=(-618393)) p229x23_24 p229x24_25
private theorem p229x25_26 : Sum (page 229) 800 32 (-443927) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x26_27 : Sum (page 229) 832 32 244012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x25_27 : Sum (page 229) 800 64 (-199915) := join (a:=800) (n:=32) (m:=32) (z:=(-443927)) (w:=244012) p229x25_26 p229x26_27
private theorem p229x23_27 : Sum (page 229) 736 128 (-1254131) := join (a:=736) (n:=64) (m:=64) (z:=(-1054216)) (w:=(-199915)) p229x23_25 p229x25_27
private theorem p229x27_28 : Sum (page 229) 864 32 (-370755) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x28_29 : Sum (page 229) 896 32 276450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x27_29 : Sum (page 229) 864 64 (-94305) := join (a:=864) (n:=32) (m:=32) (z:=(-370755)) (w:=276450) p229x27_28 p229x28_29
private theorem p229x29_30 : Sum (page 229) 928 32 1277637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x30_31 : Sum (page 229) 960 16 337207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p229x29_31 : Sum (page 229) 928 48 1614844 := join (a:=928) (n:=32) (m:=16) (z:=1277637) (w:=337207) p229x29_30 p229x30_31
private theorem p229x27_31 : Sum (page 229) 864 112 1520539 := join (a:=864) (n:=64) (m:=48) (z:=(-94305)) (w:=1614844) p229x27_29 p229x29_31
private theorem p229x23_31 : Sum (page 229) 736 240 266408 := join (a:=736) (n:=128) (m:=112) (z:=(-1254131)) (w:=1520539) p229x23_27 p229x27_31
private theorem p229x15_31 : Sum (page 229) 480 496 691560 := join (a:=480) (n:=256) (m:=240) (z:=425152) (w:=266408) p229x15_23 p229x23_31
private theorem p229x0_31 : Sum (page 229) 0 976 945627 := join (a:=0) (n:=480) (m:=496) (z:=254067) (w:=691560) p229x0_15 p229x15_31
private theorem r229 : Mixed 229 230 := rect_one (certify (K:=4369) (blocks:=976) (s:=50506) (t:=945627) (by decide +kernel) s229x0_23 p229x0_31 (by decide +kernel))
private theorem g229 : Mixed 230 233 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s233x0_1 : Sum (candidate 233) 1 192 8626 := checked (by decide +kernel)
private theorem s233x1_2 : Sum (candidate 233) 193 192 (-29596) := checked (by decide +kernel)
private theorem s233x0_2 : Sum (candidate 233) 1 384 (-20970) := join (a:=1) (n:=192) (m:=192) (z:=8626) (w:=(-29596)) s233x0_1 s233x1_2
private theorem s233x2_3 : Sum (candidate 233) 385 192 15052 := checked (by decide +kernel)
private theorem s233x3_4 : Sum (candidate 233) 577 192 35874 := checked (by decide +kernel)
private theorem s233x4_5 : Sum (candidate 233) 769 192 (-50797) := checked (by decide +kernel)
private theorem s233x3_5 : Sum (candidate 233) 577 384 (-14923) := join (a:=577) (n:=192) (m:=192) (z:=35874) (w:=(-50797)) s233x3_4 s233x4_5
private theorem s233x2_5 : Sum (candidate 233) 385 576 129 := join (a:=385) (n:=192) (m:=384) (z:=15052) (w:=(-14923)) s233x2_3 s233x3_5
private theorem s233x0_5 : Sum (candidate 233) 1 960 (-20841) := join (a:=1) (n:=384) (m:=576) (z:=(-20970)) (w:=129) s233x0_2 s233x2_5
private theorem s233x5_6 : Sum (candidate 233) 961 192 39350 := checked (by decide +kernel)
private theorem s233x6_7 : Sum (candidate 233) 1153 192 (-48125) := checked (by decide +kernel)
private theorem s233x7_8 : Sum (candidate 233) 1345 192 8098 := checked (by decide +kernel)
private theorem s233x6_8 : Sum (candidate 233) 1153 384 (-40027) := join (a:=1153) (n:=192) (m:=192) (z:=(-48125)) (w:=8098) s233x6_7 s233x7_8
private theorem s233x5_8 : Sum (candidate 233) 961 576 (-677) := join (a:=961) (n:=192) (m:=384) (z:=39350) (w:=(-40027)) s233x5_6 s233x6_8
private theorem s233x8_9 : Sum (candidate 233) 1537 192 36445 := checked (by decide +kernel)
private theorem s233x9_10 : Sum (candidate 233) 1729 192 15403 := checked (by decide +kernel)
private theorem s233x10_11 : Sum (candidate 233) 1921 192 (-62192) := checked (by decide +kernel)
private theorem s233x9_11 : Sum (candidate 233) 1729 384 (-46789) := join (a:=1729) (n:=192) (m:=192) (z:=15403) (w:=(-62192)) s233x9_10 s233x10_11
private theorem s233x8_11 : Sum (candidate 233) 1537 576 (-10344) := join (a:=1537) (n:=192) (m:=384) (z:=36445) (w:=(-46789)) s233x8_9 s233x9_11
private theorem s233x5_11 : Sum (candidate 233) 961 1152 (-11021) := join (a:=961) (n:=576) (m:=576) (z:=(-677)) (w:=(-10344)) s233x5_8 s233x8_11
private theorem s233x0_11 : Sum (candidate 233) 1 2112 (-31862) := join (a:=1) (n:=960) (m:=1152) (z:=(-20841)) (w:=(-11021)) s233x0_5 s233x5_11
private theorem s233x11_12 : Sum (candidate 233) 2113 192 (-27019) := checked (by decide +kernel)
private theorem s233x12_13 : Sum (candidate 233) 2305 192 67825 := checked (by decide +kernel)
private theorem s233x13_14 : Sum (candidate 233) 2497 192 28564 := checked (by decide +kernel)
private theorem s233x12_14 : Sum (candidate 233) 2305 384 96389 := join (a:=2305) (n:=192) (m:=192) (z:=67825) (w:=28564) s233x12_13 s233x13_14
private theorem s233x11_14 : Sum (candidate 233) 2113 576 69370 := join (a:=2113) (n:=192) (m:=384) (z:=(-27019)) (w:=96389) s233x11_12 s233x12_14
private theorem s233x14_15 : Sum (candidate 233) 2689 192 (-26053) := checked (by decide +kernel)
private theorem s233x15_16 : Sum (candidate 233) 2881 192 (-14306) := checked (by decide +kernel)
private theorem s233x16_17 : Sum (candidate 233) 3073 192 (-12024) := checked (by decide +kernel)
private theorem s233x15_17 : Sum (candidate 233) 2881 384 (-26330) := join (a:=2881) (n:=192) (m:=192) (z:=(-14306)) (w:=(-12024)) s233x15_16 s233x16_17
private theorem s233x14_17 : Sum (candidate 233) 2689 576 (-52383) := join (a:=2689) (n:=192) (m:=384) (z:=(-26053)) (w:=(-26330)) s233x14_15 s233x15_17
private theorem s233x11_17 : Sum (candidate 233) 2113 1152 16987 := join (a:=2113) (n:=576) (m:=576) (z:=69370) (w:=(-52383)) s233x11_14 s233x14_17
private theorem s233x17_18 : Sum (candidate 233) 3265 192 (-21099) := checked (by decide +kernel)
private theorem s233x18_19 : Sum (candidate 233) 3457 192 (-15149) := checked (by decide +kernel)
private theorem s233x19_20 : Sum (candidate 233) 3649 192 3096 := checked (by decide +kernel)
private theorem s233x18_20 : Sum (candidate 233) 3457 384 (-12053) := join (a:=3457) (n:=192) (m:=192) (z:=(-15149)) (w:=3096) s233x18_19 s233x19_20
private theorem s233x17_20 : Sum (candidate 233) 3265 576 (-33152) := join (a:=3265) (n:=192) (m:=384) (z:=(-21099)) (w:=(-12053)) s233x17_18 s233x18_20
private theorem s233x20_21 : Sum (candidate 233) 3841 192 44314 := checked (by decide +kernel)
private theorem s233x21_22 : Sum (candidate 233) 4033 192 40635 := checked (by decide +kernel)
private theorem s233x22_23 : Sum (candidate 233) 4225 70 12474 := checked (by decide +kernel)
private theorem s233x21_23 : Sum (candidate 233) 4033 262 53109 := join (a:=4033) (n:=192) (m:=70) (z:=40635) (w:=12474) s233x21_22 s233x22_23
private theorem s233x20_23 : Sum (candidate 233) 3841 454 97423 := join (a:=3841) (n:=192) (m:=262) (z:=44314) (w:=53109) s233x20_21 s233x21_23
private theorem s233x17_23 : Sum (candidate 233) 3265 1030 64271 := join (a:=3265) (n:=576) (m:=454) (z:=(-33152)) (w:=97423) s233x17_20 s233x20_23
private theorem s233x11_23 : Sum (candidate 233) 2113 2182 81258 := join (a:=2113) (n:=1152) (m:=1030) (z:=16987) (w:=64271) s233x11_17 s233x17_23
private theorem s233x0_23 : Sum (candidate 233) 1 4294 49396 := join (a:=1) (n:=2112) (m:=2182) (z:=(-31862)) (w:=81258) s233x0_11 s233x11_23
private theorem p233x0_1 : Sum (page 233) 0 32 3953730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x1_2 : Sum (page 233) 32 32 (-3186022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x2_3 : Sum (page 233) 64 32 (-4071284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x1_3 : Sum (page 233) 32 64 (-7257306) := join (a:=32) (n:=32) (m:=32) (z:=(-3186022)) (w:=(-4071284)) p233x1_2 p233x2_3
private theorem p233x0_3 : Sum (page 233) 0 96 (-3303576) := join (a:=0) (n:=32) (m:=64) (z:=3953730) (w:=(-7257306)) p233x0_1 p233x1_3
private theorem p233x3_4 : Sum (page 233) 96 32 2887578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x4_5 : Sum (page 233) 128 32 429043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x3_5 : Sum (page 233) 96 64 3316621 := join (a:=96) (n:=32) (m:=32) (z:=2887578) (w:=429043) p233x3_4 p233x4_5
private theorem p233x5_6 : Sum (page 233) 160 32 139113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x6_7 : Sum (page 233) 192 32 (-1880898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x5_7 : Sum (page 233) 160 64 (-1741785) := join (a:=160) (n:=32) (m:=32) (z:=139113) (w:=(-1880898)) p233x5_6 p233x6_7
private theorem p233x3_7 : Sum (page 233) 96 128 1574836 := join (a:=96) (n:=64) (m:=64) (z:=3316621) (w:=(-1741785)) p233x3_5 p233x5_7
private theorem p233x0_7 : Sum (page 233) 0 224 (-1728740) := join (a:=0) (n:=96) (m:=128) (z:=(-3303576)) (w:=1574836) p233x0_3 p233x3_7
private theorem p233x7_8 : Sum (page 233) 224 32 2076241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x8_9 : Sum (page 233) 256 32 1684966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x7_9 : Sum (page 233) 224 64 3761207 := join (a:=224) (n:=32) (m:=32) (z:=2076241) (w:=1684966) p233x7_8 p233x8_9
private theorem p233x9_10 : Sum (page 233) 288 32 (-2991234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x10_11 : Sum (page 233) 320 32 (-964896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x9_11 : Sum (page 233) 288 64 (-3956130) := join (a:=288) (n:=32) (m:=32) (z:=(-2991234)) (w:=(-964896)) p233x9_10 p233x10_11
private theorem p233x7_11 : Sum (page 233) 224 128 (-194923) := join (a:=224) (n:=64) (m:=64) (z:=3761207) (w:=(-3956130)) p233x7_9 p233x9_11
private theorem p233x11_12 : Sum (page 233) 352 32 1797694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x12_13 : Sum (page 233) 384 32 1374381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x11_13 : Sum (page 233) 352 64 3172075 := join (a:=352) (n:=32) (m:=32) (z:=1797694) (w:=1374381) p233x11_12 p233x12_13
private theorem p233x13_14 : Sum (page 233) 416 32 (-42702) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x14_15 : Sum (page 233) 448 32 (-955840) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x13_15 : Sum (page 233) 416 64 (-998542) := join (a:=416) (n:=32) (m:=32) (z:=(-42702)) (w:=(-955840)) p233x13_14 p233x14_15
private theorem p233x11_15 : Sum (page 233) 352 128 2173533 := join (a:=352) (n:=64) (m:=64) (z:=3172075) (w:=(-998542)) p233x11_13 p233x13_15
private theorem p233x7_15 : Sum (page 233) 224 256 1978610 := join (a:=224) (n:=128) (m:=128) (z:=(-194923)) (w:=2173533) p233x7_11 p233x11_15
private theorem p233x0_15 : Sum (page 233) 0 480 249870 := join (a:=0) (n:=224) (m:=256) (z:=(-1728740)) (w:=1978610) p233x0_7 p233x7_15
private theorem p233x15_16 : Sum (page 233) 480 32 (-1217532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x16_17 : Sum (page 233) 512 32 1040676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x15_17 : Sum (page 233) 480 64 (-176856) := join (a:=480) (n:=32) (m:=32) (z:=(-1217532)) (w:=1040676) p233x15_16 p233x16_17
private theorem p233x17_18 : Sum (page 233) 544 32 (-1248051) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x18_19 : Sum (page 233) 576 32 (-24629) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x17_19 : Sum (page 233) 544 64 (-1272680) := join (a:=544) (n:=32) (m:=32) (z:=(-1248051)) (w:=(-24629)) p233x17_18 p233x18_19
private theorem p233x15_19 : Sum (page 233) 480 128 (-1449536) := join (a:=480) (n:=64) (m:=64) (z:=(-176856)) (w:=(-1272680)) p233x15_17 p233x17_19
private theorem p233x19_20 : Sum (page 233) 608 32 2085551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x20_21 : Sum (page 233) 640 32 182183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x19_21 : Sum (page 233) 608 64 2267734 := join (a:=608) (n:=32) (m:=32) (z:=2085551) (w:=182183) p233x19_20 p233x20_21
private theorem p233x21_22 : Sum (page 233) 672 32 (-260119) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x22_23 : Sum (page 233) 704 32 (-140293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x21_23 : Sum (page 233) 672 64 (-400412) := join (a:=672) (n:=32) (m:=32) (z:=(-260119)) (w:=(-140293)) p233x21_22 p233x22_23
private theorem p233x19_23 : Sum (page 233) 608 128 1867322 := join (a:=608) (n:=64) (m:=64) (z:=2267734) (w:=(-400412)) p233x19_21 p233x21_23
private theorem p233x15_23 : Sum (page 233) 480 256 417786 := join (a:=480) (n:=128) (m:=128) (z:=(-1449536)) (w:=1867322) p233x15_19 p233x19_23
private theorem p233x23_24 : Sum (page 233) 736 32 (-428268) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x24_25 : Sum (page 233) 768 32 (-607876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x23_25 : Sum (page 233) 736 64 (-1036144) := join (a:=736) (n:=32) (m:=32) (z:=(-428268)) (w:=(-607876)) p233x23_24 p233x24_25
private theorem p233x25_26 : Sum (page 233) 800 32 (-436374) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x26_27 : Sum (page 233) 832 32 239917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x25_27 : Sum (page 233) 800 64 (-196457) := join (a:=800) (n:=32) (m:=32) (z:=(-436374)) (w:=239917) p233x25_26 p233x26_27
private theorem p233x23_27 : Sum (page 233) 736 128 (-1232601) := join (a:=736) (n:=64) (m:=64) (z:=(-1036144)) (w:=(-196457)) p233x23_25 p233x25_27
private theorem p233x27_28 : Sum (page 233) 864 32 (-364354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x28_29 : Sum (page 233) 896 32 271783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x27_29 : Sum (page 233) 864 64 (-92571) := join (a:=864) (n:=32) (m:=32) (z:=(-364354)) (w:=271783) p233x27_28 p233x28_29
private theorem p233x29_30 : Sum (page 233) 928 32 1255698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x30_31 : Sum (page 233) 960 16 331455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p233x29_31 : Sum (page 233) 928 48 1587153 := join (a:=928) (n:=32) (m:=16) (z:=1255698) (w:=331455) p233x29_30 p233x30_31
private theorem p233x27_31 : Sum (page 233) 864 112 1494582 := join (a:=864) (n:=64) (m:=48) (z:=(-92571)) (w:=1587153) p233x27_29 p233x29_31
private theorem p233x23_31 : Sum (page 233) 736 240 261981 := join (a:=736) (n:=128) (m:=112) (z:=(-1232601)) (w:=1494582) p233x23_27 p233x27_31
private theorem p233x15_31 : Sum (page 233) 480 496 679767 := join (a:=480) (n:=256) (m:=240) (z:=417786) (w:=261981) p233x15_23 p233x23_31
private theorem p233x0_31 : Sum (page 233) 0 976 929637 := join (a:=0) (n:=480) (m:=496) (z:=249870) (w:=679767) p233x0_15 p233x15_31
private theorem r233 : Mixed 233 234 := rect_one (certify (K:=4294) (blocks:=976) (s:=49396) (t:=929637) (by decide +kernel) s233x0_23 p233x0_31 (by decide +kernel))
private theorem g233 : Mixed 234 239 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s239x0_1 : Sum (candidate 239) 1 192 8742 := checked (by decide +kernel)
private theorem s239x1_2 : Sum (candidate 239) 193 192 (-28195) := checked (by decide +kernel)
private theorem s239x0_2 : Sum (candidate 239) 1 384 (-19453) := join (a:=1) (n:=192) (m:=192) (z:=8742) (w:=(-28195)) s239x0_1 s239x1_2
private theorem s239x2_3 : Sum (candidate 239) 385 192 4901 := checked (by decide +kernel)
private theorem s239x3_4 : Sum (candidate 239) 577 192 36036 := checked (by decide +kernel)
private theorem s239x4_5 : Sum (candidate 239) 769 192 (-32149) := checked (by decide +kernel)
private theorem s239x3_5 : Sum (candidate 239) 577 384 3887 := join (a:=577) (n:=192) (m:=192) (z:=36036) (w:=(-32149)) s239x3_4 s239x4_5
private theorem s239x2_5 : Sum (candidate 239) 385 576 8788 := join (a:=385) (n:=192) (m:=384) (z:=4901) (w:=3887) s239x2_3 s239x3_5
private theorem s239x0_5 : Sum (candidate 239) 1 960 (-10665) := join (a:=1) (n:=384) (m:=576) (z:=(-19453)) (w:=8788) s239x0_2 s239x2_5
private theorem s239x5_6 : Sum (candidate 239) 961 192 29714 := checked (by decide +kernel)
private theorem s239x6_7 : Sum (candidate 239) 1153 192 (-51519) := checked (by decide +kernel)
private theorem s239x7_8 : Sum (candidate 239) 1345 192 15012 := checked (by decide +kernel)
private theorem s239x6_8 : Sum (candidate 239) 1153 384 (-36507) := join (a:=1153) (n:=192) (m:=192) (z:=(-51519)) (w:=15012) s239x6_7 s239x7_8
private theorem s239x5_8 : Sum (candidate 239) 961 576 (-6793) := join (a:=961) (n:=192) (m:=384) (z:=29714) (w:=(-36507)) s239x5_6 s239x6_8
private theorem s239x8_9 : Sum (candidate 239) 1537 192 45520 := checked (by decide +kernel)
private theorem s239x9_10 : Sum (candidate 239) 1729 192 (-8480) := checked (by decide +kernel)
private theorem s239x10_11 : Sum (candidate 239) 1921 192 (-66165) := checked (by decide +kernel)
private theorem s239x9_11 : Sum (candidate 239) 1729 384 (-74645) := join (a:=1729) (n:=192) (m:=192) (z:=(-8480)) (w:=(-66165)) s239x9_10 s239x10_11
private theorem s239x8_11 : Sum (candidate 239) 1537 576 (-29125) := join (a:=1537) (n:=192) (m:=384) (z:=45520) (w:=(-74645)) s239x8_9 s239x9_11
private theorem s239x5_11 : Sum (candidate 239) 961 1152 (-35918) := join (a:=961) (n:=576) (m:=576) (z:=(-6793)) (w:=(-29125)) s239x5_8 s239x8_11
private theorem s239x0_11 : Sum (candidate 239) 1 2112 (-46583) := join (a:=1) (n:=960) (m:=1152) (z:=(-10665)) (w:=(-35918)) s239x0_5 s239x5_11
private theorem s239x11_12 : Sum (candidate 239) 2113 192 7204 := checked (by decide +kernel)
private theorem s239x12_13 : Sum (candidate 239) 2305 192 56027 := checked (by decide +kernel)
private theorem s239x11_13 : Sum (candidate 239) 2113 384 63231 := join (a:=2113) (n:=192) (m:=192) (z:=7204) (w:=56027) s239x11_12 s239x12_13
private theorem s239x13_14 : Sum (candidate 239) 2497 192 23050 := checked (by decide +kernel)
private theorem s239x14_15 : Sum (candidate 239) 2689 192 (-34415) := checked (by decide +kernel)
private theorem s239x15_16 : Sum (candidate 239) 2881 192 (-12499) := checked (by decide +kernel)
private theorem s239x14_16 : Sum (candidate 239) 2689 384 (-46914) := join (a:=2689) (n:=192) (m:=192) (z:=(-34415)) (w:=(-12499)) s239x14_15 s239x15_16
private theorem s239x13_16 : Sum (candidate 239) 2497 576 (-23864) := join (a:=2497) (n:=192) (m:=384) (z:=23050) (w:=(-46914)) s239x13_14 s239x14_16
private theorem s239x11_16 : Sum (candidate 239) 2113 960 39367 := join (a:=2113) (n:=384) (m:=576) (z:=63231) (w:=(-23864)) s239x11_13 s239x13_16
private theorem s239x16_17 : Sum (candidate 239) 3073 192 (-17947) := checked (by decide +kernel)
private theorem s239x17_18 : Sum (candidate 239) 3265 192 (-13638) := checked (by decide +kernel)
private theorem s239x18_19 : Sum (candidate 239) 3457 192 (-9707) := checked (by decide +kernel)
private theorem s239x17_19 : Sum (candidate 239) 3265 384 (-23345) := join (a:=3265) (n:=192) (m:=192) (z:=(-13638)) (w:=(-9707)) s239x17_18 s239x18_19
private theorem s239x16_19 : Sum (candidate 239) 3073 576 (-41292) := join (a:=3073) (n:=192) (m:=384) (z:=(-17947)) (w:=(-23345)) s239x16_17 s239x17_19
private theorem s239x19_20 : Sum (candidate 239) 3649 192 15032 := checked (by decide +kernel)
private theorem s239x20_21 : Sum (candidate 239) 3841 192 60624 := checked (by decide +kernel)
private theorem s239x21_22 : Sum (candidate 239) 4033 154 20914 := checked (by decide +kernel)
private theorem s239x20_22 : Sum (candidate 239) 3841 346 81538 := join (a:=3841) (n:=192) (m:=154) (z:=60624) (w:=20914) s239x20_21 s239x21_22
private theorem s239x19_22 : Sum (candidate 239) 3649 538 96570 := join (a:=3649) (n:=192) (m:=346) (z:=15032) (w:=81538) s239x19_20 s239x20_22
private theorem s239x16_22 : Sum (candidate 239) 3073 1114 55278 := join (a:=3073) (n:=576) (m:=538) (z:=(-41292)) (w:=96570) s239x16_19 s239x19_22
private theorem s239x11_22 : Sum (candidate 239) 2113 2074 94645 := join (a:=2113) (n:=960) (m:=1114) (z:=39367) (w:=55278) s239x11_16 s239x16_22
private theorem s239x0_22 : Sum (candidate 239) 1 4186 48062 := join (a:=1) (n:=2112) (m:=2074) (z:=(-46583)) (w:=94645) s239x0_11 s239x11_22
private theorem p239x0_1 : Sum (page 239) 0 32 3854550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x1_2 : Sum (page 239) 32 32 (-3106067) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x2_3 : Sum (page 239) 64 32 (-3968988) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x1_3 : Sum (page 239) 32 64 (-7075055) := join (a:=32) (n:=32) (m:=32) (z:=(-3106067)) (w:=(-3968988)) p239x1_2 p239x2_3
private theorem p239x0_3 : Sum (page 239) 0 96 (-3220505) := join (a:=0) (n:=32) (m:=64) (z:=3854550) (w:=(-7075055)) p239x0_1 p239x1_3
private theorem p239x3_4 : Sum (page 239) 96 32 2815048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x4_5 : Sum (page 239) 128 32 418362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x3_5 : Sum (page 239) 96 64 3233410 := join (a:=96) (n:=32) (m:=32) (z:=2815048) (w:=418362) p239x3_4 p239x4_5
private theorem p239x5_6 : Sum (page 239) 160 32 135569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x6_7 : Sum (page 239) 192 32 (-1833736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x5_7 : Sum (page 239) 160 64 (-1698167) := join (a:=160) (n:=32) (m:=32) (z:=135569) (w:=(-1833736)) p239x5_6 p239x6_7
private theorem p239x3_7 : Sum (page 239) 96 128 1535243 := join (a:=96) (n:=64) (m:=64) (z:=3233410) (w:=(-1698167)) p239x3_5 p239x5_7
private theorem p239x0_7 : Sum (page 239) 0 224 (-1685262) := join (a:=0) (n:=96) (m:=128) (z:=(-3220505)) (w:=1535243) p239x0_3 p239x3_7
private theorem p239x7_8 : Sum (page 239) 224 32 2024034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x8_9 : Sum (page 239) 256 32 1642616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x7_9 : Sum (page 239) 224 64 3666650 := join (a:=224) (n:=32) (m:=32) (z:=2024034) (w:=1642616) p239x7_8 p239x8_9
private theorem p239x9_10 : Sum (page 239) 288 32 (-2916092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x10_11 : Sum (page 239) 320 32 (-940732) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x9_11 : Sum (page 239) 288 64 (-3856824) := join (a:=288) (n:=32) (m:=32) (z:=(-2916092)) (w:=(-940732)) p239x9_10 p239x10_11
private theorem p239x7_11 : Sum (page 239) 224 128 (-190174) := join (a:=224) (n:=64) (m:=64) (z:=3666650) (w:=(-3856824)) p239x7_9 p239x9_11
private theorem p239x11_12 : Sum (page 239) 352 32 1752644 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x12_13 : Sum (page 239) 384 32 1339826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x11_13 : Sum (page 239) 352 64 3092470 := join (a:=352) (n:=32) (m:=32) (z:=1752644) (w:=1339826) p239x11_12 p239x12_13
private theorem p239x13_14 : Sum (page 239) 416 32 (-41665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x14_15 : Sum (page 239) 448 32 (-931836) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x13_15 : Sum (page 239) 416 64 (-973501) := join (a:=416) (n:=32) (m:=32) (z:=(-41665)) (w:=(-931836)) p239x13_14 p239x14_15
private theorem p239x11_15 : Sum (page 239) 352 128 2118969 := join (a:=352) (n:=64) (m:=64) (z:=3092470) (w:=(-973501)) p239x11_13 p239x13_15
private theorem p239x7_15 : Sum (page 239) 224 256 1928795 := join (a:=224) (n:=128) (m:=128) (z:=(-190174)) (w:=2118969) p239x7_11 p239x11_15
private theorem p239x0_15 : Sum (page 239) 0 480 243533 := join (a:=0) (n:=224) (m:=256) (z:=(-1685262)) (w:=1928795) p239x0_7 p239x7_15
private theorem p239x15_16 : Sum (page 239) 480 32 (-1186905) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x16_17 : Sum (page 239) 512 32 1014594 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x15_17 : Sum (page 239) 480 64 (-172311) := join (a:=480) (n:=32) (m:=32) (z:=(-1186905)) (w:=1014594) p239x15_16 p239x16_17
private theorem p239x17_18 : Sum (page 239) 544 32 (-1216793) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x18_19 : Sum (page 239) 576 32 (-23994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x17_19 : Sum (page 239) 544 64 (-1240787) := join (a:=544) (n:=32) (m:=32) (z:=(-1216793)) (w:=(-23994)) p239x17_18 p239x18_19
private theorem p239x15_19 : Sum (page 239) 480 128 (-1413098) := join (a:=480) (n:=64) (m:=64) (z:=(-172311)) (w:=(-1240787)) p239x15_17 p239x17_19
private theorem p239x19_20 : Sum (page 239) 608 32 2033183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x20_21 : Sum (page 239) 640 32 177650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x19_21 : Sum (page 239) 608 64 2210833 := join (a:=608) (n:=32) (m:=32) (z:=2033183) (w:=177650) p239x19_20 p239x20_21
private theorem p239x21_22 : Sum (page 239) 672 32 (-253564) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x22_23 : Sum (page 239) 704 32 (-136763) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x21_23 : Sum (page 239) 672 64 (-390327) := join (a:=672) (n:=32) (m:=32) (z:=(-253564)) (w:=(-136763)) p239x21_22 p239x22_23
private theorem p239x19_23 : Sum (page 239) 608 128 1820506 := join (a:=608) (n:=64) (m:=64) (z:=2210833) (w:=(-390327)) p239x19_21 p239x21_23
private theorem p239x15_23 : Sum (page 239) 480 256 407408 := join (a:=480) (n:=128) (m:=128) (z:=(-1413098)) (w:=1820506) p239x15_19 p239x19_23
private theorem p239x23_24 : Sum (page 239) 736 32 (-417518) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x24_25 : Sum (page 239) 768 32 (-592597) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x23_25 : Sum (page 239) 736 64 (-1010115) := join (a:=736) (n:=32) (m:=32) (z:=(-417518)) (w:=(-592597)) p239x23_24 p239x24_25
private theorem p239x25_26 : Sum (page 239) 800 32 (-425332) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x26_27 : Sum (page 239) 832 32 233900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x25_27 : Sum (page 239) 800 64 (-191432) := join (a:=800) (n:=32) (m:=32) (z:=(-425332)) (w:=233900) p239x25_26 p239x26_27
private theorem p239x23_27 : Sum (page 239) 736 128 (-1201547) := join (a:=736) (n:=64) (m:=64) (z:=(-1010115)) (w:=(-191432)) p239x23_25 p239x25_27
private theorem p239x27_28 : Sum (page 239) 864 32 (-355217) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x28_29 : Sum (page 239) 896 32 264915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x27_29 : Sum (page 239) 864 64 (-90302) := join (a:=864) (n:=32) (m:=32) (z:=(-355217)) (w:=264915) p239x27_28 p239x28_29
private theorem p239x29_30 : Sum (page 239) 928 32 1224099 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x30_31 : Sum (page 239) 960 16 323156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p239x29_31 : Sum (page 239) 928 48 1547255 := join (a:=928) (n:=32) (m:=16) (z:=1224099) (w:=323156) p239x29_30 p239x30_31
private theorem p239x27_31 : Sum (page 239) 864 112 1456953 := join (a:=864) (n:=64) (m:=48) (z:=(-90302)) (w:=1547255) p239x27_29 p239x29_31
private theorem p239x23_31 : Sum (page 239) 736 240 255406 := join (a:=736) (n:=128) (m:=112) (z:=(-1201547)) (w:=1456953) p239x23_27 p239x27_31
private theorem p239x15_31 : Sum (page 239) 480 496 662814 := join (a:=480) (n:=256) (m:=240) (z:=407408) (w:=255406) p239x15_23 p239x23_31
private theorem p239x0_31 : Sum (page 239) 0 976 906347 := join (a:=0) (n:=480) (m:=496) (z:=243533) (w:=662814) p239x0_15 p239x15_31
private theorem r239 : Mixed 239 240 := rect_one (certify (K:=4186) (blocks:=976) (s:=48062) (t:=906347) (by decide +kernel) s239x0_22 p239x0_31 (by decide +kernel))
private theorem g239 : Mixed 240 241 := from_sparse (skip_interval (n:=1) (w:=0xf) (by decide +kernel))
private theorem s241x0_1 : Sum (candidate 241) 1 192 8250 := checked (by decide +kernel)
private theorem s241x1_2 : Sum (candidate 241) 193 192 (-24671) := checked (by decide +kernel)
private theorem s241x0_2 : Sum (candidate 241) 1 384 (-16421) := join (a:=1) (n:=192) (m:=192) (z:=8250) (w:=(-24671)) s241x0_1 s241x1_2
private theorem s241x2_3 : Sum (candidate 241) 385 192 (-279) := checked (by decide +kernel)
private theorem s241x3_4 : Sum (candidate 241) 577 192 35078 := checked (by decide +kernel)
private theorem s241x4_5 : Sum (candidate 241) 769 192 (-24511) := checked (by decide +kernel)
private theorem s241x3_5 : Sum (candidate 241) 577 384 10567 := join (a:=577) (n:=192) (m:=192) (z:=35078) (w:=(-24511)) s241x3_4 s241x4_5
private theorem s241x2_5 : Sum (candidate 241) 385 576 10288 := join (a:=385) (n:=192) (m:=384) (z:=(-279)) (w:=10567) s241x2_3 s241x3_5
private theorem s241x0_5 : Sum (candidate 241) 1 960 (-6133) := join (a:=1) (n:=384) (m:=576) (z:=(-16421)) (w:=10288) s241x0_2 s241x2_5
private theorem s241x5_6 : Sum (candidate 241) 961 192 26138 := checked (by decide +kernel)
private theorem s241x6_7 : Sum (candidate 241) 1153 192 (-49797) := checked (by decide +kernel)
private theorem s241x7_8 : Sum (candidate 241) 1345 192 12381 := checked (by decide +kernel)
private theorem s241x6_8 : Sum (candidate 241) 1153 384 (-37416) := join (a:=1153) (n:=192) (m:=192) (z:=(-49797)) (w:=12381) s241x6_7 s241x7_8
private theorem s241x5_8 : Sum (candidate 241) 961 576 (-11278) := join (a:=961) (n:=192) (m:=384) (z:=26138) (w:=(-37416)) s241x5_6 s241x6_8
private theorem s241x8_9 : Sum (candidate 241) 1537 192 50106 := checked (by decide +kernel)
private theorem s241x9_10 : Sum (candidate 241) 1729 192 (-18675) := checked (by decide +kernel)
private theorem s241x10_11 : Sum (candidate 241) 1921 192 (-63805) := checked (by decide +kernel)
private theorem s241x9_11 : Sum (candidate 241) 1729 384 (-82480) := join (a:=1729) (n:=192) (m:=192) (z:=(-18675)) (w:=(-63805)) s241x9_10 s241x10_11
private theorem s241x8_11 : Sum (candidate 241) 1537 576 (-32374) := join (a:=1537) (n:=192) (m:=384) (z:=50106) (w:=(-82480)) s241x8_9 s241x9_11
private theorem s241x5_11 : Sum (candidate 241) 961 1152 (-43652) := join (a:=961) (n:=576) (m:=576) (z:=(-11278)) (w:=(-32374)) s241x5_8 s241x8_11
private theorem s241x0_11 : Sum (candidate 241) 1 2112 (-49785) := join (a:=1) (n:=960) (m:=1152) (z:=(-6133)) (w:=(-43652)) s241x0_5 s241x5_11
private theorem s241x11_12 : Sum (candidate 241) 2113 192 18467 := checked (by decide +kernel)
private theorem s241x12_13 : Sum (candidate 241) 2305 192 51093 := checked (by decide +kernel)
private theorem s241x11_13 : Sum (candidate 241) 2113 384 69560 := join (a:=2113) (n:=192) (m:=192) (z:=18467) (w:=51093) s241x11_12 s241x12_13
private theorem s241x13_14 : Sum (candidate 241) 2497 192 17631 := checked (by decide +kernel)
private theorem s241x14_15 : Sum (candidate 241) 2689 192 (-32963) := checked (by decide +kernel)
private theorem s241x15_16 : Sum (candidate 241) 2881 192 (-11535) := checked (by decide +kernel)
private theorem s241x14_16 : Sum (candidate 241) 2689 384 (-44498) := join (a:=2689) (n:=192) (m:=192) (z:=(-32963)) (w:=(-11535)) s241x14_15 s241x15_16
private theorem s241x13_16 : Sum (candidate 241) 2497 576 (-26867) := join (a:=2497) (n:=192) (m:=384) (z:=17631) (w:=(-44498)) s241x13_14 s241x14_16
private theorem s241x11_16 : Sum (candidate 241) 2113 960 42693 := join (a:=2113) (n:=384) (m:=576) (z:=69560) (w:=(-26867)) s241x11_13 s241x13_16
private theorem s241x16_17 : Sum (candidate 241) 3073 192 (-21556) := checked (by decide +kernel)
private theorem s241x17_18 : Sum (candidate 241) 3265 192 (-11557) := checked (by decide +kernel)
private theorem s241x18_19 : Sum (candidate 241) 3457 192 (-7797) := checked (by decide +kernel)
private theorem s241x17_19 : Sum (candidate 241) 3265 384 (-19354) := join (a:=3265) (n:=192) (m:=192) (z:=(-11557)) (w:=(-7797)) s241x17_18 s241x18_19
private theorem s241x16_19 : Sum (candidate 241) 3073 576 (-40910) := join (a:=3073) (n:=192) (m:=384) (z:=(-21556)) (w:=(-19354)) s241x16_17 s241x17_19
private theorem s241x19_20 : Sum (candidate 241) 3649 192 23568 := checked (by decide +kernel)
private theorem s241x20_21 : Sum (candidate 241) 3841 192 55534 := checked (by decide +kernel)
private theorem s241x21_22 : Sum (candidate 241) 4033 119 16699 := checked (by decide +kernel)
private theorem s241x20_22 : Sum (candidate 241) 3841 311 72233 := join (a:=3841) (n:=192) (m:=119) (z:=55534) (w:=16699) s241x20_21 s241x21_22
private theorem s241x19_22 : Sum (candidate 241) 3649 503 95801 := join (a:=3649) (n:=192) (m:=311) (z:=23568) (w:=72233) s241x19_20 s241x20_22
private theorem s241x16_22 : Sum (candidate 241) 3073 1079 54891 := join (a:=3073) (n:=576) (m:=503) (z:=(-40910)) (w:=95801) s241x16_19 s241x19_22
private theorem s241x11_22 : Sum (candidate 241) 2113 2039 97584 := join (a:=2113) (n:=960) (m:=1079) (z:=42693) (w:=54891) s241x11_16 s241x16_22
private theorem s241x0_22 : Sum (candidate 241) 1 4151 47799 := join (a:=1) (n:=2112) (m:=2039) (z:=(-49785)) (w:=97584) s241x0_11 s241x11_22
private theorem p241x0_1 : Sum (page 241) 0 32 3822518 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x1_2 : Sum (page 241) 32 32 (-3080284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x2_3 : Sum (page 241) 64 32 (-3936059) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x1_3 : Sum (page 241) 32 64 (-7016343) := join (a:=32) (n:=32) (m:=32) (z:=(-3080284)) (w:=(-3936059)) p241x1_2 p241x2_3
private theorem p241x0_3 : Sum (page 241) 0 96 (-3193825) := join (a:=0) (n:=32) (m:=64) (z:=3822518) (w:=(-7016343)) p241x0_1 p241x1_3
private theorem p241x3_4 : Sum (page 241) 96 32 2791715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x4_5 : Sum (page 241) 128 32 414781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x3_5 : Sum (page 241) 96 64 3206496 := join (a:=96) (n:=32) (m:=32) (z:=2791715) (w:=414781) p241x3_4 p241x4_5
private theorem p241x5_6 : Sum (page 241) 160 32 134418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x6_7 : Sum (page 241) 192 32 (-1818419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x5_7 : Sum (page 241) 160 64 (-1684001) := join (a:=160) (n:=32) (m:=32) (z:=134418) (w:=(-1818419)) p241x5_6 p241x6_7
private theorem p241x3_7 : Sum (page 241) 96 128 1522495 := join (a:=96) (n:=64) (m:=64) (z:=3206496) (w:=(-1684001)) p241x3_5 p241x5_7
private theorem p241x0_7 : Sum (page 241) 0 224 (-1671330) := join (a:=0) (n:=96) (m:=128) (z:=(-3193825)) (w:=1522495) p241x0_3 p241x3_7
private theorem p241x7_8 : Sum (page 241) 224 32 2007325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x8_9 : Sum (page 241) 256 32 1629008 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x7_9 : Sum (page 241) 224 64 3636333 := join (a:=224) (n:=32) (m:=32) (z:=2007325) (w:=1629008) p241x7_8 p241x8_9
private theorem p241x9_10 : Sum (page 241) 288 32 (-2891865) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x10_11 : Sum (page 241) 320 32 (-932810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x9_11 : Sum (page 241) 288 64 (-3824675) := join (a:=288) (n:=32) (m:=32) (z:=(-2891865)) (w:=(-932810)) p241x9_10 p241x10_11
private theorem p241x7_11 : Sum (page 241) 224 128 (-188342) := join (a:=224) (n:=64) (m:=64) (z:=3636333) (w:=(-3824675)) p241x7_9 p241x9_11
private theorem p241x11_12 : Sum (page 241) 352 32 1738107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x12_13 : Sum (page 241) 384 32 1328635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x11_13 : Sum (page 241) 352 64 3066742 := join (a:=352) (n:=32) (m:=32) (z:=1738107) (w:=1328635) p241x11_12 p241x12_13
private theorem p241x13_14 : Sum (page 241) 416 32 (-41271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x14_15 : Sum (page 241) 448 32 (-924160) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x13_15 : Sum (page 241) 416 64 (-965431) := join (a:=416) (n:=32) (m:=32) (z:=(-41271)) (w:=(-924160)) p241x13_14 p241x14_15
private theorem p241x11_15 : Sum (page 241) 352 128 2101311 := join (a:=352) (n:=64) (m:=64) (z:=3066742) (w:=(-965431)) p241x11_13 p241x13_15
private theorem p241x7_15 : Sum (page 241) 224 256 1912969 := join (a:=224) (n:=128) (m:=128) (z:=(-188342)) (w:=2101311) p241x7_11 p241x11_15
private theorem p241x0_15 : Sum (page 241) 0 480 241639 := join (a:=0) (n:=224) (m:=256) (z:=(-1671330)) (w:=1912969) p241x0_7 p241x7_15
private theorem p241x15_16 : Sum (page 241) 480 32 (-1177107) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x16_17 : Sum (page 241) 512 32 1006128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x15_17 : Sum (page 241) 480 64 (-170979) := join (a:=480) (n:=32) (m:=32) (z:=(-1177107)) (w:=1006128) p241x15_16 p241x16_17
private theorem p241x17_18 : Sum (page 241) 544 32 (-1206626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x18_19 : Sum (page 241) 576 32 (-23793) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x17_19 : Sum (page 241) 544 64 (-1230419) := join (a:=544) (n:=32) (m:=32) (z:=(-1206626)) (w:=(-23793)) p241x17_18 p241x18_19
private theorem p241x15_19 : Sum (page 241) 480 128 (-1401398) := join (a:=480) (n:=64) (m:=64) (z:=(-170979)) (w:=(-1230419)) p241x15_17 p241x17_19
private theorem p241x19_20 : Sum (page 241) 608 32 2016240 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x20_21 : Sum (page 241) 640 32 176155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x19_21 : Sum (page 241) 608 64 2192395 := join (a:=608) (n:=32) (m:=32) (z:=2016240) (w:=176155) p241x19_20 p241x20_21
private theorem p241x21_22 : Sum (page 241) 672 32 (-251546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x22_23 : Sum (page 241) 704 32 (-135666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x21_23 : Sum (page 241) 672 64 (-387212) := join (a:=672) (n:=32) (m:=32) (z:=(-251546)) (w:=(-135666)) p241x21_22 p241x22_23
private theorem p241x19_23 : Sum (page 241) 608 128 1805183 := join (a:=608) (n:=64) (m:=64) (z:=2192395) (w:=(-387212)) p241x19_21 p241x21_23
private theorem p241x15_23 : Sum (page 241) 480 256 403785 := join (a:=480) (n:=128) (m:=128) (z:=(-1401398)) (w:=1805183) p241x15_19 p241x19_23
private theorem p241x23_24 : Sum (page 241) 736 32 (-414033) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x24_25 : Sum (page 241) 768 32 (-587714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x23_25 : Sum (page 241) 736 64 (-1001747) := join (a:=736) (n:=32) (m:=32) (z:=(-414033)) (w:=(-587714)) p241x23_24 p241x24_25
private theorem p241x25_26 : Sum (page 241) 800 32 (-421750) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x26_27 : Sum (page 241) 832 32 231858 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x25_27 : Sum (page 241) 800 64 (-189892) := join (a:=800) (n:=32) (m:=32) (z:=(-421750)) (w:=231858) p241x25_26 p241x26_27
private theorem p241x23_27 : Sum (page 241) 736 128 (-1191639) := join (a:=736) (n:=64) (m:=64) (z:=(-1001747)) (w:=(-189892)) p241x23_25 p241x25_27
private theorem p241x27_28 : Sum (page 241) 864 32 (-352341) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x28_29 : Sum (page 241) 896 32 262722 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x27_29 : Sum (page 241) 864 64 (-89619) := join (a:=864) (n:=32) (m:=32) (z:=(-352341)) (w:=262722) p241x27_28 p241x28_29
private theorem p241x29_30 : Sum (page 241) 928 32 1213996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x30_31 : Sum (page 241) 960 16 320468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p241x29_31 : Sum (page 241) 928 48 1534464 := join (a:=928) (n:=32) (m:=16) (z:=1213996) (w:=320468) p241x29_30 p241x30_31
private theorem p241x27_31 : Sum (page 241) 864 112 1444845 := join (a:=864) (n:=64) (m:=48) (z:=(-89619)) (w:=1534464) p241x27_29 p241x29_31
private theorem p241x23_31 : Sum (page 241) 736 240 253206 := join (a:=736) (n:=128) (m:=112) (z:=(-1191639)) (w:=1444845) p241x23_27 p241x27_31
private theorem p241x15_31 : Sum (page 241) 480 496 656991 := join (a:=480) (n:=256) (m:=240) (z:=403785) (w:=253206) p241x15_23 p241x23_31
private theorem p241x0_31 : Sum (page 241) 0 976 898630 := join (a:=0) (n:=480) (m:=496) (z:=241639) (w:=656991) p241x0_15 p241x15_31
private theorem r241 : Mixed 241 242 := rect_one (certify (K:=4151) (blocks:=976) (s:=47799) (t:=898630) (by decide +kernel) s241x0_22 p241x0_31 (by decide +kernel))
private theorem g241 : Mixed 242 243 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s243x0_1 : Sum (candidate 243) 1 192 8780 := checked (by decide +kernel)
private theorem s243x1_2 : Sum (candidate 243) 193 192 (-25251) := checked (by decide +kernel)
private theorem s243x0_2 : Sum (candidate 243) 1 384 (-16471) := join (a:=1) (n:=192) (m:=192) (z:=8780) (w:=(-25251)) s243x0_1 s243x1_2
private theorem s243x2_3 : Sum (candidate 243) 385 192 (-4258) := checked (by decide +kernel)
private theorem s243x3_4 : Sum (candidate 243) 577 192 34091 := checked (by decide +kernel)
private theorem s243x4_5 : Sum (candidate 243) 769 192 (-16522) := checked (by decide +kernel)
private theorem s243x3_5 : Sum (candidate 243) 577 384 17569 := join (a:=577) (n:=192) (m:=192) (z:=34091) (w:=(-16522)) s243x3_4 s243x4_5
private theorem s243x2_5 : Sum (candidate 243) 385 576 13311 := join (a:=385) (n:=192) (m:=384) (z:=(-4258)) (w:=17569) s243x2_3 s243x3_5
private theorem s243x0_5 : Sum (candidate 243) 1 960 (-3160) := join (a:=1) (n:=384) (m:=576) (z:=(-16471)) (w:=13311) s243x0_2 s243x2_5
private theorem s243x5_6 : Sum (candidate 243) 961 192 24704 := checked (by decide +kernel)
private theorem s243x6_7 : Sum (candidate 243) 1153 192 (-47572) := checked (by decide +kernel)
private theorem s243x7_8 : Sum (candidate 243) 1345 192 10298 := checked (by decide +kernel)
private theorem s243x6_8 : Sum (candidate 243) 1153 384 (-37274) := join (a:=1153) (n:=192) (m:=192) (z:=(-47572)) (w:=10298) s243x6_7 s243x7_8
private theorem s243x5_8 : Sum (candidate 243) 961 576 (-12570) := join (a:=961) (n:=192) (m:=384) (z:=24704) (w:=(-37274)) s243x5_6 s243x6_8
private theorem s243x8_9 : Sum (candidate 243) 1537 192 52708 := checked (by decide +kernel)
private theorem s243x9_10 : Sum (candidate 243) 1729 192 (-29509) := checked (by decide +kernel)
private theorem s243x10_11 : Sum (candidate 243) 1921 192 (-61094) := checked (by decide +kernel)
private theorem s243x9_11 : Sum (candidate 243) 1729 384 (-90603) := join (a:=1729) (n:=192) (m:=192) (z:=(-29509)) (w:=(-61094)) s243x9_10 s243x10_11
private theorem s243x8_11 : Sum (candidate 243) 1537 576 (-37895) := join (a:=1537) (n:=192) (m:=384) (z:=52708) (w:=(-90603)) s243x8_9 s243x9_11
private theorem s243x5_11 : Sum (candidate 243) 961 1152 (-50465) := join (a:=961) (n:=576) (m:=576) (z:=(-12570)) (w:=(-37895)) s243x5_8 s243x8_11
private theorem s243x0_11 : Sum (candidate 243) 1 2112 (-53625) := join (a:=1) (n:=960) (m:=1152) (z:=(-3160)) (w:=(-50465)) s243x0_5 s243x5_11
private theorem s243x11_12 : Sum (candidate 243) 2113 192 32461 := checked (by decide +kernel)
private theorem s243x12_13 : Sum (candidate 243) 2305 192 44877 := checked (by decide +kernel)
private theorem s243x11_13 : Sum (candidate 243) 2113 384 77338 := join (a:=2113) (n:=192) (m:=192) (z:=32461) (w:=44877) s243x11_12 s243x12_13
private theorem s243x13_14 : Sum (candidate 243) 2497 192 9802 := checked (by decide +kernel)
private theorem s243x14_15 : Sum (candidate 243) 2689 192 (-29914) := checked (by decide +kernel)
private theorem s243x15_16 : Sum (candidate 243) 2881 192 (-12668) := checked (by decide +kernel)
private theorem s243x14_16 : Sum (candidate 243) 2689 384 (-42582) := join (a:=2689) (n:=192) (m:=192) (z:=(-29914)) (w:=(-12668)) s243x14_15 s243x15_16
private theorem s243x13_16 : Sum (candidate 243) 2497 576 (-32780) := join (a:=2497) (n:=192) (m:=384) (z:=9802) (w:=(-42582)) s243x13_14 s243x14_16
private theorem s243x11_16 : Sum (candidate 243) 2113 960 44558 := join (a:=2113) (n:=384) (m:=576) (z:=77338) (w:=(-32780)) s243x11_13 s243x13_16
private theorem s243x16_17 : Sum (candidate 243) 3073 192 (-23843) := checked (by decide +kernel)
private theorem s243x17_18 : Sum (candidate 243) 3265 192 (-11376) := checked (by decide +kernel)
private theorem s243x18_19 : Sum (candidate 243) 3457 192 (-2975) := checked (by decide +kernel)
private theorem s243x17_19 : Sum (candidate 243) 3265 384 (-14351) := join (a:=3265) (n:=192) (m:=192) (z:=(-11376)) (w:=(-2975)) s243x17_18 s243x18_19
private theorem s243x16_19 : Sum (candidate 243) 3073 576 (-38194) := join (a:=3073) (n:=192) (m:=384) (z:=(-23843)) (w:=(-14351)) s243x16_17 s243x17_19
private theorem s243x19_20 : Sum (candidate 243) 3649 192 33710 := checked (by decide +kernel)
private theorem s243x20_21 : Sum (candidate 243) 3841 192 46642 := checked (by decide +kernel)
private theorem s243x21_22 : Sum (candidate 243) 4033 85 14213 := checked (by decide +kernel)
private theorem s243x20_22 : Sum (candidate 243) 3841 277 60855 := join (a:=3841) (n:=192) (m:=85) (z:=46642) (w:=14213) s243x20_21 s243x21_22
private theorem s243x19_22 : Sum (candidate 243) 3649 469 94565 := join (a:=3649) (n:=192) (m:=277) (z:=33710) (w:=60855) s243x19_20 s243x20_22
private theorem s243x16_22 : Sum (candidate 243) 3073 1045 56371 := join (a:=3073) (n:=576) (m:=469) (z:=(-38194)) (w:=94565) s243x16_19 s243x19_22
private theorem s243x11_22 : Sum (candidate 243) 2113 2005 100929 := join (a:=2113) (n:=960) (m:=1045) (z:=44558) (w:=56371) s243x11_16 s243x16_22
private theorem s243x0_22 : Sum (candidate 243) 1 4117 47304 := join (a:=1) (n:=2112) (m:=2005) (z:=(-53625)) (w:=100929) s243x0_11 s243x11_22
private theorem p243x0_1 : Sum (page 243) 0 32 3791026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x1_2 : Sum (page 243) 32 32 (-3054928) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x2_3 : Sum (page 243) 64 32 (-3903630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x1_3 : Sum (page 243) 32 64 (-6958558) := join (a:=32) (n:=32) (m:=32) (z:=(-3054928)) (w:=(-3903630)) p243x1_2 p243x2_3
private theorem p243x0_3 : Sum (page 243) 0 96 (-3167532) := join (a:=0) (n:=32) (m:=64) (z:=3791026) (w:=(-6958558)) p243x0_1 p243x1_3
private theorem p243x3_4 : Sum (page 243) 96 32 2768772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x4_5 : Sum (page 243) 128 32 411392 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x3_5 : Sum (page 243) 96 64 3180164 := join (a:=96) (n:=32) (m:=32) (z:=2768772) (w:=411392) p243x3_4 p243x4_5
private theorem p243x5_6 : Sum (page 243) 160 32 133306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x6_7 : Sum (page 243) 192 32 (-1803550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x5_7 : Sum (page 243) 160 64 (-1670244) := join (a:=160) (n:=32) (m:=32) (z:=133306) (w:=(-1803550)) p243x5_6 p243x6_7
private theorem p243x3_7 : Sum (page 243) 96 128 1509920 := join (a:=96) (n:=64) (m:=64) (z:=3180164) (w:=(-1670244)) p243x3_5 p243x5_7
private theorem p243x0_7 : Sum (page 243) 0 224 (-1657612) := join (a:=0) (n:=96) (m:=128) (z:=(-3167532)) (w:=1509920) p243x0_3 p243x3_7
private theorem p243x7_8 : Sum (page 243) 224 32 1990828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x8_9 : Sum (page 243) 256 32 1615548 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x7_9 : Sum (page 243) 224 64 3606376 := join (a:=224) (n:=32) (m:=32) (z:=1990828) (w:=1615548) p243x7_8 p243x8_9
private theorem p243x9_10 : Sum (page 243) 288 32 (-2868153) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x10_11 : Sum (page 243) 320 32 (-925222) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x9_11 : Sum (page 243) 288 64 (-3793375) := join (a:=288) (n:=32) (m:=32) (z:=(-2868153)) (w:=(-925222)) p243x9_10 p243x10_11
private theorem p243x7_11 : Sum (page 243) 224 128 (-186999) := join (a:=224) (n:=64) (m:=64) (z:=3606376) (w:=(-3793375)) p243x7_9 p243x9_11
private theorem p243x11_12 : Sum (page 243) 352 32 1723796 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x12_13 : Sum (page 243) 384 32 1317780 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x11_13 : Sum (page 243) 352 64 3041576 := join (a:=352) (n:=32) (m:=32) (z:=1723796) (w:=1317780) p243x11_12 p243x12_13
private theorem p243x13_14 : Sum (page 243) 416 32 (-40959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x14_15 : Sum (page 243) 448 32 (-916499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x13_15 : Sum (page 243) 416 64 (-957458) := join (a:=416) (n:=32) (m:=32) (z:=(-40959)) (w:=(-916499)) p243x13_14 p243x14_15
private theorem p243x11_15 : Sum (page 243) 352 128 2084118 := join (a:=352) (n:=64) (m:=64) (z:=3041576) (w:=(-957458)) p243x11_13 p243x13_15
private theorem p243x7_15 : Sum (page 243) 224 256 1897119 := join (a:=224) (n:=128) (m:=128) (z:=(-186999)) (w:=2084118) p243x7_11 p243x11_15
private theorem p243x0_15 : Sum (page 243) 0 480 239507 := join (a:=0) (n:=224) (m:=256) (z:=(-1657612)) (w:=1897119) p243x0_7 p243x7_15
private theorem p243x15_16 : Sum (page 243) 480 32 (-1167511) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x16_17 : Sum (page 243) 512 32 997881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x15_17 : Sum (page 243) 480 64 (-169630) := join (a:=480) (n:=32) (m:=32) (z:=(-1167511)) (w:=997881) p243x15_16 p243x16_17
private theorem p243x17_18 : Sum (page 243) 544 32 (-1196653) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x18_19 : Sum (page 243) 576 32 (-23654) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x17_19 : Sum (page 243) 544 64 (-1220307) := join (a:=544) (n:=32) (m:=32) (z:=(-1196653)) (w:=(-23654)) p243x17_18 p243x18_19
private theorem p243x15_19 : Sum (page 243) 480 128 (-1389937) := join (a:=480) (n:=64) (m:=64) (z:=(-169630)) (w:=(-1220307)) p243x15_17 p243x17_19
private theorem p243x19_20 : Sum (page 243) 608 32 1999766 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x20_21 : Sum (page 243) 640 32 174755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x19_21 : Sum (page 243) 608 64 2174521 := join (a:=608) (n:=32) (m:=32) (z:=1999766) (w:=174755) p243x19_20 p243x20_21
private theorem p243x21_22 : Sum (page 243) 672 32 (-249447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x22_23 : Sum (page 243) 704 32 (-134535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x21_23 : Sum (page 243) 672 64 (-383982) := join (a:=672) (n:=32) (m:=32) (z:=(-249447)) (w:=(-134535)) p243x21_22 p243x22_23
private theorem p243x19_23 : Sum (page 243) 608 128 1790539 := join (a:=608) (n:=64) (m:=64) (z:=2174521) (w:=(-383982)) p243x19_21 p243x21_23
private theorem p243x15_23 : Sum (page 243) 480 256 400602 := join (a:=480) (n:=128) (m:=128) (z:=(-1389937)) (w:=1790539) p243x15_19 p243x19_23
private theorem p243x23_24 : Sum (page 243) 736 32 (-410639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x24_25 : Sum (page 243) 768 32 (-582831) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x23_25 : Sum (page 243) 736 64 (-993470) := join (a:=736) (n:=32) (m:=32) (z:=(-410639)) (w:=(-582831)) p243x23_24 p243x24_25
private theorem p243x25_26 : Sum (page 243) 800 32 (-418319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x26_27 : Sum (page 243) 832 32 230097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x25_27 : Sum (page 243) 800 64 (-188222) := join (a:=800) (n:=32) (m:=32) (z:=(-418319)) (w:=230097) p243x25_26 p243x26_27
private theorem p243x23_27 : Sum (page 243) 736 128 (-1181692) := join (a:=736) (n:=64) (m:=64) (z:=(-993470)) (w:=(-188222)) p243x23_25 p243x25_27
private theorem p243x27_28 : Sum (page 243) 864 32 (-349426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x28_29 : Sum (page 243) 896 32 260582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x27_29 : Sum (page 243) 864 64 (-88844) := join (a:=864) (n:=32) (m:=32) (z:=(-349426)) (w:=260582) p243x27_28 p243x28_29
private theorem p243x29_30 : Sum (page 243) 928 32 1204007 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x30_31 : Sum (page 243) 960 16 317793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p243x29_31 : Sum (page 243) 928 48 1521800 := join (a:=928) (n:=32) (m:=16) (z:=1204007) (w:=317793) p243x29_30 p243x30_31
private theorem p243x27_31 : Sum (page 243) 864 112 1432956 := join (a:=864) (n:=64) (m:=48) (z:=(-88844)) (w:=1521800) p243x27_29 p243x29_31
private theorem p243x23_31 : Sum (page 243) 736 240 251264 := join (a:=736) (n:=128) (m:=112) (z:=(-1181692)) (w:=1432956) p243x23_27 p243x27_31
private theorem p243x15_31 : Sum (page 243) 480 496 651866 := join (a:=480) (n:=256) (m:=240) (z:=400602) (w:=251264) p243x15_23 p243x23_31
private theorem p243x0_31 : Sum (page 243) 0 976 891373 := join (a:=0) (n:=480) (m:=496) (z:=239507) (w:=651866) p243x0_15 p243x15_31
private theorem r243 : Mixed 243 244 := rect_one (certify (K:=4117) (blocks:=976) (s:=47304) (t:=891373) (by decide +kernel) s243x0_22 p243x0_31 (by decide +kernel))
private theorem g243 : Mixed 244 251 := from_sparse (skip_interval (n:=7) (w:=0x80608068080a04) (by decide +kernel))
private theorem s251x0_1 : Sum (candidate 251) 1 192 6585 := checked (by decide +kernel)
private theorem s251x1_2 : Sum (candidate 251) 193 192 (-12589) := checked (by decide +kernel)
private theorem s251x0_2 : Sum (candidate 251) 1 384 (-6004) := join (a:=1) (n:=192) (m:=192) (z:=6585) (w:=(-12589)) s251x0_1 s251x1_2
private theorem s251x2_3 : Sum (candidate 251) 385 192 (-20851) := checked (by decide +kernel)
private theorem s251x3_4 : Sum (candidate 251) 577 192 24697 := checked (by decide +kernel)
private theorem s251x4_5 : Sum (candidate 251) 769 192 6401 := checked (by decide +kernel)
private theorem s251x3_5 : Sum (candidate 251) 577 384 31098 := join (a:=577) (n:=192) (m:=192) (z:=24697) (w:=6401) s251x3_4 s251x4_5
private theorem s251x2_5 : Sum (candidate 251) 385 576 10247 := join (a:=385) (n:=192) (m:=384) (z:=(-20851)) (w:=31098) s251x2_3 s251x3_5
private theorem s251x0_5 : Sum (candidate 251) 1 960 4243 := join (a:=1) (n:=384) (m:=576) (z:=(-6004)) (w:=10247) s251x0_2 s251x2_5
private theorem s251x5_6 : Sum (candidate 251) 961 192 12609 := checked (by decide +kernel)
private theorem s251x6_7 : Sum (candidate 251) 1153 192 (-33584) := checked (by decide +kernel)
private theorem s251x5_7 : Sum (candidate 251) 961 384 (-20975) := join (a:=961) (n:=192) (m:=192) (z:=12609) (w:=(-33584)) s251x5_6 s251x6_7
private theorem s251x7_8 : Sum (candidate 251) 1345 192 8849 := checked (by decide +kernel)
private theorem s251x8_9 : Sum (candidate 251) 1537 192 47409 := checked (by decide +kernel)
private theorem s251x9_10 : Sum (candidate 251) 1729 192 (-56175) := checked (by decide +kernel)
private theorem s251x8_10 : Sum (candidate 251) 1537 384 (-8766) := join (a:=1537) (n:=192) (m:=192) (z:=47409) (w:=(-56175)) s251x8_9 s251x9_10
private theorem s251x7_10 : Sum (candidate 251) 1345 576 83 := join (a:=1345) (n:=192) (m:=384) (z:=8849) (w:=(-8766)) s251x7_8 s251x8_10
private theorem s251x5_10 : Sum (candidate 251) 961 960 (-20892) := join (a:=961) (n:=384) (m:=576) (z:=(-20975)) (w:=83) s251x5_7 s251x7_10
private theorem s251x0_10 : Sum (candidate 251) 1 1920 (-16649) := join (a:=1) (n:=960) (m:=960) (z:=4243) (w:=(-20892)) s251x0_5 s251x5_10
private theorem s251x10_11 : Sum (candidate 251) 1921 192 (-41574) := checked (by decide +kernel)
private theorem s251x11_12 : Sum (candidate 251) 2113 192 64301 := checked (by decide +kernel)
private theorem s251x10_12 : Sum (candidate 251) 1921 384 22727 := join (a:=1921) (n:=192) (m:=192) (z:=(-41574)) (w:=64301) s251x10_11 s251x11_12
private theorem s251x12_13 : Sum (candidate 251) 2305 192 28994 := checked (by decide +kernel)
private theorem s251x13_14 : Sum (candidate 251) 2497 192 (-26197) := checked (by decide +kernel)
private theorem s251x14_15 : Sum (candidate 251) 2689 192 (-14015) := checked (by decide +kernel)
private theorem s251x13_15 : Sum (candidate 251) 2497 384 (-40212) := join (a:=2497) (n:=192) (m:=192) (z:=(-26197)) (w:=(-14015)) s251x13_14 s251x14_15
private theorem s251x12_15 : Sum (candidate 251) 2305 576 (-11218) := join (a:=2305) (n:=192) (m:=384) (z:=28994) (w:=(-40212)) s251x12_13 s251x13_15
private theorem s251x10_15 : Sum (candidate 251) 1921 960 11509 := join (a:=1921) (n:=384) (m:=576) (z:=22727) (w:=(-11218)) s251x10_12 s251x12_15
private theorem s251x15_16 : Sum (candidate 251) 2881 192 (-12503) := checked (by decide +kernel)
private theorem s251x16_17 : Sum (candidate 251) 3073 192 (-17037) := checked (by decide +kernel)
private theorem s251x17_18 : Sum (candidate 251) 3265 192 (-12285) := checked (by decide +kernel)
private theorem s251x16_18 : Sum (candidate 251) 3073 384 (-29322) := join (a:=3073) (n:=192) (m:=192) (z:=(-17037)) (w:=(-12285)) s251x16_17 s251x17_18
private theorem s251x15_18 : Sum (candidate 251) 2881 576 (-41825) := join (a:=2881) (n:=192) (m:=384) (z:=(-12503)) (w:=(-29322)) s251x15_16 s251x16_18
private theorem s251x18_19 : Sum (candidate 251) 3457 192 13054 := checked (by decide +kernel)
private theorem s251x19_20 : Sum (candidate 251) 3649 192 60038 := checked (by decide +kernel)
private theorem s251x20_21 : Sum (candidate 251) 3841 146 19903 := checked (by decide +kernel)
private theorem s251x19_21 : Sum (candidate 251) 3649 338 79941 := join (a:=3649) (n:=192) (m:=146) (z:=60038) (w:=19903) s251x19_20 s251x20_21
private theorem s251x18_21 : Sum (candidate 251) 3457 530 92995 := join (a:=3457) (n:=192) (m:=338) (z:=13054) (w:=79941) s251x18_19 s251x19_21
private theorem s251x15_21 : Sum (candidate 251) 2881 1106 51170 := join (a:=2881) (n:=576) (m:=530) (z:=(-41825)) (w:=92995) s251x15_18 s251x18_21
private theorem s251x10_21 : Sum (candidate 251) 1921 2066 62679 := join (a:=1921) (n:=960) (m:=1106) (z:=11509) (w:=51170) s251x10_15 s251x15_21
private theorem s251x0_21 : Sum (candidate 251) 1 3986 46030 := join (a:=1) (n:=1920) (m:=2066) (z:=(-16649)) (w:=62679) s251x0_10 s251x10_21
private theorem p251x0_1 : Sum (page 251) 0 32 3670241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x1_2 : Sum (page 251) 32 32 (-2957537) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x2_3 : Sum (page 251) 64 32 (-3779260) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x1_3 : Sum (page 251) 32 64 (-6736797) := join (a:=32) (n:=32) (m:=32) (z:=(-2957537)) (w:=(-3779260)) p251x1_2 p251x2_3
private theorem p251x0_3 : Sum (page 251) 0 96 (-3066556) := join (a:=0) (n:=32) (m:=64) (z:=3670241) (w:=(-6736797)) p251x0_1 p251x1_3
private theorem p251x3_4 : Sum (page 251) 96 32 2680531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x4_5 : Sum (page 251) 128 32 398238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x3_5 : Sum (page 251) 96 64 3078769 := join (a:=96) (n:=32) (m:=32) (z:=2680531) (w:=398238) p251x3_4 p251x4_5
private theorem p251x5_6 : Sum (page 251) 160 32 129059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x6_7 : Sum (page 251) 192 32 (-1746023) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x5_7 : Sum (page 251) 160 64 (-1616964) := join (a:=160) (n:=32) (m:=32) (z:=129059) (w:=(-1746023)) p251x5_6 p251x6_7
private theorem p251x3_7 : Sum (page 251) 96 128 1461805 := join (a:=96) (n:=64) (m:=64) (z:=3078769) (w:=(-1616964)) p251x3_5 p251x5_7
private theorem p251x0_7 : Sum (page 251) 0 224 (-1604751) := join (a:=0) (n:=96) (m:=128) (z:=(-3066556)) (w:=1461805) p251x0_3 p251x3_7
private theorem p251x7_8 : Sum (page 251) 224 32 1927223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x8_9 : Sum (page 251) 256 32 1564086 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x7_9 : Sum (page 251) 224 64 3491309 := join (a:=224) (n:=32) (m:=32) (z:=1927223) (w:=1564086) p251x7_8 p251x8_9
private theorem p251x9_10 : Sum (page 251) 288 32 (-2776631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x10_11 : Sum (page 251) 320 32 (-895712) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x9_11 : Sum (page 251) 288 64 (-3672343) := join (a:=288) (n:=32) (m:=32) (z:=(-2776631)) (w:=(-895712)) p251x9_10 p251x10_11
private theorem p251x7_11 : Sum (page 251) 224 128 (-181034) := join (a:=224) (n:=64) (m:=64) (z:=3491309) (w:=(-3672343)) p251x7_9 p251x9_11
private theorem p251x11_12 : Sum (page 251) 352 32 1668763 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x12_13 : Sum (page 251) 384 32 1275869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x11_13 : Sum (page 251) 352 64 2944632 := join (a:=352) (n:=32) (m:=32) (z:=1668763) (w:=1275869) p251x11_12 p251x12_13
private theorem p251x13_14 : Sum (page 251) 416 32 (-39678) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x14_15 : Sum (page 251) 448 32 (-887237) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x13_15 : Sum (page 251) 416 64 (-926915) := join (a:=416) (n:=32) (m:=32) (z:=(-39678)) (w:=(-887237)) p251x13_14 p251x14_15
private theorem p251x11_15 : Sum (page 251) 352 128 2017717 := join (a:=352) (n:=64) (m:=64) (z:=2944632) (w:=(-926915)) p251x11_13 p251x13_15
private theorem p251x7_15 : Sum (page 251) 224 256 1836683 := join (a:=224) (n:=128) (m:=128) (z:=(-181034)) (w:=2017717) p251x7_11 p251x11_15
private theorem p251x0_15 : Sum (page 251) 0 480 231932 := join (a:=0) (n:=224) (m:=256) (z:=(-1604751)) (w:=1836683) p251x0_7 p251x7_15
private theorem p251x15_16 : Sum (page 251) 480 32 (-1130297) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x16_17 : Sum (page 251) 512 32 966035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x15_17 : Sum (page 251) 480 64 (-164262) := join (a:=480) (n:=32) (m:=32) (z:=(-1130297)) (w:=966035) p251x15_16 p251x16_17
private theorem p251x17_18 : Sum (page 251) 544 32 (-1158519) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x18_19 : Sum (page 251) 576 32 (-22881) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x17_19 : Sum (page 251) 544 64 (-1181400) := join (a:=544) (n:=32) (m:=32) (z:=(-1158519)) (w:=(-22881)) p251x17_18 p251x18_19
private theorem p251x15_19 : Sum (page 251) 480 128 (-1345662) := join (a:=480) (n:=64) (m:=64) (z:=(-164262)) (w:=(-1181400)) p251x15_17 p251x17_19
private theorem p251x19_20 : Sum (page 251) 608 32 1935954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x20_21 : Sum (page 251) 640 32 169171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x19_21 : Sum (page 251) 608 64 2105125 := join (a:=608) (n:=32) (m:=32) (z:=1935954) (w:=169171) p251x19_20 p251x20_21
private theorem p251x21_22 : Sum (page 251) 672 32 (-241470) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x22_23 : Sum (page 251) 704 32 (-130269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x21_23 : Sum (page 251) 672 64 (-371739) := join (a:=672) (n:=32) (m:=32) (z:=(-241470)) (w:=(-130269)) p251x21_22 p251x22_23
private theorem p251x19_23 : Sum (page 251) 608 128 1733386 := join (a:=608) (n:=64) (m:=64) (z:=2105125) (w:=(-371739)) p251x19_21 p251x21_23
private theorem p251x15_23 : Sum (page 251) 480 256 387724 := join (a:=480) (n:=128) (m:=128) (z:=(-1345662)) (w:=1733386) p251x15_19 p251x19_23
private theorem p251x23_24 : Sum (page 251) 736 32 (-397610) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x24_25 : Sum (page 251) 768 32 (-564333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x23_25 : Sum (page 251) 736 64 (-961943) := join (a:=736) (n:=32) (m:=32) (z:=(-397610)) (w:=(-564333)) p251x23_24 p251x24_25
private theorem p251x25_26 : Sum (page 251) 800 32 (-405026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x26_27 : Sum (page 251) 832 32 222756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x25_27 : Sum (page 251) 800 64 (-182270) := join (a:=800) (n:=32) (m:=32) (z:=(-405026)) (w:=222756) p251x25_26 p251x26_27
private theorem p251x23_27 : Sum (page 251) 736 128 (-1144213) := join (a:=736) (n:=64) (m:=64) (z:=(-961943)) (w:=(-182270)) p251x23_25 p251x25_27
private theorem p251x27_28 : Sum (page 251) 864 32 (-338245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x28_29 : Sum (page 251) 896 32 252302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x27_29 : Sum (page 251) 864 64 (-85943) := join (a:=864) (n:=32) (m:=32) (z:=(-338245)) (w:=252302) p251x27_28 p251x28_29
private theorem p251x29_30 : Sum (page 251) 928 32 1165620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x30_31 : Sum (page 251) 960 16 307659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p251x29_31 : Sum (page 251) 928 48 1473279 := join (a:=928) (n:=32) (m:=16) (z:=1165620) (w:=307659) p251x29_30 p251x30_31
private theorem p251x27_31 : Sum (page 251) 864 112 1387336 := join (a:=864) (n:=64) (m:=48) (z:=(-85943)) (w:=1473279) p251x27_29 p251x29_31
private theorem p251x23_31 : Sum (page 251) 736 240 243123 := join (a:=736) (n:=128) (m:=112) (z:=(-1144213)) (w:=1387336) p251x23_27 p251x27_31
private theorem p251x15_31 : Sum (page 251) 480 496 630847 := join (a:=480) (n:=256) (m:=240) (z:=387724) (w:=243123) p251x15_23 p251x23_31
private theorem p251x0_31 : Sum (page 251) 0 976 862779 := join (a:=0) (n:=480) (m:=496) (z:=231932) (w:=630847) p251x0_15 p251x15_31
private theorem r251 : Mixed 251 252 := rect_one (certify (K:=3986) (blocks:=976) (s:=46030) (t:=862779) (by decide +kernel) s251x0_21 p251x0_31 (by decide +kernel))
private theorem g251 : Mixed 252 256 := from_sparse (skip_interval (n:=4) (w:=0x18081604) (by decide +kernel))
private theorem s256x0_1 : Sum (candidate 256) 1 192 3311 := checked (by decide +kernel)
private theorem s256x1_2 : Sum (candidate 256) 193 192 (-1269) := checked (by decide +kernel)
private theorem s256x0_2 : Sum (candidate 256) 1 384 2042 := join (a:=1) (n:=192) (m:=192) (z:=3311) (w:=(-1269)) s256x0_1 s256x1_2
private theorem s256x2_3 : Sum (candidate 256) 385 192 (-24098) := checked (by decide +kernel)
private theorem s256x3_4 : Sum (candidate 256) 577 192 12581 := checked (by decide +kernel)
private theorem s256x4_5 : Sum (candidate 256) 769 192 16139 := checked (by decide +kernel)
private theorem s256x3_5 : Sum (candidate 256) 577 384 28720 := join (a:=577) (n:=192) (m:=192) (z:=12581) (w:=16139) s256x3_4 s256x4_5
private theorem s256x2_5 : Sum (candidate 256) 385 576 4622 := join (a:=385) (n:=192) (m:=384) (z:=(-24098)) (w:=28720) s256x2_3 s256x3_5
private theorem s256x0_5 : Sum (candidate 256) 1 960 6664 := join (a:=1) (n:=384) (m:=576) (z:=2042) (w:=4622) s256x0_2 s256x2_5
private theorem s256x5_6 : Sum (candidate 256) 961 192 381 := checked (by decide +kernel)
private theorem s256x6_7 : Sum (candidate 256) 1153 192 (-23631) := checked (by decide +kernel)
private theorem s256x5_7 : Sum (candidate 256) 961 384 (-23250) := join (a:=961) (n:=192) (m:=192) (z:=381) (w:=(-23631)) s256x5_6 s256x6_7
private theorem s256x7_8 : Sum (candidate 256) 1345 192 17320 := checked (by decide +kernel)
private theorem s256x8_9 : Sum (candidate 256) 1537 192 30589 := checked (by decide +kernel)
private theorem s256x9_10 : Sum (candidate 256) 1729 192 (-59310) := checked (by decide +kernel)
private theorem s256x8_10 : Sum (candidate 256) 1537 384 (-28721) := join (a:=1537) (n:=192) (m:=192) (z:=30589) (w:=(-59310)) s256x8_9 s256x9_10
private theorem s256x7_10 : Sum (candidate 256) 1345 576 (-11401) := join (a:=1345) (n:=192) (m:=384) (z:=17320) (w:=(-28721)) s256x7_8 s256x8_10
private theorem s256x5_10 : Sum (candidate 256) 961 960 (-34651) := join (a:=961) (n:=384) (m:=576) (z:=(-23250)) (w:=(-11401)) s256x5_7 s256x7_10
private theorem s256x0_10 : Sum (candidate 256) 1 1920 (-27987) := join (a:=1) (n:=960) (m:=960) (z:=6664) (w:=(-34651)) s256x0_5 s256x5_10
private theorem s256x10_11 : Sum (candidate 256) 1921 192 (-21326) := checked (by decide +kernel)
private theorem s256x11_12 : Sum (candidate 256) 2113 192 60842 := checked (by decide +kernel)
private theorem s256x10_12 : Sum (candidate 256) 1921 384 39516 := join (a:=1921) (n:=192) (m:=192) (z:=(-21326)) (w:=60842) s256x10_11 s256x11_12
private theorem s256x12_13 : Sum (candidate 256) 2305 192 26299 := checked (by decide +kernel)
private theorem s256x13_14 : Sum (candidate 256) 2497 192 (-32605) := checked (by decide +kernel)
private theorem s256x14_15 : Sum (candidate 256) 2689 192 (-11898) := checked (by decide +kernel)
private theorem s256x13_15 : Sum (candidate 256) 2497 384 (-44503) := join (a:=2497) (n:=192) (m:=192) (z:=(-32605)) (w:=(-11898)) s256x13_14 s256x14_15
private theorem s256x12_15 : Sum (candidate 256) 2305 576 (-18204) := join (a:=2305) (n:=192) (m:=384) (z:=26299) (w:=(-44503)) s256x12_13 s256x13_15
private theorem s256x10_15 : Sum (candidate 256) 1921 960 21312 := join (a:=1921) (n:=384) (m:=576) (z:=39516) (w:=(-18204)) s256x10_12 s256x12_15
private theorem s256x15_16 : Sum (candidate 256) 2881 192 (-20204) := checked (by decide +kernel)
private theorem s256x16_17 : Sum (candidate 256) 3073 192 (-12550) := checked (by decide +kernel)
private theorem s256x17_18 : Sum (candidate 256) 3265 192 (-5819) := checked (by decide +kernel)
private theorem s256x16_18 : Sum (candidate 256) 3073 384 (-18369) := join (a:=3073) (n:=192) (m:=192) (z:=(-12550)) (w:=(-5819)) s256x16_17 s256x17_18
private theorem s256x15_18 : Sum (candidate 256) 2881 576 (-38573) := join (a:=2881) (n:=192) (m:=384) (z:=(-20204)) (w:=(-18369)) s256x15_16 s256x16_18
private theorem s256x18_19 : Sum (candidate 256) 3457 192 33574 := checked (by decide +kernel)
private theorem s256x19_20 : Sum (candidate 256) 3649 192 44759 := checked (by decide +kernel)
private theorem s256x20_21 : Sum (candidate 256) 3841 68 11978 := checked (by decide +kernel)
private theorem s256x19_21 : Sum (candidate 256) 3649 260 56737 := join (a:=3649) (n:=192) (m:=68) (z:=44759) (w:=11978) s256x19_20 s256x20_21
private theorem s256x18_21 : Sum (candidate 256) 3457 452 90311 := join (a:=3457) (n:=192) (m:=260) (z:=33574) (w:=56737) s256x18_19 s256x19_21
private theorem s256x15_21 : Sum (candidate 256) 2881 1028 51738 := join (a:=2881) (n:=576) (m:=452) (z:=(-38573)) (w:=90311) s256x15_18 s256x18_21
private theorem s256x10_21 : Sum (candidate 256) 1921 1988 73050 := join (a:=1921) (n:=960) (m:=1028) (z:=21312) (w:=51738) s256x10_15 s256x15_21
private theorem s256x0_21 : Sum (candidate 256) 1 3908 45063 := join (a:=1) (n:=1920) (m:=1988) (z:=(-27987)) (w:=73050) s256x0_10 s256x10_21
private theorem p256x0_1 : Sum (page 256) 0 32 3598538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x1_2 : Sum (page 256) 32 32 (-2899866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x2_3 : Sum (page 256) 64 32 (-3705494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x1_3 : Sum (page 256) 32 64 (-6605360) := join (a:=32) (n:=32) (m:=32) (z:=(-2899866)) (w:=(-3705494)) p256x1_2 p256x2_3
private theorem p256x0_3 : Sum (page 256) 0 96 (-3006822) := join (a:=0) (n:=32) (m:=64) (z:=3598538) (w:=(-6605360)) p256x0_1 p256x1_3
private theorem p256x3_4 : Sum (page 256) 96 32 2628132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x4_5 : Sum (page 256) 128 32 390516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x3_5 : Sum (page 256) 96 64 3018648 := join (a:=96) (n:=32) (m:=32) (z:=2628132) (w:=390516) p256x3_4 p256x4_5
private theorem p256x5_6 : Sum (page 256) 160 32 126560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x6_7 : Sum (page 256) 192 32 (-1711974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x5_7 : Sum (page 256) 160 64 (-1585414) := join (a:=160) (n:=32) (m:=32) (z:=126560) (w:=(-1711974)) p256x5_6 p256x6_7
private theorem p256x3_7 : Sum (page 256) 96 128 1433234 := join (a:=96) (n:=64) (m:=64) (z:=3018648) (w:=(-1585414)) p256x3_5 p256x5_7
private theorem p256x0_7 : Sum (page 256) 0 224 (-1573588) := join (a:=0) (n:=96) (m:=128) (z:=(-3006822)) (w:=1433234) p256x0_3 p256x3_7
private theorem p256x7_8 : Sum (page 256) 224 32 1889726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x8_9 : Sum (page 256) 256 32 1533554 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x7_9 : Sum (page 256) 224 64 3423280 := join (a:=224) (n:=32) (m:=32) (z:=1889726) (w:=1533554) p256x7_8 p256x8_9
private theorem p256x9_10 : Sum (page 256) 288 32 (-2722436) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x10_11 : Sum (page 256) 320 32 (-878168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x9_11 : Sum (page 256) 288 64 (-3600604) := join (a:=288) (n:=32) (m:=32) (z:=(-2722436)) (w:=(-878168)) p256x9_10 p256x10_11
private theorem p256x7_11 : Sum (page 256) 224 128 (-177324) := join (a:=224) (n:=64) (m:=64) (z:=3423280) (w:=(-3600604)) p256x7_9 p256x9_11
private theorem p256x11_12 : Sum (page 256) 352 32 1636239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x12_13 : Sum (page 256) 384 32 1250839 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x11_13 : Sum (page 256) 352 64 2887078 := join (a:=352) (n:=32) (m:=32) (z:=1636239) (w:=1250839) p256x11_12 p256x12_13
private theorem p256x13_14 : Sum (page 256) 416 32 (-38833) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x14_15 : Sum (page 256) 448 32 (-869984) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x13_15 : Sum (page 256) 416 64 (-908817) := join (a:=416) (n:=32) (m:=32) (z:=(-38833)) (w:=(-869984)) p256x13_14 p256x14_15
private theorem p256x11_15 : Sum (page 256) 352 128 1978261 := join (a:=352) (n:=64) (m:=64) (z:=2887078) (w:=(-908817)) p256x11_13 p256x13_15
private theorem p256x7_15 : Sum (page 256) 224 256 1800937 := join (a:=224) (n:=128) (m:=128) (z:=(-177324)) (w:=1978261) p256x7_11 p256x11_15
private theorem p256x0_15 : Sum (page 256) 0 480 227349 := join (a:=0) (n:=224) (m:=256) (z:=(-1573588)) (w:=1800937) p256x0_7 p256x7_15
private theorem p256x15_16 : Sum (page 256) 480 32 (-1108151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x16_17 : Sum (page 256) 512 32 947165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x15_17 : Sum (page 256) 480 64 (-160986) := join (a:=480) (n:=32) (m:=32) (z:=(-1108151)) (w:=947165) p256x15_16 p256x16_17
private theorem p256x17_18 : Sum (page 256) 544 32 (-1135841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x18_19 : Sum (page 256) 576 32 (-22406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x17_19 : Sum (page 256) 544 64 (-1158247) := join (a:=544) (n:=32) (m:=32) (z:=(-1135841)) (w:=(-22406)) p256x17_18 p256x18_19
private theorem p256x15_19 : Sum (page 256) 480 128 (-1319233) := join (a:=480) (n:=64) (m:=64) (z:=(-160986)) (w:=(-1158247)) p256x15_17 p256x17_19
private theorem p256x19_20 : Sum (page 256) 608 32 1898129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x20_21 : Sum (page 256) 640 32 165762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x19_21 : Sum (page 256) 608 64 2063891 := join (a:=608) (n:=32) (m:=32) (z:=1898129) (w:=165762) p256x19_20 p256x20_21
private theorem p256x21_22 : Sum (page 256) 672 32 (-236765) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x22_23 : Sum (page 256) 704 32 (-127710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x21_23 : Sum (page 256) 672 64 (-364475) := join (a:=672) (n:=32) (m:=32) (z:=(-236765)) (w:=(-127710)) p256x21_22 p256x22_23
private theorem p256x19_23 : Sum (page 256) 608 128 1699416 := join (a:=608) (n:=64) (m:=64) (z:=2063891) (w:=(-364475)) p256x19_21 p256x21_23
private theorem p256x15_23 : Sum (page 256) 480 256 380183 := join (a:=480) (n:=128) (m:=128) (z:=(-1319233)) (w:=1699416) p256x15_19 p256x19_23
private theorem p256x23_24 : Sum (page 256) 736 32 (-389832) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x24_25 : Sum (page 256) 768 32 (-553217) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x23_25 : Sum (page 256) 736 64 (-943049) := join (a:=736) (n:=32) (m:=32) (z:=(-389832)) (w:=(-553217)) p256x23_24 p256x24_25
private theorem p256x25_26 : Sum (page 256) 800 32 (-397055) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x26_27 : Sum (page 256) 832 32 218376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x25_27 : Sum (page 256) 800 64 (-178679) := join (a:=800) (n:=32) (m:=32) (z:=(-397055)) (w:=218376) p256x25_26 p256x26_27
private theorem p256x23_27 : Sum (page 256) 736 128 (-1121728) := join (a:=736) (n:=64) (m:=64) (z:=(-943049)) (w:=(-178679)) p256x23_25 p256x25_27
private theorem p256x27_28 : Sum (page 256) 864 32 (-331602) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x28_29 : Sum (page 256) 896 32 247237 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x27_29 : Sum (page 256) 864 64 (-84365) := join (a:=864) (n:=32) (m:=32) (z:=(-331602)) (w:=247237) p256x27_28 p256x28_29
private theorem p256x29_30 : Sum (page 256) 928 32 1142844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x30_31 : Sum (page 256) 960 16 301679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p256x29_31 : Sum (page 256) 928 48 1444523 := join (a:=928) (n:=32) (m:=16) (z:=1142844) (w:=301679) p256x29_30 p256x30_31
private theorem p256x27_31 : Sum (page 256) 864 112 1360158 := join (a:=864) (n:=64) (m:=48) (z:=(-84365)) (w:=1444523) p256x27_29 p256x29_31
private theorem p256x23_31 : Sum (page 256) 736 240 238430 := join (a:=736) (n:=128) (m:=112) (z:=(-1121728)) (w:=1360158) p256x23_27 p256x27_31
private theorem p256x15_31 : Sum (page 256) 480 496 618613 := join (a:=480) (n:=256) (m:=240) (z:=380183) (w:=238430) p256x15_23 p256x23_31
private theorem p256x0_31 : Sum (page 256) 0 976 845962 := join (a:=0) (n:=480) (m:=496) (z:=227349) (w:=618613) p256x0_15 p256x15_31
private theorem r256 : Mixed 256 257 := rect_one (certify (K:=3908) (blocks:=976) (s:=45063) (t:=845962) (by decide +kernel) s256x0_21 p256x0_31 (by decide +kernel))
private theorem s257x0_1 : Sum (candidate 257) 1 192 3472 := checked (by decide +kernel)
private theorem s257x1_2 : Sum (candidate 257) 193 192 68 := checked (by decide +kernel)
private theorem s257x0_2 : Sum (candidate 257) 1 384 3540 := join (a:=1) (n:=192) (m:=192) (z:=3472) (w:=68) s257x0_1 s257x1_2
private theorem s257x2_3 : Sum (candidate 257) 385 192 (-24322) := checked (by decide +kernel)
private theorem s257x3_4 : Sum (candidate 257) 577 192 9785 := checked (by decide +kernel)
private theorem s257x4_5 : Sum (candidate 257) 769 192 18605 := checked (by decide +kernel)
private theorem s257x3_5 : Sum (candidate 257) 577 384 28390 := join (a:=577) (n:=192) (m:=192) (z:=9785) (w:=18605) s257x3_4 s257x4_5
private theorem s257x2_5 : Sum (candidate 257) 385 576 4068 := join (a:=385) (n:=192) (m:=384) (z:=(-24322)) (w:=28390) s257x2_3 s257x3_5
private theorem s257x0_5 : Sum (candidate 257) 1 960 7608 := join (a:=1) (n:=384) (m:=576) (z:=3540) (w:=4068) s257x0_2 s257x2_5
private theorem s257x5_6 : Sum (candidate 257) 961 192 (-1902) := checked (by decide +kernel)
private theorem s257x6_7 : Sum (candidate 257) 1153 192 (-22553) := checked (by decide +kernel)
private theorem s257x5_7 : Sum (candidate 257) 961 384 (-24455) := join (a:=961) (n:=192) (m:=192) (z:=(-1902)) (w:=(-22553)) s257x5_6 s257x6_7
private theorem s257x7_8 : Sum (candidate 257) 1345 192 20167 := checked (by decide +kernel)
private theorem s257x8_9 : Sum (candidate 257) 1537 192 26610 := checked (by decide +kernel)
private theorem s257x9_10 : Sum (candidate 257) 1729 192 (-60538) := checked (by decide +kernel)
private theorem s257x8_10 : Sum (candidate 257) 1537 384 (-33928) := join (a:=1537) (n:=192) (m:=192) (z:=26610) (w:=(-60538)) s257x8_9 s257x9_10
private theorem s257x7_10 : Sum (candidate 257) 1345 576 (-13761) := join (a:=1345) (n:=192) (m:=384) (z:=20167) (w:=(-33928)) s257x7_8 s257x8_10
private theorem s257x5_10 : Sum (candidate 257) 961 960 (-38216) := join (a:=961) (n:=384) (m:=576) (z:=(-24455)) (w:=(-13761)) s257x5_7 s257x7_10
private theorem s257x0_10 : Sum (candidate 257) 1 1920 (-30608) := join (a:=1) (n:=960) (m:=960) (z:=7608) (w:=(-38216)) s257x0_5 s257x5_10
private theorem s257x10_11 : Sum (candidate 257) 1921 192 (-15877) := checked (by decide +kernel)
private theorem s257x11_12 : Sum (candidate 257) 2113 192 59749 := checked (by decide +kernel)
private theorem s257x10_12 : Sum (candidate 257) 1921 384 43872 := join (a:=1921) (n:=192) (m:=192) (z:=(-15877)) (w:=59749) s257x10_11 s257x11_12
private theorem s257x12_13 : Sum (candidate 257) 2305 192 23906 := checked (by decide +kernel)
private theorem s257x13_14 : Sum (candidate 257) 2497 192 (-32428) := checked (by decide +kernel)
private theorem s257x14_15 : Sum (candidate 257) 2689 192 (-11780) := checked (by decide +kernel)
private theorem s257x13_15 : Sum (candidate 257) 2497 384 (-44208) := join (a:=2497) (n:=192) (m:=192) (z:=(-32428)) (w:=(-11780)) s257x13_14 s257x14_15
private theorem s257x12_15 : Sum (candidate 257) 2305 576 (-20302) := join (a:=2305) (n:=192) (m:=384) (z:=23906) (w:=(-44208)) s257x12_13 s257x13_15
private theorem s257x10_15 : Sum (candidate 257) 1921 960 23570 := join (a:=1921) (n:=384) (m:=576) (z:=43872) (w:=(-20302)) s257x10_12 s257x12_15
private theorem s257x15_16 : Sum (candidate 257) 2881 192 (-22336) := checked (by decide +kernel)
private theorem s257x16_17 : Sum (candidate 257) 3073 192 (-12155) := checked (by decide +kernel)
private theorem s257x17_18 : Sum (candidate 257) 3265 192 (-2855) := checked (by decide +kernel)
private theorem s257x16_18 : Sum (candidate 257) 3073 384 (-15010) := join (a:=3073) (n:=192) (m:=192) (z:=(-12155)) (w:=(-2855)) s257x16_17 s257x17_18
private theorem s257x15_18 : Sum (candidate 257) 2881 576 (-37346) := join (a:=2881) (n:=192) (m:=384) (z:=(-22336)) (w:=(-15010)) s257x15_16 s257x16_18
private theorem s257x18_19 : Sum (candidate 257) 3457 192 37995 := checked (by decide +kernel)
private theorem s257x19_20 : Sum (candidate 257) 3649 192 41808 := checked (by decide +kernel)
private theorem s257x20_21 : Sum (candidate 257) 3841 53 9449 := checked (by decide +kernel)
private theorem s257x19_21 : Sum (candidate 257) 3649 245 51257 := join (a:=3649) (n:=192) (m:=53) (z:=41808) (w:=9449) s257x19_20 s257x20_21
private theorem s257x18_21 : Sum (candidate 257) 3457 437 89252 := join (a:=3457) (n:=192) (m:=245) (z:=37995) (w:=51257) s257x18_19 s257x19_21
private theorem s257x15_21 : Sum (candidate 257) 2881 1013 51906 := join (a:=2881) (n:=576) (m:=437) (z:=(-37346)) (w:=89252) s257x15_18 s257x18_21
private theorem s257x10_21 : Sum (candidate 257) 1921 1973 75476 := join (a:=1921) (n:=960) (m:=1013) (z:=23570) (w:=51906) s257x10_15 s257x15_21
private theorem s257x0_21 : Sum (candidate 257) 1 3893 44868 := join (a:=1) (n:=1920) (m:=1973) (z:=(-30608)) (w:=75476) s257x0_10 s257x10_21
private theorem p257x0_1 : Sum (page 257) 0 32 3584528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x1_2 : Sum (page 257) 32 32 (-2888563) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x2_3 : Sum (page 257) 64 32 (-3691037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x1_3 : Sum (page 257) 32 64 (-6579600) := join (a:=32) (n:=32) (m:=32) (z:=(-2888563)) (w:=(-3691037)) p257x1_2 p257x2_3
private theorem p257x0_3 : Sum (page 257) 0 96 (-2995072) := join (a:=0) (n:=32) (m:=64) (z:=3584528) (w:=(-6579600)) p257x0_1 p257x1_3
private theorem p257x3_4 : Sum (page 257) 96 32 2617957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x4_5 : Sum (page 257) 128 32 388963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x3_5 : Sum (page 257) 96 64 3006920 := join (a:=96) (n:=32) (m:=32) (z:=2617957) (w:=388963) p257x3_4 p257x4_5
private theorem p257x5_6 : Sum (page 257) 160 32 126052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x6_7 : Sum (page 257) 192 32 (-1705258) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x5_7 : Sum (page 257) 160 64 (-1579206) := join (a:=160) (n:=32) (m:=32) (z:=126052) (w:=(-1705258)) p257x5_6 p257x6_7
private theorem p257x3_7 : Sum (page 257) 96 128 1427714 := join (a:=96) (n:=64) (m:=64) (z:=3006920) (w:=(-1579206)) p257x3_5 p257x5_7
private theorem p257x0_7 : Sum (page 257) 0 224 (-1567358) := join (a:=0) (n:=96) (m:=128) (z:=(-2995072)) (w:=1427714) p257x0_3 p257x3_7
private theorem p257x7_8 : Sum (page 257) 224 32 1882284 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x8_9 : Sum (page 257) 256 32 1527632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x7_9 : Sum (page 257) 224 64 3409916 := join (a:=224) (n:=32) (m:=32) (z:=1882284) (w:=1527632) p257x7_8 p257x8_9
private theorem p257x9_10 : Sum (page 257) 288 32 (-2711884) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x10_11 : Sum (page 257) 320 32 (-874750) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x9_11 : Sum (page 257) 288 64 (-3586634) := join (a:=288) (n:=32) (m:=32) (z:=(-2711884)) (w:=(-874750)) p257x9_10 p257x10_11
private theorem p257x7_11 : Sum (page 257) 224 128 (-176718) := join (a:=224) (n:=64) (m:=64) (z:=3409916) (w:=(-3586634)) p257x7_9 p257x9_11
private theorem p257x11_12 : Sum (page 257) 352 32 1629884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x12_13 : Sum (page 257) 384 32 1245960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x11_13 : Sum (page 257) 352 64 2875844 := join (a:=352) (n:=32) (m:=32) (z:=1629884) (w:=1245960) p257x11_12 p257x12_13
private theorem p257x13_14 : Sum (page 257) 416 32 (-38747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x14_15 : Sum (page 257) 448 32 (-866540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x13_15 : Sum (page 257) 416 64 (-905287) := join (a:=416) (n:=32) (m:=32) (z:=(-38747)) (w:=(-866540)) p257x13_14 p257x14_15
private theorem p257x11_15 : Sum (page 257) 352 128 1970557 := join (a:=352) (n:=64) (m:=64) (z:=2875844) (w:=(-905287)) p257x11_13 p257x13_15
private theorem p257x7_15 : Sum (page 257) 224 256 1793839 := join (a:=224) (n:=128) (m:=128) (z:=(-176718)) (w:=1970557) p257x7_11 p257x11_15
private theorem p257x0_15 : Sum (page 257) 0 480 226481 := join (a:=0) (n:=224) (m:=256) (z:=(-1567358)) (w:=1793839) p257x0_7 p257x7_15
private theorem p257x15_16 : Sum (page 257) 480 32 (-1103854) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x16_17 : Sum (page 257) 512 32 943479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x15_17 : Sum (page 257) 480 64 (-160375) := join (a:=480) (n:=32) (m:=32) (z:=(-1103854)) (w:=943479) p257x15_16 p257x16_17
private theorem p257x17_18 : Sum (page 257) 544 32 (-1131511) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x18_19 : Sum (page 257) 576 32 (-22327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x17_19 : Sum (page 257) 544 64 (-1153838) := join (a:=544) (n:=32) (m:=32) (z:=(-1131511)) (w:=(-22327)) p257x17_18 p257x18_19
private theorem p257x15_19 : Sum (page 257) 480 128 (-1314213) := join (a:=480) (n:=64) (m:=64) (z:=(-160375)) (w:=(-1153838)) p257x15_17 p257x17_19
private theorem p257x19_20 : Sum (page 257) 608 32 1890748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x20_21 : Sum (page 257) 640 32 165226 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x19_21 : Sum (page 257) 608 64 2055974 := join (a:=608) (n:=32) (m:=32) (z:=1890748) (w:=165226) p257x19_20 p257x20_21
private theorem p257x21_22 : Sum (page 257) 672 32 (-235845) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x22_23 : Sum (page 257) 704 32 (-127241) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x21_23 : Sum (page 257) 672 64 (-363086) := join (a:=672) (n:=32) (m:=32) (z:=(-235845)) (w:=(-127241)) p257x21_22 p257x22_23
private theorem p257x19_23 : Sum (page 257) 608 128 1692888 := join (a:=608) (n:=64) (m:=64) (z:=2055974) (w:=(-363086)) p257x19_21 p257x21_23
private theorem p257x15_23 : Sum (page 257) 480 256 378675 := join (a:=480) (n:=128) (m:=128) (z:=(-1314213)) (w:=1692888) p257x15_19 p257x19_23
private theorem p257x23_24 : Sum (page 257) 736 32 (-388294) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x24_25 : Sum (page 257) 768 32 (-551069) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x23_25 : Sum (page 257) 736 64 (-939363) := join (a:=736) (n:=32) (m:=32) (z:=(-388294)) (w:=(-551069)) p257x23_24 p257x24_25
private theorem p257x25_26 : Sum (page 257) 800 32 (-395515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x26_27 : Sum (page 257) 832 32 217543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x25_27 : Sum (page 257) 800 64 (-177972) := join (a:=800) (n:=32) (m:=32) (z:=(-395515)) (w:=217543) p257x25_26 p257x26_27
private theorem p257x23_27 : Sum (page 257) 736 128 (-1117335) := join (a:=736) (n:=64) (m:=64) (z:=(-939363)) (w:=(-177972)) p257x23_25 p257x25_27
private theorem p257x27_28 : Sum (page 257) 864 32 (-330389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x28_29 : Sum (page 257) 896 32 246410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x27_29 : Sum (page 257) 864 64 (-83979) := join (a:=864) (n:=32) (m:=32) (z:=(-330389)) (w:=246410) p257x27_28 p257x28_29
private theorem p257x29_30 : Sum (page 257) 928 32 1138462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x30_31 : Sum (page 257) 960 16 300433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p257x29_31 : Sum (page 257) 928 48 1438895 := join (a:=928) (n:=32) (m:=16) (z:=1138462) (w:=300433) p257x29_30 p257x30_31
private theorem p257x27_31 : Sum (page 257) 864 112 1354916 := join (a:=864) (n:=64) (m:=48) (z:=(-83979)) (w:=1438895) p257x27_29 p257x29_31
private theorem p257x23_31 : Sum (page 257) 736 240 237581 := join (a:=736) (n:=128) (m:=112) (z:=(-1117335)) (w:=1354916) p257x23_27 p257x27_31
private theorem p257x15_31 : Sum (page 257) 480 496 616256 := join (a:=480) (n:=256) (m:=240) (z:=378675) (w:=237581) p257x15_23 p257x23_31
private theorem p257x0_31 : Sum (page 257) 0 976 842737 := join (a:=0) (n:=480) (m:=496) (z:=226481) (w:=616256) p257x0_15 p257x15_31
private theorem r257 : Mixed 257 258 := rect_one (certify (K:=3893) (blocks:=976) (s:=44868) (t:=842737) (by decide +kernel) s257x0_21 p257x0_31 (by decide +kernel))
private theorem g257 : Mixed 258 263 := from_sparse (skip_interval (n:=5) (w:=0x2048100e02) (by decide +kernel))
private theorem s263x0_1 : Sum (candidate 263) 1 192 (-1059) := checked (by decide +kernel)
private theorem s263x1_2 : Sum (candidate 263) 193 192 13048 := checked (by decide +kernel)
private theorem s263x0_2 : Sum (candidate 263) 1 384 11989 := join (a:=1) (n:=192) (m:=192) (z:=(-1059)) (w:=13048) s263x0_1 s263x1_2
private theorem s263x2_3 : Sum (candidate 263) 385 192 (-24384) := checked (by decide +kernel)
private theorem s263x3_4 : Sum (candidate 263) 577 192 (-9232) := checked (by decide +kernel)
private theorem s263x4_5 : Sum (candidate 263) 769 192 33247 := checked (by decide +kernel)
private theorem s263x3_5 : Sum (candidate 263) 577 384 24015 := join (a:=577) (n:=192) (m:=192) (z:=(-9232)) (w:=33247) s263x3_4 s263x4_5
private theorem s263x2_5 : Sum (candidate 263) 385 576 (-369) := join (a:=385) (n:=192) (m:=384) (z:=(-24384)) (w:=24015) s263x2_3 s263x3_5
private theorem s263x0_5 : Sum (candidate 263) 1 960 11620 := join (a:=1) (n:=384) (m:=576) (z:=11989) (w:=(-369)) s263x0_2 s263x2_5
private theorem s263x5_6 : Sum (candidate 263) 961 192 (-15487) := checked (by decide +kernel)
private theorem s263x6_7 : Sum (candidate 263) 1153 192 (-17071) := checked (by decide +kernel)
private theorem s263x5_7 : Sum (candidate 263) 961 384 (-32558) := join (a:=961) (n:=192) (m:=192) (z:=(-15487)) (w:=(-17071)) s263x5_6 s263x6_7
private theorem s263x7_8 : Sum (candidate 263) 1345 192 36317 := checked (by decide +kernel)
private theorem s263x8_9 : Sum (candidate 263) 1537 192 7880 := checked (by decide +kernel)
private theorem s263x9_10 : Sum (candidate 263) 1729 192 (-65372) := checked (by decide +kernel)
private theorem s263x8_10 : Sum (candidate 263) 1537 384 (-57492) := join (a:=1537) (n:=192) (m:=192) (z:=7880) (w:=(-65372)) s263x8_9 s263x9_10
private theorem s263x7_10 : Sum (candidate 263) 1345 576 (-21175) := join (a:=1345) (n:=192) (m:=384) (z:=36317) (w:=(-57492)) s263x7_8 s263x8_10
private theorem s263x5_10 : Sum (candidate 263) 961 960 (-53733) := join (a:=961) (n:=384) (m:=576) (z:=(-32558)) (w:=(-21175)) s263x5_7 s263x7_10
private theorem s263x0_10 : Sum (candidate 263) 1 1920 (-42113) := join (a:=1) (n:=960) (m:=960) (z:=11620) (w:=(-53733)) s263x0_5 s263x5_10
private theorem s263x10_11 : Sum (candidate 263) 1921 192 13761 := checked (by decide +kernel)
private theorem s263x11_12 : Sum (candidate 263) 2113 192 49794 := checked (by decide +kernel)
private theorem s263x10_12 : Sum (candidate 263) 1921 384 63555 := join (a:=1921) (n:=192) (m:=192) (z:=13761) (w:=49794) s263x10_11 s263x11_12
private theorem s263x12_13 : Sum (candidate 263) 2305 192 6426 := checked (by decide +kernel)
private theorem s263x13_14 : Sum (candidate 263) 2497 192 (-24245) := checked (by decide +kernel)
private theorem s263x14_15 : Sum (candidate 263) 2689 192 (-14813) := checked (by decide +kernel)
private theorem s263x13_15 : Sum (candidate 263) 2497 384 (-39058) := join (a:=2497) (n:=192) (m:=192) (z:=(-24245)) (w:=(-14813)) s263x13_14 s263x14_15
private theorem s263x12_15 : Sum (candidate 263) 2305 576 (-32632) := join (a:=2305) (n:=192) (m:=384) (z:=6426) (w:=(-39058)) s263x12_13 s263x13_15
private theorem s263x10_15 : Sum (candidate 263) 1921 960 30923 := join (a:=1921) (n:=384) (m:=576) (z:=63555) (w:=(-32632)) s263x10_12 s263x12_15
private theorem s263x15_16 : Sum (candidate 263) 2881 192 (-19781) := checked (by decide +kernel)
private theorem s263x16_17 : Sum (candidate 263) 3073 192 (-15008) := checked (by decide +kernel)
private theorem s263x15_17 : Sum (candidate 263) 2881 384 (-34789) := join (a:=2881) (n:=192) (m:=192) (z:=(-19781)) (w:=(-15008)) s263x15_16 s263x16_17
private theorem s263x17_18 : Sum (candidate 263) 3265 192 9204 := checked (by decide +kernel)
private theorem s263x18_19 : Sum (candidate 263) 3457 192 57989 := checked (by decide +kernel)
private theorem s263x19_20 : Sum (candidate 263) 3649 156 22774 := checked (by decide +kernel)
private theorem s263x18_20 : Sum (candidate 263) 3457 348 80763 := join (a:=3457) (n:=192) (m:=156) (z:=57989) (w:=22774) s263x18_19 s263x19_20
private theorem s263x17_20 : Sum (candidate 263) 3265 540 89967 := join (a:=3265) (n:=192) (m:=348) (z:=9204) (w:=80763) s263x17_18 s263x18_20
private theorem s263x15_20 : Sum (candidate 263) 2881 924 55178 := join (a:=2881) (n:=384) (m:=540) (z:=(-34789)) (w:=89967) s263x15_17 s263x17_20
private theorem s263x10_20 : Sum (candidate 263) 1921 1884 86101 := join (a:=1921) (n:=960) (m:=924) (z:=30923) (w:=55178) s263x10_15 s263x15_20
private theorem s263x0_20 : Sum (candidate 263) 1 3804 43988 := join (a:=1) (n:=1920) (m:=1884) (z:=(-42113)) (w:=86101) s263x0_10 s263x10_20
private theorem p263x0_1 : Sum (page 263) 0 32 3502800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x1_2 : Sum (page 263) 32 32 (-2822690) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x2_3 : Sum (page 263) 64 32 (-3606810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x1_3 : Sum (page 263) 32 64 (-6429500) := join (a:=32) (n:=32) (m:=32) (z:=(-2822690)) (w:=(-3606810)) p263x1_2 p263x2_3
private theorem p263x0_3 : Sum (page 263) 0 96 (-2926700) := join (a:=0) (n:=32) (m:=64) (z:=3502800) (w:=(-6429500)) p263x0_1 p263x1_3
private theorem p263x3_4 : Sum (page 263) 96 32 2558158 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x4_5 : Sum (page 263) 128 32 380100 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x3_5 : Sum (page 263) 96 64 2938258 := join (a:=96) (n:=32) (m:=32) (z:=2558158) (w:=380100) p263x3_4 p263x4_5
private theorem p263x5_6 : Sum (page 263) 160 32 123248 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x6_7 : Sum (page 263) 192 32 (-1666335) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x5_7 : Sum (page 263) 160 64 (-1543087) := join (a:=160) (n:=32) (m:=32) (z:=123248) (w:=(-1666335)) p263x5_6 p263x6_7
private theorem p263x3_7 : Sum (page 263) 96 128 1395171 := join (a:=96) (n:=64) (m:=64) (z:=2938258) (w:=(-1543087)) p263x3_5 p263x5_7
private theorem p263x0_7 : Sum (page 263) 0 224 (-1531529) := join (a:=0) (n:=96) (m:=128) (z:=(-2926700)) (w:=1395171) p263x0_3 p263x3_7
private theorem p263x7_8 : Sum (page 263) 224 32 1839364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x8_9 : Sum (page 263) 256 32 1492793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x7_9 : Sum (page 263) 224 64 3332157 := join (a:=224) (n:=32) (m:=32) (z:=1839364) (w:=1492793) p263x7_8 p263x8_9
private theorem p263x9_10 : Sum (page 263) 288 32 (-2650053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x10_11 : Sum (page 263) 320 32 (-854774) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x9_11 : Sum (page 263) 288 64 (-3504827) := join (a:=288) (n:=32) (m:=32) (z:=(-2650053)) (w:=(-854774)) p263x9_10 p263x10_11
private theorem p263x7_11 : Sum (page 263) 224 128 (-172670) := join (a:=224) (n:=64) (m:=64) (z:=3332157) (w:=(-3504827)) p263x7_9 p263x9_11
private theorem p263x11_12 : Sum (page 263) 352 32 1592721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x12_13 : Sum (page 263) 384 32 1217487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x11_13 : Sum (page 263) 352 64 2810208 := join (a:=352) (n:=32) (m:=32) (z:=1592721) (w:=1217487) p263x11_12 p263x12_13
private theorem p263x13_14 : Sum (page 263) 416 32 (-37830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x14_15 : Sum (page 263) 448 32 (-846816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x13_15 : Sum (page 263) 416 64 (-884646) := join (a:=416) (n:=32) (m:=32) (z:=(-37830)) (w:=(-846816)) p263x13_14 p263x14_15
private theorem p263x11_15 : Sum (page 263) 352 128 1925562 := join (a:=352) (n:=64) (m:=64) (z:=2810208) (w:=(-884646)) p263x11_13 p263x13_15
private theorem p263x7_15 : Sum (page 263) 224 256 1752892 := join (a:=224) (n:=128) (m:=128) (z:=(-172670)) (w:=1925562) p263x7_11 p263x11_15
private theorem p263x0_15 : Sum (page 263) 0 480 221363 := join (a:=0) (n:=224) (m:=256) (z:=(-1531529)) (w:=1752892) p263x0_7 p263x7_15
private theorem p263x15_16 : Sum (page 263) 480 32 (-1078614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x16_17 : Sum (page 263) 512 32 921918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x15_17 : Sum (page 263) 480 64 (-156696) := join (a:=480) (n:=32) (m:=32) (z:=(-1078614)) (w:=921918) p263x15_16 p263x16_17
private theorem p263x17_18 : Sum (page 263) 544 32 (-1105684) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x18_19 : Sum (page 263) 576 32 (-21805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x17_19 : Sum (page 263) 544 64 (-1127489) := join (a:=544) (n:=32) (m:=32) (z:=(-1105684)) (w:=(-21805)) p263x17_18 p263x18_19
private theorem p263x15_19 : Sum (page 263) 480 128 (-1284185) := join (a:=480) (n:=64) (m:=64) (z:=(-156696)) (w:=(-1127489)) p263x15_17 p263x17_19
private theorem p263x19_20 : Sum (page 263) 608 32 1847642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x20_21 : Sum (page 263) 640 32 161440 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x19_21 : Sum (page 263) 608 64 2009082 := join (a:=608) (n:=32) (m:=32) (z:=1847642) (w:=161440) p263x19_20 p263x20_21
private theorem p263x21_22 : Sum (page 263) 672 32 (-230478) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x22_23 : Sum (page 263) 704 32 (-124354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x21_23 : Sum (page 263) 672 64 (-354832) := join (a:=672) (n:=32) (m:=32) (z:=(-230478)) (w:=(-124354)) p263x21_22 p263x22_23
private theorem p263x19_23 : Sum (page 263) 608 128 1654250 := join (a:=608) (n:=64) (m:=64) (z:=2009082) (w:=(-354832)) p263x19_21 p263x21_23
private theorem p263x15_23 : Sum (page 263) 480 256 370065 := join (a:=480) (n:=128) (m:=128) (z:=(-1284185)) (w:=1654250) p263x15_19 p263x19_23
private theorem p263x23_24 : Sum (page 263) 736 32 (-379492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x24_25 : Sum (page 263) 768 32 (-538526) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x23_25 : Sum (page 263) 736 64 (-918018) := join (a:=736) (n:=32) (m:=32) (z:=(-379492)) (w:=(-538526)) p263x23_24 p263x24_25
private theorem p263x25_26 : Sum (page 263) 800 32 (-386505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x26_27 : Sum (page 263) 832 32 212473 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x25_27 : Sum (page 263) 800 64 (-174032) := join (a:=800) (n:=32) (m:=32) (z:=(-386505)) (w:=212473) p263x25_26 p263x26_27
private theorem p263x23_27 : Sum (page 263) 736 128 (-1092050) := join (a:=736) (n:=64) (m:=64) (z:=(-918018)) (w:=(-174032)) p263x23_25 p263x25_27
private theorem p263x27_28 : Sum (page 263) 864 32 (-322886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x28_29 : Sum (page 263) 896 32 240758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x27_29 : Sum (page 263) 864 64 (-82128) := join (a:=864) (n:=32) (m:=32) (z:=(-322886)) (w:=240758) p263x27_28 p263x28_29
private theorem p263x29_30 : Sum (page 263) 928 32 1112439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x30_31 : Sum (page 263) 960 16 293636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p263x29_31 : Sum (page 263) 928 48 1406075 := join (a:=928) (n:=32) (m:=16) (z:=1112439) (w:=293636) p263x29_30 p263x30_31
private theorem p263x27_31 : Sum (page 263) 864 112 1323947 := join (a:=864) (n:=64) (m:=48) (z:=(-82128)) (w:=1406075) p263x27_29 p263x29_31
private theorem p263x23_31 : Sum (page 263) 736 240 231897 := join (a:=736) (n:=128) (m:=112) (z:=(-1092050)) (w:=1323947) p263x23_27 p263x27_31
private theorem p263x15_31 : Sum (page 263) 480 496 601962 := join (a:=480) (n:=256) (m:=240) (z:=370065) (w:=231897) p263x15_23 p263x23_31
private theorem p263x0_31 : Sum (page 263) 0 976 823325 := join (a:=0) (n:=480) (m:=496) (z:=221363) (w:=601962) p263x0_15 p263x15_31
private theorem r263 : Mixed 263 264 := rect_one (certify (K:=3804) (blocks:=976) (s:=43988) (t:=823325) (by decide +kernel) s263x0_20 p263x0_31 (by decide +kernel))
private theorem g263 : Mixed 264 269 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s269x0_1 : Sum (candidate 269) 1 192 (-2802) := checked (by decide +kernel)
private theorem s269x1_2 : Sum (candidate 269) 193 192 17362 := checked (by decide +kernel)
private theorem s269x0_2 : Sum (candidate 269) 1 384 14560 := join (a:=1) (n:=192) (m:=192) (z:=(-2802)) (w:=17362) s269x0_1 s269x1_2
private theorem s269x2_3 : Sum (candidate 269) 385 192 (-15345) := checked (by decide +kernel)
private theorem s269x3_4 : Sum (candidate 269) 577 192 (-26245) := checked (by decide +kernel)
private theorem s269x4_5 : Sum (candidate 269) 769 192 40816 := checked (by decide +kernel)
private theorem s269x3_5 : Sum (candidate 269) 577 384 14571 := join (a:=577) (n:=192) (m:=192) (z:=(-26245)) (w:=40816) s269x3_4 s269x4_5
private theorem s269x2_5 : Sum (candidate 269) 385 576 (-774) := join (a:=385) (n:=192) (m:=384) (z:=(-15345)) (w:=14571) s269x2_3 s269x3_5
private theorem s269x0_5 : Sum (candidate 269) 1 960 13786 := join (a:=1) (n:=384) (m:=576) (z:=14560) (w:=(-774)) s269x0_2 s269x2_5
private theorem s269x5_6 : Sum (candidate 269) 961 192 (-33403) := checked (by decide +kernel)
private theorem s269x6_7 : Sum (candidate 269) 1153 192 2975 := checked (by decide +kernel)
private theorem s269x5_7 : Sum (candidate 269) 961 384 (-30428) := join (a:=961) (n:=192) (m:=192) (z:=(-33403)) (w:=2975) s269x5_6 s269x6_7
private theorem s269x7_8 : Sum (candidate 269) 1345 192 42130 := checked (by decide +kernel)
private theorem s269x8_9 : Sum (candidate 269) 1537 192 (-16357) := checked (by decide +kernel)
private theorem s269x9_10 : Sum (candidate 269) 1729 192 (-60550) := checked (by decide +kernel)
private theorem s269x8_10 : Sum (candidate 269) 1537 384 (-76907) := join (a:=1537) (n:=192) (m:=192) (z:=(-16357)) (w:=(-60550)) s269x8_9 s269x9_10
private theorem s269x7_10 : Sum (candidate 269) 1345 576 (-34777) := join (a:=1345) (n:=192) (m:=384) (z:=42130) (w:=(-76907)) s269x7_8 s269x8_10
private theorem s269x5_10 : Sum (candidate 269) 961 960 (-65205) := join (a:=961) (n:=384) (m:=576) (z:=(-30428)) (w:=(-34777)) s269x5_7 s269x7_10
private theorem s269x0_10 : Sum (candidate 269) 1 1920 (-51419) := join (a:=1) (n:=960) (m:=960) (z:=13786) (w:=(-65205)) s269x0_5 s269x5_10
private theorem s269x10_11 : Sum (candidate 269) 1921 192 45641 := checked (by decide +kernel)
private theorem s269x11_12 : Sum (candidate 269) 2113 192 34822 := checked (by decide +kernel)
private theorem s269x10_12 : Sum (candidate 269) 1921 384 80463 := join (a:=1921) (n:=192) (m:=192) (z:=45641) (w:=34822) s269x10_11 s269x11_12
private theorem s269x12_13 : Sum (candidate 269) 2305 192 (-19105) := checked (by decide +kernel)
private theorem s269x13_14 : Sum (candidate 269) 2497 192 (-14723) := checked (by decide +kernel)
private theorem s269x14_15 : Sum (candidate 269) 2689 192 (-13511) := checked (by decide +kernel)
private theorem s269x13_15 : Sum (candidate 269) 2497 384 (-28234) := join (a:=2497) (n:=192) (m:=192) (z:=(-14723)) (w:=(-13511)) s269x13_14 s269x14_15
private theorem s269x12_15 : Sum (candidate 269) 2305 576 (-47339) := join (a:=2305) (n:=192) (m:=384) (z:=(-19105)) (w:=(-28234)) s269x12_13 s269x13_15
private theorem s269x10_15 : Sum (candidate 269) 1921 960 33124 := join (a:=1921) (n:=384) (m:=576) (z:=80463) (w:=(-47339)) s269x10_12 s269x12_15
private theorem s269x15_16 : Sum (candidate 269) 2881 192 (-15893) := checked (by decide +kernel)
private theorem s269x16_17 : Sum (candidate 269) 3073 192 (-8580) := checked (by decide +kernel)
private theorem s269x15_17 : Sum (candidate 269) 2881 384 (-24473) := join (a:=2881) (n:=192) (m:=192) (z:=(-15893)) (w:=(-8580)) s269x15_16 s269x16_17
private theorem s269x17_18 : Sum (candidate 269) 3265 192 26137 := checked (by decide +kernel)
private theorem s269x18_19 : Sum (candidate 269) 3457 192 47328 := checked (by decide +kernel)
private theorem s269x19_20 : Sum (candidate 269) 3649 71 12216 := checked (by decide +kernel)
private theorem s269x18_20 : Sum (candidate 269) 3457 263 59544 := join (a:=3457) (n:=192) (m:=71) (z:=47328) (w:=12216) s269x18_19 s269x19_20
private theorem s269x17_20 : Sum (candidate 269) 3265 455 85681 := join (a:=3265) (n:=192) (m:=263) (z:=26137) (w:=59544) s269x17_18 s269x18_20
private theorem s269x15_20 : Sum (candidate 269) 2881 839 61208 := join (a:=2881) (n:=384) (m:=455) (z:=(-24473)) (w:=85681) s269x15_17 s269x17_20
private theorem s269x10_20 : Sum (candidate 269) 1921 1799 94332 := join (a:=1921) (n:=960) (m:=839) (z:=33124) (w:=61208) s269x10_15 s269x15_20
private theorem s269x0_20 : Sum (candidate 269) 1 3719 42913 := join (a:=1) (n:=1920) (m:=1799) (z:=(-51419)) (w:=94332) s269x0_10 s269x10_20
private theorem p269x0_1 : Sum (page 269) 0 32 3424646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x1_2 : Sum (page 269) 32 32 (-2759737) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x2_3 : Sum (page 269) 64 32 (-3526363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x1_3 : Sum (page 269) 32 64 (-6286100) := join (a:=32) (n:=32) (m:=32) (z:=(-2759737)) (w:=(-3526363)) p269x1_2 p269x2_3
private theorem p269x0_3 : Sum (page 269) 0 96 (-2861454) := join (a:=0) (n:=32) (m:=64) (z:=3424646) (w:=(-6286100)) p269x0_1 p269x1_3
private theorem p269x3_4 : Sum (page 269) 96 32 2501098 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x4_5 : Sum (page 269) 128 32 371640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x3_5 : Sum (page 269) 96 64 2872738 := join (a:=96) (n:=32) (m:=32) (z:=2501098) (w:=371640) p269x3_4 p269x4_5
private theorem p269x5_6 : Sum (page 269) 160 32 120455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x6_7 : Sum (page 269) 192 32 (-1629169) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x5_7 : Sum (page 269) 160 64 (-1508714) := join (a:=160) (n:=32) (m:=32) (z:=120455) (w:=(-1629169)) p269x5_6 p269x6_7
private theorem p269x3_7 : Sum (page 269) 96 128 1364024 := join (a:=96) (n:=64) (m:=64) (z:=2872738) (w:=(-1508714)) p269x3_5 p269x5_7
private theorem p269x0_7 : Sum (page 269) 0 224 (-1497430) := join (a:=0) (n:=96) (m:=128) (z:=(-2861454)) (w:=1364024) p269x0_3 p269x3_7
private theorem p269x7_8 : Sum (page 269) 224 32 1798315 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x8_9 : Sum (page 269) 256 32 1459468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x7_9 : Sum (page 269) 224 64 3257783 := join (a:=224) (n:=32) (m:=32) (z:=1798315) (w:=1459468) p269x7_8 p269x8_9
private theorem p269x9_10 : Sum (page 269) 288 32 (-2590890) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x10_11 : Sum (page 269) 320 32 (-835751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x9_11 : Sum (page 269) 288 64 (-3426641) := join (a:=288) (n:=32) (m:=32) (z:=(-2590890)) (w:=(-835751)) p269x9_10 p269x10_11
private theorem p269x7_11 : Sum (page 269) 224 128 (-168858) := join (a:=224) (n:=64) (m:=64) (z:=3257783) (w:=(-3426641)) p269x7_9 p269x9_11
private theorem p269x11_12 : Sum (page 269) 352 32 1557195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x12_13 : Sum (page 269) 384 32 1190417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x11_13 : Sum (page 269) 352 64 2747612 := join (a:=352) (n:=32) (m:=32) (z:=1557195) (w:=1190417) p269x11_12 p269x12_13
private theorem p269x13_14 : Sum (page 269) 416 32 (-37109) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x14_15 : Sum (page 269) 448 32 (-827878) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x13_15 : Sum (page 269) 416 64 (-864987) := join (a:=416) (n:=32) (m:=32) (z:=(-37109)) (w:=(-827878)) p269x13_14 p269x14_15
private theorem p269x11_15 : Sum (page 269) 352 128 1882625 := join (a:=352) (n:=64) (m:=64) (z:=2747612) (w:=(-864987)) p269x11_13 p269x13_15
private theorem p269x7_15 : Sum (page 269) 224 256 1713767 := join (a:=224) (n:=128) (m:=128) (z:=(-168858)) (w:=1882625) p269x7_11 p269x11_15
private theorem p269x0_15 : Sum (page 269) 0 480 216337 := join (a:=0) (n:=224) (m:=256) (z:=(-1497430)) (w:=1713767) p269x0_7 p269x7_15
private theorem p269x15_16 : Sum (page 269) 480 32 (-1054593) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x16_17 : Sum (page 269) 512 32 901449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x15_17 : Sum (page 269) 480 64 (-153144) := join (a:=480) (n:=32) (m:=32) (z:=(-1054593)) (w:=901449) p269x15_16 p269x16_17
private theorem p269x17_18 : Sum (page 269) 544 32 (-1081008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x18_19 : Sum (page 269) 576 32 (-21363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x17_19 : Sum (page 269) 544 64 (-1102371) := join (a:=544) (n:=32) (m:=32) (z:=(-1081008)) (w:=(-21363)) p269x17_18 p269x18_19
private theorem p269x15_19 : Sum (page 269) 480 128 (-1255515) := join (a:=480) (n:=64) (m:=64) (z:=(-153144)) (w:=(-1102371)) p269x15_17 p269x17_19
private theorem p269x19_20 : Sum (page 269) 608 32 1806433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x20_21 : Sum (page 269) 640 32 157751 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x19_21 : Sum (page 269) 608 64 1964184 := join (a:=608) (n:=32) (m:=32) (z:=1806433) (w:=157751) p269x19_20 p269x20_21
private theorem p269x21_22 : Sum (page 269) 672 32 (-225302) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x22_23 : Sum (page 269) 704 32 (-121509) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x21_23 : Sum (page 269) 672 64 (-346811) := join (a:=672) (n:=32) (m:=32) (z:=(-225302)) (w:=(-121509)) p269x21_22 p269x22_23
private theorem p269x19_23 : Sum (page 269) 608 128 1617373 := join (a:=608) (n:=64) (m:=64) (z:=1964184) (w:=(-346811)) p269x19_21 p269x21_23
private theorem p269x15_23 : Sum (page 269) 480 256 361858 := join (a:=480) (n:=128) (m:=128) (z:=(-1255515)) (w:=1617373) p269x15_19 p269x19_23
private theorem p269x23_24 : Sum (page 269) 736 32 (-371000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x24_25 : Sum (page 269) 768 32 (-526520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x23_25 : Sum (page 269) 736 64 (-897520) := join (a:=736) (n:=32) (m:=32) (z:=(-371000)) (w:=(-526520)) p269x23_24 p269x24_25
private theorem p269x25_26 : Sum (page 269) 800 32 (-377882) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x26_27 : Sum (page 269) 832 32 207813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x25_27 : Sum (page 269) 800 64 (-170069) := join (a:=800) (n:=32) (m:=32) (z:=(-377882)) (w:=207813) p269x25_26 p269x26_27
private theorem p269x23_27 : Sum (page 269) 736 128 (-1067589) := join (a:=736) (n:=64) (m:=64) (z:=(-897520)) (w:=(-170069)) p269x23_25 p269x25_27
private theorem p269x27_28 : Sum (page 269) 864 32 (-315602) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x28_29 : Sum (page 269) 896 32 235344 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x27_29 : Sum (page 269) 864 64 (-80258) := join (a:=864) (n:=32) (m:=32) (z:=(-315602)) (w:=235344) p269x27_28 p269x28_29
private theorem p269x29_30 : Sum (page 269) 928 32 1087625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x30_31 : Sum (page 269) 960 16 287047 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p269x29_31 : Sum (page 269) 928 48 1374672 := join (a:=928) (n:=32) (m:=16) (z:=1087625) (w:=287047) p269x29_30 p269x30_31
private theorem p269x27_31 : Sum (page 269) 864 112 1294414 := join (a:=864) (n:=64) (m:=48) (z:=(-80258)) (w:=1374672) p269x27_29 p269x29_31
private theorem p269x23_31 : Sum (page 269) 736 240 226825 := join (a:=736) (n:=128) (m:=112) (z:=(-1067589)) (w:=1294414) p269x23_27 p269x27_31
private theorem p269x15_31 : Sum (page 269) 480 496 588683 := join (a:=480) (n:=256) (m:=240) (z:=361858) (w:=226825) p269x15_23 p269x23_31
private theorem p269x0_31 : Sum (page 269) 0 976 805020 := join (a:=0) (n:=480) (m:=496) (z:=216337) (w:=588683) p269x0_15 p269x15_31
private theorem r269 : Mixed 269 270 := rect_one (certify (K:=3719) (blocks:=976) (s:=42913) (t:=805020) (by decide +kernel) s269x0_20 p269x0_31 (by decide +kernel))
private theorem g269 : Mixed 270 271 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s271x0_1 : Sum (candidate 271) 1 192 (-3749) := checked (by decide +kernel)
private theorem s271x1_2 : Sum (candidate 271) 193 192 19246 := checked (by decide +kernel)
private theorem s271x0_2 : Sum (candidate 271) 1 384 15497 := join (a:=1) (n:=192) (m:=192) (z:=(-3749)) (w:=19246) s271x0_1 s271x1_2
private theorem s271x2_3 : Sum (candidate 271) 385 192 (-13455) := checked (by decide +kernel)
private theorem s271x3_4 : Sum (candidate 271) 577 192 (-30783) := checked (by decide +kernel)
private theorem s271x4_5 : Sum (candidate 271) 769 192 42251 := checked (by decide +kernel)
private theorem s271x3_5 : Sum (candidate 271) 577 384 11468 := join (a:=577) (n:=192) (m:=192) (z:=(-30783)) (w:=42251) s271x3_4 s271x4_5
private theorem s271x2_5 : Sum (candidate 271) 385 576 (-1987) := join (a:=385) (n:=192) (m:=384) (z:=(-13455)) (w:=11468) s271x2_3 s271x3_5
private theorem s271x0_5 : Sum (candidate 271) 1 960 13510 := join (a:=1) (n:=384) (m:=576) (z:=15497) (w:=(-1987)) s271x0_2 s271x2_5
private theorem s271x5_6 : Sum (candidate 271) 961 192 (-38441) := checked (by decide +kernel)
private theorem s271x6_7 : Sum (candidate 271) 1153 192 9070 := checked (by decide +kernel)
private theorem s271x5_7 : Sum (candidate 271) 961 384 (-29371) := join (a:=961) (n:=192) (m:=192) (z:=(-38441)) (w:=9070) s271x5_6 s271x6_7
private theorem s271x7_8 : Sum (candidate 271) 1345 192 44041 := checked (by decide +kernel)
private theorem s271x8_9 : Sum (candidate 271) 1537 192 (-24610) := checked (by decide +kernel)
private theorem s271x9_10 : Sum (candidate 271) 1729 192 (-57486) := checked (by decide +kernel)
private theorem s271x8_10 : Sum (candidate 271) 1537 384 (-82096) := join (a:=1537) (n:=192) (m:=192) (z:=(-24610)) (w:=(-57486)) s271x8_9 s271x9_10
private theorem s271x7_10 : Sum (candidate 271) 1345 576 (-38055) := join (a:=1345) (n:=192) (m:=384) (z:=44041) (w:=(-82096)) s271x7_8 s271x8_10
private theorem s271x5_10 : Sum (candidate 271) 961 960 (-67426) := join (a:=961) (n:=384) (m:=576) (z:=(-29371)) (w:=(-38055)) s271x5_7 s271x7_10
private theorem s271x0_10 : Sum (candidate 271) 1 1920 (-53916) := join (a:=1) (n:=960) (m:=960) (z:=13510) (w:=(-67426)) s271x0_5 s271x5_10
private theorem s271x10_11 : Sum (candidate 271) 1921 192 52507 := checked (by decide +kernel)
private theorem s271x11_12 : Sum (candidate 271) 2113 192 32671 := checked (by decide +kernel)
private theorem s271x10_12 : Sum (candidate 271) 1921 384 85178 := join (a:=1921) (n:=192) (m:=192) (z:=52507) (w:=32671) s271x10_11 s271x11_12
private theorem s271x12_13 : Sum (candidate 271) 2305 192 (-23599) := checked (by decide +kernel)
private theorem s271x13_14 : Sum (candidate 271) 2497 192 (-13922) := checked (by decide +kernel)
private theorem s271x14_15 : Sum (candidate 271) 2689 192 (-15991) := checked (by decide +kernel)
private theorem s271x13_15 : Sum (candidate 271) 2497 384 (-29913) := join (a:=2497) (n:=192) (m:=192) (z:=(-13922)) (w:=(-15991)) s271x13_14 s271x14_15
private theorem s271x12_15 : Sum (candidate 271) 2305 576 (-53512) := join (a:=2305) (n:=192) (m:=384) (z:=(-23599)) (w:=(-29913)) s271x12_13 s271x13_15
private theorem s271x10_15 : Sum (candidate 271) 1921 960 31666 := join (a:=1921) (n:=384) (m:=576) (z:=85178) (w:=(-53512)) s271x10_12 s271x12_15
private theorem s271x15_16 : Sum (candidate 271) 2881 192 (-13343) := checked (by decide +kernel)
private theorem s271x16_17 : Sum (candidate 271) 3073 192 (-7164) := checked (by decide +kernel)
private theorem s271x15_17 : Sum (candidate 271) 2881 384 (-20507) := join (a:=2881) (n:=192) (m:=192) (z:=(-13343)) (w:=(-7164)) s271x15_16 s271x16_17
private theorem s271x17_18 : Sum (candidate 271) 3265 192 35400 := checked (by decide +kernel)
private theorem s271x18_19 : Sum (candidate 271) 3457 192 42178 := checked (by decide +kernel)
private theorem s271x19_20 : Sum (candidate 271) 3649 44 7868 := checked (by decide +kernel)
private theorem s271x18_20 : Sum (candidate 271) 3457 236 50046 := join (a:=3457) (n:=192) (m:=44) (z:=42178) (w:=7868) s271x18_19 s271x19_20
private theorem s271x17_20 : Sum (candidate 271) 3265 428 85446 := join (a:=3265) (n:=192) (m:=236) (z:=35400) (w:=50046) s271x17_18 s271x18_20
private theorem s271x15_20 : Sum (candidate 271) 2881 812 64939 := join (a:=2881) (n:=384) (m:=428) (z:=(-20507)) (w:=85446) s271x15_17 s271x17_20
private theorem s271x10_20 : Sum (candidate 271) 1921 1772 96605 := join (a:=1921) (n:=960) (m:=812) (z:=31666) (w:=64939) s271x10_15 s271x15_20
private theorem s271x0_20 : Sum (candidate 271) 1 3692 42689 := join (a:=1) (n:=1920) (m:=1772) (z:=(-53916)) (w:=96605) s271x0_10 s271x10_20
private theorem p271x0_1 : Sum (page 271) 0 32 3399305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x1_2 : Sum (page 271) 32 32 (-2739230) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x2_3 : Sum (page 271) 64 32 (-3500353) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x1_3 : Sum (page 271) 32 64 (-6239583) := join (a:=32) (n:=32) (m:=32) (z:=(-2739230)) (w:=(-3500353)) p271x1_2 p271x2_3
private theorem p271x0_3 : Sum (page 271) 0 96 (-2840278) := join (a:=0) (n:=32) (m:=64) (z:=3399305) (w:=(-6239583)) p271x0_1 p271x1_3
private theorem p271x3_4 : Sum (page 271) 96 32 2482619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x4_5 : Sum (page 271) 128 32 368896 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x3_5 : Sum (page 271) 96 64 2851515 := join (a:=96) (n:=32) (m:=32) (z:=2482619) (w:=368896) p271x3_4 p271x4_5
private theorem p271x5_6 : Sum (page 271) 160 32 119502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x6_7 : Sum (page 271) 192 32 (-1617180) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x5_7 : Sum (page 271) 160 64 (-1497678) := join (a:=160) (n:=32) (m:=32) (z:=119502) (w:=(-1617180)) p271x5_6 p271x6_7
private theorem p271x3_7 : Sum (page 271) 96 128 1353837 := join (a:=96) (n:=64) (m:=64) (z:=2851515) (w:=(-1497678)) p271x3_5 p271x5_7
private theorem p271x0_7 : Sum (page 271) 0 224 (-1486441) := join (a:=0) (n:=96) (m:=128) (z:=(-2840278)) (w:=1353837) p271x0_3 p271x3_7
private theorem p271x7_8 : Sum (page 271) 224 32 1785052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x8_9 : Sum (page 271) 256 32 1448640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x7_9 : Sum (page 271) 224 64 3233692 := join (a:=224) (n:=32) (m:=32) (z:=1785052) (w:=1448640) p271x7_8 p271x8_9
private theorem p271x9_10 : Sum (page 271) 288 32 (-2571733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x10_11 : Sum (page 271) 320 32 (-829578) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x9_11 : Sum (page 271) 288 64 (-3401311) := join (a:=288) (n:=32) (m:=32) (z:=(-2571733)) (w:=(-829578)) p271x9_10 p271x10_11
private theorem p271x7_11 : Sum (page 271) 224 128 (-167619) := join (a:=224) (n:=64) (m:=64) (z:=3233692) (w:=(-3401311)) p271x7_9 p271x9_11
private theorem p271x11_12 : Sum (page 271) 352 32 1545592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x12_13 : Sum (page 271) 384 32 1181642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x11_13 : Sum (page 271) 352 64 2727234 := join (a:=352) (n:=32) (m:=32) (z:=1545592) (w:=1181642) p271x11_12 p271x12_13
private theorem p271x13_14 : Sum (page 271) 416 32 (-36797) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x14_15 : Sum (page 271) 448 32 (-821828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x13_15 : Sum (page 271) 416 64 (-858625) := join (a:=416) (n:=32) (m:=32) (z:=(-36797)) (w:=(-821828)) p271x13_14 p271x14_15
private theorem p271x11_15 : Sum (page 271) 352 128 1868609 := join (a:=352) (n:=64) (m:=64) (z:=2727234) (w:=(-858625)) p271x11_13 p271x13_15
private theorem p271x7_15 : Sum (page 271) 224 256 1700990 := join (a:=224) (n:=128) (m:=128) (z:=(-167619)) (w:=1868609) p271x7_11 p271x11_15
private theorem p271x0_15 : Sum (page 271) 0 480 214549 := join (a:=0) (n:=224) (m:=256) (z:=(-1486441)) (w:=1700990) p271x0_7 p271x7_15
private theorem p271x15_16 : Sum (page 271) 480 32 (-1046845) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x16_17 : Sum (page 271) 512 32 894737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x15_17 : Sum (page 271) 480 64 (-152108) := join (a:=480) (n:=32) (m:=32) (z:=(-1046845)) (w:=894737) p271x15_16 p271x16_17
private theorem p271x17_18 : Sum (page 271) 544 32 (-1072980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x18_19 : Sum (page 271) 576 32 (-21202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x17_19 : Sum (page 271) 544 64 (-1094182) := join (a:=544) (n:=32) (m:=32) (z:=(-1072980)) (w:=(-21202)) p271x17_18 p271x18_19
private theorem p271x15_19 : Sum (page 271) 480 128 (-1246290) := join (a:=480) (n:=64) (m:=64) (z:=(-152108)) (w:=(-1094182)) p271x15_17 p271x17_19
private theorem p271x19_20 : Sum (page 271) 608 32 1793079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x20_21 : Sum (page 271) 640 32 156619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x19_21 : Sum (page 271) 608 64 1949698 := join (a:=608) (n:=32) (m:=32) (z:=1793079) (w:=156619) p271x19_20 p271x20_21
private theorem p271x21_22 : Sum (page 271) 672 32 (-223695) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x22_23 : Sum (page 271) 704 32 (-120650) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x21_23 : Sum (page 271) 672 64 (-344345) := join (a:=672) (n:=32) (m:=32) (z:=(-223695)) (w:=(-120650)) p271x21_22 p271x22_23
private theorem p271x19_23 : Sum (page 271) 608 128 1605353 := join (a:=608) (n:=64) (m:=64) (z:=1949698) (w:=(-344345)) p271x19_21 p271x21_23
private theorem p271x15_23 : Sum (page 271) 480 256 359063 := join (a:=480) (n:=128) (m:=128) (z:=(-1246290)) (w:=1605353) p271x15_19 p271x19_23
private theorem p271x23_24 : Sum (page 271) 736 32 (-368152) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x24_25 : Sum (page 271) 768 32 (-522640) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x23_25 : Sum (page 271) 736 64 (-890792) := join (a:=736) (n:=32) (m:=32) (z:=(-368152)) (w:=(-522640)) p271x23_24 p271x24_25
private theorem p271x25_26 : Sum (page 271) 800 32 (-375119) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x26_27 : Sum (page 271) 832 32 206335 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x25_27 : Sum (page 271) 800 64 (-168784) := join (a:=800) (n:=32) (m:=32) (z:=(-375119)) (w:=206335) p271x25_26 p271x26_27
private theorem p271x23_27 : Sum (page 271) 736 128 (-1059576) := join (a:=736) (n:=64) (m:=64) (z:=(-890792)) (w:=(-168784)) p271x23_25 p271x25_27
private theorem p271x27_28 : Sum (page 271) 864 32 (-313208) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x28_29 : Sum (page 271) 896 32 233682 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x27_29 : Sum (page 271) 864 64 (-79526) := join (a:=864) (n:=32) (m:=32) (z:=(-313208)) (w:=233682) p271x27_28 p271x28_29
private theorem p271x29_30 : Sum (page 271) 928 32 1079591 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x30_31 : Sum (page 271) 960 16 284987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p271x29_31 : Sum (page 271) 928 48 1364578 := join (a:=928) (n:=32) (m:=16) (z:=1079591) (w:=284987) p271x29_30 p271x30_31
private theorem p271x27_31 : Sum (page 271) 864 112 1285052 := join (a:=864) (n:=64) (m:=48) (z:=(-79526)) (w:=1364578) p271x27_29 p271x29_31
private theorem p271x23_31 : Sum (page 271) 736 240 225476 := join (a:=736) (n:=128) (m:=112) (z:=(-1059576)) (w:=1285052) p271x23_27 p271x27_31
private theorem p271x15_31 : Sum (page 271) 480 496 584539 := join (a:=480) (n:=256) (m:=240) (z:=359063) (w:=225476) p271x15_23 p271x23_31
private theorem p271x0_31 : Sum (page 271) 0 976 799088 := join (a:=0) (n:=480) (m:=496) (z:=214549) (w:=584539) p271x0_15 p271x15_31
private theorem r271 : Mixed 271 272 := rect_one (certify (K:=3692) (blocks:=976) (s:=42689) (t:=799088) (by decide +kernel) s271x0_20 p271x0_31 (by decide +kernel))
private theorem g271 : Mixed 272 277 := from_sparse (skip_interval (n:=5) (w:=0x4058080610) (by decide +kernel))
private theorem s277x0_1 : Sum (candidate 277) 1 192 (-6256) := checked (by decide +kernel)
private theorem s277x1_2 : Sum (candidate 277) 193 192 21850 := checked (by decide +kernel)
private theorem s277x0_2 : Sum (candidate 277) 1 384 15594 := join (a:=1) (n:=192) (m:=192) (z:=(-6256)) (w:=21850) s277x0_1 s277x1_2
private theorem s277x2_3 : Sum (candidate 277) 385 192 (-8513) := checked (by decide +kernel)
private theorem s277x3_4 : Sum (candidate 277) 577 192 (-35284) := checked (by decide +kernel)
private theorem s277x2_4 : Sum (candidate 277) 385 384 (-43797) := join (a:=385) (n:=192) (m:=192) (z:=(-8513)) (w:=(-35284)) s277x2_3 s277x3_4
private theorem s277x0_4 : Sum (candidate 277) 1 768 (-28203) := join (a:=1) (n:=384) (m:=384) (z:=15594) (w:=(-43797)) s277x0_2 s277x2_4
private theorem s277x4_5 : Sum (candidate 277) 769 192 44726 := checked (by decide +kernel)
private theorem s277x5_6 : Sum (candidate 277) 961 192 (-44781) := checked (by decide +kernel)
private theorem s277x4_6 : Sum (candidate 277) 769 384 (-55) := join (a:=769) (n:=192) (m:=192) (z:=44726) (w:=(-44781)) s277x4_5 s277x5_6
private theorem s277x6_7 : Sum (candidate 277) 1153 192 13992 := checked (by decide +kernel)
private theorem s277x7_8 : Sum (candidate 277) 1345 192 50773 := checked (by decide +kernel)
private theorem s277x8_9 : Sum (candidate 277) 1537 192 (-48095) := checked (by decide +kernel)
private theorem s277x7_9 : Sum (candidate 277) 1345 384 2678 := join (a:=1345) (n:=192) (m:=192) (z:=50773) (w:=(-48095)) s277x7_8 s277x8_9
private theorem s277x6_9 : Sum (candidate 277) 1153 576 16670 := join (a:=1153) (n:=192) (m:=384) (z:=13992) (w:=2678) s277x6_7 s277x7_9
private theorem s277x4_9 : Sum (candidate 277) 769 960 16615 := join (a:=769) (n:=384) (m:=576) (z:=(-55)) (w:=16670) s277x4_6 s277x6_9
private theorem s277x0_9 : Sum (candidate 277) 1 1728 (-11588) := join (a:=1) (n:=768) (m:=960) (z:=(-28203)) (w:=16615) s277x0_4 s277x4_9
private theorem s277x9_10 : Sum (candidate 277) 1729 192 (-40608) := checked (by decide +kernel)
private theorem s277x10_11 : Sum (candidate 277) 1921 192 61016 := checked (by decide +kernel)
private theorem s277x9_11 : Sum (candidate 277) 1729 384 20408 := join (a:=1729) (n:=192) (m:=192) (z:=(-40608)) (w:=61016) s277x9_10 s277x10_11
private theorem s277x11_12 : Sum (candidate 277) 2113 192 26057 := checked (by decide +kernel)
private theorem s277x12_13 : Sum (candidate 277) 2305 192 (-30522) := checked (by decide +kernel)
private theorem s277x13_14 : Sum (candidate 277) 2497 192 (-12100) := checked (by decide +kernel)
private theorem s277x12_14 : Sum (candidate 277) 2305 384 (-42622) := join (a:=2305) (n:=192) (m:=192) (z:=(-30522)) (w:=(-12100)) s277x12_13 s277x13_14
private theorem s277x11_14 : Sum (candidate 277) 2113 576 (-16565) := join (a:=2113) (n:=192) (m:=384) (z:=26057) (w:=(-42622)) s277x11_12 s277x12_14
private theorem s277x9_14 : Sum (candidate 277) 1729 960 3843 := join (a:=1729) (n:=384) (m:=576) (z:=20408) (w:=(-16565)) s277x9_11 s277x11_14
private theorem s277x14_15 : Sum (candidate 277) 2689 192 (-22588) := checked (by decide +kernel)
private theorem s277x15_16 : Sum (candidate 277) 2881 192 (-12494) := checked (by decide +kernel)
private theorem s277x14_16 : Sum (candidate 277) 2689 384 (-35082) := join (a:=2689) (n:=192) (m:=192) (z:=(-22588)) (w:=(-12494)) s277x14_15 s277x15_16
private theorem s277x16_17 : Sum (candidate 277) 3073 192 4370 := checked (by decide +kernel)
private theorem s277x17_18 : Sum (candidate 277) 3265 192 56511 := checked (by decide +kernel)
private theorem s277x18_19 : Sum (candidate 277) 3457 156 23479 := checked (by decide +kernel)
private theorem s277x17_19 : Sum (candidate 277) 3265 348 79990 := join (a:=3265) (n:=192) (m:=156) (z:=56511) (w:=23479) s277x17_18 s277x18_19
private theorem s277x16_19 : Sum (candidate 277) 3073 540 84360 := join (a:=3073) (n:=192) (m:=348) (z:=4370) (w:=79990) s277x16_17 s277x17_19
private theorem s277x14_19 : Sum (candidate 277) 2689 924 49278 := join (a:=2689) (n:=384) (m:=540) (z:=(-35082)) (w:=84360) s277x14_16 s277x16_19
private theorem s277x9_19 : Sum (candidate 277) 1729 1884 53121 := join (a:=1729) (n:=960) (m:=924) (z:=3843) (w:=49278) s277x9_14 s277x14_19
private theorem s277x0_19 : Sum (candidate 277) 1 3612 41533 := join (a:=1) (n:=1728) (m:=1884) (z:=(-11588)) (w:=53121) s277x0_9 s277x9_19
private theorem p277x0_1 : Sum (page 277) 0 32 3325753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x1_2 : Sum (page 277) 32 32 (-2679936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x2_3 : Sum (page 277) 64 32 (-3424594) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x1_3 : Sum (page 277) 32 64 (-6104530) := join (a:=32) (n:=32) (m:=32) (z:=(-2679936)) (w:=(-3424594)) p277x1_2 p277x2_3
private theorem p277x0_3 : Sum (page 277) 0 96 (-2778777) := join (a:=0) (n:=32) (m:=64) (z:=3325753) (w:=(-6104530)) p277x0_1 p277x1_3
private theorem p277x3_4 : Sum (page 277) 96 32 2428943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x4_5 : Sum (page 277) 128 32 360922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x3_5 : Sum (page 277) 96 64 2789865 := join (a:=96) (n:=32) (m:=32) (z:=2428943) (w:=360922) p277x3_4 p277x4_5
private theorem p277x5_6 : Sum (page 277) 160 32 117034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x6_7 : Sum (page 277) 192 32 (-1582133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x5_7 : Sum (page 277) 160 64 (-1465099) := join (a:=160) (n:=32) (m:=32) (z:=117034) (w:=(-1582133)) p277x5_6 p277x6_7
private theorem p277x3_7 : Sum (page 277) 96 128 1324766 := join (a:=96) (n:=64) (m:=64) (z:=2789865) (w:=(-1465099)) p277x3_5 p277x5_7
private theorem p277x0_7 : Sum (page 277) 0 224 (-1454011) := join (a:=0) (n:=96) (m:=128) (z:=(-2778777)) (w:=1324766) p277x0_3 p277x3_7
private theorem p277x7_8 : Sum (page 277) 224 32 1746361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x8_9 : Sum (page 277) 256 32 1417419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x7_9 : Sum (page 277) 224 64 3163780 := join (a:=224) (n:=32) (m:=32) (z:=1746361) (w:=1417419) p277x7_8 p277x8_9
private theorem p277x9_10 : Sum (page 277) 288 32 (-2516086) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x10_11 : Sum (page 277) 320 32 (-811605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x9_11 : Sum (page 277) 288 64 (-3327691) := join (a:=288) (n:=32) (m:=32) (z:=(-2516086)) (w:=(-811605)) p277x9_10 p277x10_11
private theorem p277x7_11 : Sum (page 277) 224 128 (-163911) := join (a:=224) (n:=64) (m:=64) (z:=3163780) (w:=(-3327691)) p277x7_9 p277x9_11
private theorem p277x11_12 : Sum (page 277) 352 32 1512165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x12_13 : Sum (page 277) 384 32 1156076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x11_13 : Sum (page 277) 352 64 2668241 := join (a:=352) (n:=32) (m:=32) (z:=1512165) (w:=1156076) p277x11_12 p277x12_13
private theorem p277x13_14 : Sum (page 277) 416 32 (-35968) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x14_15 : Sum (page 277) 448 32 (-804001) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x13_15 : Sum (page 277) 416 64 (-839969) := join (a:=416) (n:=32) (m:=32) (z:=(-35968)) (w:=(-804001)) p277x13_14 p277x14_15
private theorem p277x11_15 : Sum (page 277) 352 128 1828272 := join (a:=352) (n:=64) (m:=64) (z:=2668241) (w:=(-839969)) p277x11_13 p277x13_15
private theorem p277x7_15 : Sum (page 277) 224 256 1664361 := join (a:=224) (n:=128) (m:=128) (z:=(-163911)) (w:=1828272) p277x7_11 p277x11_15
private theorem p277x0_15 : Sum (page 277) 0 480 210350 := join (a:=0) (n:=224) (m:=256) (z:=(-1454011)) (w:=1664361) p277x0_7 p277x7_15
private theorem p277x15_16 : Sum (page 277) 480 32 (-1024074) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x16_17 : Sum (page 277) 512 32 875294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x15_17 : Sum (page 277) 480 64 (-148780) := join (a:=480) (n:=32) (m:=32) (z:=(-1024074)) (w:=875294) p277x15_16 p277x16_17
private theorem p277x17_18 : Sum (page 277) 544 32 (-1049745) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x18_19 : Sum (page 277) 576 32 (-20701) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x17_19 : Sum (page 277) 544 64 (-1070446) := join (a:=544) (n:=32) (m:=32) (z:=(-1049745)) (w:=(-20701)) p277x17_18 p277x18_19
private theorem p277x15_19 : Sum (page 277) 480 128 (-1219226) := join (a:=480) (n:=64) (m:=64) (z:=(-148780)) (w:=(-1070446)) p277x15_17 p277x17_19
private theorem p277x19_20 : Sum (page 277) 608 32 1754167 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x20_21 : Sum (page 277) 640 32 153208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x19_21 : Sum (page 277) 608 64 1907375 := join (a:=608) (n:=32) (m:=32) (z:=1754167) (w:=153208) p277x19_20 p277x20_21
private theorem p277x21_22 : Sum (page 277) 672 32 (-218804) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x22_23 : Sum (page 277) 704 32 (-118039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x21_23 : Sum (page 277) 672 64 (-336843) := join (a:=672) (n:=32) (m:=32) (z:=(-218804)) (w:=(-118039)) p277x21_22 p277x22_23
private theorem p277x19_23 : Sum (page 277) 608 128 1570532 := join (a:=608) (n:=64) (m:=64) (z:=1907375) (w:=(-336843)) p277x19_21 p277x21_23
private theorem p277x15_23 : Sum (page 277) 480 256 351306 := join (a:=480) (n:=128) (m:=128) (z:=(-1219226)) (w:=1570532) p277x15_19 p277x19_23
private theorem p277x23_24 : Sum (page 277) 736 32 (-360271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x24_25 : Sum (page 277) 768 32 (-511262) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x23_25 : Sum (page 277) 736 64 (-871533) := join (a:=736) (n:=32) (m:=32) (z:=(-360271)) (w:=(-511262)) p277x23_24 p277x24_25
private theorem p277x25_26 : Sum (page 277) 800 32 (-367028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x26_27 : Sum (page 277) 832 32 201765 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x25_27 : Sum (page 277) 800 64 (-165263) := join (a:=800) (n:=32) (m:=32) (z:=(-367028)) (w:=201765) p277x25_26 p277x26_27
private theorem p277x23_27 : Sum (page 277) 736 128 (-1036796) := join (a:=736) (n:=64) (m:=64) (z:=(-871533)) (w:=(-165263)) p277x23_25 p277x25_27
private theorem p277x27_28 : Sum (page 277) 864 32 (-306431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x28_29 : Sum (page 277) 896 32 228587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x27_29 : Sum (page 277) 864 64 (-77844) := join (a:=864) (n:=32) (m:=32) (z:=(-306431)) (w:=228587) p277x27_28 p277x28_29
private theorem p277x29_30 : Sum (page 277) 928 32 1056143 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x30_31 : Sum (page 277) 960 16 278845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p277x29_31 : Sum (page 277) 928 48 1334988 := join (a:=928) (n:=32) (m:=16) (z:=1056143) (w:=278845) p277x29_30 p277x30_31
private theorem p277x27_31 : Sum (page 277) 864 112 1257144 := join (a:=864) (n:=64) (m:=48) (z:=(-77844)) (w:=1334988) p277x27_29 p277x29_31
private theorem p277x23_31 : Sum (page 277) 736 240 220348 := join (a:=736) (n:=128) (m:=112) (z:=(-1036796)) (w:=1257144) p277x23_27 p277x27_31
private theorem p277x15_31 : Sum (page 277) 480 496 571654 := join (a:=480) (n:=256) (m:=240) (z:=351306) (w:=220348) p277x15_23 p277x23_31
private theorem p277x0_31 : Sum (page 277) 0 976 782004 := join (a:=0) (n:=480) (m:=496) (z:=210350) (w:=571654) p277x0_15 p277x15_31
private theorem r277 : Mixed 277 278 := rect_one (certify (K:=3612) (blocks:=976) (s:=41533) (t:=782004) (by decide +kernel) s277x0_19 p277x0_31 (by decide +kernel))
private theorem g277 : Mixed 278 281 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s281x0_1 : Sum (candidate 281) 1 192 (-4483) := checked (by decide +kernel)
private theorem s281x1_2 : Sum (candidate 281) 193 192 18388 := checked (by decide +kernel)
private theorem s281x0_2 : Sum (candidate 281) 1 384 13905 := join (a:=1) (n:=192) (m:=192) (z:=(-4483)) (w:=18388) s281x0_1 s281x1_2
private theorem s281x2_3 : Sum (candidate 281) 385 192 (-4920) := checked (by decide +kernel)
private theorem s281x3_4 : Sum (candidate 281) 577 192 (-35487) := checked (by decide +kernel)
private theorem s281x2_4 : Sum (candidate 281) 385 384 (-40407) := join (a:=385) (n:=192) (m:=192) (z:=(-4920)) (w:=(-35487)) s281x2_3 s281x3_4
private theorem s281x0_4 : Sum (candidate 281) 1 768 (-26502) := join (a:=1) (n:=384) (m:=384) (z:=13905) (w:=(-40407)) s281x0_2 s281x2_4
private theorem s281x4_5 : Sum (candidate 281) 769 192 41598 := checked (by decide +kernel)
private theorem s281x5_6 : Sum (candidate 281) 961 192 (-40490) := checked (by decide +kernel)
private theorem s281x4_6 : Sum (candidate 281) 769 384 1108 := join (a:=769) (n:=192) (m:=192) (z:=41598) (w:=(-40490)) s281x4_5 s281x5_6
private theorem s281x6_7 : Sum (candidate 281) 1153 192 13098 := checked (by decide +kernel)
private theorem s281x7_8 : Sum (candidate 281) 1345 192 49148 := checked (by decide +kernel)
private theorem s281x8_9 : Sum (candidate 281) 1537 192 (-55687) := checked (by decide +kernel)
private theorem s281x7_9 : Sum (candidate 281) 1345 384 (-6539) := join (a:=1345) (n:=192) (m:=192) (z:=49148) (w:=(-55687)) s281x7_8 s281x8_9
private theorem s281x6_9 : Sum (candidate 281) 1153 576 6559 := join (a:=1153) (n:=192) (m:=384) (z:=13098) (w:=(-6539)) s281x6_7 s281x7_9
private theorem s281x4_9 : Sum (candidate 281) 769 960 7667 := join (a:=769) (n:=384) (m:=576) (z:=1108) (w:=6559) s281x4_6 s281x6_9
private theorem s281x0_9 : Sum (candidate 281) 1 1728 (-18835) := join (a:=1) (n:=768) (m:=960) (z:=(-26502)) (w:=7667) s281x0_4 s281x4_9
private theorem s281x9_10 : Sum (candidate 281) 1729 192 (-27224) := checked (by decide +kernel)
private theorem s281x10_11 : Sum (candidate 281) 1921 192 59220 := checked (by decide +kernel)
private theorem s281x9_11 : Sum (candidate 281) 1729 384 31996 := join (a:=1729) (n:=192) (m:=192) (z:=(-27224)) (w:=59220) s281x9_10 s281x10_11
private theorem s281x11_12 : Sum (candidate 281) 2113 192 19096 := checked (by decide +kernel)
private theorem s281x12_13 : Sum (candidate 281) 2305 192 (-28966) := checked (by decide +kernel)
private theorem s281x13_14 : Sum (candidate 281) 2497 192 (-12939) := checked (by decide +kernel)
private theorem s281x12_14 : Sum (candidate 281) 2305 384 (-41905) := join (a:=2305) (n:=192) (m:=192) (z:=(-28966)) (w:=(-12939)) s281x12_13 s281x13_14
private theorem s281x11_14 : Sum (candidate 281) 2113 576 (-22809) := join (a:=2113) (n:=192) (m:=384) (z:=19096) (w:=(-41905)) s281x11_12 s281x12_14
private theorem s281x9_14 : Sum (candidate 281) 1729 960 9187 := join (a:=1729) (n:=384) (m:=576) (z:=31996) (w:=(-22809)) s281x9_11 s281x11_14
private theorem s281x14_15 : Sum (candidate 281) 2689 192 (-18792) := checked (by decide +kernel)
private theorem s281x15_16 : Sum (candidate 281) 2881 192 (-14386) := checked (by decide +kernel)
private theorem s281x14_16 : Sum (candidate 281) 2689 384 (-33178) := join (a:=2689) (n:=192) (m:=192) (z:=(-18792)) (w:=(-14386)) s281x14_15 s281x15_16
private theorem s281x16_17 : Sum (candidate 281) 3073 192 14221 := checked (by decide +kernel)
private theorem s281x17_18 : Sum (candidate 281) 3265 192 55412 := checked (by decide +kernel)
private theorem s281x18_19 : Sum (candidate 281) 3457 104 14504 := checked (by decide +kernel)
private theorem s281x17_19 : Sum (candidate 281) 3265 296 69916 := join (a:=3265) (n:=192) (m:=104) (z:=55412) (w:=14504) s281x17_18 s281x18_19
private theorem s281x16_19 : Sum (candidate 281) 3073 488 84137 := join (a:=3073) (n:=192) (m:=296) (z:=14221) (w:=69916) s281x16_17 s281x17_19
private theorem s281x14_19 : Sum (candidate 281) 2689 872 50959 := join (a:=2689) (n:=384) (m:=488) (z:=(-33178)) (w:=84137) s281x14_16 s281x16_19
private theorem s281x9_19 : Sum (candidate 281) 1729 1832 60146 := join (a:=1729) (n:=960) (m:=872) (z:=9187) (w:=50959) s281x9_14 s281x14_19
private theorem s281x0_19 : Sum (candidate 281) 1 3560 41311 := join (a:=1) (n:=1728) (m:=1832) (z:=(-18835)) (w:=60146) s281x0_9 s281x9_19
private theorem p281x0_1 : Sum (page 281) 0 32 3278382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x1_2 : Sum (page 281) 32 32 (-2641827) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x2_3 : Sum (page 281) 64 32 (-3375796) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x1_3 : Sum (page 281) 32 64 (-6017623) := join (a:=32) (n:=32) (m:=32) (z:=(-2641827)) (w:=(-3375796)) p281x1_2 p281x2_3
private theorem p281x0_3 : Sum (page 281) 0 96 (-2739241) := join (a:=0) (n:=32) (m:=64) (z:=3278382) (w:=(-6017623)) p281x0_1 p281x1_3
private theorem p281x3_4 : Sum (page 281) 96 32 2394323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x4_5 : Sum (page 281) 128 32 355818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x3_5 : Sum (page 281) 96 64 2750141 := join (a:=96) (n:=32) (m:=32) (z:=2394323) (w:=355818) p281x3_4 p281x4_5
private theorem p281x5_6 : Sum (page 281) 160 32 115300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x6_7 : Sum (page 281) 192 32 (-1559639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x5_7 : Sum (page 281) 160 64 (-1444339) := join (a:=160) (n:=32) (m:=32) (z:=115300) (w:=(-1559639)) p281x5_6 p281x6_7
private theorem p281x3_7 : Sum (page 281) 96 128 1305802 := join (a:=96) (n:=64) (m:=64) (z:=2750141) (w:=(-1444339)) p281x3_5 p281x5_7
private theorem p281x0_7 : Sum (page 281) 0 224 (-1433439) := join (a:=0) (n:=96) (m:=128) (z:=(-2739241)) (w:=1305802) p281x0_3 p281x3_7
private theorem p281x7_8 : Sum (page 281) 224 32 1721526 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x8_9 : Sum (page 281) 256 32 1397090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x7_9 : Sum (page 281) 224 64 3118616 := join (a:=224) (n:=32) (m:=32) (z:=1721526) (w:=1397090) p281x7_8 p281x8_9
private theorem p281x9_10 : Sum (page 281) 288 32 (-2480194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x10_11 : Sum (page 281) 320 32 (-800052) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x9_11 : Sum (page 281) 288 64 (-3280246) := join (a:=288) (n:=32) (m:=32) (z:=(-2480194)) (w:=(-800052)) p281x9_10 p281x10_11
private theorem p281x7_11 : Sum (page 281) 224 128 (-161630) := join (a:=224) (n:=64) (m:=64) (z:=3118616) (w:=(-3280246)) p281x7_9 p281x9_11
private theorem p281x11_12 : Sum (page 281) 352 32 1490699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x12_13 : Sum (page 281) 384 32 1139604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x11_13 : Sum (page 281) 352 64 2630303 := join (a:=352) (n:=32) (m:=32) (z:=1490699) (w:=1139604) p281x11_12 p281x12_13
private theorem p281x13_14 : Sum (page 281) 416 32 (-35482) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x14_15 : Sum (page 281) 448 32 (-792581) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x13_15 : Sum (page 281) 416 64 (-828063) := join (a:=416) (n:=32) (m:=32) (z:=(-35482)) (w:=(-792581)) p281x13_14 p281x14_15
private theorem p281x11_15 : Sum (page 281) 352 128 1802240 := join (a:=352) (n:=64) (m:=64) (z:=2630303) (w:=(-828063)) p281x11_13 p281x13_15
private theorem p281x7_15 : Sum (page 281) 224 256 1640610 := join (a:=224) (n:=128) (m:=128) (z:=(-161630)) (w:=1802240) p281x7_11 p281x11_15
private theorem p281x0_15 : Sum (page 281) 0 480 207171 := join (a:=0) (n:=224) (m:=256) (z:=(-1433439)) (w:=1640610) p281x0_7 p281x7_15
private theorem p281x15_16 : Sum (page 281) 480 32 (-1009598) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x16_17 : Sum (page 281) 512 32 862833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x15_17 : Sum (page 281) 480 64 (-146765) := join (a:=480) (n:=32) (m:=32) (z:=(-1009598)) (w:=862833) p281x15_16 p281x16_17
private theorem p281x17_18 : Sum (page 281) 544 32 (-1034764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x18_19 : Sum (page 281) 576 32 (-20406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x17_19 : Sum (page 281) 544 64 (-1055170) := join (a:=544) (n:=32) (m:=32) (z:=(-1034764)) (w:=(-20406)) p281x17_18 p281x18_19
private theorem p281x15_19 : Sum (page 281) 480 128 (-1201935) := join (a:=480) (n:=64) (m:=64) (z:=(-146765)) (w:=(-1055170)) p281x15_17 p281x17_19
private theorem p281x19_20 : Sum (page 281) 608 32 1729178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x20_21 : Sum (page 281) 640 32 150986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x19_21 : Sum (page 281) 608 64 1880164 := join (a:=608) (n:=32) (m:=32) (z:=1729178) (w:=150986) p281x19_20 p281x20_21
private theorem p281x21_22 : Sum (page 281) 672 32 (-215734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x22_23 : Sum (page 281) 704 32 (-116402) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x21_23 : Sum (page 281) 672 64 (-332136) := join (a:=672) (n:=32) (m:=32) (z:=(-215734)) (w:=(-116402)) p281x21_22 p281x22_23
private theorem p281x19_23 : Sum (page 281) 608 128 1548028 := join (a:=608) (n:=64) (m:=64) (z:=1880164) (w:=(-332136)) p281x19_21 p281x21_23
private theorem p281x15_23 : Sum (page 281) 480 256 346093 := join (a:=480) (n:=128) (m:=128) (z:=(-1201935)) (w:=1548028) p281x15_19 p281x19_23
private theorem p281x23_24 : Sum (page 281) 736 32 (-355164) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x24_25 : Sum (page 281) 768 32 (-504046) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x23_25 : Sum (page 281) 736 64 (-859210) := join (a:=736) (n:=32) (m:=32) (z:=(-355164)) (w:=(-504046)) p281x23_24 p281x24_25
private theorem p281x25_26 : Sum (page 281) 800 32 (-361742) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x26_27 : Sum (page 281) 832 32 198946 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x25_27 : Sum (page 281) 800 64 (-162796) := join (a:=800) (n:=32) (m:=32) (z:=(-361742)) (w:=198946) p281x25_26 p281x26_27
private theorem p281x23_27 : Sum (page 281) 736 128 (-1022006) := join (a:=736) (n:=64) (m:=64) (z:=(-859210)) (w:=(-162796)) p281x23_25 p281x25_27
private theorem p281x27_28 : Sum (page 281) 864 32 (-302117) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x28_29 : Sum (page 281) 896 32 225308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x27_29 : Sum (page 281) 864 64 (-76809) := join (a:=864) (n:=32) (m:=32) (z:=(-302117)) (w:=225308) p281x27_28 p281x28_29
private theorem p281x29_30 : Sum (page 281) 928 32 1041129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x30_31 : Sum (page 281) 960 16 274792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p281x29_31 : Sum (page 281) 928 48 1315921 := join (a:=928) (n:=32) (m:=16) (z:=1041129) (w:=274792) p281x29_30 p281x30_31
private theorem p281x27_31 : Sum (page 281) 864 112 1239112 := join (a:=864) (n:=64) (m:=48) (z:=(-76809)) (w:=1315921) p281x27_29 p281x29_31
private theorem p281x23_31 : Sum (page 281) 736 240 217106 := join (a:=736) (n:=128) (m:=112) (z:=(-1022006)) (w:=1239112) p281x23_27 p281x27_31
private theorem p281x15_31 : Sum (page 281) 480 496 563199 := join (a:=480) (n:=256) (m:=240) (z:=346093) (w:=217106) p281x15_23 p281x23_31
private theorem p281x0_31 : Sum (page 281) 0 976 770370 := join (a:=0) (n:=480) (m:=496) (z:=207171) (w:=563199) p281x0_15 p281x15_31
private theorem r281 : Mixed 281 282 := rect_one (certify (K:=3560) (blocks:=976) (s:=41311) (t:=770370) (by decide +kernel) s281x0_19 p281x0_31 (by decide +kernel))
private theorem g281 : Mixed 282 283 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s283x0_1 : Sum (candidate 283) 1 192 (-4983) := checked (by decide +kernel)
private theorem s283x1_2 : Sum (candidate 283) 193 192 17282 := checked (by decide +kernel)
private theorem s283x0_2 : Sum (candidate 283) 1 384 12299 := join (a:=1) (n:=192) (m:=192) (z:=(-4983)) (w:=17282) s283x0_1 s283x1_2
private theorem s283x2_3 : Sum (candidate 283) 385 192 (-2253) := checked (by decide +kernel)
private theorem s283x3_4 : Sum (candidate 283) 577 192 (-34442) := checked (by decide +kernel)
private theorem s283x2_4 : Sum (candidate 283) 385 384 (-36695) := join (a:=385) (n:=192) (m:=192) (z:=(-2253)) (w:=(-34442)) s283x2_3 s283x3_4
private theorem s283x0_4 : Sum (candidate 283) 1 768 (-24396) := join (a:=1) (n:=384) (m:=384) (z:=12299) (w:=(-36695)) s283x0_2 s283x2_4
private theorem s283x4_5 : Sum (candidate 283) 769 192 40061 := checked (by decide +kernel)
private theorem s283x5_6 : Sum (candidate 283) 961 192 (-38378) := checked (by decide +kernel)
private theorem s283x4_6 : Sum (candidate 283) 769 384 1683 := join (a:=769) (n:=192) (m:=192) (z:=40061) (w:=(-38378)) s283x4_5 s283x5_6
private theorem s283x6_7 : Sum (candidate 283) 1153 192 12733 := checked (by decide +kernel)
private theorem s283x7_8 : Sum (candidate 283) 1345 192 44669 := checked (by decide +kernel)
private theorem s283x8_9 : Sum (candidate 283) 1537 192 (-56539) := checked (by decide +kernel)
private theorem s283x7_9 : Sum (candidate 283) 1345 384 (-11870) := join (a:=1345) (n:=192) (m:=192) (z:=44669) (w:=(-56539)) s283x7_8 s283x8_9
private theorem s283x6_9 : Sum (candidate 283) 1153 576 863 := join (a:=1153) (n:=192) (m:=384) (z:=12733) (w:=(-11870)) s283x6_7 s283x7_9
private theorem s283x4_9 : Sum (candidate 283) 769 960 2546 := join (a:=769) (n:=384) (m:=576) (z:=1683) (w:=863) s283x4_6 s283x6_9
private theorem s283x0_9 : Sum (candidate 283) 1 1728 (-21850) := join (a:=1) (n:=768) (m:=960) (z:=(-24396)) (w:=2546) s283x0_4 s283x4_9
private theorem s283x9_10 : Sum (candidate 283) 1729 192 (-19403) := checked (by decide +kernel)
private theorem s283x10_11 : Sum (candidate 283) 1921 192 56086 := checked (by decide +kernel)
private theorem s283x9_11 : Sum (candidate 283) 1729 384 36683 := join (a:=1729) (n:=192) (m:=192) (z:=(-19403)) (w:=56086) s283x9_10 s283x10_11
private theorem s283x11_12 : Sum (candidate 283) 2113 192 14578 := checked (by decide +kernel)
private theorem s283x12_13 : Sum (candidate 283) 2305 192 (-25983) := checked (by decide +kernel)
private theorem s283x13_14 : Sum (candidate 283) 2497 192 (-15437) := checked (by decide +kernel)
private theorem s283x12_14 : Sum (candidate 283) 2305 384 (-41420) := join (a:=2305) (n:=192) (m:=192) (z:=(-25983)) (w:=(-15437)) s283x12_13 s283x13_14
private theorem s283x11_14 : Sum (candidate 283) 2113 576 (-26842) := join (a:=2113) (n:=192) (m:=384) (z:=14578) (w:=(-41420)) s283x11_12 s283x12_14
private theorem s283x9_14 : Sum (candidate 283) 1729 960 9841 := join (a:=1729) (n:=384) (m:=576) (z:=36683) (w:=(-26842)) s283x9_11 s283x11_14
private theorem s283x14_15 : Sum (candidate 283) 2689 192 (-17742) := checked (by decide +kernel)
private theorem s283x15_16 : Sum (candidate 283) 2881 192 (-11518) := checked (by decide +kernel)
private theorem s283x14_16 : Sum (candidate 283) 2689 384 (-29260) := join (a:=2689) (n:=192) (m:=192) (z:=(-17742)) (w:=(-11518)) s283x14_15 s283x15_16
private theorem s283x16_17 : Sum (candidate 283) 3073 192 18846 := checked (by decide +kernel)
private theorem s283x17_18 : Sum (candidate 283) 3265 192 50529 := checked (by decide +kernel)
private theorem s283x18_19 : Sum (candidate 283) 3457 79 12707 := checked (by decide +kernel)
private theorem s283x17_19 : Sum (candidate 283) 3265 271 63236 := join (a:=3265) (n:=192) (m:=79) (z:=50529) (w:=12707) s283x17_18 s283x18_19
private theorem s283x16_19 : Sum (candidate 283) 3073 463 82082 := join (a:=3073) (n:=192) (m:=271) (z:=18846) (w:=63236) s283x16_17 s283x17_19
private theorem s283x14_19 : Sum (candidate 283) 2689 847 52822 := join (a:=2689) (n:=384) (m:=463) (z:=(-29260)) (w:=82082) s283x14_16 s283x16_19
private theorem s283x9_19 : Sum (candidate 283) 1729 1807 62663 := join (a:=1729) (n:=960) (m:=847) (z:=9841) (w:=52822) s283x9_14 s283x14_19
private theorem s283x0_19 : Sum (candidate 283) 1 3535 40813 := join (a:=1) (n:=1728) (m:=1807) (z:=(-21850)) (w:=62663) s283x0_9 s283x9_19
private theorem p283x0_1 : Sum (page 283) 0 32 3255226 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x1_2 : Sum (page 283) 32 32 (-2623203) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x2_3 : Sum (page 283) 64 32 (-3351992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x1_3 : Sum (page 283) 32 64 (-5975195) := join (a:=32) (n:=32) (m:=32) (z:=(-2623203)) (w:=(-3351992)) p283x1_2 p283x2_3
private theorem p283x0_3 : Sum (page 283) 0 96 (-2719969) := join (a:=0) (n:=32) (m:=64) (z:=3255226) (w:=(-5975195)) p283x0_1 p283x1_3
private theorem p283x3_4 : Sum (page 283) 96 32 2377340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x4_5 : Sum (page 283) 128 32 353294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x3_5 : Sum (page 283) 96 64 2730634 := join (a:=96) (n:=32) (m:=32) (z:=2377340) (w:=353294) p283x3_4 p283x4_5
private theorem p283x5_6 : Sum (page 283) 160 32 114470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x6_7 : Sum (page 283) 192 32 (-1548583) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x5_7 : Sum (page 283) 160 64 (-1434113) := join (a:=160) (n:=32) (m:=32) (z:=114470) (w:=(-1548583)) p283x5_6 p283x6_7
private theorem p283x3_7 : Sum (page 283) 96 128 1296521 := join (a:=96) (n:=64) (m:=64) (z:=2730634) (w:=(-1434113)) p283x3_5 p283x5_7
private theorem p283x0_7 : Sum (page 283) 0 224 (-1423448) := join (a:=0) (n:=96) (m:=128) (z:=(-2719969)) (w:=1296521) p283x0_3 p283x3_7
private theorem p283x7_8 : Sum (page 283) 224 32 1709424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x8_9 : Sum (page 283) 256 32 1387290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x7_9 : Sum (page 283) 224 64 3096714 := join (a:=224) (n:=32) (m:=32) (z:=1709424) (w:=1387290) p283x7_8 p283x8_9
private theorem p283x9_10 : Sum (page 283) 288 32 (-2462699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x10_11 : Sum (page 283) 320 32 (-794321) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x9_11 : Sum (page 283) 288 64 (-3257020) := join (a:=288) (n:=32) (m:=32) (z:=(-2462699)) (w:=(-794321)) p283x9_10 p283x10_11
private theorem p283x7_11 : Sum (page 283) 224 128 (-160306) := join (a:=224) (n:=64) (m:=64) (z:=3096714) (w:=(-3257020)) p283x7_9 p283x9_11
private theorem p283x11_12 : Sum (page 283) 352 32 1480128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x12_13 : Sum (page 283) 384 32 1131516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x11_13 : Sum (page 283) 352 64 2611644 := join (a:=352) (n:=32) (m:=32) (z:=1480128) (w:=1131516) p283x11_12 p283x12_13
private theorem p283x13_14 : Sum (page 283) 416 32 (-35202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x14_15 : Sum (page 283) 448 32 (-786974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x13_15 : Sum (page 283) 416 64 (-822176) := join (a:=416) (n:=32) (m:=32) (z:=(-35202)) (w:=(-786974)) p283x13_14 p283x14_15
private theorem p283x11_15 : Sum (page 283) 352 128 1789468 := join (a:=352) (n:=64) (m:=64) (z:=2611644) (w:=(-822176)) p283x11_13 p283x13_15
private theorem p283x7_15 : Sum (page 283) 224 256 1629162 := join (a:=224) (n:=128) (m:=128) (z:=(-160306)) (w:=1789468) p283x7_11 p283x11_15
private theorem p283x0_15 : Sum (page 283) 0 480 205714 := join (a:=0) (n:=224) (m:=256) (z:=(-1423448)) (w:=1629162) p283x0_7 p283x7_15
private theorem p283x15_16 : Sum (page 283) 480 32 (-1002364) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x16_17 : Sum (page 283) 512 32 856807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x15_17 : Sum (page 283) 480 64 (-145557) := join (a:=480) (n:=32) (m:=32) (z:=(-1002364)) (w:=856807) p283x15_16 p283x16_17
private theorem p283x17_18 : Sum (page 283) 544 32 (-1027535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x18_19 : Sum (page 283) 576 32 (-20212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x17_19 : Sum (page 283) 544 64 (-1047747) := join (a:=544) (n:=32) (m:=32) (z:=(-1027535)) (w:=(-20212)) p283x17_18 p283x18_19
private theorem p283x15_19 : Sum (page 283) 480 128 (-1193304) := join (a:=480) (n:=64) (m:=64) (z:=(-145557)) (w:=(-1047747)) p283x15_17 p283x17_19
private theorem p283x19_20 : Sum (page 283) 608 32 1716956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x20_21 : Sum (page 283) 640 32 149976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x19_21 : Sum (page 283) 608 64 1866932 := join (a:=608) (n:=32) (m:=32) (z:=1716956) (w:=149976) p283x19_20 p283x20_21
private theorem p283x21_22 : Sum (page 283) 672 32 (-214143) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x22_23 : Sum (page 283) 704 32 (-115517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x21_23 : Sum (page 283) 672 64 (-329660) := join (a:=672) (n:=32) (m:=32) (z:=(-214143)) (w:=(-115517)) p283x21_22 p283x22_23
private theorem p283x19_23 : Sum (page 283) 608 128 1537272 := join (a:=608) (n:=64) (m:=64) (z:=1866932) (w:=(-329660)) p283x19_21 p283x21_23
private theorem p283x15_23 : Sum (page 283) 480 256 343968 := join (a:=480) (n:=128) (m:=128) (z:=(-1193304)) (w:=1537272) p283x15_19 p283x19_23
private theorem p283x23_24 : Sum (page 283) 736 32 (-352649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x24_25 : Sum (page 283) 768 32 (-500482) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x23_25 : Sum (page 283) 736 64 (-853131) := join (a:=736) (n:=32) (m:=32) (z:=(-352649)) (w:=(-500482)) p283x23_24 p283x24_25
private theorem p283x25_26 : Sum (page 283) 800 32 (-359206) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x26_27 : Sum (page 283) 832 32 197479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x25_27 : Sum (page 283) 800 64 (-161727) := join (a:=800) (n:=32) (m:=32) (z:=(-359206)) (w:=197479) p283x25_26 p283x26_27
private theorem p283x23_27 : Sum (page 283) 736 128 (-1014858) := join (a:=736) (n:=64) (m:=64) (z:=(-853131)) (w:=(-161727)) p283x23_25 p283x25_27
private theorem p283x27_28 : Sum (page 283) 864 32 (-299971) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x28_29 : Sum (page 283) 896 32 223660 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x27_29 : Sum (page 283) 864 64 (-76311) := join (a:=864) (n:=32) (m:=32) (z:=(-299971)) (w:=223660) p283x27_28 p283x28_29
private theorem p283x29_30 : Sum (page 283) 928 32 1033805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x30_31 : Sum (page 283) 960 16 272850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p283x29_31 : Sum (page 283) 928 48 1306655 := join (a:=928) (n:=32) (m:=16) (z:=1033805) (w:=272850) p283x29_30 p283x30_31
private theorem p283x27_31 : Sum (page 283) 864 112 1230344 := join (a:=864) (n:=64) (m:=48) (z:=(-76311)) (w:=1306655) p283x27_29 p283x29_31
private theorem p283x23_31 : Sum (page 283) 736 240 215486 := join (a:=736) (n:=128) (m:=112) (z:=(-1014858)) (w:=1230344) p283x23_27 p283x27_31
private theorem p283x15_31 : Sum (page 283) 480 496 559454 := join (a:=480) (n:=256) (m:=240) (z:=343968) (w:=215486) p283x15_23 p283x23_31
private theorem p283x0_31 : Sum (page 283) 0 976 765168 := join (a:=0) (n:=480) (m:=496) (z:=205714) (w:=559454) p283x0_15 p283x15_31
private theorem r283 : Mixed 283 284 := rect_one (certify (K:=3535) (blocks:=976) (s:=40813) (t:=765168) (by decide +kernel) s283x0_19 p283x0_31 (by decide +kernel))
private theorem g283 : Mixed 284 289 := from_sparse (skip_interval (n:=5) (w:=0x9038080604) (by decide +kernel))
private theorem s289x0_1 : Sum (candidate 289) 1 192 (-7600) := checked (by decide +kernel)
private theorem s289x1_2 : Sum (candidate 289) 193 192 16926 := checked (by decide +kernel)
private theorem s289x0_2 : Sum (candidate 289) 1 384 9326 := join (a:=1) (n:=192) (m:=192) (z:=(-7600)) (w:=16926) s289x0_1 s289x1_2
private theorem s289x2_3 : Sum (candidate 289) 385 192 1818 := checked (by decide +kernel)
private theorem s289x3_4 : Sum (candidate 289) 577 192 (-30321) := checked (by decide +kernel)
private theorem s289x2_4 : Sum (candidate 289) 385 384 (-28503) := join (a:=385) (n:=192) (m:=192) (z:=1818) (w:=(-30321)) s289x2_3 s289x3_4
private theorem s289x0_4 : Sum (candidate 289) 1 768 (-19177) := join (a:=1) (n:=384) (m:=384) (z:=9326) (w:=(-28503)) s289x0_2 s289x2_4
private theorem s289x4_5 : Sum (candidate 289) 769 192 35036 := checked (by decide +kernel)
private theorem s289x5_6 : Sum (candidate 289) 961 192 (-32052) := checked (by decide +kernel)
private theorem s289x4_6 : Sum (candidate 289) 769 384 2984 := join (a:=769) (n:=192) (m:=192) (z:=35036) (w:=(-32052)) s289x4_5 s289x5_6
private theorem s289x6_7 : Sum (candidate 289) 1153 192 11161 := checked (by decide +kernel)
private theorem s289x7_8 : Sum (candidate 289) 1345 192 31726 := checked (by decide +kernel)
private theorem s289x8_9 : Sum (candidate 289) 1537 192 (-60479) := checked (by decide +kernel)
private theorem s289x7_9 : Sum (candidate 289) 1345 384 (-28753) := join (a:=1345) (n:=192) (m:=192) (z:=31726) (w:=(-60479)) s289x7_8 s289x8_9
private theorem s289x6_9 : Sum (candidate 289) 1153 576 (-17592) := join (a:=1153) (n:=192) (m:=384) (z:=11161) (w:=(-28753)) s289x6_7 s289x7_9
private theorem s289x4_9 : Sum (candidate 289) 769 960 (-14608) := join (a:=769) (n:=384) (m:=576) (z:=2984) (w:=(-17592)) s289x4_6 s289x6_9
private theorem s289x0_9 : Sum (candidate 289) 1 1728 (-33785) := join (a:=1) (n:=768) (m:=960) (z:=(-19177)) (w:=(-14608)) s289x0_4 s289x4_9
private theorem s289x9_10 : Sum (candidate 289) 1729 192 7176 := checked (by decide +kernel)
private theorem s289x10_11 : Sum (candidate 289) 1921 192 48584 := checked (by decide +kernel)
private theorem s289x9_11 : Sum (candidate 289) 1729 384 55760 := join (a:=1729) (n:=192) (m:=192) (z:=7176) (w:=48584) s289x9_10 s289x10_11
private theorem s289x11_12 : Sum (candidate 289) 2113 192 (-6756) := checked (by decide +kernel)
private theorem s289x12_13 : Sum (candidate 289) 2305 192 (-19122) := checked (by decide +kernel)
private theorem s289x13_14 : Sum (candidate 289) 2497 192 (-14583) := checked (by decide +kernel)
private theorem s289x12_14 : Sum (candidate 289) 2305 384 (-33705) := join (a:=2305) (n:=192) (m:=192) (z:=(-19122)) (w:=(-14583)) s289x12_13 s289x13_14
private theorem s289x11_14 : Sum (candidate 289) 2113 576 (-40461) := join (a:=2113) (n:=192) (m:=384) (z:=(-6756)) (w:=(-33705)) s289x11_12 s289x12_14
private theorem s289x9_14 : Sum (candidate 289) 1729 960 15299 := join (a:=1729) (n:=384) (m:=576) (z:=55760) (w:=(-40461)) s289x9_11 s289x11_14
private theorem s289x14_15 : Sum (candidate 289) 2689 192 (-14841) := checked (by decide +kernel)
private theorem s289x15_16 : Sum (candidate 289) 2881 192 (-6094) := checked (by decide +kernel)
private theorem s289x14_16 : Sum (candidate 289) 2689 384 (-20935) := join (a:=2689) (n:=192) (m:=192) (z:=(-14841)) (w:=(-6094)) s289x14_15 s289x15_16
private theorem s289x16_17 : Sum (candidate 289) 3073 192 41595 := checked (by decide +kernel)
private theorem s289x17_18 : Sum (candidate 289) 3265 192 36673 := checked (by decide +kernel)
private theorem s289x18_19 : Sum (candidate 289) 3457 6 1303 := checked (by decide +kernel)
private theorem s289x17_19 : Sum (candidate 289) 3265 198 37976 := join (a:=3265) (n:=192) (m:=6) (z:=36673) (w:=1303) s289x17_18 s289x18_19
private theorem s289x16_19 : Sum (candidate 289) 3073 390 79571 := join (a:=3073) (n:=192) (m:=198) (z:=41595) (w:=37976) s289x16_17 s289x17_19
private theorem s289x14_19 : Sum (candidate 289) 2689 774 58636 := join (a:=2689) (n:=384) (m:=390) (z:=(-20935)) (w:=79571) s289x14_16 s289x16_19
private theorem s289x9_19 : Sum (candidate 289) 1729 1734 73935 := join (a:=1729) (n:=960) (m:=774) (z:=15299) (w:=58636) s289x9_14 s289x14_19
private theorem s289x0_19 : Sum (candidate 289) 1 3462 40150 := join (a:=1) (n:=1728) (m:=1734) (z:=(-33785)) (w:=73935) s289x0_9 s289x9_19
private theorem p289x0_1 : Sum (page 289) 0 32 3187650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x1_2 : Sum (page 289) 32 32 (-2568643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x2_3 : Sum (page 289) 64 32 (-3282437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x1_3 : Sum (page 289) 32 64 (-5851080) := join (a:=32) (n:=32) (m:=32) (z:=(-2568643)) (w:=(-3282437)) p289x1_2 p289x2_3
private theorem p289x0_3 : Sum (page 289) 0 96 (-2663430) := join (a:=0) (n:=32) (m:=64) (z:=3187650) (w:=(-5851080)) p289x0_1 p289x1_3
private theorem p289x3_4 : Sum (page 289) 96 32 2328084 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x4_5 : Sum (page 289) 128 32 345994 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x3_5 : Sum (page 289) 96 64 2674078 := join (a:=96) (n:=32) (m:=32) (z:=2328084) (w:=345994) p289x3_4 p289x4_5
private theorem p289x5_6 : Sum (page 289) 160 32 112161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x6_7 : Sum (page 289) 192 32 (-1516438) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x5_7 : Sum (page 289) 160 64 (-1404277) := join (a:=160) (n:=32) (m:=32) (z:=112161) (w:=(-1516438)) p289x5_6 p289x6_7
private theorem p289x3_7 : Sum (page 289) 96 128 1269801 := join (a:=96) (n:=64) (m:=64) (z:=2674078) (w:=(-1404277)) p289x3_5 p289x5_7
private theorem p289x0_7 : Sum (page 289) 0 224 (-1393629) := join (a:=0) (n:=96) (m:=128) (z:=(-2663430)) (w:=1269801) p289x0_3 p289x3_7
private theorem p289x7_8 : Sum (page 289) 224 32 1673876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x8_9 : Sum (page 289) 256 32 1358494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x7_9 : Sum (page 289) 224 64 3032370 := join (a:=224) (n:=32) (m:=32) (z:=1673876) (w:=1358494) p289x7_8 p289x8_9
private theorem p289x9_10 : Sum (page 289) 288 32 (-2411610) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x10_11 : Sum (page 289) 320 32 (-777906) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x9_11 : Sum (page 289) 288 64 (-3189516) := join (a:=288) (n:=32) (m:=32) (z:=(-2411610)) (w:=(-777906)) p289x9_10 p289x10_11
private theorem p289x7_11 : Sum (page 289) 224 128 (-157146) := join (a:=224) (n:=64) (m:=64) (z:=3032370) (w:=(-3189516)) p289x7_9 p289x9_11
private theorem p289x11_12 : Sum (page 289) 352 32 1449301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x12_13 : Sum (page 289) 384 32 1108019 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x11_13 : Sum (page 289) 352 64 2557320 := join (a:=352) (n:=32) (m:=32) (z:=1449301) (w:=1108019) p289x11_12 p289x12_13
private theorem p289x13_14 : Sum (page 289) 416 32 (-34492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x14_15 : Sum (page 289) 448 32 (-770666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x13_15 : Sum (page 289) 416 64 (-805158) := join (a:=416) (n:=32) (m:=32) (z:=(-34492)) (w:=(-770666)) p289x13_14 p289x14_15
private theorem p289x11_15 : Sum (page 289) 352 128 1752162 := join (a:=352) (n:=64) (m:=64) (z:=2557320) (w:=(-805158)) p289x11_13 p289x13_15
private theorem p289x7_15 : Sum (page 289) 224 256 1595016 := join (a:=224) (n:=128) (m:=128) (z:=(-157146)) (w:=1752162) p289x7_11 p289x11_15
private theorem p289x0_15 : Sum (page 289) 0 480 201387 := join (a:=0) (n:=224) (m:=256) (z:=(-1393629)) (w:=1595016) p289x0_7 p289x7_15
private theorem p289x15_16 : Sum (page 289) 480 32 (-981642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x16_17 : Sum (page 289) 512 32 838954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x15_17 : Sum (page 289) 480 64 (-142688) := join (a:=480) (n:=32) (m:=32) (z:=(-981642)) (w:=838954) p289x15_16 p289x16_17
private theorem p289x17_18 : Sum (page 289) 544 32 (-1006203) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x18_19 : Sum (page 289) 576 32 (-19853) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x17_19 : Sum (page 289) 544 64 (-1026056) := join (a:=544) (n:=32) (m:=32) (z:=(-1006203)) (w:=(-19853)) p289x17_18 p289x18_19
private theorem p289x15_19 : Sum (page 289) 480 128 (-1168744) := join (a:=480) (n:=64) (m:=64) (z:=(-142688)) (w:=(-1026056)) p289x15_17 p289x17_19
private theorem p289x19_20 : Sum (page 289) 608 32 1681407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x20_21 : Sum (page 289) 640 32 146928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x19_21 : Sum (page 289) 608 64 1828335 := join (a:=608) (n:=32) (m:=32) (z:=1681407) (w:=146928) p289x19_20 p289x20_21
private theorem p289x21_22 : Sum (page 289) 672 32 (-209718) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x22_23 : Sum (page 289) 704 32 (-113196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x21_23 : Sum (page 289) 672 64 (-322914) := join (a:=672) (n:=32) (m:=32) (z:=(-209718)) (w:=(-113196)) p289x21_22 p289x22_23
private theorem p289x19_23 : Sum (page 289) 608 128 1505421 := join (a:=608) (n:=64) (m:=64) (z:=1828335) (w:=(-322914)) p289x19_21 p289x21_23
private theorem p289x15_23 : Sum (page 289) 480 256 336677 := join (a:=480) (n:=128) (m:=128) (z:=(-1168744)) (w:=1505421) p289x15_19 p289x19_23
private theorem p289x23_24 : Sum (page 289) 736 32 (-345331) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x24_25 : Sum (page 289) 768 32 (-489993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x23_25 : Sum (page 289) 736 64 (-835324) := join (a:=736) (n:=32) (m:=32) (z:=(-345331)) (w:=(-489993)) p289x23_24 p289x24_25
private theorem p289x25_26 : Sum (page 289) 800 32 (-351780) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x26_27 : Sum (page 289) 832 32 193344 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x25_27 : Sum (page 289) 800 64 (-158436) := join (a:=800) (n:=32) (m:=32) (z:=(-351780)) (w:=193344) p289x25_26 p289x26_27
private theorem p289x23_27 : Sum (page 289) 736 128 (-993760) := join (a:=736) (n:=64) (m:=64) (z:=(-835324)) (w:=(-158436)) p289x23_25 p289x25_27
private theorem p289x27_28 : Sum (page 289) 864 32 (-293792) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x28_29 : Sum (page 289) 896 32 219070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x27_29 : Sum (page 289) 864 64 (-74722) := join (a:=864) (n:=32) (m:=32) (z:=(-293792)) (w:=219070) p289x27_28 p289x28_29
private theorem p289x29_30 : Sum (page 289) 928 32 1012406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x30_31 : Sum (page 289) 960 16 267199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p289x29_31 : Sum (page 289) 928 48 1279605 := join (a:=928) (n:=32) (m:=16) (z:=1012406) (w:=267199) p289x29_30 p289x30_31
private theorem p289x27_31 : Sum (page 289) 864 112 1204883 := join (a:=864) (n:=64) (m:=48) (z:=(-74722)) (w:=1279605) p289x27_29 p289x29_31
private theorem p289x23_31 : Sum (page 289) 736 240 211123 := join (a:=736) (n:=128) (m:=112) (z:=(-993760)) (w:=1204883) p289x23_27 p289x27_31
private theorem p289x15_31 : Sum (page 289) 480 496 547800 := join (a:=480) (n:=256) (m:=240) (z:=336677) (w:=211123) p289x15_23 p289x23_31
private theorem p289x0_31 : Sum (page 289) 0 976 749187 := join (a:=0) (n:=480) (m:=496) (z:=201387) (w:=547800) p289x0_15 p289x15_31
private theorem r289 : Mixed 289 290 := rect_one (certify (K:=3462) (blocks:=976) (s:=40150) (t:=749187) (by decide +kernel) s289x0_19 p289x0_31 (by decide +kernel))
private theorem g289 : Mixed 290 293 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s293x0_1 : Sum (candidate 293) 1 192 (-8644) := checked (by decide +kernel)
private theorem s293x1_2 : Sum (candidate 293) 193 192 16013 := checked (by decide +kernel)
private theorem s293x0_2 : Sum (candidate 293) 1 384 7369 := join (a:=1) (n:=192) (m:=192) (z:=(-8644)) (w:=16013) s293x0_1 s293x1_2
private theorem s293x2_3 : Sum (candidate 293) 385 192 5250 := checked (by decide +kernel)
private theorem s293x3_4 : Sum (candidate 293) 577 192 (-28349) := checked (by decide +kernel)
private theorem s293x2_4 : Sum (candidate 293) 385 384 (-23099) := join (a:=385) (n:=192) (m:=192) (z:=5250) (w:=(-28349)) s293x2_3 s293x3_4
private theorem s293x0_4 : Sum (candidate 293) 1 768 (-15730) := join (a:=1) (n:=384) (m:=384) (z:=7369) (w:=(-23099)) s293x0_2 s293x2_4
private theorem s293x4_5 : Sum (candidate 293) 769 192 34827 := checked (by decide +kernel)
private theorem s293x5_6 : Sum (candidate 293) 961 192 (-33405) := checked (by decide +kernel)
private theorem s293x4_6 : Sum (candidate 293) 769 384 1422 := join (a:=769) (n:=192) (m:=192) (z:=34827) (w:=(-33405)) s293x4_5 s293x5_6
private theorem s293x6_7 : Sum (candidate 293) 1153 192 16046 := checked (by decide +kernel)
private theorem s293x7_8 : Sum (candidate 293) 1345 192 22169 := checked (by decide +kernel)
private theorem s293x8_9 : Sum (candidate 293) 1537 192 (-62348) := checked (by decide +kernel)
private theorem s293x7_9 : Sum (candidate 293) 1345 384 (-40179) := join (a:=1345) (n:=192) (m:=192) (z:=22169) (w:=(-62348)) s293x7_8 s293x8_9
private theorem s293x6_9 : Sum (candidate 293) 1153 576 (-24133) := join (a:=1153) (n:=192) (m:=384) (z:=16046) (w:=(-40179)) s293x6_7 s293x7_9
private theorem s293x4_9 : Sum (candidate 293) 769 960 (-22711) := join (a:=769) (n:=384) (m:=576) (z:=1422) (w:=(-24133)) s293x4_6 s293x6_9
private theorem s293x0_9 : Sum (candidate 293) 1 1728 (-38441) := join (a:=1) (n:=768) (m:=960) (z:=(-15730)) (w:=(-22711)) s293x0_4 s293x4_9
private theorem s293x9_10 : Sum (candidate 293) 1729 192 24806 := checked (by decide +kernel)
private theorem s293x10_11 : Sum (candidate 293) 1921 192 39683 := checked (by decide +kernel)
private theorem s293x9_11 : Sum (candidate 293) 1729 384 64489 := join (a:=1729) (n:=192) (m:=192) (z:=24806) (w:=39683) s293x9_10 s293x10_11
private theorem s293x11_12 : Sum (candidate 293) 2113 192 (-18396) := checked (by decide +kernel)
private theorem s293x12_13 : Sum (candidate 293) 2305 192 (-13338) := checked (by decide +kernel)
private theorem s293x11_13 : Sum (candidate 293) 2113 384 (-31734) := join (a:=2113) (n:=192) (m:=192) (z:=(-18396)) (w:=(-13338)) s293x11_12 s293x12_13
private theorem s293x9_13 : Sum (candidate 293) 1729 768 32755 := join (a:=1729) (n:=384) (m:=384) (z:=64489) (w:=(-31734)) s293x9_11 s293x11_13
private theorem s293x13_14 : Sum (candidate 293) 2497 192 (-18441) := checked (by decide +kernel)
private theorem s293x14_15 : Sum (candidate 293) 2689 192 (-14613) := checked (by decide +kernel)
private theorem s293x13_15 : Sum (candidate 293) 2497 384 (-33054) := join (a:=2497) (n:=192) (m:=192) (z:=(-18441)) (w:=(-14613)) s293x13_14 s293x14_15
private theorem s293x15_16 : Sum (candidate 293) 2881 192 1076 := checked (by decide +kernel)
private theorem s293x16_17 : Sum (candidate 293) 3073 192 54248 := checked (by decide +kernel)
private theorem s293x17_18 : Sum (candidate 293) 3265 150 22820 := checked (by decide +kernel)
private theorem s293x16_18 : Sum (candidate 293) 3073 342 77068 := join (a:=3073) (n:=192) (m:=150) (z:=54248) (w:=22820) s293x16_17 s293x17_18
private theorem s293x15_18 : Sum (candidate 293) 2881 534 78144 := join (a:=2881) (n:=192) (m:=342) (z:=1076) (w:=77068) s293x15_16 s293x16_18
private theorem s293x13_18 : Sum (candidate 293) 2497 918 45090 := join (a:=2497) (n:=384) (m:=534) (z:=(-33054)) (w:=78144) s293x13_15 s293x15_18
private theorem s293x9_18 : Sum (candidate 293) 1729 1686 77845 := join (a:=1729) (n:=768) (m:=918) (z:=32755) (w:=45090) s293x9_13 s293x13_18
private theorem s293x0_18 : Sum (candidate 293) 1 3414 39404 := join (a:=1) (n:=1728) (m:=1686) (z:=(-38441)) (w:=77845) s293x0_9 s293x9_18
private theorem p293x0_1 : Sum (page 293) 0 32 3144088 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x1_2 : Sum (page 293) 32 32 (-2533591) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x2_3 : Sum (page 293) 64 32 (-3237453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x1_3 : Sum (page 293) 32 64 (-5771044) := join (a:=32) (n:=32) (m:=32) (z:=(-2533591)) (w:=(-3237453)) p293x1_2 p293x2_3
private theorem p293x0_3 : Sum (page 293) 0 96 (-2626956) := join (a:=0) (n:=32) (m:=64) (z:=3144088) (w:=(-5771044)) p293x0_1 p293x1_3
private theorem p293x3_4 : Sum (page 293) 96 32 2296253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x4_5 : Sum (page 293) 128 32 341221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x3_5 : Sum (page 293) 96 64 2637474 := join (a:=96) (n:=32) (m:=32) (z:=2296253) (w:=341221) p293x3_4 p293x4_5
private theorem p293x5_6 : Sum (page 293) 160 32 110565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x6_7 : Sum (page 293) 192 32 (-1495751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x5_7 : Sum (page 293) 160 64 (-1385186) := join (a:=160) (n:=32) (m:=32) (z:=110565) (w:=(-1495751)) p293x5_6 p293x6_7
private theorem p293x3_7 : Sum (page 293) 96 128 1252288 := join (a:=96) (n:=64) (m:=64) (z:=2637474) (w:=(-1385186)) p293x3_5 p293x5_7
private theorem p293x0_7 : Sum (page 293) 0 224 (-1374668) := join (a:=0) (n:=96) (m:=128) (z:=(-2626956)) (w:=1252288) p293x0_3 p293x3_7
private theorem p293x7_8 : Sum (page 293) 224 32 1650966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x8_9 : Sum (page 293) 256 32 1339973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x7_9 : Sum (page 293) 224 64 2990939 := join (a:=224) (n:=32) (m:=32) (z:=1650966) (w:=1339973) p293x7_8 p293x8_9
private theorem p293x9_10 : Sum (page 293) 288 32 (-2378658) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x10_11 : Sum (page 293) 320 32 (-767285) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x9_11 : Sum (page 293) 288 64 (-3145943) := join (a:=288) (n:=32) (m:=32) (z:=(-2378658)) (w:=(-767285)) p293x9_10 p293x10_11
private theorem p293x7_11 : Sum (page 293) 224 128 (-155004) := join (a:=224) (n:=64) (m:=64) (z:=2990939) (w:=(-3145943)) p293x7_9 p293x9_11
private theorem p293x11_12 : Sum (page 293) 352 32 1429620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x12_13 : Sum (page 293) 384 32 1092900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x11_13 : Sum (page 293) 352 64 2522520 := join (a:=352) (n:=32) (m:=32) (z:=1429620) (w:=1092900) p293x11_12 p293x12_13
private theorem p293x13_14 : Sum (page 293) 416 32 (-34024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x14_15 : Sum (page 293) 448 32 (-760121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x13_15 : Sum (page 293) 416 64 (-794145) := join (a:=416) (n:=32) (m:=32) (z:=(-34024)) (w:=(-760121)) p293x13_14 p293x14_15
private theorem p293x11_15 : Sum (page 293) 352 128 1728375 := join (a:=352) (n:=64) (m:=64) (z:=2522520) (w:=(-794145)) p293x11_13 p293x13_15
private theorem p293x7_15 : Sum (page 293) 224 256 1573371 := join (a:=224) (n:=128) (m:=128) (z:=(-155004)) (w:=1728375) p293x7_11 p293x11_15
private theorem p293x0_15 : Sum (page 293) 0 480 198703 := join (a:=0) (n:=224) (m:=256) (z:=(-1374668)) (w:=1573371) p293x0_7 p293x7_15
private theorem p293x15_16 : Sum (page 293) 480 32 (-968200) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x16_17 : Sum (page 293) 512 32 827486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x15_17 : Sum (page 293) 480 64 (-140714) := join (a:=480) (n:=32) (m:=32) (z:=(-968200)) (w:=827486) p293x15_16 p293x16_17
private theorem p293x17_18 : Sum (page 293) 544 32 (-992455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x18_19 : Sum (page 293) 576 32 (-19592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x17_19 : Sum (page 293) 544 64 (-1012047) := join (a:=544) (n:=32) (m:=32) (z:=(-992455)) (w:=(-19592)) p293x17_18 p293x18_19
private theorem p293x15_19 : Sum (page 293) 480 128 (-1152761) := join (a:=480) (n:=64) (m:=64) (z:=(-140714)) (w:=(-1012047)) p293x15_17 p293x17_19
private theorem p293x19_20 : Sum (page 293) 608 32 1658464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x20_21 : Sum (page 293) 640 32 144856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x19_21 : Sum (page 293) 608 64 1803320 := join (a:=608) (n:=32) (m:=32) (z:=1658464) (w:=144856) p293x19_20 p293x20_21
private theorem p293x21_22 : Sum (page 293) 672 32 (-206892) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x22_23 : Sum (page 293) 704 32 (-111569) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x21_23 : Sum (page 293) 672 64 (-318461) := join (a:=672) (n:=32) (m:=32) (z:=(-206892)) (w:=(-111569)) p293x21_22 p293x22_23
private theorem p293x19_23 : Sum (page 293) 608 128 1484859 := join (a:=608) (n:=64) (m:=64) (z:=1803320) (w:=(-318461)) p293x19_21 p293x21_23
private theorem p293x15_23 : Sum (page 293) 480 256 332098 := join (a:=480) (n:=128) (m:=128) (z:=(-1152761)) (w:=1484859) p293x15_19 p293x19_23
private theorem p293x23_24 : Sum (page 293) 736 32 (-340597) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x24_25 : Sum (page 293) 768 32 (-483372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x23_25 : Sum (page 293) 736 64 (-823969) := join (a:=736) (n:=32) (m:=32) (z:=(-340597)) (w:=(-483372)) p293x23_24 p293x24_25
private theorem p293x25_26 : Sum (page 293) 800 32 (-346950) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x26_27 : Sum (page 293) 832 32 190832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x25_27 : Sum (page 293) 800 64 (-156118) := join (a:=800) (n:=32) (m:=32) (z:=(-346950)) (w:=190832) p293x25_26 p293x26_27
private theorem p293x23_27 : Sum (page 293) 736 128 (-980087) := join (a:=736) (n:=64) (m:=64) (z:=(-823969)) (w:=(-156118)) p293x23_25 p293x25_27
private theorem p293x27_28 : Sum (page 293) 864 32 (-289782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x28_29 : Sum (page 293) 896 32 216071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x27_29 : Sum (page 293) 864 64 (-73711) := join (a:=864) (n:=32) (m:=32) (z:=(-289782)) (w:=216071) p293x27_28 p293x28_29
private theorem p293x29_30 : Sum (page 293) 928 32 998439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x30_31 : Sum (page 293) 960 16 263547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p293x29_31 : Sum (page 293) 928 48 1261986 := join (a:=928) (n:=32) (m:=16) (z:=998439) (w:=263547) p293x29_30 p293x30_31
private theorem p293x27_31 : Sum (page 293) 864 112 1188275 := join (a:=864) (n:=64) (m:=48) (z:=(-73711)) (w:=1261986) p293x27_29 p293x29_31
private theorem p293x23_31 : Sum (page 293) 736 240 208188 := join (a:=736) (n:=128) (m:=112) (z:=(-980087)) (w:=1188275) p293x23_27 p293x27_31
private theorem p293x15_31 : Sum (page 293) 480 496 540286 := join (a:=480) (n:=256) (m:=240) (z:=332098) (w:=208188) p293x15_23 p293x23_31
private theorem p293x0_31 : Sum (page 293) 0 976 738989 := join (a:=0) (n:=480) (m:=496) (z:=198703) (w:=540286) p293x0_15 p293x15_31
private theorem r293 : Mixed 293 294 := rect_one (certify (K:=3414) (blocks:=976) (s:=39404) (t:=738989) (by decide +kernel) s293x0_18 p293x0_31 (by decide +kernel))
private theorem g293 : Mixed 294 307 := from_sparse (skip_interval (n:=13) (w:=0x2028400602038101a02058200a02) (by decide +kernel))
private theorem s307x0_1 : Sum (candidate 307) 1 192 (-10204) := checked (by decide +kernel)
private theorem s307x1_2 : Sum (candidate 307) 193 192 11012 := checked (by decide +kernel)
private theorem s307x0_2 : Sum (candidate 307) 1 384 808 := join (a:=1) (n:=192) (m:=192) (z:=(-10204)) (w:=11012) s307x0_1 s307x1_2
private theorem s307x2_3 : Sum (candidate 307) 385 192 22521 := checked (by decide +kernel)
private theorem s307x3_4 : Sum (candidate 307) 577 192 (-23437) := checked (by decide +kernel)
private theorem s307x2_4 : Sum (candidate 307) 385 384 (-916) := join (a:=385) (n:=192) (m:=192) (z:=22521) (w:=(-23437)) s307x2_3 s307x3_4
private theorem s307x0_4 : Sum (candidate 307) 1 768 (-108) := join (a:=1) (n:=384) (m:=384) (z:=808) (w:=(-916)) s307x0_2 s307x2_4
private theorem s307x4_5 : Sum (candidate 307) 769 192 7303 := checked (by decide +kernel)
private theorem s307x5_6 : Sum (candidate 307) 961 192 (-24658) := checked (by decide +kernel)
private theorem s307x4_6 : Sum (candidate 307) 769 384 (-17355) := join (a:=769) (n:=192) (m:=192) (z:=7303) (w:=(-24658)) s307x4_5 s307x5_6
private theorem s307x6_7 : Sum (candidate 307) 1153 192 40019 := checked (by decide +kernel)
private theorem s307x7_8 : Sum (candidate 307) 1345 192 (-23003) := checked (by decide +kernel)
private theorem s307x6_8 : Sum (candidate 307) 1153 384 17016 := join (a:=1153) (n:=192) (m:=192) (z:=40019) (w:=(-23003)) s307x6_7 s307x7_8
private theorem s307x4_8 : Sum (candidate 307) 769 768 (-339) := join (a:=769) (n:=384) (m:=384) (z:=(-17355)) (w:=17016) s307x4_6 s307x6_8
private theorem s307x0_8 : Sum (candidate 307) 1 1536 (-447) := join (a:=1) (n:=768) (m:=768) (z:=(-108)) (w:=(-339)) s307x0_4 s307x4_8
private theorem s307x8_9 : Sum (candidate 307) 1537 192 (-46568) := checked (by decide +kernel)
private theorem s307x9_10 : Sum (candidate 307) 1729 192 56803 := checked (by decide +kernel)
private theorem s307x8_10 : Sum (candidate 307) 1537 384 10235 := join (a:=1537) (n:=192) (m:=192) (z:=(-46568)) (w:=56803) s307x8_9 s307x9_10
private theorem s307x10_11 : Sum (candidate 307) 1921 192 19575 := checked (by decide +kernel)
private theorem s307x11_12 : Sum (candidate 307) 2113 192 (-26398) := checked (by decide +kernel)
private theorem s307x10_12 : Sum (candidate 307) 1921 384 (-6823) := join (a:=1921) (n:=192) (m:=192) (z:=19575) (w:=(-26398)) s307x10_11 s307x11_12
private theorem s307x8_12 : Sum (candidate 307) 1537 768 3412 := join (a:=1537) (n:=384) (m:=384) (z:=10235) (w:=(-6823)) s307x8_10 s307x10_12
private theorem s307x12_13 : Sum (candidate 307) 2305 192 (-15558) := checked (by decide +kernel)
private theorem s307x13_14 : Sum (candidate 307) 2497 192 (-17320) := checked (by decide +kernel)
private theorem s307x12_14 : Sum (candidate 307) 2305 384 (-32878) := join (a:=2305) (n:=192) (m:=192) (z:=(-15558)) (w:=(-17320)) s307x12_13 s307x13_14
private theorem s307x14_15 : Sum (candidate 307) 2689 192 (-7903) := checked (by decide +kernel)
private theorem s307x15_16 : Sum (candidate 307) 2881 192 39679 := checked (by decide +kernel)
private theorem s307x16_17 : Sum (candidate 307) 3073 187 35754 := checked (by decide +kernel)
private theorem s307x15_17 : Sum (candidate 307) 2881 379 75433 := join (a:=2881) (n:=192) (m:=187) (z:=39679) (w:=35754) s307x15_16 s307x16_17
private theorem s307x14_17 : Sum (candidate 307) 2689 571 67530 := join (a:=2689) (n:=192) (m:=379) (z:=(-7903)) (w:=75433) s307x14_15 s307x15_17
private theorem s307x12_17 : Sum (candidate 307) 2305 955 34652 := join (a:=2305) (n:=384) (m:=571) (z:=(-32878)) (w:=67530) s307x12_14 s307x14_17
private theorem s307x8_17 : Sum (candidate 307) 1537 1723 38064 := join (a:=1537) (n:=768) (m:=955) (z:=3412) (w:=34652) s307x8_12 s307x12_17
private theorem s307x0_17 : Sum (candidate 307) 1 3259 37617 := join (a:=1) (n:=1536) (m:=1723) (z:=(-447)) (w:=38064) s307x0_8 s307x8_17
private theorem p307x0_1 : Sum (page 307) 0 32 3000746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x1_2 : Sum (page 307) 32 32 (-2418161) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x2_3 : Sum (page 307) 64 32 (-3089926) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x1_3 : Sum (page 307) 32 64 (-5508087) := join (a:=32) (n:=32) (m:=32) (z:=(-2418161)) (w:=(-3089926)) p307x1_2 p307x2_3
private theorem p307x0_3 : Sum (page 307) 0 96 (-2507341) := join (a:=0) (n:=32) (m:=64) (z:=3000746) (w:=(-5508087)) p307x0_1 p307x1_3
private theorem p307x3_4 : Sum (page 307) 96 32 2191564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x4_5 : Sum (page 307) 128 32 325609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x3_5 : Sum (page 307) 96 64 2517173 := join (a:=96) (n:=32) (m:=32) (z:=2191564) (w:=325609) p307x3_4 p307x4_5
private theorem p307x5_6 : Sum (page 307) 160 32 105602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x6_7 : Sum (page 307) 192 32 (-1427463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x5_7 : Sum (page 307) 160 64 (-1321861) := join (a:=160) (n:=32) (m:=32) (z:=105602) (w:=(-1427463)) p307x5_6 p307x6_7
private theorem p307x3_7 : Sum (page 307) 96 128 1195312 := join (a:=96) (n:=64) (m:=64) (z:=2517173) (w:=(-1321861)) p307x3_5 p307x5_7
private theorem p307x0_7 : Sum (page 307) 0 224 (-1312029) := join (a:=0) (n:=96) (m:=128) (z:=(-2507341)) (w:=1195312) p307x0_3 p307x3_7
private theorem p307x7_8 : Sum (page 307) 224 32 1575760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x8_9 : Sum (page 307) 256 32 1278775 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x7_9 : Sum (page 307) 224 64 2854535 := join (a:=224) (n:=32) (m:=32) (z:=1575760) (w:=1278775) p307x7_8 p307x8_9
private theorem p307x9_10 : Sum (page 307) 288 32 (-2270127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x10_11 : Sum (page 307) 320 32 (-732284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x9_11 : Sum (page 307) 288 64 (-3002411) := join (a:=288) (n:=32) (m:=32) (z:=(-2270127)) (w:=(-732284)) p307x9_10 p307x10_11
private theorem p307x7_11 : Sum (page 307) 224 128 (-147876) := join (a:=224) (n:=64) (m:=64) (z:=2854535) (w:=(-3002411)) p307x7_9 p307x9_11
private theorem p307x11_12 : Sum (page 307) 352 32 1364408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x12_13 : Sum (page 307) 384 32 1043070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x11_13 : Sum (page 307) 352 64 2407478 := join (a:=352) (n:=32) (m:=32) (z:=1364408) (w:=1043070) p307x11_12 p307x12_13
private theorem p307x13_14 : Sum (page 307) 416 32 (-32423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x14_15 : Sum (page 307) 448 32 (-725394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x13_15 : Sum (page 307) 416 64 (-757817) := join (a:=416) (n:=32) (m:=32) (z:=(-32423)) (w:=(-725394)) p307x13_14 p307x14_15
private theorem p307x11_15 : Sum (page 307) 352 128 1649661 := join (a:=352) (n:=64) (m:=64) (z:=2407478) (w:=(-757817)) p307x11_13 p307x13_15
private theorem p307x7_15 : Sum (page 307) 224 256 1501785 := join (a:=224) (n:=128) (m:=128) (z:=(-147876)) (w:=1649661) p307x7_11 p307x11_15
private theorem p307x0_15 : Sum (page 307) 0 480 189756 := join (a:=0) (n:=224) (m:=256) (z:=(-1312029)) (w:=1501785) p307x0_7 p307x7_15
private theorem p307x15_16 : Sum (page 307) 480 32 (-923986) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x16_17 : Sum (page 307) 512 32 789770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x15_17 : Sum (page 307) 480 64 (-134216) := join (a:=480) (n:=32) (m:=32) (z:=(-923986)) (w:=789770) p307x15_16 p307x16_17
private theorem p307x17_18 : Sum (page 307) 544 32 (-947213) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x18_19 : Sum (page 307) 576 32 (-18713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x17_19 : Sum (page 307) 544 64 (-965926) := join (a:=544) (n:=32) (m:=32) (z:=(-947213)) (w:=(-18713)) p307x17_18 p307x18_19
private theorem p307x15_19 : Sum (page 307) 480 128 (-1100142) := join (a:=480) (n:=64) (m:=64) (z:=(-134216)) (w:=(-965926)) p307x15_17 p307x17_19
private theorem p307x19_20 : Sum (page 307) 608 32 1582774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x20_21 : Sum (page 307) 640 32 138321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x19_21 : Sum (page 307) 608 64 1721095 := join (a:=608) (n:=32) (m:=32) (z:=1582774) (w:=138321) p307x19_20 p307x20_21
private theorem p307x21_22 : Sum (page 307) 672 32 (-197446) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x22_23 : Sum (page 307) 704 32 (-106530) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x21_23 : Sum (page 307) 672 64 (-303976) := join (a:=672) (n:=32) (m:=32) (z:=(-197446)) (w:=(-106530)) p307x21_22 p307x22_23
private theorem p307x19_23 : Sum (page 307) 608 128 1417119 := join (a:=608) (n:=64) (m:=64) (z:=1721095) (w:=(-303976)) p307x19_21 p307x21_23
private theorem p307x15_23 : Sum (page 307) 480 256 316977 := join (a:=480) (n:=128) (m:=128) (z:=(-1100142)) (w:=1417119) p307x15_19 p307x19_23
private theorem p307x23_24 : Sum (page 307) 736 32 (-325027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x24_25 : Sum (page 307) 768 32 (-461312) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x23_25 : Sum (page 307) 736 64 (-786339) := join (a:=736) (n:=32) (m:=32) (z:=(-325027)) (w:=(-461312)) p307x23_24 p307x24_25
private theorem p307x25_26 : Sum (page 307) 800 32 (-331133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x26_27 : Sum (page 307) 832 32 182022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x25_27 : Sum (page 307) 800 64 (-149111) := join (a:=800) (n:=32) (m:=32) (z:=(-331133)) (w:=182022) p307x25_26 p307x26_27
private theorem p307x23_27 : Sum (page 307) 736 128 (-935450) := join (a:=736) (n:=64) (m:=64) (z:=(-786339)) (w:=(-149111)) p307x23_25 p307x25_27
private theorem p307x27_28 : Sum (page 307) 864 32 (-276558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x28_29 : Sum (page 307) 896 32 206262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x27_29 : Sum (page 307) 864 64 (-70296) := join (a:=864) (n:=32) (m:=32) (z:=(-276558)) (w:=206262) p307x27_28 p307x28_29
private theorem p307x29_30 : Sum (page 307) 928 32 952943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x30_31 : Sum (page 307) 960 16 251506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p307x29_31 : Sum (page 307) 928 48 1204449 := join (a:=928) (n:=32) (m:=16) (z:=952943) (w:=251506) p307x29_30 p307x30_31
private theorem p307x27_31 : Sum (page 307) 864 112 1134153 := join (a:=864) (n:=64) (m:=48) (z:=(-70296)) (w:=1204449) p307x27_29 p307x29_31
private theorem p307x23_31 : Sum (page 307) 736 240 198703 := join (a:=736) (n:=128) (m:=112) (z:=(-935450)) (w:=1134153) p307x23_27 p307x27_31
private theorem p307x15_31 : Sum (page 307) 480 496 515680 := join (a:=480) (n:=256) (m:=240) (z:=316977) (w:=198703) p307x15_23 p307x23_31
private theorem p307x0_31 : Sum (page 307) 0 976 705436 := join (a:=0) (n:=480) (m:=496) (z:=189756) (w:=515680) p307x0_15 p307x15_31
private theorem r307 : Mixed 307 308 := rect_one (certify (K:=3259) (blocks:=976) (s:=37617) (t:=705436) (by decide +kernel) s307x0_17 p307x0_31 (by decide +kernel))
private theorem g307 : Mixed 308 311 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s311x0_1 : Sum (candidate 311) 1 192 (-9848) := checked (by decide +kernel)
private theorem s311x1_2 : Sum (candidate 311) 193 192 10755 := checked (by decide +kernel)
private theorem s311x0_2 : Sum (candidate 311) 1 384 907 := join (a:=1) (n:=192) (m:=192) (z:=(-9848)) (w:=10755) s311x0_1 s311x1_2
private theorem s311x2_3 : Sum (candidate 311) 385 192 22041 := checked (by decide +kernel)
private theorem s311x3_4 : Sum (candidate 311) 577 192 (-21041) := checked (by decide +kernel)
private theorem s311x2_4 : Sum (candidate 311) 385 384 1000 := join (a:=385) (n:=192) (m:=192) (z:=22041) (w:=(-21041)) s311x2_3 s311x3_4
private theorem s311x0_4 : Sum (candidate 311) 1 768 1907 := join (a:=1) (n:=384) (m:=384) (z:=907) (w:=1000) s311x0_2 s311x2_4
private theorem s311x4_5 : Sum (candidate 311) 769 192 703 := checked (by decide +kernel)
private theorem s311x5_6 : Sum (candidate 311) 961 192 (-18475) := checked (by decide +kernel)
private theorem s311x4_6 : Sum (candidate 311) 769 384 (-17772) := join (a:=769) (n:=192) (m:=192) (z:=703) (w:=(-18475)) s311x4_5 s311x5_6
private theorem s311x6_7 : Sum (candidate 311) 1153 192 42822 := checked (by decide +kernel)
private theorem s311x7_8 : Sum (candidate 311) 1345 192 (-35979) := checked (by decide +kernel)
private theorem s311x6_8 : Sum (candidate 311) 1153 384 6843 := join (a:=1153) (n:=192) (m:=192) (z:=42822) (w:=(-35979)) s311x6_7 s311x7_8
private theorem s311x4_8 : Sum (candidate 311) 769 768 (-10929) := join (a:=769) (n:=384) (m:=384) (z:=(-17772)) (w:=6843) s311x4_6 s311x6_8
private theorem s311x0_8 : Sum (candidate 311) 1 1536 (-9022) := join (a:=1) (n:=768) (m:=768) (z:=1907) (w:=(-10929)) s311x0_4 s311x4_8
private theorem s311x8_9 : Sum (candidate 311) 1537 192 (-34461) := checked (by decide +kernel)
private theorem s311x9_10 : Sum (candidate 311) 1729 192 56815 := checked (by decide +kernel)
private theorem s311x8_10 : Sum (candidate 311) 1537 384 22354 := join (a:=1537) (n:=192) (m:=192) (z:=(-34461)) (w:=56815) s311x8_9 s311x9_10
private theorem s311x10_11 : Sum (candidate 311) 1921 192 9858 := checked (by decide +kernel)
private theorem s311x11_12 : Sum (candidate 311) 2113 192 (-25188) := checked (by decide +kernel)
private theorem s311x10_12 : Sum (candidate 311) 1921 384 (-15330) := join (a:=1921) (n:=192) (m:=192) (z:=9858) (w:=(-25188)) s311x10_11 s311x11_12
private theorem s311x8_12 : Sum (candidate 311) 1537 768 7024 := join (a:=1537) (n:=384) (m:=384) (z:=22354) (w:=(-15330)) s311x8_10 s311x10_12
private theorem s311x12_13 : Sum (candidate 311) 2305 192 (-14711) := checked (by decide +kernel)
private theorem s311x13_14 : Sum (candidate 311) 2497 192 (-15858) := checked (by decide +kernel)
private theorem s311x12_14 : Sum (candidate 311) 2305 384 (-30569) := join (a:=2305) (n:=192) (m:=192) (z:=(-14711)) (w:=(-15858)) s311x12_13 s311x13_14
private theorem s311x14_15 : Sum (candidate 311) 2689 192 (-3205) := checked (by decide +kernel)
private theorem s311x15_16 : Sum (candidate 311) 2881 192 50450 := checked (by decide +kernel)
private theorem s311x16_17 : Sum (candidate 311) 3073 145 22378 := checked (by decide +kernel)
private theorem s311x15_17 : Sum (candidate 311) 2881 337 72828 := join (a:=2881) (n:=192) (m:=145) (z:=50450) (w:=22378) s311x15_16 s311x16_17
private theorem s311x14_17 : Sum (candidate 311) 2689 529 69623 := join (a:=2689) (n:=192) (m:=337) (z:=(-3205)) (w:=72828) s311x14_15 s311x15_17
private theorem s311x12_17 : Sum (candidate 311) 2305 913 39054 := join (a:=2305) (n:=384) (m:=529) (z:=(-30569)) (w:=69623) s311x12_14 s311x14_17
private theorem s311x8_17 : Sum (candidate 311) 1537 1681 46078 := join (a:=1537) (n:=768) (m:=913) (z:=7024) (w:=39054) s311x8_12 s311x12_17
private theorem s311x0_17 : Sum (candidate 311) 1 3217 37056 := join (a:=1) (n:=1536) (m:=1681) (z:=(-9022)) (w:=46078) s311x0_8 s311x8_17
private theorem p311x0_1 : Sum (page 311) 0 32 2962163 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x1_2 : Sum (page 311) 32 32 (-2386985) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x2_3 : Sum (page 311) 64 32 (-3050142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x1_3 : Sum (page 311) 32 64 (-5437127) := join (a:=32) (n:=32) (m:=32) (z:=(-2386985)) (w:=(-3050142)) p311x1_2 p311x2_3
private theorem p311x0_3 : Sum (page 311) 0 96 (-2474964) := join (a:=0) (n:=32) (m:=64) (z:=2962163) (w:=(-5437127)) p311x0_1 p311x1_3
private theorem p311x3_4 : Sum (page 311) 96 32 2163403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x4_5 : Sum (page 311) 128 32 321424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x3_5 : Sum (page 311) 96 64 2484827 := join (a:=96) (n:=32) (m:=32) (z:=2163403) (w:=321424) p311x3_4 p311x4_5
private theorem p311x5_6 : Sum (page 311) 160 32 104194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x6_7 : Sum (page 311) 192 32 (-1409196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x5_7 : Sum (page 311) 160 64 (-1305002) := join (a:=160) (n:=32) (m:=32) (z:=104194) (w:=(-1409196)) p311x5_6 p311x6_7
private theorem p311x3_7 : Sum (page 311) 96 128 1179825 := join (a:=96) (n:=64) (m:=64) (z:=2484827) (w:=(-1305002)) p311x3_5 p311x5_7
private theorem p311x0_7 : Sum (page 311) 0 224 (-1295139) := join (a:=0) (n:=96) (m:=128) (z:=(-2474964)) (w:=1179825) p311x0_3 p311x3_7
private theorem p311x7_8 : Sum (page 311) 224 32 1555472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x8_9 : Sum (page 311) 256 32 1262274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x7_9 : Sum (page 311) 224 64 2817746 := join (a:=224) (n:=32) (m:=32) (z:=1555472) (w:=1262274) p311x7_8 p311x8_9
private theorem p311x9_10 : Sum (page 311) 288 32 (-2240937) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x10_11 : Sum (page 311) 320 32 (-722845) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x9_11 : Sum (page 311) 288 64 (-2963782) := join (a:=288) (n:=32) (m:=32) (z:=(-2240937)) (w:=(-722845)) p311x9_10 p311x10_11
private theorem p311x7_11 : Sum (page 311) 224 128 (-146036) := join (a:=224) (n:=64) (m:=64) (z:=2817746) (w:=(-2963782)) p311x7_9 p311x9_11
private theorem p311x11_12 : Sum (page 311) 352 32 1346855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x12_13 : Sum (page 311) 384 32 1029674 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x11_13 : Sum (page 311) 352 64 2376529 := join (a:=352) (n:=32) (m:=32) (z:=1346855) (w:=1029674) p311x11_12 p311x12_13
private theorem p311x13_14 : Sum (page 311) 416 32 (-32092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x14_15 : Sum (page 311) 448 32 (-716089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x13_15 : Sum (page 311) 416 64 (-748181) := join (a:=416) (n:=32) (m:=32) (z:=(-32092)) (w:=(-716089)) p311x13_14 p311x14_15
private theorem p311x11_15 : Sum (page 311) 352 128 1628348 := join (a:=352) (n:=64) (m:=64) (z:=2376529) (w:=(-748181)) p311x11_13 p311x13_15
private theorem p311x7_15 : Sum (page 311) 224 256 1482312 := join (a:=224) (n:=128) (m:=128) (z:=(-146036)) (w:=1628348) p311x7_11 p311x11_15
private theorem p311x0_15 : Sum (page 311) 0 480 187173 := join (a:=0) (n:=224) (m:=256) (z:=(-1295139)) (w:=1482312) p311x0_7 p311x7_15
private theorem p311x15_16 : Sum (page 311) 480 32 (-912181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x16_17 : Sum (page 311) 512 32 779613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x15_17 : Sum (page 311) 480 64 (-132568) := join (a:=480) (n:=32) (m:=32) (z:=(-912181)) (w:=779613) p311x15_16 p311x16_17
private theorem p311x17_18 : Sum (page 311) 544 32 (-934950) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x18_19 : Sum (page 311) 576 32 (-18462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x17_19 : Sum (page 311) 544 64 (-953412) := join (a:=544) (n:=32) (m:=32) (z:=(-934950)) (w:=(-18462)) p311x17_18 p311x18_19
private theorem p311x15_19 : Sum (page 311) 480 128 (-1085980) := join (a:=480) (n:=64) (m:=64) (z:=(-132568)) (w:=(-953412)) p311x15_17 p311x17_19
private theorem p311x19_20 : Sum (page 311) 608 32 1562408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x20_21 : Sum (page 311) 640 32 136442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x19_21 : Sum (page 311) 608 64 1698850 := join (a:=608) (n:=32) (m:=32) (z:=1562408) (w:=136442) p311x19_20 p311x20_21
private theorem p311x21_22 : Sum (page 311) 672 32 (-194887) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x22_23 : Sum (page 311) 704 32 (-105014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x21_23 : Sum (page 311) 672 64 (-299901) := join (a:=672) (n:=32) (m:=32) (z:=(-194887)) (w:=(-105014)) p311x21_22 p311x22_23
private theorem p311x19_23 : Sum (page 311) 608 128 1398949 := join (a:=608) (n:=64) (m:=64) (z:=1698850) (w:=(-299901)) p311x19_21 p311x21_23
private theorem p311x15_23 : Sum (page 311) 480 256 312969 := join (a:=480) (n:=128) (m:=128) (z:=(-1085980)) (w:=1398949) p311x15_19 p311x19_23
private theorem p311x23_24 : Sum (page 311) 736 32 (-320823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x24_25 : Sum (page 311) 768 32 (-455351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x23_25 : Sum (page 311) 736 64 (-776174) := join (a:=736) (n:=32) (m:=32) (z:=(-320823)) (w:=(-455351)) p311x23_24 p311x24_25
private theorem p311x25_26 : Sum (page 311) 800 32 (-326904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x26_27 : Sum (page 311) 832 32 179742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x25_27 : Sum (page 311) 800 64 (-147162) := join (a:=800) (n:=32) (m:=32) (z:=(-326904)) (w:=179742) p311x25_26 p311x26_27
private theorem p311x23_27 : Sum (page 311) 736 128 (-923336) := join (a:=736) (n:=64) (m:=64) (z:=(-776174)) (w:=(-147162)) p311x23_25 p311x25_27
private theorem p311x27_28 : Sum (page 311) 864 32 (-273005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x28_29 : Sum (page 311) 896 32 203568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x27_29 : Sum (page 311) 864 64 (-69437) := join (a:=864) (n:=32) (m:=32) (z:=(-273005)) (w:=203568) p311x27_28 p311x28_29
private theorem p311x29_30 : Sum (page 311) 928 32 940776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x30_31 : Sum (page 311) 960 16 248276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p311x29_31 : Sum (page 311) 928 48 1189052 := join (a:=928) (n:=32) (m:=16) (z:=940776) (w:=248276) p311x29_30 p311x30_31
private theorem p311x27_31 : Sum (page 311) 864 112 1119615 := join (a:=864) (n:=64) (m:=48) (z:=(-69437)) (w:=1189052) p311x27_29 p311x29_31
private theorem p311x23_31 : Sum (page 311) 736 240 196279 := join (a:=736) (n:=128) (m:=112) (z:=(-923336)) (w:=1119615) p311x23_27 p311x27_31
private theorem p311x15_31 : Sum (page 311) 480 496 509248 := join (a:=480) (n:=256) (m:=240) (z:=312969) (w:=196279) p311x15_23 p311x23_31
private theorem p311x0_31 : Sum (page 311) 0 976 696421 := join (a:=0) (n:=480) (m:=496) (z:=187173) (w:=509248) p311x0_15 p311x15_31
private theorem r311 : Mixed 311 312 := rect_one (certify (K:=3217) (blocks:=976) (s:=37056) (t:=696421) (by decide +kernel) s311x0_17 p311x0_31 (by decide +kernel))
private theorem g311 : Mixed 312 313 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s313x0_1 : Sum (candidate 313) 1 192 (-8511) := checked (by decide +kernel)
private theorem s313x1_2 : Sum (candidate 313) 193 192 9603 := checked (by decide +kernel)
private theorem s313x0_2 : Sum (candidate 313) 1 384 1092 := join (a:=1) (n:=192) (m:=192) (z:=(-8511)) (w:=9603) s313x0_1 s313x1_2
private theorem s313x2_3 : Sum (candidate 313) 385 192 21062 := checked (by decide +kernel)
private theorem s313x3_4 : Sum (candidate 313) 577 192 (-18345) := checked (by decide +kernel)
private theorem s313x2_4 : Sum (candidate 313) 385 384 2717 := join (a:=385) (n:=192) (m:=192) (z:=21062) (w:=(-18345)) s313x2_3 s313x3_4
private theorem s313x0_4 : Sum (candidate 313) 1 768 3809 := join (a:=1) (n:=384) (m:=384) (z:=1092) (w:=2717) s313x0_2 s313x2_4
private theorem s313x4_5 : Sum (candidate 313) 769 192 (-2783) := checked (by decide +kernel)
private theorem s313x5_6 : Sum (candidate 313) 961 192 (-15192) := checked (by decide +kernel)
private theorem s313x4_6 : Sum (candidate 313) 769 384 (-17975) := join (a:=769) (n:=192) (m:=192) (z:=(-2783)) (w:=(-15192)) s313x4_5 s313x5_6
private theorem s313x6_7 : Sum (candidate 313) 1153 192 44356 := checked (by decide +kernel)
private theorem s313x7_8 : Sum (candidate 313) 1345 192 (-42038) := checked (by decide +kernel)
private theorem s313x6_8 : Sum (candidate 313) 1153 384 2318 := join (a:=1153) (n:=192) (m:=192) (z:=44356) (w:=(-42038)) s313x6_7 s313x7_8
private theorem s313x4_8 : Sum (candidate 313) 769 768 (-15657) := join (a:=769) (n:=384) (m:=384) (z:=(-17975)) (w:=2318) s313x4_6 s313x6_8
private theorem s313x0_8 : Sum (candidate 313) 1 1536 (-11848) := join (a:=1) (n:=768) (m:=768) (z:=3809) (w:=(-15657)) s313x0_4 s313x4_8
private theorem s313x8_9 : Sum (candidate 313) 1537 192 (-27828) := checked (by decide +kernel)
private theorem s313x9_10 : Sum (candidate 313) 1729 192 54990 := checked (by decide +kernel)
private theorem s313x8_10 : Sum (candidate 313) 1537 384 27162 := join (a:=1537) (n:=192) (m:=192) (z:=(-27828)) (w:=54990) s313x8_9 s313x9_10
private theorem s313x10_11 : Sum (candidate 313) 1921 192 3628 := checked (by decide +kernel)
private theorem s313x11_12 : Sum (candidate 313) 2113 192 (-22385) := checked (by decide +kernel)
private theorem s313x10_12 : Sum (candidate 313) 1921 384 (-18757) := join (a:=1921) (n:=192) (m:=192) (z:=3628) (w:=(-22385)) s313x10_11 s313x11_12
private theorem s313x8_12 : Sum (candidate 313) 1537 768 8405 := join (a:=1537) (n:=384) (m:=384) (z:=27162) (w:=(-18757)) s313x8_10 s313x10_12
private theorem s313x12_13 : Sum (candidate 313) 2305 192 (-16116) := checked (by decide +kernel)
private theorem s313x13_14 : Sum (candidate 313) 2497 192 (-15528) := checked (by decide +kernel)
private theorem s313x12_14 : Sum (candidate 313) 2305 384 (-31644) := join (a:=2305) (n:=192) (m:=192) (z:=(-16116)) (w:=(-15528)) s313x12_13 s313x13_14
private theorem s313x14_15 : Sum (candidate 313) 2689 192 295 := checked (by decide +kernel)
private theorem s313x15_16 : Sum (candidate 313) 2881 192 54492 := checked (by decide +kernel)
private theorem s313x16_17 : Sum (candidate 313) 3073 124 17368 := checked (by decide +kernel)
private theorem s313x15_17 : Sum (candidate 313) 2881 316 71860 := join (a:=2881) (n:=192) (m:=124) (z:=54492) (w:=17368) s313x15_16 s313x16_17
private theorem s313x14_17 : Sum (candidate 313) 2689 508 72155 := join (a:=2689) (n:=192) (m:=316) (z:=295) (w:=71860) s313x14_15 s313x15_17
private theorem s313x12_17 : Sum (candidate 313) 2305 892 40511 := join (a:=2305) (n:=384) (m:=508) (z:=(-31644)) (w:=72155) s313x12_14 s313x14_17
private theorem s313x8_17 : Sum (candidate 313) 1537 1660 48916 := join (a:=1537) (n:=768) (m:=892) (z:=8405) (w:=40511) s313x8_12 s313x12_17
private theorem s313x0_17 : Sum (candidate 313) 1 3196 37068 := join (a:=1) (n:=1536) (m:=1660) (z:=(-11848)) (w:=48916) s313x0_8 s313x8_17
private theorem p313x0_1 : Sum (page 313) 0 32 2943204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x1_2 : Sum (page 313) 32 32 (-2371661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x2_3 : Sum (page 313) 64 32 (-3030680) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x1_3 : Sum (page 313) 32 64 (-5402341) := join (a:=32) (n:=32) (m:=32) (z:=(-2371661)) (w:=(-3030680)) p313x1_2 p313x2_3
private theorem p313x0_3 : Sum (page 313) 0 96 (-2459137) := join (a:=0) (n:=32) (m:=64) (z:=2943204) (w:=(-5402341)) p313x0_1 p313x1_3
private theorem p313x3_4 : Sum (page 313) 96 32 2149545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x4_5 : Sum (page 313) 128 32 319407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x3_5 : Sum (page 313) 96 64 2468952 := join (a:=96) (n:=32) (m:=32) (z:=2149545) (w:=319407) p313x3_4 p313x4_5
private theorem p313x5_6 : Sum (page 313) 160 32 103517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x6_7 : Sum (page 313) 192 32 (-1400216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x5_7 : Sum (page 313) 160 64 (-1296699) := join (a:=160) (n:=32) (m:=32) (z:=103517) (w:=(-1400216)) p313x5_6 p313x6_7
private theorem p313x3_7 : Sum (page 313) 96 128 1172253 := join (a:=96) (n:=64) (m:=64) (z:=2468952) (w:=(-1296699)) p313x3_5 p313x5_7
private theorem p313x0_7 : Sum (page 313) 0 224 (-1286884) := join (a:=0) (n:=96) (m:=128) (z:=(-2459137)) (w:=1172253) p313x0_3 p313x3_7
private theorem p313x7_8 : Sum (page 313) 224 32 1545480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x8_9 : Sum (page 313) 256 32 1254225 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x7_9 : Sum (page 313) 224 64 2799705 := join (a:=224) (n:=32) (m:=32) (z:=1545480) (w:=1254225) p313x7_8 p313x8_9
private theorem p313x9_10 : Sum (page 313) 288 32 (-2226715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x10_11 : Sum (page 313) 320 32 (-718305) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x9_11 : Sum (page 313) 288 64 (-2945020) := join (a:=288) (n:=32) (m:=32) (z:=(-2226715)) (w:=(-718305)) p313x9_10 p313x10_11
private theorem p313x7_11 : Sum (page 313) 224 128 (-145315) := join (a:=224) (n:=64) (m:=64) (z:=2799705) (w:=(-2945020)) p313x7_9 p313x9_11
private theorem p313x11_12 : Sum (page 313) 352 32 1338243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x12_13 : Sum (page 313) 384 32 1023086 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x11_13 : Sum (page 313) 352 64 2361329 := join (a:=352) (n:=32) (m:=32) (z:=1338243) (w:=1023086) p313x11_12 p313x12_13
private theorem p313x13_14 : Sum (page 313) 416 32 (-31782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x14_15 : Sum (page 313) 448 32 (-711524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x13_15 : Sum (page 313) 416 64 (-743306) := join (a:=416) (n:=32) (m:=32) (z:=(-31782)) (w:=(-711524)) p313x13_14 p313x14_15
private theorem p313x11_15 : Sum (page 313) 352 128 1618023 := join (a:=352) (n:=64) (m:=64) (z:=2361329) (w:=(-743306)) p313x11_13 p313x13_15
private theorem p313x7_15 : Sum (page 313) 224 256 1472708 := join (a:=224) (n:=128) (m:=128) (z:=(-145315)) (w:=1618023) p313x7_11 p313x11_15
private theorem p313x0_15 : Sum (page 313) 0 480 185824 := join (a:=0) (n:=224) (m:=256) (z:=(-1286884)) (w:=1472708) p313x0_7 p313x7_15
private theorem p313x15_16 : Sum (page 313) 480 32 (-906359) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x16_17 : Sum (page 313) 512 32 774627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x15_17 : Sum (page 313) 480 64 (-131732) := join (a:=480) (n:=32) (m:=32) (z:=(-906359)) (w:=774627) p313x15_16 p313x16_17
private theorem p313x17_18 : Sum (page 313) 544 32 (-929091) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x18_19 : Sum (page 313) 576 32 (-18359) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x17_19 : Sum (page 313) 544 64 (-947450) := join (a:=544) (n:=32) (m:=32) (z:=(-929091)) (w:=(-18359)) p313x17_18 p313x18_19
private theorem p313x15_19 : Sum (page 313) 480 128 (-1079182) := join (a:=480) (n:=64) (m:=64) (z:=(-131732)) (w:=(-947450)) p313x15_17 p313x17_19
private theorem p313x19_20 : Sum (page 313) 608 32 1552430 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x20_21 : Sum (page 313) 640 32 135579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x19_21 : Sum (page 313) 608 64 1688009 := join (a:=608) (n:=32) (m:=32) (z:=1552430) (w:=135579) p313x19_20 p313x20_21
private theorem p313x21_22 : Sum (page 313) 672 32 (-193592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x22_23 : Sum (page 313) 704 32 (-104455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x21_23 : Sum (page 313) 672 64 (-298047) := join (a:=672) (n:=32) (m:=32) (z:=(-193592)) (w:=(-104455)) p313x21_22 p313x22_23
private theorem p313x19_23 : Sum (page 313) 608 128 1389962 := join (a:=608) (n:=64) (m:=64) (z:=1688009) (w:=(-298047)) p313x19_21 p313x21_23
private theorem p313x15_23 : Sum (page 313) 480 256 310780 := join (a:=480) (n:=128) (m:=128) (z:=(-1079182)) (w:=1389962) p313x15_19 p313x19_23
private theorem p313x23_24 : Sum (page 313) 736 32 (-318769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x24_25 : Sum (page 313) 768 32 (-452433) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x23_25 : Sum (page 313) 736 64 (-771202) := join (a:=736) (n:=32) (m:=32) (z:=(-318769)) (w:=(-452433)) p313x23_24 p313x24_25
private theorem p313x25_26 : Sum (page 313) 800 32 (-324777) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x26_27 : Sum (page 313) 832 32 178517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x25_27 : Sum (page 313) 800 64 (-146260) := join (a:=800) (n:=32) (m:=32) (z:=(-324777)) (w:=178517) p313x25_26 p313x26_27
private theorem p313x23_27 : Sum (page 313) 736 128 (-917462) := join (a:=736) (n:=64) (m:=64) (z:=(-771202)) (w:=(-146260)) p313x23_25 p313x25_27
private theorem p313x27_28 : Sum (page 313) 864 32 (-271272) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x28_29 : Sum (page 313) 896 32 202283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x27_29 : Sum (page 313) 864 64 (-68989) := join (a:=864) (n:=32) (m:=32) (z:=(-271272)) (w:=202283) p313x27_28 p313x28_29
private theorem p313x29_30 : Sum (page 313) 928 32 934709 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x30_31 : Sum (page 313) 960 16 246759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p313x29_31 : Sum (page 313) 928 48 1181468 := join (a:=928) (n:=32) (m:=16) (z:=934709) (w:=246759) p313x29_30 p313x30_31
private theorem p313x27_31 : Sum (page 313) 864 112 1112479 := join (a:=864) (n:=64) (m:=48) (z:=(-68989)) (w:=1181468) p313x27_29 p313x29_31
private theorem p313x23_31 : Sum (page 313) 736 240 195017 := join (a:=736) (n:=128) (m:=112) (z:=(-917462)) (w:=1112479) p313x23_27 p313x27_31
private theorem p313x15_31 : Sum (page 313) 480 496 505797 := join (a:=480) (n:=256) (m:=240) (z:=310780) (w:=195017) p313x15_23 p313x23_31
private theorem p313x0_31 : Sum (page 313) 0 976 691621 := join (a:=0) (n:=480) (m:=496) (z:=185824) (w:=505797) p313x0_15 p313x15_31
private theorem r313 : Mixed 313 314 := rect_one (certify (K:=3196) (blocks:=976) (s:=37068) (t:=691621) (by decide +kernel) s313x0_17 p313x0_31 (by decide +kernel))
private theorem g313 : Mixed 314 317 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s317x0_1 : Sum (candidate 317) 1 192 (-7660) := checked (by decide +kernel)
private theorem s317x1_2 : Sum (candidate 317) 193 192 7485 := checked (by decide +kernel)
private theorem s317x0_2 : Sum (candidate 317) 1 384 (-175) := join (a:=1) (n:=192) (m:=192) (z:=(-7660)) (w:=7485) s317x0_1 s317x1_2
private theorem s317x2_3 : Sum (candidate 317) 385 192 17811 := checked (by decide +kernel)
private theorem s317x3_4 : Sum (candidate 317) 577 192 (-12918) := checked (by decide +kernel)
private theorem s317x2_4 : Sum (candidate 317) 385 384 4893 := join (a:=385) (n:=192) (m:=192) (z:=17811) (w:=(-12918)) s317x2_3 s317x3_4
private theorem s317x0_4 : Sum (candidate 317) 1 768 4718 := join (a:=1) (n:=384) (m:=384) (z:=(-175)) (w:=4893) s317x0_2 s317x2_4
private theorem s317x4_5 : Sum (candidate 317) 769 192 (-11511) := checked (by decide +kernel)
private theorem s317x5_6 : Sum (candidate 317) 961 192 (-6608) := checked (by decide +kernel)
private theorem s317x4_6 : Sum (candidate 317) 769 384 (-18119) := join (a:=769) (n:=192) (m:=192) (z:=(-11511)) (w:=(-6608)) s317x4_5 s317x5_6
private theorem s317x6_7 : Sum (candidate 317) 1153 192 45310 := checked (by decide +kernel)
private theorem s317x7_8 : Sum (candidate 317) 1345 192 (-50377) := checked (by decide +kernel)
private theorem s317x6_8 : Sum (candidate 317) 1153 384 (-5067) := join (a:=1153) (n:=192) (m:=192) (z:=45310) (w:=(-50377)) s317x6_7 s317x7_8
private theorem s317x4_8 : Sum (candidate 317) 769 768 (-23186) := join (a:=769) (n:=384) (m:=384) (z:=(-18119)) (w:=(-5067)) s317x4_6 s317x6_8
private theorem s317x0_8 : Sum (candidate 317) 1 1536 (-18468) := join (a:=1) (n:=768) (m:=768) (z:=4718) (w:=(-23186)) s317x0_4 s317x4_8
private theorem s317x8_9 : Sum (candidate 317) 1537 192 (-14875) := checked (by decide +kernel)
private theorem s317x9_10 : Sum (candidate 317) 1729 192 52292 := checked (by decide +kernel)
private theorem s317x8_10 : Sum (candidate 317) 1537 384 37417 := join (a:=1537) (n:=192) (m:=192) (z:=(-14875)) (w:=52292) s317x8_9 s317x9_10
private theorem s317x10_11 : Sum (candidate 317) 1921 192 (-9135) := checked (by decide +kernel)
private theorem s317x11_12 : Sum (candidate 317) 2113 192 (-15400) := checked (by decide +kernel)
private theorem s317x10_12 : Sum (candidate 317) 1921 384 (-24535) := join (a:=1921) (n:=192) (m:=192) (z:=(-9135)) (w:=(-15400)) s317x10_11 s317x11_12
private theorem s317x8_12 : Sum (candidate 317) 1537 768 12882 := join (a:=1537) (n:=384) (m:=384) (z:=37417) (w:=(-24535)) s317x8_10 s317x10_12
private theorem s317x12_13 : Sum (candidate 317) 2305 192 (-19110) := checked (by decide +kernel)
private theorem s317x13_14 : Sum (candidate 317) 2497 192 (-12802) := checked (by decide +kernel)
private theorem s317x12_14 : Sum (candidate 317) 2305 384 (-31912) := join (a:=2305) (n:=192) (m:=192) (z:=(-19110)) (w:=(-12802)) s317x12_13 s317x13_14
private theorem s317x14_15 : Sum (candidate 317) 2689 192 8990 := checked (by decide +kernel)
private theorem s317x15_16 : Sum (candidate 317) 2881 192 52649 := checked (by decide +kernel)
private theorem s317x16_17 : Sum (candidate 317) 3073 84 12229 := checked (by decide +kernel)
private theorem s317x15_17 : Sum (candidate 317) 2881 276 64878 := join (a:=2881) (n:=192) (m:=84) (z:=52649) (w:=12229) s317x15_16 s317x16_17
private theorem s317x14_17 : Sum (candidate 317) 2689 468 73868 := join (a:=2689) (n:=192) (m:=276) (z:=8990) (w:=64878) s317x14_15 s317x15_17
private theorem s317x12_17 : Sum (candidate 317) 2305 852 41956 := join (a:=2305) (n:=384) (m:=468) (z:=(-31912)) (w:=73868) s317x12_14 s317x14_17
private theorem s317x8_17 : Sum (candidate 317) 1537 1620 54838 := join (a:=1537) (n:=768) (m:=852) (z:=12882) (w:=41956) s317x8_12 s317x12_17
private theorem s317x0_17 : Sum (candidate 317) 1 3156 36370 := join (a:=1) (n:=1536) (m:=1620) (z:=(-18468)) (w:=54838) s317x0_8 s317x8_17
private theorem p317x0_1 : Sum (page 317) 0 32 2906052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x1_2 : Sum (page 317) 32 32 (-2341768) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x2_3 : Sum (page 317) 64 32 (-2992375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x1_3 : Sum (page 317) 32 64 (-5334143) := join (a:=32) (n:=32) (m:=32) (z:=(-2341768)) (w:=(-2992375)) p317x1_2 p317x2_3
private theorem p317x0_3 : Sum (page 317) 0 96 (-2428091) := join (a:=0) (n:=32) (m:=64) (z:=2906052) (w:=(-5334143)) p317x0_1 p317x1_3
private theorem p317x3_4 : Sum (page 317) 96 32 2122303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x4_5 : Sum (page 317) 128 32 315352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x3_5 : Sum (page 317) 96 64 2437655 := join (a:=96) (n:=32) (m:=32) (z:=2122303) (w:=315352) p317x3_4 p317x4_5
private theorem p317x5_6 : Sum (page 317) 160 32 102217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x6_7 : Sum (page 317) 192 32 (-1382483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x5_7 : Sum (page 317) 160 64 (-1280266) := join (a:=160) (n:=32) (m:=32) (z:=102217) (w:=(-1382483)) p317x5_6 p317x6_7
private theorem p317x3_7 : Sum (page 317) 96 128 1157389 := join (a:=96) (n:=64) (m:=64) (z:=2437655) (w:=(-1280266)) p317x3_5 p317x5_7
private theorem p317x0_7 : Sum (page 317) 0 224 (-1270702) := join (a:=0) (n:=96) (m:=128) (z:=(-2428091)) (w:=1157389) p317x0_3 p317x3_7
private theorem p317x7_8 : Sum (page 317) 224 32 1526043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x8_9 : Sum (page 317) 256 32 1238367 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x7_9 : Sum (page 317) 224 64 2764410 := join (a:=224) (n:=32) (m:=32) (z:=1526043) (w:=1238367) p317x7_8 p317x8_9
private theorem p317x9_10 : Sum (page 317) 288 32 (-2198580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x10_11 : Sum (page 317) 320 32 (-709201) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x9_11 : Sum (page 317) 288 64 (-2907781) := join (a:=288) (n:=32) (m:=32) (z:=(-2198580)) (w:=(-709201)) p317x9_10 p317x10_11
private theorem p317x7_11 : Sum (page 317) 224 128 (-143371) := join (a:=224) (n:=64) (m:=64) (z:=2764410) (w:=(-2907781)) p317x7_9 p317x9_11
private theorem p317x11_12 : Sum (page 317) 352 32 1321429 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x12_13 : Sum (page 317) 384 32 1010155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x11_13 : Sum (page 317) 352 64 2331584 := join (a:=352) (n:=32) (m:=32) (z:=1321429) (w:=1010155) p317x11_12 p317x12_13
private theorem p317x13_14 : Sum (page 317) 416 32 (-31323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x14_15 : Sum (page 317) 448 32 (-702550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x13_15 : Sum (page 317) 416 64 (-733873) := join (a:=416) (n:=32) (m:=32) (z:=(-31323)) (w:=(-702550)) p317x13_14 p317x14_15
private theorem p317x11_15 : Sum (page 317) 352 128 1597711 := join (a:=352) (n:=64) (m:=64) (z:=2331584) (w:=(-733873)) p317x11_13 p317x13_15
private theorem p317x7_15 : Sum (page 317) 224 256 1454340 := join (a:=224) (n:=128) (m:=128) (z:=(-143371)) (w:=1597711) p317x7_11 p317x11_15
private theorem p317x0_15 : Sum (page 317) 0 480 183638 := join (a:=0) (n:=224) (m:=256) (z:=(-1270702)) (w:=1454340) p317x0_7 p317x7_15
private theorem p317x15_16 : Sum (page 317) 480 32 (-894898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x16_17 : Sum (page 317) 512 32 764848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x15_17 : Sum (page 317) 480 64 (-130050) := join (a:=480) (n:=32) (m:=32) (z:=(-894898)) (w:=764848) p317x15_16 p317x16_17
private theorem p317x17_18 : Sum (page 317) 544 32 (-917297) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x18_19 : Sum (page 317) 576 32 (-18041) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x17_19 : Sum (page 317) 544 64 (-935338) := join (a:=544) (n:=32) (m:=32) (z:=(-917297)) (w:=(-18041)) p317x17_18 p317x18_19
private theorem p317x15_19 : Sum (page 317) 480 128 (-1065388) := join (a:=480) (n:=64) (m:=64) (z:=(-130050)) (w:=(-935338)) p317x15_17 p317x17_19
private theorem p317x19_20 : Sum (page 317) 608 32 1532878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x20_21 : Sum (page 317) 640 32 133949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x19_21 : Sum (page 317) 608 64 1666827 := join (a:=608) (n:=32) (m:=32) (z:=1532878) (w:=133949) p317x19_20 p317x20_21
private theorem p317x21_22 : Sum (page 317) 672 32 (-191211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x22_23 : Sum (page 317) 704 32 (-103140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x21_23 : Sum (page 317) 672 64 (-294351) := join (a:=672) (n:=32) (m:=32) (z:=(-191211)) (w:=(-103140)) p317x21_22 p317x22_23
private theorem p317x19_23 : Sum (page 317) 608 128 1372476 := join (a:=608) (n:=64) (m:=64) (z:=1666827) (w:=(-294351)) p317x19_21 p317x21_23
private theorem p317x15_23 : Sum (page 317) 480 256 307088 := join (a:=480) (n:=128) (m:=128) (z:=(-1065388)) (w:=1372476) p317x15_19 p317x19_23
private theorem p317x23_24 : Sum (page 317) 736 32 (-314841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x24_25 : Sum (page 317) 768 32 (-446816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x23_25 : Sum (page 317) 736 64 (-761657) := join (a:=736) (n:=32) (m:=32) (z:=(-314841)) (w:=(-446816)) p317x23_24 p317x24_25
private theorem p317x25_26 : Sum (page 317) 800 32 (-320665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x26_27 : Sum (page 317) 832 32 176296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x25_27 : Sum (page 317) 800 64 (-144369) := join (a:=800) (n:=32) (m:=32) (z:=(-320665)) (w:=176296) p317x25_26 p317x26_27
private theorem p317x23_27 : Sum (page 317) 736 128 (-906026) := join (a:=736) (n:=64) (m:=64) (z:=(-761657)) (w:=(-144369)) p317x23_25 p317x25_27
private theorem p317x27_28 : Sum (page 317) 864 32 (-267764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x28_29 : Sum (page 317) 896 32 199753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x27_29 : Sum (page 317) 864 64 (-68011) := join (a:=864) (n:=32) (m:=32) (z:=(-267764)) (w:=199753) p317x27_28 p317x28_29
private theorem p317x29_30 : Sum (page 317) 928 32 922862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x30_31 : Sum (page 317) 960 16 243648 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p317x29_31 : Sum (page 317) 928 48 1166510 := join (a:=928) (n:=32) (m:=16) (z:=922862) (w:=243648) p317x29_30 p317x30_31
private theorem p317x27_31 : Sum (page 317) 864 112 1098499 := join (a:=864) (n:=64) (m:=48) (z:=(-68011)) (w:=1166510) p317x27_29 p317x29_31
private theorem p317x23_31 : Sum (page 317) 736 240 192473 := join (a:=736) (n:=128) (m:=112) (z:=(-906026)) (w:=1098499) p317x23_27 p317x27_31
private theorem p317x15_31 : Sum (page 317) 480 496 499561 := join (a:=480) (n:=256) (m:=240) (z:=307088) (w:=192473) p317x15_23 p317x23_31
private theorem p317x0_31 : Sum (page 317) 0 976 683199 := join (a:=0) (n:=480) (m:=496) (z:=183638) (w:=499561) p317x0_15 p317x15_31
private theorem r317 : Mixed 317 318 := rect_one (certify (K:=3156) (blocks:=976) (s:=36370) (t:=683199) (by decide +kernel) s317x0_17 p317x0_31 (by decide +kernel))
private theorem g317 : Mixed 318 331 := from_sparse (skip_interval (n:=13) (w:=0x2038200602068102202018141602) (by decide +kernel))
private theorem s331x0_1 : Sum (candidate 331) 1 192 (-220) := checked (by decide +kernel)
private theorem s331x1_2 : Sum (candidate 331) 193 192 (-186) := checked (by decide +kernel)
private theorem s331x0_2 : Sum (candidate 331) 1 384 (-406) := join (a:=1) (n:=192) (m:=192) (z:=(-220)) (w:=(-186)) s331x0_1 s331x1_2
private theorem s331x2_3 : Sum (candidate 331) 385 192 1383 := checked (by decide +kernel)
private theorem s331x3_4 : Sum (candidate 331) 577 192 7429 := checked (by decide +kernel)
private theorem s331x2_4 : Sum (candidate 331) 385 384 8812 := join (a:=385) (n:=192) (m:=192) (z:=1383) (w:=7429) s331x2_3 s331x3_4
private theorem s331x0_4 : Sum (candidate 331) 1 768 8406 := join (a:=1) (n:=384) (m:=384) (z:=(-406)) (w:=8812) s331x0_2 s331x2_4
private theorem s331x4_5 : Sum (candidate 331) 769 192 (-31929) := checked (by decide +kernel)
private theorem s331x5_6 : Sum (candidate 331) 961 192 15364 := checked (by decide +kernel)
private theorem s331x4_6 : Sum (candidate 331) 769 384 (-16565) := join (a:=769) (n:=192) (m:=192) (z:=(-31929)) (w:=15364) s331x4_5 s331x5_6
private theorem s331x6_7 : Sum (candidate 331) 1153 192 31172 := checked (by decide +kernel)
private theorem s331x7_8 : Sum (candidate 331) 1345 192 (-58553) := checked (by decide +kernel)
private theorem s331x6_8 : Sum (candidate 331) 1153 384 (-27381) := join (a:=1153) (n:=192) (m:=192) (z:=31172) (w:=(-58553)) s331x6_7 s331x7_8
private theorem s331x4_8 : Sum (candidate 331) 769 768 (-43946) := join (a:=769) (n:=384) (m:=384) (z:=(-16565)) (w:=(-27381)) s331x4_6 s331x6_8
private theorem s331x0_8 : Sum (candidate 331) 1 1536 (-35540) := join (a:=1) (n:=768) (m:=768) (z:=8406) (w:=(-43946)) s331x0_4 s331x4_8
private theorem s331x8_9 : Sum (candidate 331) 1537 192 34319 := checked (by decide +kernel)
private theorem s331x9_10 : Sum (candidate 331) 1729 192 30511 := checked (by decide +kernel)
private theorem s331x8_10 : Sum (candidate 331) 1537 384 64830 := join (a:=1537) (n:=192) (m:=192) (z:=34319) (w:=30511) s331x8_9 s331x9_10
private theorem s331x10_11 : Sum (candidate 331) 1921 192 (-26889) := checked (by decide +kernel)
private theorem s331x11_12 : Sum (candidate 331) 2113 192 (-13153) := checked (by decide +kernel)
private theorem s331x10_12 : Sum (candidate 331) 1921 384 (-40042) := join (a:=1921) (n:=192) (m:=192) (z:=(-26889)) (w:=(-13153)) s331x10_11 s331x11_12
private theorem s331x8_12 : Sum (candidate 331) 1537 768 24788 := join (a:=1537) (n:=384) (m:=384) (z:=64830) (w:=(-40042)) s331x8_10 s331x10_12
private theorem s331x12_13 : Sum (candidate 331) 2305 192 (-17206) := checked (by decide +kernel)
private theorem s331x13_14 : Sum (candidate 331) 2497 192 (-6210) := checked (by decide +kernel)
private theorem s331x12_14 : Sum (candidate 331) 2305 384 (-23416) := join (a:=2305) (n:=192) (m:=192) (z:=(-17206)) (w:=(-6210)) s331x12_13 s331x13_14
private theorem s331x14_15 : Sum (candidate 331) 2689 192 46172 := checked (by decide +kernel)
private theorem s331x15_16 : Sum (candidate 331) 2881 142 22686 := checked (by decide +kernel)
private theorem s331x14_16 : Sum (candidate 331) 2689 334 68858 := join (a:=2689) (n:=192) (m:=142) (z:=46172) (w:=22686) s331x14_15 s331x15_16
private theorem s331x12_16 : Sum (candidate 331) 2305 718 45442 := join (a:=2305) (n:=384) (m:=334) (z:=(-23416)) (w:=68858) s331x12_14 s331x14_16
private theorem s331x8_16 : Sum (candidate 331) 1537 1486 70230 := join (a:=1537) (n:=768) (m:=718) (z:=24788) (w:=45442) s331x8_12 s331x12_16
private theorem s331x0_16 : Sum (candidate 331) 1 3022 34690 := join (a:=1) (n:=1536) (m:=1486) (z:=(-35540)) (w:=70230) s331x0_8 s331x8_16
private theorem p331x0_1 : Sum (page 331) 0 32 2783176 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x1_2 : Sum (page 331) 32 32 (-2242795) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x2_3 : Sum (page 331) 64 32 (-2865872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x1_3 : Sum (page 331) 32 64 (-5108667) := join (a:=32) (n:=32) (m:=32) (z:=(-2242795)) (w:=(-2865872)) p331x1_2 p331x2_3
private theorem p331x0_3 : Sum (page 331) 0 96 (-2325491) := join (a:=0) (n:=32) (m:=64) (z:=2783176) (w:=(-5108667)) p331x0_1 p331x1_3
private theorem p331x3_4 : Sum (page 331) 96 32 2032560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x4_5 : Sum (page 331) 128 32 302044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x3_5 : Sum (page 331) 96 64 2334604 := join (a:=96) (n:=32) (m:=32) (z:=2032560) (w:=302044) p331x3_4 p331x4_5
private theorem p331x5_6 : Sum (page 331) 160 32 97874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x6_7 : Sum (page 331) 192 32 (-1324001) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x5_7 : Sum (page 331) 160 64 (-1226127) := join (a:=160) (n:=32) (m:=32) (z:=97874) (w:=(-1324001)) p331x5_6 p331x6_7
private theorem p331x3_7 : Sum (page 331) 96 128 1108477 := join (a:=96) (n:=64) (m:=64) (z:=2334604) (w:=(-1226127)) p331x3_5 p331x5_7
private theorem p331x0_7 : Sum (page 331) 0 224 (-1217014) := join (a:=0) (n:=96) (m:=128) (z:=(-2325491)) (w:=1108477) p331x0_3 p331x3_7
private theorem p331x7_8 : Sum (page 331) 224 32 1461450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x8_9 : Sum (page 331) 256 32 1186096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x7_9 : Sum (page 331) 224 64 2647546 := join (a:=224) (n:=32) (m:=32) (z:=1461450) (w:=1186096) p331x7_8 p331x8_9
private theorem p331x9_10 : Sum (page 331) 288 32 (-2105609) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x10_11 : Sum (page 331) 320 32 (-679233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x9_11 : Sum (page 331) 288 64 (-2784842) := join (a:=288) (n:=32) (m:=32) (z:=(-2105609)) (w:=(-679233)) p331x9_10 p331x10_11
private theorem p331x7_11 : Sum (page 331) 224 128 (-137296) := join (a:=224) (n:=64) (m:=64) (z:=2647546) (w:=(-2784842)) p331x7_9 p331x9_11
private theorem p331x11_12 : Sum (page 331) 352 32 1265467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x12_13 : Sum (page 331) 384 32 967444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x11_13 : Sum (page 331) 352 64 2232911 := join (a:=352) (n:=32) (m:=32) (z:=1265467) (w:=967444) p331x11_12 p331x12_13
private theorem p331x13_14 : Sum (page 331) 416 32 (-30118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x14_15 : Sum (page 331) 448 32 (-672838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x13_15 : Sum (page 331) 416 64 (-702956) := join (a:=416) (n:=32) (m:=32) (z:=(-30118)) (w:=(-672838)) p331x13_14 p331x14_15
private theorem p331x11_15 : Sum (page 331) 352 128 1529955 := join (a:=352) (n:=64) (m:=64) (z:=2232911) (w:=(-702956)) p331x11_13 p331x13_15
private theorem p331x7_15 : Sum (page 331) 224 256 1392659 := join (a:=224) (n:=128) (m:=128) (z:=(-137296)) (w:=1529955) p331x7_11 p331x11_15
private theorem p331x0_15 : Sum (page 331) 0 480 175645 := join (a:=0) (n:=224) (m:=256) (z:=(-1217014)) (w:=1392659) p331x0_7 p331x7_15
private theorem p331x15_16 : Sum (page 331) 480 32 (-857034) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x16_17 : Sum (page 331) 512 32 732538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x15_17 : Sum (page 331) 480 64 (-124496) := join (a:=480) (n:=32) (m:=32) (z:=(-857034)) (w:=732538) p331x15_16 p331x16_17
private theorem p331x17_18 : Sum (page 331) 544 32 (-878530) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x18_19 : Sum (page 331) 576 32 (-17281) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x17_19 : Sum (page 331) 544 64 (-895811) := join (a:=544) (n:=32) (m:=32) (z:=(-878530)) (w:=(-17281)) p331x17_18 p331x18_19
private theorem p331x15_19 : Sum (page 331) 480 128 (-1020307) := join (a:=480) (n:=64) (m:=64) (z:=(-124496)) (w:=(-895811)) p331x15_17 p331x17_19
private theorem p331x19_20 : Sum (page 331) 608 32 1467997 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x20_21 : Sum (page 331) 640 32 128273 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x19_21 : Sum (page 331) 608 64 1596270 := join (a:=608) (n:=32) (m:=32) (z:=1467997) (w:=128273) p331x19_20 p331x20_21
private theorem p331x21_22 : Sum (page 331) 672 32 (-183067) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x22_23 : Sum (page 331) 704 32 (-98710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x21_23 : Sum (page 331) 672 64 (-281777) := join (a:=672) (n:=32) (m:=32) (z:=(-183067)) (w:=(-98710)) p331x21_22 p331x22_23
private theorem p331x19_23 : Sum (page 331) 608 128 1314493 := join (a:=608) (n:=64) (m:=64) (z:=1596270) (w:=(-281777)) p331x19_21 p331x21_23
private theorem p331x15_23 : Sum (page 331) 480 256 294186 := join (a:=480) (n:=128) (m:=128) (z:=(-1020307)) (w:=1314493) p331x15_19 p331x19_23
private theorem p331x23_24 : Sum (page 331) 736 32 (-301440) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x24_25 : Sum (page 331) 768 32 (-427838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x23_25 : Sum (page 331) 736 64 (-729278) := join (a:=736) (n:=32) (m:=32) (z:=(-301440)) (w:=(-427838)) p331x23_24 p331x24_25
private theorem p331x25_26 : Sum (page 331) 800 32 (-307126) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x26_27 : Sum (page 331) 832 32 168807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x25_27 : Sum (page 331) 800 64 (-138319) := join (a:=800) (n:=32) (m:=32) (z:=(-307126)) (w:=168807) p331x25_26 p331x26_27
private theorem p331x23_27 : Sum (page 331) 736 128 (-867597) := join (a:=736) (n:=64) (m:=64) (z:=(-729278)) (w:=(-138319)) p331x23_25 p331x25_27
private theorem p331x27_28 : Sum (page 331) 864 32 (-256423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x28_29 : Sum (page 331) 896 32 191245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x27_29 : Sum (page 331) 864 64 (-65178) := join (a:=864) (n:=32) (m:=32) (z:=(-256423)) (w:=191245) p331x27_28 p331x28_29
private theorem p331x29_30 : Sum (page 331) 928 32 883882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x30_31 : Sum (page 331) 960 16 233389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p331x29_31 : Sum (page 331) 928 48 1117271 := join (a:=928) (n:=32) (m:=16) (z:=883882) (w:=233389) p331x29_30 p331x30_31
private theorem p331x27_31 : Sum (page 331) 864 112 1052093 := join (a:=864) (n:=64) (m:=48) (z:=(-65178)) (w:=1117271) p331x27_29 p331x29_31
private theorem p331x23_31 : Sum (page 331) 736 240 184496 := join (a:=736) (n:=128) (m:=112) (z:=(-867597)) (w:=1052093) p331x23_27 p331x27_31
private theorem p331x15_31 : Sum (page 331) 480 496 478682 := join (a:=480) (n:=256) (m:=240) (z:=294186) (w:=184496) p331x15_23 p331x23_31
private theorem p331x0_31 : Sum (page 331) 0 976 654327 := join (a:=0) (n:=480) (m:=496) (z:=175645) (w:=478682) p331x0_15 p331x15_31
private theorem r331 : Mixed 331 332 := rect_one (certify (K:=3022) (blocks:=976) (s:=34690) (t:=654327) (by decide +kernel) s331x0_16 p331x0_31 (by decide +kernel))
private theorem g331 : Mixed 332 337 := from_sparse (skip_interval (n:=5) (w:=0x10028081204) (by decide +kernel))
private theorem s337x0_1 : Sum (candidate 337) 1 192 737 := checked (by decide +kernel)
private theorem s337x1_2 : Sum (candidate 337) 193 192 (-1612) := checked (by decide +kernel)
private theorem s337x0_2 : Sum (candidate 337) 1 384 (-875) := join (a:=1) (n:=192) (m:=192) (z:=737) (w:=(-1612)) s337x0_1 s337x1_2
private theorem s337x2_3 : Sum (candidate 337) 385 192 (-2510) := checked (by decide +kernel)
private theorem s337x3_4 : Sum (candidate 337) 577 192 14229 := checked (by decide +kernel)
private theorem s337x2_4 : Sum (candidate 337) 385 384 11719 := join (a:=385) (n:=192) (m:=192) (z:=(-2510)) (w:=14229) s337x2_3 s337x3_4
private theorem s337x0_4 : Sum (candidate 337) 1 768 10844 := join (a:=1) (n:=384) (m:=384) (z:=(-875)) (w:=11719) s337x0_2 s337x2_4
private theorem s337x4_5 : Sum (candidate 337) 769 192 (-32477) := checked (by decide +kernel)
private theorem s337x5_6 : Sum (candidate 337) 961 192 17450 := checked (by decide +kernel)
private theorem s337x4_6 : Sum (candidate 337) 769 384 (-15027) := join (a:=769) (n:=192) (m:=192) (z:=(-32477)) (w:=17450) s337x4_5 s337x5_6
private theorem s337x6_7 : Sum (candidate 337) 1153 192 23257 := checked (by decide +kernel)
private theorem s337x7_8 : Sum (candidate 337) 1345 192 (-60779) := checked (by decide +kernel)
private theorem s337x6_8 : Sum (candidate 337) 1153 384 (-37522) := join (a:=1153) (n:=192) (m:=192) (z:=23257) (w:=(-60779)) s337x6_7 s337x7_8
private theorem s337x4_8 : Sum (candidate 337) 769 768 (-52549) := join (a:=769) (n:=384) (m:=384) (z:=(-15027)) (w:=(-37522)) s337x4_6 s337x6_8
private theorem s337x0_8 : Sum (candidate 337) 1 1536 (-41705) := join (a:=1) (n:=768) (m:=768) (z:=10844) (w:=(-52549)) s337x0_4 s337x4_8
private theorem s337x8_9 : Sum (candidate 337) 1537 192 48505 := checked (by decide +kernel)
private theorem s337x9_10 : Sum (candidate 337) 1729 192 20320 := checked (by decide +kernel)
private theorem s337x8_10 : Sum (candidate 337) 1537 384 68825 := join (a:=1537) (n:=192) (m:=192) (z:=48505) (w:=20320) s337x8_9 s337x9_10
private theorem s337x10_11 : Sum (candidate 337) 1921 192 (-26463) := checked (by decide +kernel)
private theorem s337x11_12 : Sum (candidate 337) 2113 192 (-16434) := checked (by decide +kernel)
private theorem s337x10_12 : Sum (candidate 337) 1921 384 (-42897) := join (a:=1921) (n:=192) (m:=192) (z:=(-26463)) (w:=(-16434)) s337x10_11 s337x11_12
private theorem s337x8_12 : Sum (candidate 337) 1537 768 25928 := join (a:=1537) (n:=384) (m:=384) (z:=68825) (w:=(-42897)) s337x8_10 s337x10_12
private theorem s337x12_13 : Sum (candidate 337) 2305 192 (-16907) := checked (by decide +kernel)
private theorem s337x13_14 : Sum (candidate 337) 2497 192 2156 := checked (by decide +kernel)
private theorem s337x12_14 : Sum (candidate 337) 2305 384 (-14751) := join (a:=2305) (n:=192) (m:=192) (z:=(-16907)) (w:=2156) s337x12_13 s337x13_14
private theorem s337x14_15 : Sum (candidate 337) 2689 192 52565 := checked (by decide +kernel)
private theorem s337x15_16 : Sum (candidate 337) 2881 89 12306 := checked (by decide +kernel)
private theorem s337x14_16 : Sum (candidate 337) 2689 281 64871 := join (a:=2689) (n:=192) (m:=89) (z:=52565) (w:=12306) s337x14_15 s337x15_16
private theorem s337x12_16 : Sum (candidate 337) 2305 665 50120 := join (a:=2305) (n:=384) (m:=281) (z:=(-14751)) (w:=64871) s337x12_14 s337x14_16
private theorem s337x8_16 : Sum (candidate 337) 1537 1433 76048 := join (a:=1537) (n:=768) (m:=665) (z:=25928) (w:=50120) s337x8_12 s337x12_16
private theorem s337x0_16 : Sum (candidate 337) 1 2969 34343 := join (a:=1) (n:=1536) (m:=1433) (z:=(-41705)) (w:=76048) s337x0_8 s337x8_16
private theorem p337x0_1 : Sum (page 337) 0 32 2733557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x1_2 : Sum (page 337) 32 32 (-2202842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x2_3 : Sum (page 337) 64 32 (-2814807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x1_3 : Sum (page 337) 32 64 (-5017649) := join (a:=32) (n:=32) (m:=32) (z:=(-2202842)) (w:=(-2814807)) p337x1_2 p337x2_3
private theorem p337x0_3 : Sum (page 337) 0 96 (-2284092) := join (a:=0) (n:=32) (m:=64) (z:=2733557) (w:=(-5017649)) p337x0_1 p337x1_3
private theorem p337x3_4 : Sum (page 337) 96 32 1996451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x4_5 : Sum (page 337) 128 32 296626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x3_5 : Sum (page 337) 96 64 2293077 := join (a:=96) (n:=32) (m:=32) (z:=1996451) (w:=296626) p337x3_4 p337x4_5
private theorem p337x5_6 : Sum (page 337) 160 32 96058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x6_7 : Sum (page 337) 192 32 (-1300415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x5_7 : Sum (page 337) 160 64 (-1204357) := join (a:=160) (n:=32) (m:=32) (z:=96058) (w:=(-1300415)) p337x5_6 p337x6_7
private theorem p337x3_7 : Sum (page 337) 96 128 1088720 := join (a:=96) (n:=64) (m:=64) (z:=2293077) (w:=(-1204357)) p337x3_5 p337x5_7
private theorem p337x0_7 : Sum (page 337) 0 224 (-1195372) := join (a:=0) (n:=96) (m:=128) (z:=(-2284092)) (w:=1088720) p337x0_3 p337x3_7
private theorem p337x7_8 : Sum (page 337) 224 32 1435396 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x8_9 : Sum (page 337) 256 32 1164918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x7_9 : Sum (page 337) 224 64 2600314 := join (a:=224) (n:=32) (m:=32) (z:=1435396) (w:=1164918) p337x7_8 p337x8_9
private theorem p337x9_10 : Sum (page 337) 288 32 (-2068050) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x10_11 : Sum (page 337) 320 32 (-667069) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x9_11 : Sum (page 337) 288 64 (-2735119) := join (a:=288) (n:=32) (m:=32) (z:=(-2068050)) (w:=(-667069)) p337x9_10 p337x10_11
private theorem p337x7_11 : Sum (page 337) 224 128 (-134805) := join (a:=224) (n:=64) (m:=64) (z:=2600314) (w:=(-2735119)) p337x7_9 p337x9_11
private theorem p337x11_12 : Sum (page 337) 352 32 1242938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x12_13 : Sum (page 337) 384 32 950197 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x11_13 : Sum (page 337) 352 64 2193135 := join (a:=352) (n:=32) (m:=32) (z:=1242938) (w:=950197) p337x11_12 p337x12_13
private theorem p337x13_14 : Sum (page 337) 416 32 (-29577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x14_15 : Sum (page 337) 448 32 (-660826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x13_15 : Sum (page 337) 416 64 (-690403) := join (a:=416) (n:=32) (m:=32) (z:=(-29577)) (w:=(-660826)) p337x13_14 p337x14_15
private theorem p337x11_15 : Sum (page 337) 352 128 1502732 := join (a:=352) (n:=64) (m:=64) (z:=2193135) (w:=(-690403)) p337x11_13 p337x13_15
private theorem p337x7_15 : Sum (page 337) 224 256 1367927 := join (a:=224) (n:=128) (m:=128) (z:=(-134805)) (w:=1502732) p337x7_11 p337x11_15
private theorem p337x0_15 : Sum (page 337) 0 480 172555 := join (a:=0) (n:=224) (m:=256) (z:=(-1195372)) (w:=1367927) p337x0_7 p337x7_15
private theorem p337x15_16 : Sum (page 337) 480 32 (-841772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x16_17 : Sum (page 337) 512 32 719523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x15_17 : Sum (page 337) 480 64 (-122249) := join (a:=480) (n:=32) (m:=32) (z:=(-841772)) (w:=719523) p337x15_16 p337x16_17
private theorem p337x17_18 : Sum (page 337) 544 32 (-862798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x18_19 : Sum (page 337) 576 32 (-16983) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x17_19 : Sum (page 337) 544 64 (-879781) := join (a:=544) (n:=32) (m:=32) (z:=(-862798)) (w:=(-16983)) p337x17_18 p337x18_19
private theorem p337x15_19 : Sum (page 337) 480 128 (-1002030) := join (a:=480) (n:=64) (m:=64) (z:=(-122249)) (w:=(-879781)) p337x15_17 p337x17_19
private theorem p337x19_20 : Sum (page 337) 608 32 1441940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x20_21 : Sum (page 337) 640 32 125972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x19_21 : Sum (page 337) 608 64 1567912 := join (a:=608) (n:=32) (m:=32) (z:=1441940) (w:=125972) p337x19_20 p337x20_21
private theorem p337x21_22 : Sum (page 337) 672 32 (-179846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x22_23 : Sum (page 337) 704 32 (-97014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x21_23 : Sum (page 337) 672 64 (-276860) := join (a:=672) (n:=32) (m:=32) (z:=(-179846)) (w:=(-97014)) p337x21_22 p337x22_23
private theorem p337x19_23 : Sum (page 337) 608 128 1291052 := join (a:=608) (n:=64) (m:=64) (z:=1567912) (w:=(-276860)) p337x19_21 p337x21_23
private theorem p337x15_23 : Sum (page 337) 480 256 289022 := join (a:=480) (n:=128) (m:=128) (z:=(-1002030)) (w:=1291052) p337x15_19 p337x19_23
private theorem p337x23_24 : Sum (page 337) 736 32 (-296116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x24_25 : Sum (page 337) 768 32 (-420179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x23_25 : Sum (page 337) 736 64 (-716295) := join (a:=736) (n:=32) (m:=32) (z:=(-296116)) (w:=(-420179)) p337x23_24 p337x24_25
private theorem p337x25_26 : Sum (page 337) 800 32 (-301651) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x26_27 : Sum (page 337) 832 32 165875 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x25_27 : Sum (page 337) 800 64 (-135776) := join (a:=800) (n:=32) (m:=32) (z:=(-301651)) (w:=165875) p337x25_26 p337x26_27
private theorem p337x23_27 : Sum (page 337) 736 128 (-852071) := join (a:=736) (n:=64) (m:=64) (z:=(-716295)) (w:=(-135776)) p337x23_25 p337x25_27
private theorem p337x27_28 : Sum (page 337) 864 32 (-251957) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x28_29 : Sum (page 337) 896 32 187789 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x27_29 : Sum (page 337) 864 64 (-64168) := join (a:=864) (n:=32) (m:=32) (z:=(-251957)) (w:=187789) p337x27_28 p337x28_29
private theorem p337x29_30 : Sum (page 337) 928 32 868129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x30_31 : Sum (page 337) 960 16 229123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p337x29_31 : Sum (page 337) 928 48 1097252 := join (a:=928) (n:=32) (m:=16) (z:=868129) (w:=229123) p337x29_30 p337x30_31
private theorem p337x27_31 : Sum (page 337) 864 112 1033084 := join (a:=864) (n:=64) (m:=48) (z:=(-64168)) (w:=1097252) p337x27_29 p337x29_31
private theorem p337x23_31 : Sum (page 337) 736 240 181013 := join (a:=736) (n:=128) (m:=112) (z:=(-852071)) (w:=1033084) p337x23_27 p337x27_31
private theorem p337x15_31 : Sum (page 337) 480 496 470035 := join (a:=480) (n:=256) (m:=240) (z:=289022) (w:=181013) p337x15_23 p337x23_31
private theorem p337x0_31 : Sum (page 337) 0 976 642590 := join (a:=0) (n:=480) (m:=496) (z:=172555) (w:=470035) p337x0_15 p337x15_31
private theorem r337 : Mixed 337 338 := rect_one (certify (K:=2969) (blocks:=976) (s:=34343) (t:=642590) (by decide +kernel) s337x0_16 p337x0_31 (by decide +kernel))
private theorem g337 : Mixed 338 343 := from_sparse (skip_interval (n:=5) (w:=0x2058100602) (by decide +kernel))
private theorem s343x0_1 : Sum (candidate 343) 1 192 2525 := checked (by decide +kernel)
private theorem s343x1_2 : Sum (candidate 343) 193 192 (-5360) := checked (by decide +kernel)
private theorem s343x0_2 : Sum (candidate 343) 1 384 (-2835) := join (a:=1) (n:=192) (m:=192) (z:=2525) (w:=(-5360)) s343x0_1 s343x1_2
private theorem s343x2_3 : Sum (candidate 343) 385 192 (-5666) := checked (by decide +kernel)
private theorem s343x3_4 : Sum (candidate 343) 577 192 20756 := checked (by decide +kernel)
private theorem s343x2_4 : Sum (candidate 343) 385 384 15090 := join (a:=385) (n:=192) (m:=192) (z:=(-5666)) (w:=20756) s343x2_3 s343x3_4
private theorem s343x0_4 : Sum (candidate 343) 1 768 12255 := join (a:=1) (n:=384) (m:=384) (z:=(-2835)) (w:=15090) s343x0_2 s343x2_4
private theorem s343x4_5 : Sum (candidate 343) 769 192 (-28257) := checked (by decide +kernel)
private theorem s343x5_6 : Sum (candidate 343) 961 192 18621 := checked (by decide +kernel)
private theorem s343x4_6 : Sum (candidate 343) 769 384 (-9636) := join (a:=769) (n:=192) (m:=192) (z:=(-28257)) (w:=18621) s343x4_5 s343x5_6
private theorem s343x6_7 : Sum (candidate 343) 1153 192 8806 := checked (by decide +kernel)
private theorem s343x7_8 : Sum (candidate 343) 1345 192 (-54835) := checked (by decide +kernel)
private theorem s343x6_8 : Sum (candidate 343) 1153 384 (-46029) := join (a:=1153) (n:=192) (m:=192) (z:=8806) (w:=(-54835)) s343x6_7 s343x7_8
private theorem s343x4_8 : Sum (candidate 343) 769 768 (-55665) := join (a:=769) (n:=384) (m:=384) (z:=(-9636)) (w:=(-46029)) s343x4_6 s343x6_8
private theorem s343x0_8 : Sum (candidate 343) 1 1536 (-43410) := join (a:=1) (n:=768) (m:=768) (z:=12255) (w:=(-55665)) s343x0_4 s343x4_8
private theorem s343x8_9 : Sum (candidate 343) 1537 192 53515 := checked (by decide +kernel)
private theorem s343x9_10 : Sum (candidate 343) 1729 192 8968 := checked (by decide +kernel)
private theorem s343x8_10 : Sum (candidate 343) 1537 384 62483 := join (a:=1537) (n:=192) (m:=192) (z:=53515) (w:=8968) s343x8_9 s343x9_10
private theorem s343x10_11 : Sum (candidate 343) 1921 192 (-23858) := checked (by decide +kernel)
private theorem s343x11_12 : Sum (candidate 343) 2113 192 (-17844) := checked (by decide +kernel)
private theorem s343x10_12 : Sum (candidate 343) 1921 384 (-41702) := join (a:=1921) (n:=192) (m:=192) (z:=(-23858)) (w:=(-17844)) s343x10_11 s343x11_12
private theorem s343x8_12 : Sum (candidate 343) 1537 768 20781 := join (a:=1537) (n:=384) (m:=384) (z:=62483) (w:=(-41702)) s343x8_10 s343x10_12
private theorem s343x12_13 : Sum (candidate 343) 2305 192 (-12556) := checked (by decide +kernel)
private theorem s343x13_14 : Sum (candidate 343) 2497 192 15327 := checked (by decide +kernel)
private theorem s343x12_14 : Sum (candidate 343) 2305 384 2771 := join (a:=2305) (n:=192) (m:=192) (z:=(-12556)) (w:=15327) s343x12_13 s343x13_14
private theorem s343x14_15 : Sum (candidate 343) 2689 192 46783 := checked (by decide +kernel)
private theorem s343x15_16 : Sum (candidate 343) 2881 37 6623 := checked (by decide +kernel)
private theorem s343x14_16 : Sum (candidate 343) 2689 229 53406 := join (a:=2689) (n:=192) (m:=37) (z:=46783) (w:=6623) s343x14_15 s343x15_16
private theorem s343x12_16 : Sum (candidate 343) 2305 613 56177 := join (a:=2305) (n:=384) (m:=229) (z:=2771) (w:=53406) s343x12_14 s343x14_16
private theorem s343x8_16 : Sum (candidate 343) 1537 1381 76958 := join (a:=1537) (n:=768) (m:=613) (z:=20781) (w:=56177) s343x8_12 s343x12_16
private theorem s343x0_16 : Sum (candidate 343) 1 2917 33548 := join (a:=1) (n:=1536) (m:=1381) (z:=(-43410)) (w:=76958) s343x0_8 s343x8_16
private theorem p343x0_1 : Sum (page 343) 0 32 2685760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x1_2 : Sum (page 343) 32 32 (-2164255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x2_3 : Sum (page 343) 64 32 (-2765611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x1_3 : Sum (page 343) 32 64 (-4929866) := join (a:=32) (n:=32) (m:=32) (z:=(-2164255)) (w:=(-2765611)) p343x1_2 p343x2_3
private theorem p343x0_3 : Sum (page 343) 0 96 (-2244106) := join (a:=0) (n:=32) (m:=64) (z:=2685760) (w:=(-4929866)) p343x0_1 p343x1_3
private theorem p343x3_4 : Sum (page 343) 96 32 1961501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x4_5 : Sum (page 343) 128 32 291505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x3_5 : Sum (page 343) 96 64 2253006 := join (a:=96) (n:=32) (m:=32) (z:=1961501) (w:=291505) p343x3_4 p343x4_5
private theorem p343x5_6 : Sum (page 343) 160 32 94513 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x6_7 : Sum (page 343) 192 32 (-1277662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x5_7 : Sum (page 343) 160 64 (-1183149) := join (a:=160) (n:=32) (m:=32) (z:=94513) (w:=(-1277662)) p343x5_6 p343x6_7
private theorem p343x3_7 : Sum (page 343) 96 128 1069857 := join (a:=96) (n:=64) (m:=64) (z:=2253006) (w:=(-1183149)) p343x3_5 p343x5_7
private theorem p343x0_7 : Sum (page 343) 0 224 (-1174249) := join (a:=0) (n:=96) (m:=128) (z:=(-2244106)) (w:=1069857) p343x0_3 p343x3_7
private theorem p343x7_8 : Sum (page 343) 224 32 1410359 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x8_9 : Sum (page 343) 256 32 1144620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x7_9 : Sum (page 343) 224 64 2554979 := join (a:=224) (n:=32) (m:=32) (z:=1410359) (w:=1144620) p343x7_8 p343x8_9
private theorem p343x9_10 : Sum (page 343) 288 32 (-2031888) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x10_11 : Sum (page 343) 320 32 (-655398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x9_11 : Sum (page 343) 288 64 (-2687286) := join (a:=288) (n:=32) (m:=32) (z:=(-2031888)) (w:=(-655398)) p343x9_10 p343x10_11
private theorem p343x7_11 : Sum (page 343) 224 128 (-132307) := join (a:=224) (n:=64) (m:=64) (z:=2554979) (w:=(-2687286)) p343x7_9 p343x9_11
private theorem p343x11_12 : Sum (page 343) 352 32 1221171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x12_13 : Sum (page 343) 384 32 933574 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x11_13 : Sum (page 343) 352 64 2154745 := join (a:=352) (n:=32) (m:=32) (z:=1221171) (w:=933574) p343x11_12 p343x12_13
private theorem p343x13_14 : Sum (page 343) 416 32 (-29093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x14_15 : Sum (page 343) 448 32 (-649312) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x13_15 : Sum (page 343) 416 64 (-678405) := join (a:=416) (n:=32) (m:=32) (z:=(-29093)) (w:=(-649312)) p343x13_14 p343x14_15
private theorem p343x11_15 : Sum (page 343) 352 128 1476340 := join (a:=352) (n:=64) (m:=64) (z:=2154745) (w:=(-678405)) p343x11_13 p343x13_15
private theorem p343x7_15 : Sum (page 343) 224 256 1344033 := join (a:=224) (n:=128) (m:=128) (z:=(-132307)) (w:=1476340) p343x7_11 p343x11_15
private theorem p343x0_15 : Sum (page 343) 0 480 169784 := join (a:=0) (n:=224) (m:=256) (z:=(-1174249)) (w:=1344033) p343x0_7 p343x7_15
private theorem p343x15_16 : Sum (page 343) 480 32 (-827069) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x16_17 : Sum (page 343) 512 32 706965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x15_17 : Sum (page 343) 480 64 (-120104) := join (a:=480) (n:=32) (m:=32) (z:=(-827069)) (w:=706965) p343x15_16 p343x16_17
private theorem p343x17_18 : Sum (page 343) 544 32 (-847759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x18_19 : Sum (page 343) 576 32 (-16771) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x17_19 : Sum (page 343) 544 64 (-864530) := join (a:=544) (n:=32) (m:=32) (z:=(-847759)) (w:=(-16771)) p343x17_18 p343x18_19
private theorem p343x15_19 : Sum (page 343) 480 128 (-984634) := join (a:=480) (n:=64) (m:=64) (z:=(-120104)) (w:=(-864530)) p343x15_17 p343x17_19
private theorem p343x19_20 : Sum (page 343) 608 32 1416649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x20_21 : Sum (page 343) 640 32 123751 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x19_21 : Sum (page 343) 608 64 1540400 := join (a:=608) (n:=32) (m:=32) (z:=1416649) (w:=123751) p343x19_20 p343x20_21
private theorem p343x21_22 : Sum (page 343) 672 32 (-176634) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x22_23 : Sum (page 343) 704 32 (-95292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x21_23 : Sum (page 343) 672 64 (-271926) := join (a:=672) (n:=32) (m:=32) (z:=(-176634)) (w:=(-95292)) p343x21_22 p343x22_23
private theorem p343x19_23 : Sum (page 343) 608 128 1268474 := join (a:=608) (n:=64) (m:=64) (z:=1540400) (w:=(-271926)) p343x19_21 p343x21_23
private theorem p343x15_23 : Sum (page 343) 480 256 283840 := join (a:=480) (n:=128) (m:=128) (z:=(-984634)) (w:=1268474) p343x15_19 p343x19_23
private theorem p343x23_24 : Sum (page 343) 736 32 (-290904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x24_25 : Sum (page 343) 768 32 (-412921) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x23_25 : Sum (page 343) 736 64 (-703825) := join (a:=736) (n:=32) (m:=32) (z:=(-290904)) (w:=(-412921)) p343x23_24 p343x24_25
private theorem p343x25_26 : Sum (page 343) 800 32 (-296363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x26_27 : Sum (page 343) 832 32 162898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x25_27 : Sum (page 343) 800 64 (-133465) := join (a:=800) (n:=32) (m:=32) (z:=(-296363)) (w:=162898) p343x25_26 p343x26_27
private theorem p343x23_27 : Sum (page 343) 736 128 (-837290) := join (a:=736) (n:=64) (m:=64) (z:=(-703825)) (w:=(-133465)) p343x23_25 p343x25_27
private theorem p343x27_28 : Sum (page 343) 864 32 (-247497) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x28_29 : Sum (page 343) 896 32 184573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x27_29 : Sum (page 343) 864 64 (-62924) := join (a:=864) (n:=32) (m:=32) (z:=(-247497)) (w:=184573) p343x27_28 p343x28_29
private theorem p343x29_30 : Sum (page 343) 928 32 852972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x30_31 : Sum (page 343) 960 16 225147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p343x29_31 : Sum (page 343) 928 48 1078119 := join (a:=928) (n:=32) (m:=16) (z:=852972) (w:=225147) p343x29_30 p343x30_31
private theorem p343x27_31 : Sum (page 343) 864 112 1015195 := join (a:=864) (n:=64) (m:=48) (z:=(-62924)) (w:=1078119) p343x27_29 p343x29_31
private theorem p343x23_31 : Sum (page 343) 736 240 177905 := join (a:=736) (n:=128) (m:=112) (z:=(-837290)) (w:=1015195) p343x23_27 p343x27_31
private theorem p343x15_31 : Sum (page 343) 480 496 461745 := join (a:=480) (n:=256) (m:=240) (z:=283840) (w:=177905) p343x15_23 p343x23_31
private theorem p343x0_31 : Sum (page 343) 0 976 631529 := join (a:=0) (n:=480) (m:=496) (z:=169784) (w:=461745) p343x0_15 p343x15_31
private theorem r343 : Mixed 343 344 := rect_one (certify (K:=2917) (blocks:=976) (s:=33548) (t:=631529) (by decide +kernel) s343x0_16 p343x0_31 (by decide +kernel))
private theorem g343 : Mixed 344 347 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s347x0_1 : Sum (candidate 347) 1 192 3786 := checked (by decide +kernel)
private theorem s347x1_2 : Sum (candidate 347) 193 192 (-8001) := checked (by decide +kernel)
private theorem s347x0_2 : Sum (candidate 347) 1 384 (-4215) := join (a:=1) (n:=192) (m:=192) (z:=3786) (w:=(-8001)) s347x0_1 s347x1_2
private theorem s347x2_3 : Sum (candidate 347) 385 192 (-8823) := checked (by decide +kernel)
private theorem s347x3_4 : Sum (candidate 347) 577 192 25477 := checked (by decide +kernel)
private theorem s347x2_4 : Sum (candidate 347) 385 384 16654 := join (a:=385) (n:=192) (m:=192) (z:=(-8823)) (w:=25477) s347x2_3 s347x3_4
private theorem s347x0_4 : Sum (candidate 347) 1 768 12439 := join (a:=1) (n:=384) (m:=384) (z:=(-4215)) (w:=16654) s347x0_2 s347x2_4
private theorem s347x4_5 : Sum (candidate 347) 769 192 (-25916) := checked (by decide +kernel)
private theorem s347x5_6 : Sum (candidate 347) 961 192 20749 := checked (by decide +kernel)
private theorem s347x4_6 : Sum (candidate 347) 769 384 (-5167) := join (a:=769) (n:=192) (m:=192) (z:=(-25916)) (w:=20749) s347x4_5 s347x5_6
private theorem s347x6_7 : Sum (candidate 347) 1153 192 (-2309) := checked (by decide +kernel)
private theorem s347x7_8 : Sum (candidate 347) 1345 192 (-46155) := checked (by decide +kernel)
private theorem s347x6_8 : Sum (candidate 347) 1153 384 (-48464) := join (a:=1153) (n:=192) (m:=192) (z:=(-2309)) (w:=(-46155)) s347x6_7 s347x7_8
private theorem s347x4_8 : Sum (candidate 347) 769 768 (-53631) := join (a:=769) (n:=384) (m:=384) (z:=(-5167)) (w:=(-48464)) s347x4_6 s347x6_8
private theorem s347x0_8 : Sum (candidate 347) 1 1536 (-41192) := join (a:=1) (n:=768) (m:=768) (z:=12439) (w:=(-53631)) s347x0_4 s347x4_8
private theorem s347x8_9 : Sum (candidate 347) 1537 192 54006 := checked (by decide +kernel)
private theorem s347x9_10 : Sum (candidate 347) 1729 192 (-631) := checked (by decide +kernel)
private theorem s347x8_10 : Sum (candidate 347) 1537 384 53375 := join (a:=1537) (n:=192) (m:=192) (z:=54006) (w:=(-631)) s347x8_9 s347x9_10
private theorem s347x10_11 : Sum (candidate 347) 1921 192 (-17021) := checked (by decide +kernel)
private theorem s347x11_12 : Sum (candidate 347) 2113 192 (-19481) := checked (by decide +kernel)
private theorem s347x10_12 : Sum (candidate 347) 1921 384 (-36502) := join (a:=1921) (n:=192) (m:=192) (z:=(-17021)) (w:=(-19481)) s347x10_11 s347x11_12
private theorem s347x8_12 : Sum (candidate 347) 1537 768 16873 := join (a:=1537) (n:=384) (m:=384) (z:=53375) (w:=(-36502)) s347x8_10 s347x10_12
private theorem s347x12_13 : Sum (candidate 347) 2305 192 (-10008) := checked (by decide +kernel)
private theorem s347x13_14 : Sum (candidate 347) 2497 192 24520 := checked (by decide +kernel)
private theorem s347x12_14 : Sum (candidate 347) 2305 384 14512 := join (a:=2305) (n:=192) (m:=192) (z:=(-10008)) (w:=24520) s347x12_13 s347x13_14
private theorem s347x14_15 : Sum (candidate 347) 2689 192 42320 := checked (by decide +kernel)
private theorem s347x15_16 : Sum (candidate 347) 2881 3 669 := checked (by decide +kernel)
private theorem s347x14_16 : Sum (candidate 347) 2689 195 42989 := join (a:=2689) (n:=192) (m:=3) (z:=42320) (w:=669) s347x14_15 s347x15_16
private theorem s347x12_16 : Sum (candidate 347) 2305 579 57501 := join (a:=2305) (n:=384) (m:=195) (z:=14512) (w:=42989) s347x12_14 s347x14_16
private theorem s347x8_16 : Sum (candidate 347) 1537 1347 74374 := join (a:=1537) (n:=768) (m:=579) (z:=16873) (w:=57501) s347x8_12 s347x12_16
private theorem s347x0_16 : Sum (candidate 347) 1 2883 33182 := join (a:=1) (n:=1536) (m:=1347) (z:=(-41192)) (w:=74374) s347x0_8 s347x8_16
private theorem p347x0_1 : Sum (page 347) 0 32 2654772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x1_2 : Sum (page 347) 32 32 (-2139304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x2_3 : Sum (page 347) 64 32 (-2733693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x1_3 : Sum (page 347) 32 64 (-4872997) := join (a:=32) (n:=32) (m:=32) (z:=(-2139304)) (w:=(-2733693)) p347x1_2 p347x2_3
private theorem p347x0_3 : Sum (page 347) 0 96 (-2218225) := join (a:=0) (n:=32) (m:=64) (z:=2654772) (w:=(-4872997)) p347x0_1 p347x1_3
private theorem p347x3_4 : Sum (page 347) 96 32 1938892 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x4_5 : Sum (page 347) 128 32 288052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x3_5 : Sum (page 347) 96 64 2226944 := join (a:=96) (n:=32) (m:=32) (z:=1938892) (w:=288052) p347x3_4 p347x4_5
private theorem p347x5_6 : Sum (page 347) 160 32 93425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x6_7 : Sum (page 347) 192 32 (-1262950) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x5_7 : Sum (page 347) 160 64 (-1169525) := join (a:=160) (n:=32) (m:=32) (z:=93425) (w:=(-1262950)) p347x5_6 p347x6_7
private theorem p347x3_7 : Sum (page 347) 96 128 1057419 := join (a:=96) (n:=64) (m:=64) (z:=2226944) (w:=(-1169525)) p347x3_5 p347x5_7
private theorem p347x0_7 : Sum (page 347) 0 224 (-1160806) := join (a:=0) (n:=96) (m:=128) (z:=(-2218225)) (w:=1057419) p347x0_3 p347x3_7
private theorem p347x7_8 : Sum (page 347) 224 32 1394089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x8_9 : Sum (page 347) 256 32 1131385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x7_9 : Sum (page 347) 224 64 2525474 := join (a:=224) (n:=32) (m:=32) (z:=1394089) (w:=1131385) p347x7_8 p347x8_9
private theorem p347x9_10 : Sum (page 347) 288 32 (-2008482) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x10_11 : Sum (page 347) 320 32 (-647830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x9_11 : Sum (page 347) 288 64 (-2656312) := join (a:=288) (n:=32) (m:=32) (z:=(-2008482)) (w:=(-647830)) p347x9_10 p347x10_11
private theorem p347x7_11 : Sum (page 347) 224 128 (-130838) := join (a:=224) (n:=64) (m:=64) (z:=2525474) (w:=(-2656312)) p347x7_9 p347x9_11
private theorem p347x11_12 : Sum (page 347) 352 32 1207032 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x12_13 : Sum (page 347) 384 32 922763 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x11_13 : Sum (page 347) 352 64 2129795 := join (a:=352) (n:=32) (m:=32) (z:=1207032) (w:=922763) p347x11_12 p347x12_13
private theorem p347x13_14 : Sum (page 347) 416 32 (-28672) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x14_15 : Sum (page 347) 448 32 (-641737) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x13_15 : Sum (page 347) 416 64 (-670409) := join (a:=416) (n:=32) (m:=32) (z:=(-28672)) (w:=(-641737)) p347x13_14 p347x14_15
private theorem p347x11_15 : Sum (page 347) 352 128 1459386 := join (a:=352) (n:=64) (m:=64) (z:=2129795) (w:=(-670409)) p347x11_13 p347x13_15
private theorem p347x7_15 : Sum (page 347) 224 256 1328548 := join (a:=224) (n:=128) (m:=128) (z:=(-130838)) (w:=1459386) p347x7_11 p347x11_15
private theorem p347x0_15 : Sum (page 347) 0 480 167742 := join (a:=0) (n:=224) (m:=256) (z:=(-1160806)) (w:=1328548) p347x0_7 p347x7_15
private theorem p347x15_16 : Sum (page 347) 480 32 (-817534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x16_17 : Sum (page 347) 512 32 698778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x15_17 : Sum (page 347) 480 64 (-118756) := join (a:=480) (n:=32) (m:=32) (z:=(-817534)) (w:=698778) p347x15_16 p347x16_17
private theorem p347x17_18 : Sum (page 347) 544 32 (-837874) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x18_19 : Sum (page 347) 576 32 (-16508) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x17_19 : Sum (page 347) 544 64 (-854382) := join (a:=544) (n:=32) (m:=32) (z:=(-837874)) (w:=(-16508)) p347x17_18 p347x18_19
private theorem p347x15_19 : Sum (page 347) 480 128 (-973138) := join (a:=480) (n:=64) (m:=64) (z:=(-118756)) (w:=(-854382)) p347x15_17 p347x17_19
private theorem p347x19_20 : Sum (page 347) 608 32 1400355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x20_21 : Sum (page 347) 640 32 122281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x19_21 : Sum (page 347) 608 64 1522636 := join (a:=608) (n:=32) (m:=32) (z:=1400355) (w:=122281) p347x19_20 p347x20_21
private theorem p347x21_22 : Sum (page 347) 672 32 (-174688) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x22_23 : Sum (page 347) 704 32 (-94236) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x21_23 : Sum (page 347) 672 64 (-268924) := join (a:=672) (n:=32) (m:=32) (z:=(-174688)) (w:=(-94236)) p347x21_22 p347x22_23
private theorem p347x19_23 : Sum (page 347) 608 128 1253712 := join (a:=608) (n:=64) (m:=64) (z:=1522636) (w:=(-268924)) p347x19_21 p347x21_23
private theorem p347x15_23 : Sum (page 347) 480 256 280574 := join (a:=480) (n:=128) (m:=128) (z:=(-973138)) (w:=1253712) p347x15_19 p347x19_23
private theorem p347x23_24 : Sum (page 347) 736 32 (-287545) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x24_25 : Sum (page 347) 768 32 (-408193) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x23_25 : Sum (page 347) 736 64 (-695738) := join (a:=736) (n:=32) (m:=32) (z:=(-287545)) (w:=(-408193)) p347x23_24 p347x24_25
private theorem p347x25_26 : Sum (page 347) 800 32 (-292898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x26_27 : Sum (page 347) 832 32 161046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x25_27 : Sum (page 347) 800 64 (-131852) := join (a:=800) (n:=32) (m:=32) (z:=(-292898)) (w:=161046) p347x25_26 p347x26_27
private theorem p347x23_27 : Sum (page 347) 736 128 (-827590) := join (a:=736) (n:=64) (m:=64) (z:=(-695738)) (w:=(-131852)) p347x23_25 p347x25_27
private theorem p347x27_28 : Sum (page 347) 864 32 (-244615) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x28_29 : Sum (page 347) 896 32 182441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x27_29 : Sum (page 347) 864 64 (-62174) := join (a:=864) (n:=32) (m:=32) (z:=(-244615)) (w:=182441) p347x27_28 p347x28_29
private theorem p347x29_30 : Sum (page 347) 928 32 843068 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x30_31 : Sum (page 347) 960 16 222523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p347x29_31 : Sum (page 347) 928 48 1065591 := join (a:=928) (n:=32) (m:=16) (z:=843068) (w:=222523) p347x29_30 p347x30_31
private theorem p347x27_31 : Sum (page 347) 864 112 1003417 := join (a:=864) (n:=64) (m:=48) (z:=(-62174)) (w:=1065591) p347x27_29 p347x29_31
private theorem p347x23_31 : Sum (page 347) 736 240 175827 := join (a:=736) (n:=128) (m:=112) (z:=(-827590)) (w:=1003417) p347x23_27 p347x27_31
private theorem p347x15_31 : Sum (page 347) 480 496 456401 := join (a:=480) (n:=256) (m:=240) (z:=280574) (w:=175827) p347x15_23 p347x23_31
private theorem p347x0_31 : Sum (page 347) 0 976 624143 := join (a:=0) (n:=480) (m:=496) (z:=167742) (w:=456401) p347x0_15 p347x15_31
private theorem r347 : Mixed 347 348 := rect_one (certify (K:=2883) (blocks:=976) (s:=33182) (t:=624143) (by decide +kernel) s347x0_16 p347x0_31 (by decide +kernel))
private theorem g347 : Mixed 348 349 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s349x0_1 : Sum (candidate 349) 1 192 4609 := checked (by decide +kernel)
private theorem s349x1_2 : Sum (candidate 349) 193 192 (-7267) := checked (by decide +kernel)
private theorem s349x2_3 : Sum (candidate 349) 385 192 (-11825) := checked (by decide +kernel)
private theorem s349x1_3 : Sum (candidate 349) 193 384 (-19092) := join (a:=193) (n:=192) (m:=192) (z:=(-7267)) (w:=(-11825)) s349x1_2 s349x2_3
private theorem s349x0_3 : Sum (candidate 349) 1 576 (-14483) := join (a:=1) (n:=192) (m:=384) (z:=4609) (w:=(-19092)) s349x0_1 s349x1_3
private theorem s349x3_4 : Sum (candidate 349) 577 192 26384 := checked (by decide +kernel)
private theorem s349x4_5 : Sum (candidate 349) 769 192 (-24284) := checked (by decide +kernel)
private theorem s349x3_5 : Sum (candidate 349) 577 384 2100 := join (a:=577) (n:=192) (m:=192) (z:=26384) (w:=(-24284)) s349x3_4 s349x4_5
private theorem s349x5_6 : Sum (candidate 349) 961 192 22089 := checked (by decide +kernel)
private theorem s349x6_7 : Sum (candidate 349) 1153 192 (-7442) := checked (by decide +kernel)
private theorem s349x5_7 : Sum (candidate 349) 961 384 14647 := join (a:=961) (n:=192) (m:=192) (z:=22089) (w:=(-7442)) s349x5_6 s349x6_7
private theorem s349x3_7 : Sum (candidate 349) 577 768 16747 := join (a:=577) (n:=384) (m:=384) (z:=2100) (w:=14647) s349x3_5 s349x5_7
private theorem s349x0_7 : Sum (candidate 349) 1 1344 2264 := join (a:=1) (n:=576) (m:=768) (z:=(-14483)) (w:=16747) s349x0_3 s349x3_7
private theorem s349x7_8 : Sum (candidate 349) 1345 192 (-41655) := checked (by decide +kernel)
private theorem s349x8_9 : Sum (candidate 349) 1537 192 53942 := checked (by decide +kernel)
private theorem s349x7_9 : Sum (candidate 349) 1345 384 12287 := join (a:=1345) (n:=192) (m:=192) (z:=(-41655)) (w:=53942) s349x7_8 s349x8_9
private theorem s349x9_10 : Sum (candidate 349) 1729 192 (-5802) := checked (by decide +kernel)
private theorem s349x10_11 : Sum (candidate 349) 1921 192 (-13619) := checked (by decide +kernel)
private theorem s349x9_11 : Sum (candidate 349) 1729 384 (-19421) := join (a:=1729) (n:=192) (m:=192) (z:=(-5802)) (w:=(-13619)) s349x9_10 s349x10_11
private theorem s349x7_11 : Sum (candidate 349) 1345 768 (-7134) := join (a:=1345) (n:=384) (m:=384) (z:=12287) (w:=(-19421)) s349x7_9 s349x9_11
private theorem s349x11_12 : Sum (candidate 349) 2113 192 (-19057) := checked (by decide +kernel)
private theorem s349x12_13 : Sum (candidate 349) 2305 192 (-9221) := checked (by decide +kernel)
private theorem s349x11_13 : Sum (candidate 349) 2113 384 (-28278) := join (a:=2113) (n:=192) (m:=192) (z:=(-19057)) (w:=(-9221)) s349x11_12 s349x12_13
private theorem s349x13_14 : Sum (candidate 349) 2497 192 29417 := checked (by decide +kernel)
private theorem s349x14_15 : Sum (candidate 349) 2689 178 36799 := checked (by decide +kernel)
private theorem s349x13_15 : Sum (candidate 349) 2497 370 66216 := join (a:=2497) (n:=192) (m:=178) (z:=29417) (w:=36799) s349x13_14 s349x14_15
private theorem s349x11_15 : Sum (candidate 349) 2113 754 37938 := join (a:=2113) (n:=384) (m:=370) (z:=(-28278)) (w:=66216) s349x11_13 s349x13_15
private theorem s349x7_15 : Sum (candidate 349) 1345 1522 30804 := join (a:=1345) (n:=768) (m:=754) (z:=(-7134)) (w:=37938) s349x7_11 s349x11_15
private theorem s349x0_15 : Sum (candidate 349) 1 2866 33068 := join (a:=1) (n:=1344) (m:=1522) (z:=2264) (w:=30804) s349x0_7 s349x7_15
private theorem p349x0_1 : Sum (page 349) 0 32 2639621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x1_2 : Sum (page 349) 32 32 (-2127094) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x2_3 : Sum (page 349) 64 32 (-2718096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x1_3 : Sum (page 349) 32 64 (-4845190) := join (a:=32) (n:=32) (m:=32) (z:=(-2127094)) (w:=(-2718096)) p349x1_2 p349x2_3
private theorem p349x0_3 : Sum (page 349) 0 96 (-2205569) := join (a:=0) (n:=32) (m:=64) (z:=2639621) (w:=(-4845190)) p349x0_1 p349x1_3
private theorem p349x3_4 : Sum (page 349) 96 32 1927804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x4_5 : Sum (page 349) 128 32 286423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x3_5 : Sum (page 349) 96 64 2214227 := join (a:=96) (n:=32) (m:=32) (z:=1927804) (w:=286423) p349x3_4 p349x4_5
private theorem p349x5_6 : Sum (page 349) 160 32 92851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x6_7 : Sum (page 349) 192 32 (-1255750) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x5_7 : Sum (page 349) 160 64 (-1162899) := join (a:=160) (n:=32) (m:=32) (z:=92851) (w:=(-1255750)) p349x5_6 p349x6_7
private theorem p349x3_7 : Sum (page 349) 96 128 1051328 := join (a:=96) (n:=64) (m:=64) (z:=2214227) (w:=(-1162899)) p349x3_5 p349x5_7
private theorem p349x0_7 : Sum (page 349) 0 224 (-1154241) := join (a:=0) (n:=96) (m:=128) (z:=(-2205569)) (w:=1051328) p349x0_3 p349x3_7
private theorem p349x7_8 : Sum (page 349) 224 32 1386051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x8_9 : Sum (page 349) 256 32 1125025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x7_9 : Sum (page 349) 224 64 2511076 := join (a:=224) (n:=32) (m:=32) (z:=1386051) (w:=1125025) p349x7_8 p349x8_9
private theorem p349x9_10 : Sum (page 349) 288 32 (-1996988) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x10_11 : Sum (page 349) 320 32 (-644211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x9_11 : Sum (page 349) 288 64 (-2641199) := join (a:=288) (n:=32) (m:=32) (z:=(-1996988)) (w:=(-644211)) p349x9_10 p349x10_11
private theorem p349x7_11 : Sum (page 349) 224 128 (-130123) := join (a:=224) (n:=64) (m:=64) (z:=2511076) (w:=(-2641199)) p349x7_9 p349x9_11
private theorem p349x11_12 : Sum (page 349) 352 32 1200243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x12_13 : Sum (page 349) 384 32 917615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x11_13 : Sum (page 349) 352 64 2117858 := join (a:=352) (n:=32) (m:=32) (z:=1200243) (w:=917615) p349x11_12 p349x12_13
private theorem p349x13_14 : Sum (page 349) 416 32 (-28440) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x14_15 : Sum (page 349) 448 32 (-638137) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x13_15 : Sum (page 349) 416 64 (-666577) := join (a:=416) (n:=32) (m:=32) (z:=(-28440)) (w:=(-638137)) p349x13_14 p349x14_15
private theorem p349x11_15 : Sum (page 349) 352 128 1451281 := join (a:=352) (n:=64) (m:=64) (z:=2117858) (w:=(-666577)) p349x11_13 p349x13_15
private theorem p349x7_15 : Sum (page 349) 224 256 1321158 := join (a:=224) (n:=128) (m:=128) (z:=(-130123)) (w:=1451281) p349x7_11 p349x11_15
private theorem p349x0_15 : Sum (page 349) 0 480 166917 := join (a:=0) (n:=224) (m:=256) (z:=(-1154241)) (w:=1321158) p349x0_7 p349x7_15
private theorem p349x15_16 : Sum (page 349) 480 32 (-812850) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x16_17 : Sum (page 349) 512 32 694707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x15_17 : Sum (page 349) 480 64 (-118143) := join (a:=480) (n:=32) (m:=32) (z:=(-812850)) (w:=694707) p349x15_16 p349x16_17
private theorem p349x17_18 : Sum (page 349) 544 32 (-833194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x18_19 : Sum (page 349) 576 32 (-16480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x17_19 : Sum (page 349) 544 64 (-849674) := join (a:=544) (n:=32) (m:=32) (z:=(-833194)) (w:=(-16480)) p349x17_18 p349x18_19
private theorem p349x15_19 : Sum (page 349) 480 128 (-967817) := join (a:=480) (n:=64) (m:=64) (z:=(-118143)) (w:=(-849674)) p349x15_17 p349x17_19
private theorem p349x19_20 : Sum (page 349) 608 32 1392308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x20_21 : Sum (page 349) 640 32 121612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x19_21 : Sum (page 349) 608 64 1513920 := join (a:=608) (n:=32) (m:=32) (z:=1392308) (w:=121612) p349x19_20 p349x20_21
private theorem p349x21_22 : Sum (page 349) 672 32 (-173598) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x22_23 : Sum (page 349) 704 32 (-93675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x21_23 : Sum (page 349) 672 64 (-267273) := join (a:=672) (n:=32) (m:=32) (z:=(-173598)) (w:=(-93675)) p349x21_22 p349x22_23
private theorem p349x19_23 : Sum (page 349) 608 128 1246647 := join (a:=608) (n:=64) (m:=64) (z:=1513920) (w:=(-267273)) p349x19_21 p349x21_23
private theorem p349x15_23 : Sum (page 349) 480 256 278830 := join (a:=480) (n:=128) (m:=128) (z:=(-967817)) (w:=1246647) p349x15_19 p349x19_23
private theorem p349x23_24 : Sum (page 349) 736 32 (-285971) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x24_25 : Sum (page 349) 768 32 (-405810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x23_25 : Sum (page 349) 736 64 (-691781) := join (a:=736) (n:=32) (m:=32) (z:=(-285971)) (w:=(-405810)) p349x23_24 p349x24_25
private theorem p349x25_26 : Sum (page 349) 800 32 (-291351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x26_27 : Sum (page 349) 832 32 160130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x25_27 : Sum (page 349) 800 64 (-131221) := join (a:=800) (n:=32) (m:=32) (z:=(-291351)) (w:=160130) p349x25_26 p349x26_27
private theorem p349x23_27 : Sum (page 349) 736 128 (-823002) := join (a:=736) (n:=64) (m:=64) (z:=(-691781)) (w:=(-131221)) p349x23_25 p349x25_27
private theorem p349x27_28 : Sum (page 349) 864 32 (-243269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x28_29 : Sum (page 349) 896 32 181335 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x27_29 : Sum (page 349) 864 64 (-61934) := join (a:=864) (n:=32) (m:=32) (z:=(-243269)) (w:=181335) p349x27_28 p349x28_29
private theorem p349x29_30 : Sum (page 349) 928 32 838249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x30_31 : Sum (page 349) 960 16 221321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p349x29_31 : Sum (page 349) 928 48 1059570 := join (a:=928) (n:=32) (m:=16) (z:=838249) (w:=221321) p349x29_30 p349x30_31
private theorem p349x27_31 : Sum (page 349) 864 112 997636 := join (a:=864) (n:=64) (m:=48) (z:=(-61934)) (w:=1059570) p349x27_29 p349x29_31
private theorem p349x23_31 : Sum (page 349) 736 240 174634 := join (a:=736) (n:=128) (m:=112) (z:=(-823002)) (w:=997636) p349x23_27 p349x27_31
private theorem p349x15_31 : Sum (page 349) 480 496 453464 := join (a:=480) (n:=256) (m:=240) (z:=278830) (w:=174634) p349x15_23 p349x23_31
private theorem p349x0_31 : Sum (page 349) 0 976 620381 := join (a:=0) (n:=480) (m:=496) (z:=166917) (w:=453464) p349x0_15 p349x15_31
private theorem r349 : Mixed 349 350 := rect_one (certify (K:=2866) (blocks:=976) (s:=33068) (t:=620381) (by decide +kernel) s349x0_15 p349x0_31 (by decide +kernel))
private theorem g349 : Mixed 350 353 := from_sparse (skip_interval (n:=3) (w:=0x2c1a02) (by decide +kernel))
private theorem s353x0_1 : Sum (candidate 353) 1 192 6731 := checked (by decide +kernel)
private theorem s353x1_2 : Sum (candidate 353) 193 192 (-12578) := checked (by decide +kernel)
private theorem s353x2_3 : Sum (candidate 353) 385 192 (-12363) := checked (by decide +kernel)
private theorem s353x1_3 : Sum (candidate 353) 193 384 (-24941) := join (a:=193) (n:=192) (m:=192) (z:=(-12578)) (w:=(-12363)) s353x1_2 s353x2_3
private theorem s353x0_3 : Sum (candidate 353) 1 576 (-18210) := join (a:=1) (n:=192) (m:=384) (z:=6731) (w:=(-24941)) s353x0_1 s353x1_3
private theorem s353x3_4 : Sum (candidate 353) 577 192 30207 := checked (by decide +kernel)
private theorem s353x4_5 : Sum (candidate 353) 769 192 (-23731) := checked (by decide +kernel)
private theorem s353x3_5 : Sum (candidate 353) 577 384 6476 := join (a:=577) (n:=192) (m:=192) (z:=30207) (w:=(-23731)) s353x3_4 s353x4_5
private theorem s353x5_6 : Sum (candidate 353) 961 192 25518 := checked (by decide +kernel)
private theorem s353x6_7 : Sum (candidate 353) 1153 192 (-18118) := checked (by decide +kernel)
private theorem s353x5_7 : Sum (candidate 353) 961 384 7400 := join (a:=961) (n:=192) (m:=192) (z:=25518) (w:=(-18118)) s353x5_6 s353x6_7
private theorem s353x3_7 : Sum (candidate 353) 577 768 13876 := join (a:=577) (n:=384) (m:=384) (z:=6476) (w:=7400) s353x3_5 s353x5_7
private theorem s353x0_7 : Sum (candidate 353) 1 1344 (-4334) := join (a:=1) (n:=576) (m:=768) (z:=(-18210)) (w:=13876) s353x0_3 s353x3_7
private theorem s353x7_8 : Sum (candidate 353) 1345 192 (-29749) := checked (by decide +kernel)
private theorem s353x8_9 : Sum (candidate 353) 1537 192 52005 := checked (by decide +kernel)
private theorem s353x7_9 : Sum (candidate 353) 1345 384 22256 := join (a:=1345) (n:=192) (m:=192) (z:=(-29749)) (w:=52005) s353x7_8 s353x8_9
private theorem s353x9_10 : Sum (candidate 353) 1729 192 (-12303) := checked (by decide +kernel)
private theorem s353x10_11 : Sum (candidate 353) 1921 192 (-11876) := checked (by decide +kernel)
private theorem s353x9_11 : Sum (candidate 353) 1729 384 (-24179) := join (a:=1729) (n:=192) (m:=192) (z:=(-12303)) (w:=(-11876)) s353x9_10 s353x10_11
private theorem s353x7_11 : Sum (candidate 353) 1345 768 (-1923) := join (a:=1345) (n:=384) (m:=384) (z:=22256) (w:=(-24179)) s353x7_9 s353x9_11
private theorem s353x11_12 : Sum (candidate 353) 2113 192 (-17217) := checked (by decide +kernel)
private theorem s353x12_13 : Sum (candidate 353) 2305 192 (-9581) := checked (by decide +kernel)
private theorem s353x11_13 : Sum (candidate 353) 2113 384 (-26798) := join (a:=2113) (n:=192) (m:=192) (z:=(-17217)) (w:=(-9581)) s353x11_12 s353x12_13
private theorem s353x13_14 : Sum (candidate 353) 2497 192 40490 := checked (by decide +kernel)
private theorem s353x14_15 : Sum (candidate 353) 2689 146 25241 := checked (by decide +kernel)
private theorem s353x13_15 : Sum (candidate 353) 2497 338 65731 := join (a:=2497) (n:=192) (m:=146) (z:=40490) (w:=25241) s353x13_14 s353x14_15
private theorem s353x11_15 : Sum (candidate 353) 2113 722 38933 := join (a:=2113) (n:=384) (m:=338) (z:=(-26798)) (w:=65731) s353x11_13 s353x13_15
private theorem s353x7_15 : Sum (candidate 353) 1345 1490 37010 := join (a:=1345) (n:=768) (m:=722) (z:=(-1923)) (w:=38933) s353x7_11 s353x11_15
private theorem s353x0_15 : Sum (candidate 353) 1 2834 32676 := join (a:=1) (n:=1344) (m:=1490) (z:=(-4334)) (w:=37010) s353x0_7 s353x7_15
private theorem p353x0_1 : Sum (page 353) 0 32 2609723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x1_2 : Sum (page 353) 32 32 (-2103012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x2_3 : Sum (page 353) 64 32 (-2687192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x1_3 : Sum (page 353) 32 64 (-4790204) := join (a:=32) (n:=32) (m:=32) (z:=(-2103012)) (w:=(-2687192)) p353x1_2 p353x2_3
private theorem p353x0_3 : Sum (page 353) 0 96 (-2180481) := join (a:=0) (n:=32) (m:=64) (z:=2609723) (w:=(-4790204)) p353x0_1 p353x1_3
private theorem p353x3_4 : Sum (page 353) 96 32 1905973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x4_5 : Sum (page 353) 128 32 283244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x3_5 : Sum (page 353) 96 64 2189217 := join (a:=96) (n:=32) (m:=32) (z:=1905973) (w:=283244) p353x3_4 p353x4_5
private theorem p353x5_6 : Sum (page 353) 160 32 91803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x6_7 : Sum (page 353) 192 32 (-1241531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x5_7 : Sum (page 353) 160 64 (-1149728) := join (a:=160) (n:=32) (m:=32) (z:=91803) (w:=(-1241531)) p353x5_6 p353x6_7
private theorem p353x3_7 : Sum (page 353) 96 128 1039489 := join (a:=96) (n:=64) (m:=64) (z:=2189217) (w:=(-1149728)) p353x3_5 p353x5_7
private theorem p353x0_7 : Sum (page 353) 0 224 (-1140992) := join (a:=0) (n:=96) (m:=128) (z:=(-2180481)) (w:=1039489) p353x0_3 p353x3_7
private theorem p353x7_8 : Sum (page 353) 224 32 1370405 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x8_9 : Sum (page 353) 256 32 1112061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x7_9 : Sum (page 353) 224 64 2482466 := join (a:=224) (n:=32) (m:=32) (z:=1370405) (w:=1112061) p353x7_8 p353x8_9
private theorem p353x9_10 : Sum (page 353) 288 32 (-1974324) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x10_11 : Sum (page 353) 320 32 (-636840) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x9_11 : Sum (page 353) 288 64 (-2611164) := join (a:=288) (n:=32) (m:=32) (z:=(-1974324)) (w:=(-636840)) p353x9_10 p353x10_11
private theorem p353x7_11 : Sum (page 353) 224 128 (-128698) := join (a:=224) (n:=64) (m:=64) (z:=2482466) (w:=(-2611164)) p353x7_9 p353x9_11
private theorem p353x11_12 : Sum (page 353) 352 32 1186635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x12_13 : Sum (page 353) 384 32 907063 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x11_13 : Sum (page 353) 352 64 2093698 := join (a:=352) (n:=32) (m:=32) (z:=1186635) (w:=907063) p353x11_12 p353x12_13
private theorem p353x13_14 : Sum (page 353) 416 32 (-28218) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x14_15 : Sum (page 353) 448 32 (-630932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x13_15 : Sum (page 353) 416 64 (-659150) := join (a:=416) (n:=32) (m:=32) (z:=(-28218)) (w:=(-630932)) p353x13_14 p353x14_15
private theorem p353x11_15 : Sum (page 353) 352 128 1434548 := join (a:=352) (n:=64) (m:=64) (z:=2093698) (w:=(-659150)) p353x11_13 p353x13_15
private theorem p353x7_15 : Sum (page 353) 224 256 1305850 := join (a:=224) (n:=128) (m:=128) (z:=(-128698)) (w:=1434548) p353x7_11 p353x11_15
private theorem p353x0_15 : Sum (page 353) 0 480 164858 := join (a:=0) (n:=224) (m:=256) (z:=(-1140992)) (w:=1305850) p353x0_7 p353x7_15
private theorem p353x15_16 : Sum (page 353) 480 32 (-803617) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x16_17 : Sum (page 353) 512 32 686866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x15_17 : Sum (page 353) 480 64 (-116751) := join (a:=480) (n:=32) (m:=32) (z:=(-803617)) (w:=686866) p353x15_16 p353x16_17
private theorem p353x17_18 : Sum (page 353) 544 32 (-823729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x18_19 : Sum (page 353) 576 32 (-16248) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x17_19 : Sum (page 353) 544 64 (-839977) := join (a:=544) (n:=32) (m:=32) (z:=(-823729)) (w:=(-16248)) p353x17_18 p353x18_19
private theorem p353x15_19 : Sum (page 353) 480 128 (-956728) := join (a:=480) (n:=64) (m:=64) (z:=(-116751)) (w:=(-839977)) p353x15_17 p353x17_19
private theorem p353x19_20 : Sum (page 353) 608 32 1376542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x20_21 : Sum (page 353) 640 32 120283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x19_21 : Sum (page 353) 608 64 1496825 := join (a:=608) (n:=32) (m:=32) (z:=1376542) (w:=120283) p353x19_20 p353x20_21
private theorem p353x21_22 : Sum (page 353) 672 32 (-171717) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x22_23 : Sum (page 353) 704 32 (-92625) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x21_23 : Sum (page 353) 672 64 (-264342) := join (a:=672) (n:=32) (m:=32) (z:=(-171717)) (w:=(-92625)) p353x21_22 p353x22_23
private theorem p353x19_23 : Sum (page 353) 608 128 1232483 := join (a:=608) (n:=64) (m:=64) (z:=1496825) (w:=(-264342)) p353x19_21 p353x21_23
private theorem p353x15_23 : Sum (page 353) 480 256 275755 := join (a:=480) (n:=128) (m:=128) (z:=(-956728)) (w:=1232483) p353x15_19 p353x19_23
private theorem p353x23_24 : Sum (page 353) 736 32 (-282694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x24_25 : Sum (page 353) 768 32 (-401184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x23_25 : Sum (page 353) 736 64 (-683878) := join (a:=736) (n:=32) (m:=32) (z:=(-282694)) (w:=(-401184)) p353x23_24 p353x24_25
private theorem p353x25_26 : Sum (page 353) 800 32 (-287940) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x26_27 : Sum (page 353) 832 32 158423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x25_27 : Sum (page 353) 800 64 (-129517) := join (a:=800) (n:=32) (m:=32) (z:=(-287940)) (w:=158423) p353x25_26 p353x26_27
private theorem p353x23_27 : Sum (page 353) 736 128 (-813395) := join (a:=736) (n:=64) (m:=64) (z:=(-683878)) (w:=(-129517)) p353x23_25 p353x25_27
private theorem p353x27_28 : Sum (page 353) 864 32 (-240517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x28_29 : Sum (page 353) 896 32 179314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x27_29 : Sum (page 353) 864 64 (-61203) := join (a:=864) (n:=32) (m:=32) (z:=(-240517)) (w:=179314) p353x27_28 p353x28_29
private theorem p353x29_30 : Sum (page 353) 928 32 828755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x30_31 : Sum (page 353) 960 16 218707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p353x29_31 : Sum (page 353) 928 48 1047462 := join (a:=928) (n:=32) (m:=16) (z:=828755) (w:=218707) p353x29_30 p353x30_31
private theorem p353x27_31 : Sum (page 353) 864 112 986259 := join (a:=864) (n:=64) (m:=48) (z:=(-61203)) (w:=1047462) p353x27_29 p353x29_31
private theorem p353x23_31 : Sum (page 353) 736 240 172864 := join (a:=736) (n:=128) (m:=112) (z:=(-813395)) (w:=986259) p353x23_27 p353x27_31
private theorem p353x15_31 : Sum (page 353) 480 496 448619 := join (a:=480) (n:=256) (m:=240) (z:=275755) (w:=172864) p353x15_23 p353x23_31
private theorem p353x0_31 : Sum (page 353) 0 976 613477 := join (a:=0) (n:=480) (m:=496) (z:=164858) (w:=448619) p353x0_15 p353x15_31
private theorem r353 : Mixed 353 354 := rect_one (certify (K:=2834) (blocks:=976) (s:=32676) (t:=613477) (by decide +kernel) s353x0_15 p353x0_31 (by decide +kernel))
private theorem g353 : Mixed 354 359 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s359x0_1 : Sum (candidate 359) 1 192 6877 := checked (by decide +kernel)
private theorem s359x1_2 : Sum (candidate 359) 193 192 (-17202) := checked (by decide +kernel)
private theorem s359x2_3 : Sum (candidate 359) 385 192 (-11246) := checked (by decide +kernel)
private theorem s359x1_3 : Sum (candidate 359) 193 384 (-28448) := join (a:=193) (n:=192) (m:=192) (z:=(-17202)) (w:=(-11246)) s359x1_2 s359x2_3
private theorem s359x0_3 : Sum (candidate 359) 1 576 (-21571) := join (a:=1) (n:=192) (m:=384) (z:=6877) (w:=(-28448)) s359x0_1 s359x1_3
private theorem s359x3_4 : Sum (candidate 359) 577 192 33541 := checked (by decide +kernel)
private theorem s359x4_5 : Sum (candidate 359) 769 192 (-24494) := checked (by decide +kernel)
private theorem s359x3_5 : Sum (candidate 359) 577 384 9047 := join (a:=577) (n:=192) (m:=192) (z:=33541) (w:=(-24494)) s359x3_4 s359x4_5
private theorem s359x5_6 : Sum (candidate 359) 961 192 31670 := checked (by decide +kernel)
private theorem s359x6_7 : Sum (candidate 359) 1153 192 (-31813) := checked (by decide +kernel)
private theorem s359x5_7 : Sum (candidate 359) 961 384 (-143) := join (a:=961) (n:=192) (m:=192) (z:=31670) (w:=(-31813)) s359x5_6 s359x6_7
private theorem s359x3_7 : Sum (candidate 359) 577 768 8904 := join (a:=577) (n:=384) (m:=384) (z:=9047) (w:=(-143)) s359x3_5 s359x5_7
private theorem s359x0_7 : Sum (candidate 359) 1 1344 (-12667) := join (a:=1) (n:=576) (m:=768) (z:=(-21571)) (w:=8904) s359x0_3 s359x3_7
private theorem s359x7_8 : Sum (candidate 359) 1345 192 (-12590) := checked (by decide +kernel)
private theorem s359x8_9 : Sum (candidate 359) 1537 192 47249 := checked (by decide +kernel)
private theorem s359x7_9 : Sum (candidate 359) 1345 384 34659 := join (a:=1345) (n:=192) (m:=192) (z:=(-12590)) (w:=47249) s359x7_8 s359x8_9
private theorem s359x9_10 : Sum (candidate 359) 1729 192 (-18477) := checked (by decide +kernel)
private theorem s359x10_11 : Sum (candidate 359) 1921 192 (-12251) := checked (by decide +kernel)
private theorem s359x9_11 : Sum (candidate 359) 1729 384 (-30728) := join (a:=1729) (n:=192) (m:=192) (z:=(-18477)) (w:=(-12251)) s359x9_10 s359x10_11
private theorem s359x7_11 : Sum (candidate 359) 1345 768 3931 := join (a:=1345) (n:=384) (m:=384) (z:=34659) (w:=(-30728)) s359x7_9 s359x9_11
private theorem s359x11_12 : Sum (candidate 359) 2113 192 (-17052) := checked (by decide +kernel)
private theorem s359x12_13 : Sum (candidate 359) 2305 192 (-5297) := checked (by decide +kernel)
private theorem s359x11_13 : Sum (candidate 359) 2113 384 (-22349) := join (a:=2113) (n:=192) (m:=192) (z:=(-17052)) (w:=(-5297)) s359x11_12 s359x12_13
private theorem s359x13_14 : Sum (candidate 359) 2497 192 50022 := checked (by decide +kernel)
private theorem s359x14_15 : Sum (candidate 359) 2689 99 13355 := checked (by decide +kernel)
private theorem s359x13_15 : Sum (candidate 359) 2497 291 63377 := join (a:=2497) (n:=192) (m:=99) (z:=50022) (w:=13355) s359x13_14 s359x14_15
private theorem s359x11_15 : Sum (candidate 359) 2113 675 41028 := join (a:=2113) (n:=384) (m:=291) (z:=(-22349)) (w:=63377) s359x11_13 s359x13_15
private theorem s359x7_15 : Sum (candidate 359) 1345 1443 44959 := join (a:=1345) (n:=768) (m:=675) (z:=3931) (w:=41028) s359x7_11 s359x11_15
private theorem s359x0_15 : Sum (candidate 359) 1 2787 32292 := join (a:=1) (n:=1344) (m:=1443) (z:=(-12667)) (w:=44959) s359x0_7 s359x7_15
private theorem p359x0_1 : Sum (page 359) 0 32 2566035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x1_2 : Sum (page 359) 32 32 (-2067769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x2_3 : Sum (page 359) 64 32 (-2642270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x1_3 : Sum (page 359) 32 64 (-4710039) := join (a:=32) (n:=32) (m:=32) (z:=(-2067769)) (w:=(-2642270)) p359x1_2 p359x2_3
private theorem p359x0_3 : Sum (page 359) 0 96 (-2144004) := join (a:=0) (n:=32) (m:=64) (z:=2566035) (w:=(-4710039)) p359x0_1 p359x1_3
private theorem p359x3_4 : Sum (page 359) 96 32 1874069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x4_5 : Sum (page 359) 128 32 278426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x3_5 : Sum (page 359) 96 64 2152495 := join (a:=96) (n:=32) (m:=32) (z:=1874069) (w:=278426) p359x3_4 p359x4_5
private theorem p359x5_6 : Sum (page 359) 160 32 90219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x6_7 : Sum (page 359) 192 32 (-1220707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x5_7 : Sum (page 359) 160 64 (-1130488) := join (a:=160) (n:=32) (m:=32) (z:=90219) (w:=(-1220707)) p359x5_6 p359x6_7
private theorem p359x3_7 : Sum (page 359) 96 128 1022007 := join (a:=96) (n:=64) (m:=64) (z:=2152495) (w:=(-1130488)) p359x3_5 p359x5_7
private theorem p359x0_7 : Sum (page 359) 0 224 (-1121997) := join (a:=0) (n:=96) (m:=128) (z:=(-2144004)) (w:=1022007) p359x0_3 p359x3_7
private theorem p359x7_8 : Sum (page 359) 224 32 1347442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x8_9 : Sum (page 359) 256 32 1093621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x7_9 : Sum (page 359) 224 64 2441063 := join (a:=224) (n:=32) (m:=32) (z:=1347442) (w:=1093621) p359x7_8 p359x8_9
private theorem p359x9_10 : Sum (page 359) 288 32 (-1941307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x10_11 : Sum (page 359) 320 32 (-626199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x9_11 : Sum (page 359) 288 64 (-2567506) := join (a:=288) (n:=32) (m:=32) (z:=(-1941307)) (w:=(-626199)) p359x9_10 p359x10_11
private theorem p359x7_11 : Sum (page 359) 224 128 (-126443) := join (a:=224) (n:=64) (m:=64) (z:=2441063) (w:=(-2567506)) p359x7_9 p359x9_11
private theorem p359x11_12 : Sum (page 359) 352 32 1166827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x12_13 : Sum (page 359) 384 32 891925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x11_13 : Sum (page 359) 352 64 2058752 := join (a:=352) (n:=32) (m:=32) (z:=1166827) (w:=891925) p359x11_12 p359x12_13
private theorem p359x13_14 : Sum (page 359) 416 32 (-27782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x14_15 : Sum (page 359) 448 32 (-620354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x13_15 : Sum (page 359) 416 64 (-648136) := join (a:=416) (n:=32) (m:=32) (z:=(-27782)) (w:=(-620354)) p359x13_14 p359x14_15
private theorem p359x11_15 : Sum (page 359) 352 128 1410616 := join (a:=352) (n:=64) (m:=64) (z:=2058752) (w:=(-648136)) p359x11_13 p359x13_15
private theorem p359x7_15 : Sum (page 359) 224 256 1284173 := join (a:=224) (n:=128) (m:=128) (z:=(-126443)) (w:=1410616) p359x7_11 p359x11_15
private theorem p359x0_15 : Sum (page 359) 0 480 162176 := join (a:=0) (n:=224) (m:=256) (z:=(-1121997)) (w:=1284173) p359x0_7 p359x7_15
private theorem p359x15_16 : Sum (page 359) 480 32 (-790170) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x16_17 : Sum (page 359) 512 32 675386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x15_17 : Sum (page 359) 480 64 (-114784) := join (a:=480) (n:=32) (m:=32) (z:=(-790170)) (w:=675386) p359x15_16 p359x16_17
private theorem p359x17_18 : Sum (page 359) 544 32 (-809971) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x18_19 : Sum (page 359) 576 32 (-15954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x17_19 : Sum (page 359) 544 64 (-825925) := join (a:=544) (n:=32) (m:=32) (z:=(-809971)) (w:=(-15954)) p359x17_18 p359x18_19
private theorem p359x15_19 : Sum (page 359) 480 128 (-940709) := join (a:=480) (n:=64) (m:=64) (z:=(-114784)) (w:=(-825925)) p359x15_17 p359x17_19
private theorem p359x19_20 : Sum (page 359) 608 32 1353484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x20_21 : Sum (page 359) 640 32 118211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x19_21 : Sum (page 359) 608 64 1471695 := join (a:=608) (n:=32) (m:=32) (z:=1353484) (w:=118211) p359x19_20 p359x20_21
private theorem p359x21_22 : Sum (page 359) 672 32 (-168848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x22_23 : Sum (page 359) 704 32 (-91071) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x21_23 : Sum (page 359) 672 64 (-259919) := join (a:=672) (n:=32) (m:=32) (z:=(-168848)) (w:=(-91071)) p359x21_22 p359x22_23
private theorem p359x19_23 : Sum (page 359) 608 128 1211776 := join (a:=608) (n:=64) (m:=64) (z:=1471695) (w:=(-259919)) p359x19_21 p359x21_23
private theorem p359x15_23 : Sum (page 359) 480 256 271067 := join (a:=480) (n:=128) (m:=128) (z:=(-940709)) (w:=1211776) p359x15_19 p359x19_23
private theorem p359x23_24 : Sum (page 359) 736 32 (-277980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x24_25 : Sum (page 359) 768 32 (-394431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x23_25 : Sum (page 359) 736 64 (-672411) := join (a:=736) (n:=32) (m:=32) (z:=(-277980)) (w:=(-394431)) p359x23_24 p359x24_25
private theorem p359x25_26 : Sum (page 359) 800 32 (-283203) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x26_27 : Sum (page 359) 832 32 155648 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x25_27 : Sum (page 359) 800 64 (-127555) := join (a:=800) (n:=32) (m:=32) (z:=(-283203)) (w:=155648) p359x25_26 p359x26_27
private theorem p359x23_27 : Sum (page 359) 736 128 (-799966) := join (a:=736) (n:=64) (m:=64) (z:=(-672411)) (w:=(-127555)) p359x23_25 p359x25_27
private theorem p359x27_28 : Sum (page 359) 864 32 (-236512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x28_29 : Sum (page 359) 896 32 176322 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x27_29 : Sum (page 359) 864 64 (-60190) := join (a:=864) (n:=32) (m:=32) (z:=(-236512)) (w:=176322) p359x27_28 p359x28_29
private theorem p359x29_30 : Sum (page 359) 928 32 814938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x30_31 : Sum (page 359) 960 16 215120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p359x29_31 : Sum (page 359) 928 48 1030058 := join (a:=928) (n:=32) (m:=16) (z:=814938) (w:=215120) p359x29_30 p359x30_31
private theorem p359x27_31 : Sum (page 359) 864 112 969868 := join (a:=864) (n:=64) (m:=48) (z:=(-60190)) (w:=1030058) p359x27_29 p359x29_31
private theorem p359x23_31 : Sum (page 359) 736 240 169902 := join (a:=736) (n:=128) (m:=112) (z:=(-799966)) (w:=969868) p359x23_27 p359x27_31
private theorem p359x15_31 : Sum (page 359) 480 496 440969 := join (a:=480) (n:=256) (m:=240) (z:=271067) (w:=169902) p359x15_23 p359x23_31
private theorem p359x0_31 : Sum (page 359) 0 976 603145 := join (a:=0) (n:=480) (m:=496) (z:=162176) (w:=440969) p359x0_15 p359x15_31
private theorem r359 : Mixed 359 360 := rect_one (certify (K:=2787) (blocks:=976) (s:=32292) (t:=603145) (by decide +kernel) s359x0_15 p359x0_31 (by decide +kernel))
private theorem g359 : Mixed 360 361 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s361x0_1 : Sum (candidate 361) 1 192 7414 := checked (by decide +kernel)
private theorem s361x1_2 : Sum (candidate 361) 193 192 (-17835) := checked (by decide +kernel)
private theorem s361x2_3 : Sum (candidate 361) 385 192 (-10000) := checked (by decide +kernel)
private theorem s361x1_3 : Sum (candidate 361) 193 384 (-27835) := join (a:=193) (n:=192) (m:=192) (z:=(-17835)) (w:=(-10000)) s361x1_2 s361x2_3
private theorem s361x0_3 : Sum (candidate 361) 1 576 (-20421) := join (a:=1) (n:=192) (m:=384) (z:=7414) (w:=(-27835)) s361x0_1 s361x1_3
private theorem s361x3_4 : Sum (candidate 361) 577 192 33701 := checked (by decide +kernel)
private theorem s361x4_5 : Sum (candidate 361) 769 192 (-25300) := checked (by decide +kernel)
private theorem s361x3_5 : Sum (candidate 361) 577 384 8401 := join (a:=577) (n:=192) (m:=192) (z:=33701) (w:=(-25300)) s361x3_4 s361x4_5
private theorem s361x5_6 : Sum (candidate 361) 961 192 33411 := checked (by decide +kernel)
private theorem s361x6_7 : Sum (candidate 361) 1153 192 (-35949) := checked (by decide +kernel)
private theorem s361x5_7 : Sum (candidate 361) 961 384 (-2538) := join (a:=961) (n:=192) (m:=192) (z:=33411) (w:=(-35949)) s361x5_6 s361x6_7
private theorem s361x3_7 : Sum (candidate 361) 577 768 5863 := join (a:=577) (n:=384) (m:=384) (z:=8401) (w:=(-2538)) s361x3_5 s361x5_7
private theorem s361x0_7 : Sum (candidate 361) 1 1344 (-14558) := join (a:=1) (n:=576) (m:=768) (z:=(-20421)) (w:=5863) s361x0_3 s361x3_7
private theorem s361x7_8 : Sum (candidate 361) 1345 192 (-7096) := checked (by decide +kernel)
private theorem s361x8_9 : Sum (candidate 361) 1537 192 44942 := checked (by decide +kernel)
private theorem s361x7_9 : Sum (candidate 361) 1345 384 37846 := join (a:=1345) (n:=192) (m:=192) (z:=(-7096)) (w:=44942) s361x7_8 s361x8_9
private theorem s361x9_10 : Sum (candidate 361) 1729 192 (-20079) := checked (by decide +kernel)
private theorem s361x10_11 : Sum (candidate 361) 1921 192 (-13078) := checked (by decide +kernel)
private theorem s361x9_11 : Sum (candidate 361) 1729 384 (-33157) := join (a:=1729) (n:=192) (m:=192) (z:=(-20079)) (w:=(-13078)) s361x9_10 s361x10_11
private theorem s361x7_11 : Sum (candidate 361) 1345 768 4689 := join (a:=1345) (n:=384) (m:=384) (z:=37846) (w:=(-33157)) s361x7_9 s361x9_11
private theorem s361x11_12 : Sum (candidate 361) 2113 192 (-16708) := checked (by decide +kernel)
private theorem s361x12_13 : Sum (candidate 361) 2305 192 (-3934) := checked (by decide +kernel)
private theorem s361x11_13 : Sum (candidate 361) 2113 384 (-20642) := join (a:=2113) (n:=192) (m:=192) (z:=(-16708)) (w:=(-3934)) s361x11_12 s361x12_13
private theorem s361x13_14 : Sum (candidate 361) 2497 192 50938 := checked (by decide +kernel)
private theorem s361x14_15 : Sum (candidate 361) 2689 83 11388 := checked (by decide +kernel)
private theorem s361x13_15 : Sum (candidate 361) 2497 275 62326 := join (a:=2497) (n:=192) (m:=83) (z:=50938) (w:=11388) s361x13_14 s361x14_15
private theorem s361x11_15 : Sum (candidate 361) 2113 659 41684 := join (a:=2113) (n:=384) (m:=275) (z:=(-20642)) (w:=62326) s361x11_13 s361x13_15
private theorem s361x7_15 : Sum (candidate 361) 1345 1427 46373 := join (a:=1345) (n:=768) (m:=659) (z:=4689) (w:=41684) s361x7_11 s361x11_15
private theorem s361x0_15 : Sum (candidate 361) 1 2771 31815 := join (a:=1) (n:=1344) (m:=1427) (z:=(-14558)) (w:=46373) s361x0_7 s361x7_15
private theorem p361x0_1 : Sum (page 361) 0 32 2551878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x1_2 : Sum (page 361) 32 32 (-2056330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x2_3 : Sum (page 361) 64 32 (-2627606) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x1_3 : Sum (page 361) 32 64 (-4683936) := join (a:=32) (n:=32) (m:=32) (z:=(-2056330)) (w:=(-2627606)) p361x1_2 p361x2_3
private theorem p361x0_3 : Sum (page 361) 0 96 (-2132058) := join (a:=0) (n:=32) (m:=64) (z:=2551878) (w:=(-4683936)) p361x0_1 p361x1_3
private theorem p361x3_4 : Sum (page 361) 96 32 1863679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x4_5 : Sum (page 361) 128 32 276931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x3_5 : Sum (page 361) 96 64 2140610 := join (a:=96) (n:=32) (m:=32) (z:=1863679) (w:=276931) p361x3_4 p361x4_5
private theorem p361x5_6 : Sum (page 361) 160 32 89717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x6_7 : Sum (page 361) 192 32 (-1213976) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x5_7 : Sum (page 361) 160 64 (-1124259) := join (a:=160) (n:=32) (m:=32) (z:=89717) (w:=(-1213976)) p361x5_6 p361x6_7
private theorem p361x3_7 : Sum (page 361) 96 128 1016351 := join (a:=96) (n:=64) (m:=64) (z:=2140610) (w:=(-1124259)) p361x3_5 p361x5_7
private theorem p361x0_7 : Sum (page 361) 0 224 (-1115707) := join (a:=0) (n:=96) (m:=128) (z:=(-2132058)) (w:=1016351) p361x0_3 p361x3_7
private theorem p361x7_8 : Sum (page 361) 224 32 1340047 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x8_9 : Sum (page 361) 256 32 1087458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x7_9 : Sum (page 361) 224 64 2427505 := join (a:=224) (n:=32) (m:=32) (z:=1340047) (w:=1087458) p361x7_8 p361x8_9
private theorem p361x9_10 : Sum (page 361) 288 32 (-1930634) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x10_11 : Sum (page 361) 320 32 (-622764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x9_11 : Sum (page 361) 288 64 (-2553398) := join (a:=288) (n:=32) (m:=32) (z:=(-1930634)) (w:=(-622764)) p361x9_10 p361x10_11
private theorem p361x7_11 : Sum (page 361) 224 128 (-125893) := join (a:=224) (n:=64) (m:=64) (z:=2427505) (w:=(-2553398)) p361x7_9 p361x9_11
private theorem p361x11_12 : Sum (page 361) 352 32 1160294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x12_13 : Sum (page 361) 384 32 887017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x11_13 : Sum (page 361) 352 64 2047311 := join (a:=352) (n:=32) (m:=32) (z:=1160294) (w:=887017) p361x11_12 p361x12_13
private theorem p361x13_14 : Sum (page 361) 416 32 (-27580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x14_15 : Sum (page 361) 448 32 (-616942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x13_15 : Sum (page 361) 416 64 (-644522) := join (a:=416) (n:=32) (m:=32) (z:=(-27580)) (w:=(-616942)) p361x13_14 p361x14_15
private theorem p361x11_15 : Sum (page 361) 352 128 1402789 := join (a:=352) (n:=64) (m:=64) (z:=2047311) (w:=(-644522)) p361x11_13 p361x13_15
private theorem p361x7_15 : Sum (page 361) 224 256 1276896 := join (a:=224) (n:=128) (m:=128) (z:=(-125893)) (w:=1402789) p361x7_11 p361x11_15
private theorem p361x0_15 : Sum (page 361) 0 480 161189 := join (a:=0) (n:=224) (m:=256) (z:=(-1115707)) (w:=1276896) p361x0_7 p361x7_15
private theorem p361x15_16 : Sum (page 361) 480 32 (-785809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x16_17 : Sum (page 361) 512 32 671659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x15_17 : Sum (page 361) 480 64 (-114150) := join (a:=480) (n:=32) (m:=32) (z:=(-785809)) (w:=671659) p361x15_16 p361x16_17
private theorem p361x17_18 : Sum (page 361) 544 32 (-805472) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x18_19 : Sum (page 361) 576 32 (-15825) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x17_19 : Sum (page 361) 544 64 (-821297) := join (a:=544) (n:=32) (m:=32) (z:=(-805472)) (w:=(-15825)) p361x17_18 p361x18_19
private theorem p361x15_19 : Sum (page 361) 480 128 (-935447) := join (a:=480) (n:=64) (m:=64) (z:=(-114150)) (w:=(-821297)) p361x15_17 p361x17_19
private theorem p361x19_20 : Sum (page 361) 608 32 1346001 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x20_21 : Sum (page 361) 640 32 117527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x19_21 : Sum (page 361) 608 64 1463528 := join (a:=608) (n:=32) (m:=32) (z:=1346001) (w:=117527) p361x19_20 p361x20_21
private theorem p361x21_22 : Sum (page 361) 672 32 (-167891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x22_23 : Sum (page 361) 704 32 (-90616) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x21_23 : Sum (page 361) 672 64 (-258507) := join (a:=672) (n:=32) (m:=32) (z:=(-167891)) (w:=(-90616)) p361x21_22 p361x22_23
private theorem p361x19_23 : Sum (page 361) 608 128 1205021 := join (a:=608) (n:=64) (m:=64) (z:=1463528) (w:=(-258507)) p361x19_21 p361x21_23
private theorem p361x15_23 : Sum (page 361) 480 256 269574 := join (a:=480) (n:=128) (m:=128) (z:=(-935447)) (w:=1205021) p361x15_19 p361x19_23
private theorem p361x23_24 : Sum (page 361) 736 32 (-276448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x24_25 : Sum (page 361) 768 32 (-392297) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x23_25 : Sum (page 361) 736 64 (-668745) := join (a:=736) (n:=32) (m:=32) (z:=(-276448)) (w:=(-392297)) p361x23_24 p361x24_25
private theorem p361x25_26 : Sum (page 361) 800 32 (-281521) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x26_27 : Sum (page 361) 832 32 154799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x25_27 : Sum (page 361) 800 64 (-126722) := join (a:=800) (n:=32) (m:=32) (z:=(-281521)) (w:=154799) p361x25_26 p361x26_27
private theorem p361x23_27 : Sum (page 361) 736 128 (-795467) := join (a:=736) (n:=64) (m:=64) (z:=(-668745)) (w:=(-126722)) p361x23_25 p361x25_27
private theorem p361x27_28 : Sum (page 361) 864 32 (-235114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x28_29 : Sum (page 361) 896 32 175395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x27_29 : Sum (page 361) 864 64 (-59719) := join (a:=864) (n:=32) (m:=32) (z:=(-235114)) (w:=175395) p361x27_28 p361x28_29
private theorem p361x29_30 : Sum (page 361) 928 32 810486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x30_31 : Sum (page 361) 960 16 213911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p361x29_31 : Sum (page 361) 928 48 1024397 := join (a:=928) (n:=32) (m:=16) (z:=810486) (w:=213911) p361x29_30 p361x30_31
private theorem p361x27_31 : Sum (page 361) 864 112 964678 := join (a:=864) (n:=64) (m:=48) (z:=(-59719)) (w:=1024397) p361x27_29 p361x29_31
private theorem p361x23_31 : Sum (page 361) 736 240 169211 := join (a:=736) (n:=128) (m:=112) (z:=(-795467)) (w:=964678) p361x23_27 p361x27_31
private theorem p361x15_31 : Sum (page 361) 480 496 438785 := join (a:=480) (n:=256) (m:=240) (z:=269574) (w:=169211) p361x15_23 p361x23_31
private theorem p361x0_31 : Sum (page 361) 0 976 599974 := join (a:=0) (n:=480) (m:=496) (z:=161189) (w:=438785) p361x0_15 p361x15_31
private theorem r361 : Mixed 361 362 := rect_one (certify (K:=2771) (blocks:=976) (s:=31815) (t:=599974) (by decide +kernel) s361x0_15 p361x0_31 (by decide +kernel))
private theorem g361 : Mixed 362 367 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s367x0_1 : Sum (candidate 367) 1 192 10118 := checked (by decide +kernel)
private theorem s367x1_2 : Sum (candidate 367) 193 192 (-25781) := checked (by decide +kernel)
private theorem s367x2_3 : Sum (candidate 367) 385 192 (-5362) := checked (by decide +kernel)
private theorem s367x1_3 : Sum (candidate 367) 193 384 (-31143) := join (a:=193) (n:=192) (m:=192) (z:=(-25781)) (w:=(-5362)) s367x1_2 s367x2_3
private theorem s367x0_3 : Sum (candidate 367) 1 576 (-21025) := join (a:=1) (n:=192) (m:=384) (z:=10118) (w:=(-31143)) s367x0_1 s367x1_3
private theorem s367x3_4 : Sum (candidate 367) 577 192 36672 := checked (by decide +kernel)
private theorem s367x4_5 : Sum (candidate 367) 769 192 (-30546) := checked (by decide +kernel)
private theorem s367x3_5 : Sum (candidate 367) 577 384 6126 := join (a:=577) (n:=192) (m:=192) (z:=36672) (w:=(-30546)) s367x3_4 s367x4_5
private theorem s367x5_6 : Sum (candidate 367) 961 192 41546 := checked (by decide +kernel)
private theorem s367x6_7 : Sum (candidate 367) 1153 192 (-47594) := checked (by decide +kernel)
private theorem s367x5_7 : Sum (candidate 367) 961 384 (-6048) := join (a:=961) (n:=192) (m:=192) (z:=41546) (w:=(-47594)) s367x5_6 s367x6_7
private theorem s367x3_7 : Sum (candidate 367) 577 768 78 := join (a:=577) (n:=384) (m:=384) (z:=6126) (w:=(-6048)) s367x3_5 s367x5_7
private theorem s367x0_7 : Sum (candidate 367) 1 1344 (-20947) := join (a:=1) (n:=576) (m:=768) (z:=(-21025)) (w:=78) s367x0_3 s367x3_7
private theorem s367x7_8 : Sum (candidate 367) 1345 192 11584 := checked (by decide +kernel)
private theorem s367x8_9 : Sum (candidate 367) 1537 192 35866 := checked (by decide +kernel)
private theorem s367x7_9 : Sum (candidate 367) 1345 384 47450 := join (a:=1345) (n:=192) (m:=192) (z:=11584) (w:=35866) s367x7_8 s367x8_9
private theorem s367x9_10 : Sum (candidate 367) 1729 192 (-23644) := checked (by decide +kernel)
private theorem s367x10_11 : Sum (candidate 367) 1921 192 (-16411) := checked (by decide +kernel)
private theorem s367x9_11 : Sum (candidate 367) 1729 384 (-40055) := join (a:=1729) (n:=192) (m:=192) (z:=(-23644)) (w:=(-16411)) s367x9_10 s367x10_11
private theorem s367x7_11 : Sum (candidate 367) 1345 768 7395 := join (a:=1345) (n:=384) (m:=384) (z:=47450) (w:=(-40055)) s367x7_9 s367x9_11
private theorem s367x11_12 : Sum (candidate 367) 2113 192 (-18126) := checked (by decide +kernel)
private theorem s367x12_13 : Sum (candidate 367) 2305 192 8867 := checked (by decide +kernel)
private theorem s367x11_13 : Sum (candidate 367) 2113 384 (-9259) := join (a:=2113) (n:=192) (m:=192) (z:=(-18126)) (w:=8867) s367x11_12 s367x12_13
private theorem s367x13_14 : Sum (candidate 367) 2497 192 47631 := checked (by decide +kernel)
private theorem s367x14_15 : Sum (candidate 367) 2689 38 6803 := checked (by decide +kernel)
private theorem s367x13_15 : Sum (candidate 367) 2497 230 54434 := join (a:=2497) (n:=192) (m:=38) (z:=47631) (w:=6803) s367x13_14 s367x14_15
private theorem s367x11_15 : Sum (candidate 367) 2113 614 45175 := join (a:=2113) (n:=384) (m:=230) (z:=(-9259)) (w:=54434) s367x11_13 s367x13_15
private theorem s367x7_15 : Sum (candidate 367) 1345 1382 52570 := join (a:=1345) (n:=768) (m:=614) (z:=7395) (w:=45175) s367x7_11 s367x11_15
private theorem s367x0_15 : Sum (candidate 367) 1 2726 31623 := join (a:=1) (n:=1344) (m:=1382) (z:=(-20947)) (w:=52570) s367x0_7 s367x7_15
private theorem p367x0_1 : Sum (page 367) 0 32 2510155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x1_2 : Sum (page 367) 32 32 (-2022732) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x2_3 : Sum (page 367) 64 32 (-2584720) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x1_3 : Sum (page 367) 32 64 (-4607452) := join (a:=32) (n:=32) (m:=32) (z:=(-2022732)) (w:=(-2584720)) p367x1_2 p367x2_3
private theorem p367x0_3 : Sum (page 367) 0 96 (-2097297) := join (a:=0) (n:=32) (m:=64) (z:=2510155) (w:=(-4607452)) p367x0_1 p367x1_3
private theorem p367x3_4 : Sum (page 367) 96 32 1833245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x4_5 : Sum (page 367) 128 32 272344 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x3_5 : Sum (page 367) 96 64 2105589 := join (a:=96) (n:=32) (m:=32) (z:=1833245) (w:=272344) p367x3_4 p367x4_5
private theorem p367x5_6 : Sum (page 367) 160 32 88241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x6_7 : Sum (page 367) 192 32 (-1194175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x5_7 : Sum (page 367) 160 64 (-1105934) := join (a:=160) (n:=32) (m:=32) (z:=88241) (w:=(-1194175)) p367x5_6 p367x6_7
private theorem p367x3_7 : Sum (page 367) 96 128 999655 := join (a:=96) (n:=64) (m:=64) (z:=2105589) (w:=(-1105934)) p367x3_5 p367x5_7
private theorem p367x0_7 : Sum (page 367) 0 224 (-1097642) := join (a:=0) (n:=96) (m:=128) (z:=(-2097297)) (w:=999655) p367x0_3 p367x3_7
private theorem p367x7_8 : Sum (page 367) 224 32 1318117 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x8_9 : Sum (page 367) 256 32 1069687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x7_9 : Sum (page 367) 224 64 2387804 := join (a:=224) (n:=32) (m:=32) (z:=1318117) (w:=1069687) p367x7_8 p367x8_9
private theorem p367x9_10 : Sum (page 367) 288 32 (-1899052) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x10_11 : Sum (page 367) 320 32 (-612618) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x9_11 : Sum (page 367) 288 64 (-2511670) := join (a:=288) (n:=32) (m:=32) (z:=(-1899052)) (w:=(-612618)) p367x9_10 p367x10_11
private theorem p367x7_11 : Sum (page 367) 224 128 (-123866) := join (a:=224) (n:=64) (m:=64) (z:=2387804) (w:=(-2511670)) p367x7_9 p367x9_11
private theorem p367x11_12 : Sum (page 367) 352 32 1141369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x12_13 : Sum (page 367) 384 32 872543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x11_13 : Sum (page 367) 352 64 2013912 := join (a:=352) (n:=32) (m:=32) (z:=1141369) (w:=872543) p367x11_12 p367x12_13
private theorem p367x13_14 : Sum (page 367) 416 32 (-27223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x14_15 : Sum (page 367) 448 32 (-606850) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x13_15 : Sum (page 367) 416 64 (-634073) := join (a:=416) (n:=32) (m:=32) (z:=(-27223)) (w:=(-606850)) p367x13_14 p367x14_15
private theorem p367x11_15 : Sum (page 367) 352 128 1379839 := join (a:=352) (n:=64) (m:=64) (z:=2013912) (w:=(-634073)) p367x11_13 p367x13_15
private theorem p367x7_15 : Sum (page 367) 224 256 1255973 := join (a:=224) (n:=128) (m:=128) (z:=(-123866)) (w:=1379839) p367x7_11 p367x11_15
private theorem p367x0_15 : Sum (page 367) 0 480 158331 := join (a:=0) (n:=224) (m:=256) (z:=(-1097642)) (w:=1255973) p367x0_7 p367x7_15
private theorem p367x15_16 : Sum (page 367) 480 32 (-772998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x16_17 : Sum (page 367) 512 32 660637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x15_17 : Sum (page 367) 480 64 (-112361) := join (a:=480) (n:=32) (m:=32) (z:=(-772998)) (w:=660637) p367x15_16 p367x16_17
private theorem p367x17_18 : Sum (page 367) 544 32 (-792294) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x18_19 : Sum (page 367) 576 32 (-15599) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x17_19 : Sum (page 367) 544 64 (-807893) := join (a:=544) (n:=32) (m:=32) (z:=(-792294)) (w:=(-15599)) p367x17_18 p367x18_19
private theorem p367x15_19 : Sum (page 367) 480 128 (-920254) := join (a:=480) (n:=64) (m:=64) (z:=(-112361)) (w:=(-807893)) p367x15_17 p367x17_19
private theorem p367x19_20 : Sum (page 367) 608 32 1323962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x20_21 : Sum (page 367) 640 32 115665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x19_21 : Sum (page 367) 608 64 1439627 := join (a:=608) (n:=32) (m:=32) (z:=1323962) (w:=115665) p367x19_20 p367x20_21
private theorem p367x21_22 : Sum (page 367) 672 32 (-165148) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x22_23 : Sum (page 367) 704 32 (-89016) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x21_23 : Sum (page 367) 672 64 (-254164) := join (a:=672) (n:=32) (m:=32) (z:=(-165148)) (w:=(-89016)) p367x21_22 p367x22_23
private theorem p367x19_23 : Sum (page 367) 608 128 1185463 := join (a:=608) (n:=64) (m:=64) (z:=1439627) (w:=(-254164)) p367x19_21 p367x21_23
private theorem p367x15_23 : Sum (page 367) 480 256 265209 := join (a:=480) (n:=128) (m:=128) (z:=(-920254)) (w:=1185463) p367x15_19 p367x19_23
private theorem p367x23_24 : Sum (page 367) 736 32 (-271959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x24_25 : Sum (page 367) 768 32 (-385833) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x23_25 : Sum (page 367) 736 64 (-657792) := join (a:=736) (n:=32) (m:=32) (z:=(-271959)) (w:=(-385833)) p367x23_24 p367x24_25
private theorem p367x25_26 : Sum (page 367) 800 32 (-276938) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x26_27 : Sum (page 367) 832 32 152296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x25_27 : Sum (page 367) 800 64 (-124642) := join (a:=800) (n:=32) (m:=32) (z:=(-276938)) (w:=152296) p367x25_26 p367x26_27
private theorem p367x23_27 : Sum (page 367) 736 128 (-782434) := join (a:=736) (n:=64) (m:=64) (z:=(-657792)) (w:=(-124642)) p367x23_25 p367x25_27
private theorem p367x27_28 : Sum (page 367) 864 32 (-231321) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x28_29 : Sum (page 367) 896 32 172553 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x27_29 : Sum (page 367) 864 64 (-58768) := join (a:=864) (n:=32) (m:=32) (z:=(-231321)) (w:=172553) p367x27_28 p367x28_29
private theorem p367x29_30 : Sum (page 367) 928 32 797196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x30_31 : Sum (page 367) 960 16 210372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p367x29_31 : Sum (page 367) 928 48 1007568 := join (a:=928) (n:=32) (m:=16) (z:=797196) (w:=210372) p367x29_30 p367x30_31
private theorem p367x27_31 : Sum (page 367) 864 112 948800 := join (a:=864) (n:=64) (m:=48) (z:=(-58768)) (w:=1007568) p367x27_29 p367x29_31
private theorem p367x23_31 : Sum (page 367) 736 240 166366 := join (a:=736) (n:=128) (m:=112) (z:=(-782434)) (w:=948800) p367x23_27 p367x27_31
private theorem p367x15_31 : Sum (page 367) 480 496 431575 := join (a:=480) (n:=256) (m:=240) (z:=265209) (w:=166366) p367x15_23 p367x23_31
private theorem p367x0_31 : Sum (page 367) 0 976 589906 := join (a:=0) (n:=480) (m:=496) (z:=158331) (w:=431575) p367x0_15 p367x15_31
private theorem r367 : Mixed 367 368 := rect_one (certify (K:=2726) (blocks:=976) (s:=31623) (t:=589906) (by decide +kernel) s367x0_15 p367x0_31 (by decide +kernel))
private theorem g367 : Mixed 368 373 := from_sparse (skip_interval (n:=5) (w:=0x4038081210) (by decide +kernel))
private theorem s373x0_1 : Sum (candidate 373) 1 192 9025 := checked (by decide +kernel)
private theorem s373x1_2 : Sum (candidate 373) 193 192 (-27994) := checked (by decide +kernel)
private theorem s373x2_3 : Sum (candidate 373) 385 192 (-1873) := checked (by decide +kernel)
private theorem s373x1_3 : Sum (candidate 373) 193 384 (-29867) := join (a:=193) (n:=192) (m:=192) (z:=(-27994)) (w:=(-1873)) s373x1_2 s373x2_3
private theorem s373x0_3 : Sum (candidate 373) 1 576 (-20842) := join (a:=1) (n:=192) (m:=384) (z:=9025) (w:=(-29867)) s373x0_1 s373x1_3
private theorem s373x3_4 : Sum (candidate 373) 577 192 34945 := checked (by decide +kernel)
private theorem s373x4_5 : Sum (candidate 373) 769 192 (-27891) := checked (by decide +kernel)
private theorem s373x3_5 : Sum (candidate 373) 577 384 7054 := join (a:=577) (n:=192) (m:=192) (z:=34945) (w:=(-27891)) s373x3_4 s373x4_5
private theorem s373x5_6 : Sum (candidate 373) 961 192 41321 := checked (by decide +kernel)
private theorem s373x6_7 : Sum (candidate 373) 1153 192 (-55274) := checked (by decide +kernel)
private theorem s373x5_7 : Sum (candidate 373) 961 384 (-13953) := join (a:=961) (n:=192) (m:=192) (z:=41321) (w:=(-55274)) s373x5_6 s373x6_7
private theorem s373x3_7 : Sum (candidate 373) 577 768 (-6899) := join (a:=577) (n:=384) (m:=384) (z:=7054) (w:=(-13953)) s373x3_5 s373x5_7
private theorem s373x0_7 : Sum (candidate 373) 1 1344 (-27741) := join (a:=1) (n:=576) (m:=768) (z:=(-20842)) (w:=(-6899)) s373x0_3 s373x3_7
private theorem s373x7_8 : Sum (candidate 373) 1345 192 27093 := checked (by decide +kernel)
private theorem s373x8_9 : Sum (candidate 373) 1537 192 25640 := checked (by decide +kernel)
private theorem s373x9_10 : Sum (candidate 373) 1729 192 (-26938) := checked (by decide +kernel)
private theorem s373x8_10 : Sum (candidate 373) 1537 384 (-1298) := join (a:=1537) (n:=192) (m:=192) (z:=25640) (w:=(-26938)) s373x8_9 s373x9_10
private theorem s373x7_10 : Sum (candidate 373) 1345 576 25795 := join (a:=1345) (n:=192) (m:=384) (z:=27093) (w:=(-1298)) s373x7_8 s373x8_10
private theorem s373x10_11 : Sum (candidate 373) 1921 192 (-17349) := checked (by decide +kernel)
private theorem s373x11_12 : Sum (candidate 373) 2113 192 (-13564) := checked (by decide +kernel)
private theorem s373x10_12 : Sum (candidate 373) 1921 384 (-30913) := join (a:=1921) (n:=192) (m:=192) (z:=(-17349)) (w:=(-13564)) s373x10_11 s373x11_12
private theorem s373x12_13 : Sum (candidate 373) 2305 192 22152 := checked (by decide +kernel)
private theorem s373x13_14 : Sum (candidate 373) 2497 186 41441 := checked (by decide +kernel)
private theorem s373x12_14 : Sum (candidate 373) 2305 378 63593 := join (a:=2305) (n:=192) (m:=186) (z:=22152) (w:=41441) s373x12_13 s373x13_14
private theorem s373x10_14 : Sum (candidate 373) 1921 762 32680 := join (a:=1921) (n:=384) (m:=378) (z:=(-30913)) (w:=63593) s373x10_12 s373x12_14
private theorem s373x7_14 : Sum (candidate 373) 1345 1338 58475 := join (a:=1345) (n:=576) (m:=762) (z:=25795) (w:=32680) s373x7_10 s373x10_14
private theorem s373x0_14 : Sum (candidate 373) 1 2682 30734 := join (a:=1) (n:=1344) (m:=1338) (z:=(-27741)) (w:=58475) s373x0_7 s373x7_14
private theorem p373x0_1 : Sum (page 373) 0 32 2469779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x1_2 : Sum (page 373) 32 32 (-1990221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x2_3 : Sum (page 373) 64 32 (-2543257) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x1_3 : Sum (page 373) 32 64 (-4533478) := join (a:=32) (n:=32) (m:=32) (z:=(-1990221)) (w:=(-2543257)) p373x1_2 p373x2_3
private theorem p373x0_3 : Sum (page 373) 0 96 (-2063699) := join (a:=0) (n:=32) (m:=64) (z:=2469779) (w:=(-4533478)) p373x0_1 p373x1_3
private theorem p373x3_4 : Sum (page 373) 96 32 1803683 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x4_5 : Sum (page 373) 128 32 268057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x3_5 : Sum (page 373) 96 64 2071740 := join (a:=96) (n:=32) (m:=32) (z:=1803683) (w:=268057) p373x3_4 p373x4_5
private theorem p373x5_6 : Sum (page 373) 160 32 86930 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x6_7 : Sum (page 373) 192 32 (-1174902) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x5_7 : Sum (page 373) 160 64 (-1087972) := join (a:=160) (n:=32) (m:=32) (z:=86930) (w:=(-1174902)) p373x5_6 p373x6_7
private theorem p373x3_7 : Sum (page 373) 96 128 983768 := join (a:=96) (n:=64) (m:=64) (z:=2071740) (w:=(-1087972)) p373x3_5 p373x5_7
private theorem p373x0_7 : Sum (page 373) 0 224 (-1079931) := join (a:=0) (n:=96) (m:=128) (z:=(-2063699)) (w:=983768) p373x0_3 p373x3_7
private theorem p373x7_8 : Sum (page 373) 224 32 1296921 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x8_9 : Sum (page 373) 256 32 1052518 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x7_9 : Sum (page 373) 224 64 2349439 := join (a:=224) (n:=32) (m:=32) (z:=1296921) (w:=1052518) p373x7_8 p373x8_9
private theorem p373x9_10 : Sum (page 373) 288 32 (-1868461) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x10_11 : Sum (page 373) 320 32 (-602677) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x9_11 : Sum (page 373) 288 64 (-2471138) := join (a:=288) (n:=32) (m:=32) (z:=(-1868461)) (w:=(-602677)) p373x9_10 p373x10_11
private theorem p373x7_11 : Sum (page 373) 224 128 (-121699) := join (a:=224) (n:=64) (m:=64) (z:=2349439) (w:=(-2471138)) p373x7_9 p373x9_11
private theorem p373x11_12 : Sum (page 373) 352 32 1122995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x12_13 : Sum (page 373) 384 32 858462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x11_13 : Sum (page 373) 352 64 1981457 := join (a:=352) (n:=32) (m:=32) (z:=1122995) (w:=858462) p373x11_12 p373x12_13
private theorem p373x13_14 : Sum (page 373) 416 32 (-26725) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x14_15 : Sum (page 373) 448 32 (-597068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x13_15 : Sum (page 373) 416 64 (-623793) := join (a:=416) (n:=32) (m:=32) (z:=(-26725)) (w:=(-597068)) p373x13_14 p373x14_15
private theorem p373x11_15 : Sum (page 373) 352 128 1357664 := join (a:=352) (n:=64) (m:=64) (z:=1981457) (w:=(-623793)) p373x11_13 p373x13_15
private theorem p373x7_15 : Sum (page 373) 224 256 1235965 := join (a:=224) (n:=128) (m:=128) (z:=(-121699)) (w:=1357664) p373x7_11 p373x11_15
private theorem p373x0_15 : Sum (page 373) 0 480 156034 := join (a:=0) (n:=224) (m:=256) (z:=(-1079931)) (w:=1235965) p373x0_7 p373x7_15
private theorem p373x15_16 : Sum (page 373) 480 32 (-760503) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x16_17 : Sum (page 373) 512 32 650033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x15_17 : Sum (page 373) 480 64 (-110470) := join (a:=480) (n:=32) (m:=32) (z:=(-760503)) (w:=650033) p373x15_16 p373x16_17
private theorem p373x17_18 : Sum (page 373) 544 32 (-779573) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x18_19 : Sum (page 373) 576 32 (-15378) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x17_19 : Sum (page 373) 544 64 (-794951) := join (a:=544) (n:=32) (m:=32) (z:=(-779573)) (w:=(-15378)) p373x17_18 p373x18_19
private theorem p373x15_19 : Sum (page 373) 480 128 (-905421) := join (a:=480) (n:=64) (m:=64) (z:=(-110470)) (w:=(-794951)) p373x15_17 p373x17_19
private theorem p373x19_20 : Sum (page 373) 608 32 1302714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x20_21 : Sum (page 373) 640 32 113839 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x19_21 : Sum (page 373) 608 64 1416553 := join (a:=608) (n:=32) (m:=32) (z:=1302714) (w:=113839) p373x19_20 p373x20_21
private theorem p373x21_22 : Sum (page 373) 672 32 (-162456) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x22_23 : Sum (page 373) 704 32 (-87608) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x21_23 : Sum (page 373) 672 64 (-250064) := join (a:=672) (n:=32) (m:=32) (z:=(-162456)) (w:=(-87608)) p373x21_22 p373x22_23
private theorem p373x19_23 : Sum (page 373) 608 128 1166489 := join (a:=608) (n:=64) (m:=64) (z:=1416553) (w:=(-250064)) p373x19_21 p373x21_23
private theorem p373x15_23 : Sum (page 373) 480 256 261068 := join (a:=480) (n:=128) (m:=128) (z:=(-905421)) (w:=1166489) p373x15_19 p373x19_23
private theorem p373x23_24 : Sum (page 373) 736 32 (-267496) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x24_25 : Sum (page 373) 768 32 (-379624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x23_25 : Sum (page 373) 736 64 (-647120) := join (a:=736) (n:=32) (m:=32) (z:=(-267496)) (w:=(-379624)) p373x23_24 p373x24_25
private theorem p373x25_26 : Sum (page 373) 800 32 (-272478) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x26_27 : Sum (page 373) 832 32 149845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x25_27 : Sum (page 373) 800 64 (-122633) := join (a:=800) (n:=32) (m:=32) (z:=(-272478)) (w:=149845) p373x25_26 p373x26_27
private theorem p373x23_27 : Sum (page 373) 736 128 (-769753) := join (a:=736) (n:=64) (m:=64) (z:=(-647120)) (w:=(-122633)) p373x23_25 p373x25_27
private theorem p373x27_28 : Sum (page 373) 864 32 (-227565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x28_29 : Sum (page 373) 896 32 169714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x27_29 : Sum (page 373) 864 64 (-57851) := join (a:=864) (n:=32) (m:=32) (z:=(-227565)) (w:=169714) p373x27_28 p373x28_29
private theorem p373x29_30 : Sum (page 373) 928 32 784283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x30_31 : Sum (page 373) 960 16 206982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p373x29_31 : Sum (page 373) 928 48 991265 := join (a:=928) (n:=32) (m:=16) (z:=784283) (w:=206982) p373x29_30 p373x30_31
private theorem p373x27_31 : Sum (page 373) 864 112 933414 := join (a:=864) (n:=64) (m:=48) (z:=(-57851)) (w:=991265) p373x27_29 p373x29_31
private theorem p373x23_31 : Sum (page 373) 736 240 163661 := join (a:=736) (n:=128) (m:=112) (z:=(-769753)) (w:=933414) p373x23_27 p373x27_31
private theorem p373x15_31 : Sum (page 373) 480 496 424729 := join (a:=480) (n:=256) (m:=240) (z:=261068) (w:=163661) p373x15_23 p373x23_31
private theorem p373x0_31 : Sum (page 373) 0 976 580763 := join (a:=0) (n:=480) (m:=496) (z:=156034) (w:=424729) p373x0_15 p373x15_31
private theorem r373 : Mixed 373 374 := rect_one (certify (K:=2682) (blocks:=976) (s:=30734) (t:=580763) (by decide +kernel) s373x0_14 p373x0_31 (by decide +kernel))
private theorem g373 : Mixed 374 379 := from_sparse (skip_interval (n:=5) (w:=0x2068200602) (by decide +kernel))
private theorem s379x0_1 : Sum (candidate 379) 1 192 9892 := checked (by decide +kernel)
private theorem s379x1_2 : Sum (candidate 379) 193 192 (-27400) := checked (by decide +kernel)
private theorem s379x2_3 : Sum (candidate 379) 385 192 (-518) := checked (by decide +kernel)
private theorem s379x1_3 : Sum (candidate 379) 193 384 (-27918) := join (a:=193) (n:=192) (m:=192) (z:=(-27400)) (w:=(-518)) s379x1_2 s379x2_3
private theorem s379x0_3 : Sum (candidate 379) 1 576 (-18026) := join (a:=1) (n:=192) (m:=384) (z:=9892) (w:=(-27918)) s379x0_1 s379x1_3
private theorem s379x3_4 : Sum (candidate 379) 577 192 25911 := checked (by decide +kernel)
private theorem s379x4_5 : Sum (candidate 379) 769 192 (-19555) := checked (by decide +kernel)
private theorem s379x3_5 : Sum (candidate 379) 577 384 6356 := join (a:=577) (n:=192) (m:=192) (z:=25911) (w:=(-19555)) s379x3_4 s379x4_5
private theorem s379x5_6 : Sum (candidate 379) 961 192 35496 := checked (by decide +kernel)
private theorem s379x6_7 : Sum (candidate 379) 1153 192 (-56427) := checked (by decide +kernel)
private theorem s379x5_7 : Sum (candidate 379) 961 384 (-20931) := join (a:=961) (n:=192) (m:=192) (z:=35496) (w:=(-56427)) s379x5_6 s379x6_7
private theorem s379x3_7 : Sum (candidate 379) 577 768 (-14575) := join (a:=577) (n:=384) (m:=384) (z:=6356) (w:=(-20931)) s379x3_5 s379x5_7
private theorem s379x0_7 : Sum (candidate 379) 1 1344 (-32601) := join (a:=1) (n:=576) (m:=768) (z:=(-18026)) (w:=(-14575)) s379x0_3 s379x3_7
private theorem s379x7_8 : Sum (candidate 379) 1345 192 37894 := checked (by decide +kernel)
private theorem s379x8_9 : Sum (candidate 379) 1537 192 14462 := checked (by decide +kernel)
private theorem s379x9_10 : Sum (candidate 379) 1729 192 (-24519) := checked (by decide +kernel)
private theorem s379x8_10 : Sum (candidate 379) 1537 384 (-10057) := join (a:=1537) (n:=192) (m:=192) (z:=14462) (w:=(-24519)) s379x8_9 s379x9_10
private theorem s379x7_10 : Sum (candidate 379) 1345 576 27837 := join (a:=1345) (n:=192) (m:=384) (z:=37894) (w:=(-10057)) s379x7_8 s379x8_10
private theorem s379x10_11 : Sum (candidate 379) 1921 192 (-17783) := checked (by decide +kernel)
private theorem s379x11_12 : Sum (candidate 379) 2113 192 (-7876) := checked (by decide +kernel)
private theorem s379x10_12 : Sum (candidate 379) 1921 384 (-25659) := join (a:=1921) (n:=192) (m:=192) (z:=(-17783)) (w:=(-7876)) s379x10_11 s379x11_12
private theorem s379x12_13 : Sum (candidate 379) 2305 192 34376 := checked (by decide +kernel)
private theorem s379x13_14 : Sum (candidate 379) 2497 144 26449 := checked (by decide +kernel)
private theorem s379x12_14 : Sum (candidate 379) 2305 336 60825 := join (a:=2305) (n:=192) (m:=144) (z:=34376) (w:=26449) s379x12_13 s379x13_14
private theorem s379x10_14 : Sum (candidate 379) 1921 720 35166 := join (a:=1921) (n:=384) (m:=336) (z:=(-25659)) (w:=60825) s379x10_12 s379x12_14
private theorem s379x7_14 : Sum (candidate 379) 1345 1296 63003 := join (a:=1345) (n:=576) (m:=720) (z:=27837) (w:=35166) s379x7_10 s379x10_14
private theorem s379x0_14 : Sum (candidate 379) 1 2640 30402 := join (a:=1) (n:=1344) (m:=1296) (z:=(-32601)) (w:=63003) s379x0_7 s379x7_14
private theorem p379x0_1 : Sum (page 379) 0 32 2430637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x1_2 : Sum (page 379) 32 32 (-1958649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x2_3 : Sum (page 379) 64 32 (-2502831) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x1_3 : Sum (page 379) 32 64 (-4461480) := join (a:=32) (n:=32) (m:=32) (z:=(-1958649)) (w:=(-2502831)) p379x1_2 p379x2_3
private theorem p379x0_3 : Sum (page 379) 0 96 (-2030843) := join (a:=0) (n:=32) (m:=64) (z:=2430637) (w:=(-4461480)) p379x0_1 p379x1_3
private theorem p379x3_4 : Sum (page 379) 96 32 1775237 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x4_5 : Sum (page 379) 128 32 263687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x3_5 : Sum (page 379) 96 64 2038924 := join (a:=96) (n:=32) (m:=32) (z:=1775237) (w:=263687) p379x3_4 p379x4_5
private theorem p379x5_6 : Sum (page 379) 160 32 85485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x6_7 : Sum (page 379) 192 32 (-1156344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x5_7 : Sum (page 379) 160 64 (-1070859) := join (a:=160) (n:=32) (m:=32) (z:=85485) (w:=(-1156344)) p379x5_6 p379x6_7
private theorem p379x3_7 : Sum (page 379) 96 128 968065 := join (a:=96) (n:=64) (m:=64) (z:=2038924) (w:=(-1070859)) p379x3_5 p379x5_7
private theorem p379x0_7 : Sum (page 379) 0 224 (-1062778) := join (a:=0) (n:=96) (m:=128) (z:=(-2030843)) (w:=968065) p379x0_3 p379x3_7
private theorem p379x7_8 : Sum (page 379) 224 32 1276305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x8_9 : Sum (page 379) 256 32 1035833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x7_9 : Sum (page 379) 224 64 2312138 := join (a:=224) (n:=32) (m:=32) (z:=1276305) (w:=1035833) p379x7_8 p379x8_9
private theorem p379x9_10 : Sum (page 379) 288 32 (-1838815) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x10_11 : Sum (page 379) 320 32 (-593209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x9_11 : Sum (page 379) 288 64 (-2432024) := join (a:=288) (n:=32) (m:=32) (z:=(-1838815)) (w:=(-593209)) p379x9_10 p379x10_11
private theorem p379x7_11 : Sum (page 379) 224 128 (-119886) := join (a:=224) (n:=64) (m:=64) (z:=2312138) (w:=(-2432024)) p379x7_9 p379x9_11
private theorem p379x11_12 : Sum (page 379) 352 32 1105146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x12_13 : Sum (page 379) 384 32 844959 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x11_13 : Sum (page 379) 352 64 1950105 := join (a:=352) (n:=32) (m:=32) (z:=1105146) (w:=844959) p379x11_12 p379x12_13
private theorem p379x13_14 : Sum (page 379) 416 32 (-26270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x14_15 : Sum (page 379) 448 32 (-587534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x13_15 : Sum (page 379) 416 64 (-613804) := join (a:=416) (n:=32) (m:=32) (z:=(-26270)) (w:=(-587534)) p379x13_14 p379x14_15
private theorem p379x11_15 : Sum (page 379) 352 128 1336301 := join (a:=352) (n:=64) (m:=64) (z:=1950105) (w:=(-613804)) p379x11_13 p379x13_15
private theorem p379x7_15 : Sum (page 379) 224 256 1216415 := join (a:=224) (n:=128) (m:=128) (z:=(-119886)) (w:=1336301) p379x7_11 p379x11_15
private theorem p379x0_15 : Sum (page 379) 0 480 153637 := join (a:=0) (n:=224) (m:=256) (z:=(-1062778)) (w:=1216415) p379x0_7 p379x7_15
private theorem p379x15_16 : Sum (page 379) 480 32 (-748480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x16_17 : Sum (page 379) 512 32 639742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x15_17 : Sum (page 379) 480 64 (-108738) := join (a:=480) (n:=32) (m:=32) (z:=(-748480)) (w:=639742) p379x15_16 p379x16_17
private theorem p379x17_18 : Sum (page 379) 544 32 (-767217) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x18_19 : Sum (page 379) 576 32 (-15179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x17_19 : Sum (page 379) 544 64 (-782396) := join (a:=544) (n:=32) (m:=32) (z:=(-767217)) (w:=(-15179)) p379x17_18 p379x18_19
private theorem p379x15_19 : Sum (page 379) 480 128 (-891134) := join (a:=480) (n:=64) (m:=64) (z:=(-108738)) (w:=(-782396)) p379x15_17 p379x17_19
private theorem p379x19_20 : Sum (page 379) 608 32 1282089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x20_21 : Sum (page 379) 640 32 111964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x19_21 : Sum (page 379) 608 64 1394053 := join (a:=608) (n:=32) (m:=32) (z:=1282089) (w:=111964) p379x19_20 p379x20_21
private theorem p379x21_22 : Sum (page 379) 672 32 (-159868) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x22_23 : Sum (page 379) 704 32 (-86278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x21_23 : Sum (page 379) 672 64 (-246146) := join (a:=672) (n:=32) (m:=32) (z:=(-159868)) (w:=(-86278)) p379x21_22 p379x22_23
private theorem p379x19_23 : Sum (page 379) 608 128 1147907 := join (a:=608) (n:=64) (m:=64) (z:=1394053) (w:=(-246146)) p379x19_21 p379x21_23
private theorem p379x15_23 : Sum (page 379) 480 256 256773 := join (a:=480) (n:=128) (m:=128) (z:=(-891134)) (w:=1147907) p379x15_19 p379x19_23
private theorem p379x23_24 : Sum (page 379) 736 32 (-263244) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x24_25 : Sum (page 379) 768 32 (-373719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x23_25 : Sum (page 379) 736 64 (-636963) := join (a:=736) (n:=32) (m:=32) (z:=(-263244)) (w:=(-373719)) p379x23_24 p379x24_25
private theorem p379x25_26 : Sum (page 379) 800 32 (-268215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x26_27 : Sum (page 379) 832 32 147477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x25_27 : Sum (page 379) 800 64 (-120738) := join (a:=800) (n:=32) (m:=32) (z:=(-268215)) (w:=147477) p379x25_26 p379x26_27
private theorem p379x23_27 : Sum (page 379) 736 128 (-757701) := join (a:=736) (n:=64) (m:=64) (z:=(-636963)) (w:=(-120738)) p379x23_25 p379x25_27
private theorem p379x27_28 : Sum (page 379) 864 32 (-223983) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x28_29 : Sum (page 379) 896 32 167022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x27_29 : Sum (page 379) 864 64 (-56961) := join (a:=864) (n:=32) (m:=32) (z:=(-223983)) (w:=167022) p379x27_28 p379x28_29
private theorem p379x29_30 : Sum (page 379) 928 32 771971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x30_31 : Sum (page 379) 960 16 203800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p379x29_31 : Sum (page 379) 928 48 975771 := join (a:=928) (n:=32) (m:=16) (z:=771971) (w:=203800) p379x29_30 p379x30_31
private theorem p379x27_31 : Sum (page 379) 864 112 918810 := join (a:=864) (n:=64) (m:=48) (z:=(-56961)) (w:=975771) p379x27_29 p379x29_31
private theorem p379x23_31 : Sum (page 379) 736 240 161109 := join (a:=736) (n:=128) (m:=112) (z:=(-757701)) (w:=918810) p379x23_27 p379x27_31
private theorem p379x15_31 : Sum (page 379) 480 496 417882 := join (a:=480) (n:=256) (m:=240) (z:=256773) (w:=161109) p379x15_23 p379x23_31
private theorem p379x0_31 : Sum (page 379) 0 976 571519 := join (a:=0) (n:=480) (m:=496) (z:=153637) (w:=417882) p379x0_15 p379x15_31
private theorem r379 : Mixed 379 380 := rect_one (certify (K:=2640) (blocks:=976) (s:=30402) (t:=571519) (by decide +kernel) s379x0_14 p379x0_31 (by decide +kernel))
private theorem g379 : Mixed 380 383 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s383x0_1 : Sum (candidate 383) 1 192 9599 := checked (by decide +kernel)
private theorem s383x1_2 : Sum (candidate 383) 193 192 (-24759) := checked (by decide +kernel)
private theorem s383x2_3 : Sum (candidate 383) 385 192 514 := checked (by decide +kernel)
private theorem s383x1_3 : Sum (candidate 383) 193 384 (-24245) := join (a:=193) (n:=192) (m:=192) (z:=(-24759)) (w:=514) s383x1_2 s383x2_3
private theorem s383x0_3 : Sum (candidate 383) 1 576 (-14646) := join (a:=1) (n:=192) (m:=384) (z:=9599) (w:=(-24245)) s383x0_1 s383x1_3
private theorem s383x3_4 : Sum (candidate 383) 577 192 20682 := checked (by decide +kernel)
private theorem s383x4_5 : Sum (candidate 383) 769 192 (-16388) := checked (by decide +kernel)
private theorem s383x3_5 : Sum (candidate 383) 577 384 4294 := join (a:=577) (n:=192) (m:=192) (z:=20682) (w:=(-16388)) s383x3_4 s383x4_5
private theorem s383x5_6 : Sum (candidate 383) 961 192 32210 := checked (by decide +kernel)
private theorem s383x6_7 : Sum (candidate 383) 1153 192 (-56601) := checked (by decide +kernel)
private theorem s383x5_7 : Sum (candidate 383) 961 384 (-24391) := join (a:=961) (n:=192) (m:=192) (z:=32210) (w:=(-56601)) s383x5_6 s383x6_7
private theorem s383x3_7 : Sum (candidate 383) 577 768 (-20097) := join (a:=577) (n:=384) (m:=384) (z:=4294) (w:=(-24391)) s383x3_5 s383x5_7
private theorem s383x0_7 : Sum (candidate 383) 1 1344 (-34743) := join (a:=1) (n:=576) (m:=768) (z:=(-14646)) (w:=(-20097)) s383x0_3 s383x3_7
private theorem s383x7_8 : Sum (candidate 383) 1345 192 42111 := checked (by decide +kernel)
private theorem s383x8_9 : Sum (candidate 383) 1537 192 7539 := checked (by decide +kernel)
private theorem s383x9_10 : Sum (candidate 383) 1729 192 (-19110) := checked (by decide +kernel)
private theorem s383x8_10 : Sum (candidate 383) 1537 384 (-11571) := join (a:=1537) (n:=192) (m:=192) (z:=7539) (w:=(-19110)) s383x8_9 s383x9_10
private theorem s383x7_10 : Sum (candidate 383) 1345 576 30540 := join (a:=1345) (n:=192) (m:=384) (z:=42111) (w:=(-11571)) s383x7_8 s383x8_10
private theorem s383x10_11 : Sum (candidate 383) 1921 192 (-16771) := checked (by decide +kernel)
private theorem s383x11_12 : Sum (candidate 383) 2113 192 (-9396) := checked (by decide +kernel)
private theorem s383x10_12 : Sum (candidate 383) 1921 384 (-26167) := join (a:=1921) (n:=192) (m:=192) (z:=(-16771)) (w:=(-9396)) s383x10_11 s383x11_12
private theorem s383x12_13 : Sum (candidate 383) 2305 192 42722 := checked (by decide +kernel)
private theorem s383x13_14 : Sum (candidate 383) 2497 116 17748 := checked (by decide +kernel)
private theorem s383x12_14 : Sum (candidate 383) 2305 308 60470 := join (a:=2305) (n:=192) (m:=116) (z:=42722) (w:=17748) s383x12_13 s383x13_14
private theorem s383x10_14 : Sum (candidate 383) 1921 692 34303 := join (a:=1921) (n:=384) (m:=308) (z:=(-26167)) (w:=60470) s383x10_12 s383x12_14
private theorem s383x7_14 : Sum (candidate 383) 1345 1268 64843 := join (a:=1345) (n:=576) (m:=692) (z:=30540) (w:=34303) s383x7_10 s383x10_14
private theorem s383x0_14 : Sum (candidate 383) 1 2612 30100 := join (a:=1) (n:=1344) (m:=1268) (z:=(-34743)) (w:=64843) s383x0_7 s383x7_14
private theorem p383x0_1 : Sum (page 383) 0 32 2405300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x1_2 : Sum (page 383) 32 32 (-1938226) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x2_3 : Sum (page 383) 64 32 (-2476796) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x1_3 : Sum (page 383) 32 64 (-4415022) := join (a:=32) (n:=32) (m:=32) (z:=(-1938226)) (w:=(-2476796)) p383x1_2 p383x2_3
private theorem p383x0_3 : Sum (page 383) 0 96 (-2009722) := join (a:=0) (n:=32) (m:=64) (z:=2405300) (w:=(-4415022)) p383x0_1 p383x1_3
private theorem p383x3_4 : Sum (page 383) 96 32 1756711 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x4_5 : Sum (page 383) 128 32 260962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x3_5 : Sum (page 383) 96 64 2017673 := join (a:=96) (n:=32) (m:=32) (z:=1756711) (w:=260962) p383x3_4 p383x4_5
private theorem p383x5_6 : Sum (page 383) 160 32 84574 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x6_7 : Sum (page 383) 192 32 (-1144275) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x5_7 : Sum (page 383) 160 64 (-1059701) := join (a:=160) (n:=32) (m:=32) (z:=84574) (w:=(-1144275)) p383x5_6 p383x6_7
private theorem p383x3_7 : Sum (page 383) 96 128 957972 := join (a:=96) (n:=64) (m:=64) (z:=2017673) (w:=(-1059701)) p383x3_5 p383x5_7
private theorem p383x0_7 : Sum (page 383) 0 224 (-1051750) := join (a:=0) (n:=96) (m:=128) (z:=(-2009722)) (w:=957972) p383x0_3 p383x3_7
private theorem p383x7_8 : Sum (page 383) 224 32 1262996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x8_9 : Sum (page 383) 256 32 1025054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x7_9 : Sum (page 383) 224 64 2288050 := join (a:=224) (n:=32) (m:=32) (z:=1262996) (w:=1025054) p383x7_8 p383x8_9
private theorem p383x9_10 : Sum (page 383) 288 32 (-1819651) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x10_11 : Sum (page 383) 320 32 (-587008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x9_11 : Sum (page 383) 288 64 (-2406659) := join (a:=288) (n:=32) (m:=32) (z:=(-1819651)) (w:=(-587008)) p383x9_10 p383x10_11
private theorem p383x7_11 : Sum (page 383) 224 128 (-118609) := join (a:=224) (n:=64) (m:=64) (z:=2288050) (w:=(-2406659)) p383x7_9 p383x9_11
private theorem p383x11_12 : Sum (page 383) 352 32 1093699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x12_13 : Sum (page 383) 384 32 836054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x11_13 : Sum (page 383) 352 64 1929753 := join (a:=352) (n:=32) (m:=32) (z:=1093699) (w:=836054) p383x11_12 p383x12_13
private theorem p383x13_14 : Sum (page 383) 416 32 (-25963) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x14_15 : Sum (page 383) 448 32 (-581532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x13_15 : Sum (page 383) 416 64 (-607495) := join (a:=416) (n:=32) (m:=32) (z:=(-25963)) (w:=(-581532)) p383x13_14 p383x14_15
private theorem p383x11_15 : Sum (page 383) 352 128 1322258 := join (a:=352) (n:=64) (m:=64) (z:=1929753) (w:=(-607495)) p383x11_13 p383x13_15
private theorem p383x7_15 : Sum (page 383) 224 256 1203649 := join (a:=224) (n:=128) (m:=128) (z:=(-118609)) (w:=1322258) p383x7_11 p383x11_15
private theorem p383x0_15 : Sum (page 383) 0 480 151899 := join (a:=0) (n:=224) (m:=256) (z:=(-1051750)) (w:=1203649) p383x0_7 p383x7_15
private theorem p383x15_16 : Sum (page 383) 480 32 (-740655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x16_17 : Sum (page 383) 512 32 633055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x15_17 : Sum (page 383) 480 64 (-107600) := join (a:=480) (n:=32) (m:=32) (z:=(-740655)) (w:=633055) p383x15_16 p383x16_17
private theorem p383x17_18 : Sum (page 383) 544 32 (-759166) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x18_19 : Sum (page 383) 576 32 (-14988) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x17_19 : Sum (page 383) 544 64 (-774154) := join (a:=544) (n:=32) (m:=32) (z:=(-759166)) (w:=(-14988)) p383x17_18 p383x18_19
private theorem p383x15_19 : Sum (page 383) 480 128 (-881754) := join (a:=480) (n:=64) (m:=64) (z:=(-107600)) (w:=(-774154)) p383x15_17 p383x17_19
private theorem p383x19_20 : Sum (page 383) 608 32 1268700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x20_21 : Sum (page 383) 640 32 110838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x19_21 : Sum (page 383) 608 64 1379538 := join (a:=608) (n:=32) (m:=32) (z:=1268700) (w:=110838) p383x19_20 p383x20_21
private theorem p383x21_22 : Sum (page 383) 672 32 (-158298) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x22_23 : Sum (page 383) 704 32 (-85327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x21_23 : Sum (page 383) 672 64 (-243625) := join (a:=672) (n:=32) (m:=32) (z:=(-158298)) (w:=(-85327)) p383x21_22 p383x22_23
private theorem p383x19_23 : Sum (page 383) 608 128 1135913 := join (a:=608) (n:=64) (m:=64) (z:=1379538) (w:=(-243625)) p383x19_21 p383x21_23
private theorem p383x15_23 : Sum (page 383) 480 256 254159 := join (a:=480) (n:=128) (m:=128) (z:=(-881754)) (w:=1135913) p383x15_19 p383x19_23
private theorem p383x23_24 : Sum (page 383) 736 32 (-260571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x24_25 : Sum (page 383) 768 32 (-369790) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x23_25 : Sum (page 383) 736 64 (-630361) := join (a:=736) (n:=32) (m:=32) (z:=(-260571)) (w:=(-369790)) p383x23_24 p383x24_25
private theorem p383x25_26 : Sum (page 383) 800 32 (-265401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x26_27 : Sum (page 383) 832 32 145877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x25_27 : Sum (page 383) 800 64 (-119524) := join (a:=800) (n:=32) (m:=32) (z:=(-265401)) (w:=145877) p383x25_26 p383x26_27
private theorem p383x23_27 : Sum (page 383) 736 128 (-749885) := join (a:=736) (n:=64) (m:=64) (z:=(-630361)) (w:=(-119524)) p383x23_25 p383x25_27
private theorem p383x27_28 : Sum (page 383) 864 32 (-221599) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x28_29 : Sum (page 383) 896 32 165324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x27_29 : Sum (page 383) 864 64 (-56275) := join (a:=864) (n:=32) (m:=32) (z:=(-221599)) (w:=165324) p383x27_28 p383x28_29
private theorem p383x29_30 : Sum (page 383) 928 32 763907 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x30_31 : Sum (page 383) 960 16 201632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p383x29_31 : Sum (page 383) 928 48 965539 := join (a:=928) (n:=32) (m:=16) (z:=763907) (w:=201632) p383x29_30 p383x30_31
private theorem p383x27_31 : Sum (page 383) 864 112 909264 := join (a:=864) (n:=64) (m:=48) (z:=(-56275)) (w:=965539) p383x27_29 p383x29_31
private theorem p383x23_31 : Sum (page 383) 736 240 159379 := join (a:=736) (n:=128) (m:=112) (z:=(-749885)) (w:=909264) p383x23_27 p383x27_31
private theorem p383x15_31 : Sum (page 383) 480 496 413538 := join (a:=480) (n:=256) (m:=240) (z:=254159) (w:=159379) p383x15_23 p383x23_31
private theorem p383x0_31 : Sum (page 383) 0 976 565437 := join (a:=0) (n:=480) (m:=496) (z:=151899) (w:=413538) p383x0_15 p383x15_31
private theorem r383 : Mixed 383 384 := rect_one (certify (K:=2612) (blocks:=976) (s:=30100) (t:=565437) (by decide +kernel) s383x0_14 p383x0_31 (by decide +kernel))
private theorem g383 : Mixed 384 389 := from_sparse (skip_interval (n:=5) (w:=0x4048080a03) (by decide +kernel))
private theorem s389x0_1 : Sum (candidate 389) 1 192 9563 := checked (by decide +kernel)
private theorem s389x1_2 : Sum (candidate 389) 193 192 (-21327) := checked (by decide +kernel)
private theorem s389x2_3 : Sum (candidate 389) 385 192 (-616) := checked (by decide +kernel)
private theorem s389x1_3 : Sum (candidate 389) 193 384 (-21943) := join (a:=193) (n:=192) (m:=192) (z:=(-21327)) (w:=(-616)) s389x1_2 s389x2_3
private theorem s389x0_3 : Sum (candidate 389) 1 576 (-12380) := join (a:=1) (n:=192) (m:=384) (z:=9563) (w:=(-21943)) s389x0_1 s389x1_3
private theorem s389x3_4 : Sum (candidate 389) 577 192 14456 := checked (by decide +kernel)
private theorem s389x4_5 : Sum (candidate 389) 769 192 (-11745) := checked (by decide +kernel)
private theorem s389x3_5 : Sum (candidate 389) 577 384 2711 := join (a:=577) (n:=192) (m:=192) (z:=14456) (w:=(-11745)) s389x3_4 s389x4_5
private theorem s389x5_6 : Sum (candidate 389) 961 192 28097 := checked (by decide +kernel)
private theorem s389x6_7 : Sum (candidate 389) 1153 192 (-56359) := checked (by decide +kernel)
private theorem s389x5_7 : Sum (candidate 389) 961 384 (-28262) := join (a:=961) (n:=192) (m:=192) (z:=28097) (w:=(-56359)) s389x5_6 s389x6_7
private theorem s389x3_7 : Sum (candidate 389) 577 768 (-25551) := join (a:=577) (n:=384) (m:=384) (z:=2711) (w:=(-28262)) s389x3_5 s389x5_7
private theorem s389x0_7 : Sum (candidate 389) 1 1344 (-37931) := join (a:=1) (n:=576) (m:=768) (z:=(-12380)) (w:=(-25551)) s389x0_3 s389x3_7
private theorem s389x7_8 : Sum (candidate 389) 1345 192 48827 := checked (by decide +kernel)
private theorem s389x8_9 : Sum (candidate 389) 1537 192 (-4178) := checked (by decide +kernel)
private theorem s389x9_10 : Sum (candidate 389) 1729 192 (-12413) := checked (by decide +kernel)
private theorem s389x8_10 : Sum (candidate 389) 1537 384 (-16591) := join (a:=1537) (n:=192) (m:=192) (z:=(-4178)) (w:=(-12413)) s389x8_9 s389x9_10
private theorem s389x7_10 : Sum (candidate 389) 1345 576 32236 := join (a:=1345) (n:=192) (m:=384) (z:=48827) (w:=(-16591)) s389x7_8 s389x8_10
private theorem s389x10_11 : Sum (candidate 389) 1921 192 (-17147) := checked (by decide +kernel)
private theorem s389x11_12 : Sum (candidate 389) 2113 192 (-5848) := checked (by decide +kernel)
private theorem s389x10_12 : Sum (candidate 389) 1921 384 (-22995) := join (a:=1921) (n:=192) (m:=192) (z:=(-17147)) (w:=(-5848)) s389x10_11 s389x11_12
private theorem s389x12_13 : Sum (candidate 389) 2305 192 47846 := checked (by decide +kernel)
private theorem s389x13_14 : Sum (candidate 389) 2497 76 10619 := checked (by decide +kernel)
private theorem s389x12_14 : Sum (candidate 389) 2305 268 58465 := join (a:=2305) (n:=192) (m:=76) (z:=47846) (w:=10619) s389x12_13 s389x13_14
private theorem s389x10_14 : Sum (candidate 389) 1921 652 35470 := join (a:=1921) (n:=384) (m:=268) (z:=(-22995)) (w:=58465) s389x10_12 s389x12_14
private theorem s389x7_14 : Sum (candidate 389) 1345 1228 67706 := join (a:=1345) (n:=576) (m:=652) (z:=32236) (w:=35470) s389x7_10 s389x10_14
private theorem s389x0_14 : Sum (candidate 389) 1 2572 29775 := join (a:=1) (n:=1344) (m:=1228) (z:=(-37931)) (w:=67706) s389x0_7 s389x7_14
private theorem p389x0_1 : Sum (page 389) 0 32 2368187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x1_2 : Sum (page 389) 32 32 (-1908288) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x2_3 : Sum (page 389) 64 32 (-2438599) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x1_3 : Sum (page 389) 32 64 (-4346887) := join (a:=32) (n:=32) (m:=32) (z:=(-1908288)) (w:=(-2438599)) p389x1_2 p389x2_3
private theorem p389x0_3 : Sum (page 389) 0 96 (-1978700) := join (a:=0) (n:=32) (m:=64) (z:=2368187) (w:=(-4346887)) p389x0_1 p389x1_3
private theorem p389x3_4 : Sum (page 389) 96 32 1729543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x4_5 : Sum (page 389) 128 32 257039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x3_5 : Sum (page 389) 96 64 1986582 := join (a:=96) (n:=32) (m:=32) (z:=1729543) (w:=257039) p389x3_4 p389x4_5
private theorem p389x5_6 : Sum (page 389) 160 32 83361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x6_7 : Sum (page 389) 192 32 (-1126597) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x5_7 : Sum (page 389) 160 64 (-1043236) := join (a:=160) (n:=32) (m:=32) (z:=83361) (w:=(-1126597)) p389x5_6 p389x6_7
private theorem p389x3_7 : Sum (page 389) 96 128 943346 := join (a:=96) (n:=64) (m:=64) (z:=1986582) (w:=(-1043236)) p389x3_5 p389x5_7
private theorem p389x0_7 : Sum (page 389) 0 224 (-1035354) := join (a:=0) (n:=96) (m:=128) (z:=(-1978700)) (w:=943346) p389x0_3 p389x3_7
private theorem p389x7_8 : Sum (page 389) 224 32 1243543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x8_9 : Sum (page 389) 256 32 1009165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x7_9 : Sum (page 389) 224 64 2252708 := join (a:=224) (n:=32) (m:=32) (z:=1243543) (w:=1009165) p389x7_8 p389x8_9
private theorem p389x9_10 : Sum (page 389) 288 32 (-1791562) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x10_11 : Sum (page 389) 320 32 (-577964) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x9_11 : Sum (page 389) 288 64 (-2369526) := join (a:=288) (n:=32) (m:=32) (z:=(-1791562)) (w:=(-577964)) p389x9_10 p389x10_11
private theorem p389x7_11 : Sum (page 389) 224 128 (-116818) := join (a:=224) (n:=64) (m:=64) (z:=2252708) (w:=(-2369526)) p389x7_9 p389x9_11
private theorem p389x11_12 : Sum (page 389) 352 32 1076856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x12_13 : Sum (page 389) 384 32 823165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x11_13 : Sum (page 389) 352 64 1900021 := join (a:=352) (n:=32) (m:=32) (z:=1076856) (w:=823165) p389x11_12 p389x12_13
private theorem p389x13_14 : Sum (page 389) 416 32 (-25614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x14_15 : Sum (page 389) 448 32 (-572562) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x13_15 : Sum (page 389) 416 64 (-598176) := join (a:=416) (n:=32) (m:=32) (z:=(-25614)) (w:=(-572562)) p389x13_14 p389x14_15
private theorem p389x11_15 : Sum (page 389) 352 128 1301845 := join (a:=352) (n:=64) (m:=64) (z:=1900021) (w:=(-598176)) p389x11_13 p389x13_15
private theorem p389x7_15 : Sum (page 389) 224 256 1185027 := join (a:=224) (n:=128) (m:=128) (z:=(-116818)) (w:=1301845) p389x7_11 p389x11_15
private theorem p389x0_15 : Sum (page 389) 0 480 149673 := join (a:=0) (n:=224) (m:=256) (z:=(-1035354)) (w:=1185027) p389x0_7 p389x7_15
private theorem p389x15_16 : Sum (page 389) 480 32 (-729259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x16_17 : Sum (page 389) 512 32 623274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x15_17 : Sum (page 389) 480 64 (-105985) := join (a:=480) (n:=32) (m:=32) (z:=(-729259)) (w:=623274) p389x15_16 p389x16_17
private theorem p389x17_18 : Sum (page 389) 544 32 (-747491) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x18_19 : Sum (page 389) 576 32 (-14703) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x17_19 : Sum (page 389) 544 64 (-762194) := join (a:=544) (n:=32) (m:=32) (z:=(-747491)) (w:=(-14703)) p389x17_18 p389x18_19
private theorem p389x15_19 : Sum (page 389) 480 128 (-868179) := join (a:=480) (n:=64) (m:=64) (z:=(-105985)) (w:=(-762194)) p389x15_17 p389x17_19
private theorem p389x19_20 : Sum (page 389) 608 32 1249061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x20_21 : Sum (page 389) 640 32 109096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x19_21 : Sum (page 389) 608 64 1358157 := join (a:=608) (n:=32) (m:=32) (z:=1249061) (w:=109096) p389x19_20 p389x20_21
private theorem p389x21_22 : Sum (page 389) 672 32 (-155848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x22_23 : Sum (page 389) 704 32 (-84067) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x21_23 : Sum (page 389) 672 64 (-239915) := join (a:=672) (n:=32) (m:=32) (z:=(-155848)) (w:=(-84067)) p389x21_22 p389x22_23
private theorem p389x19_23 : Sum (page 389) 608 128 1118242 := join (a:=608) (n:=64) (m:=64) (z:=1358157) (w:=(-239915)) p389x19_21 p389x21_23
private theorem p389x15_23 : Sum (page 389) 480 256 250063 := join (a:=480) (n:=128) (m:=128) (z:=(-868179)) (w:=1118242) p389x15_19 p389x19_23
private theorem p389x23_24 : Sum (page 389) 736 32 (-256594) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x24_25 : Sum (page 389) 768 32 (-364055) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x23_25 : Sum (page 389) 736 64 (-620649) := join (a:=736) (n:=32) (m:=32) (z:=(-256594)) (w:=(-364055)) p389x23_24 p389x24_25
private theorem p389x25_26 : Sum (page 389) 800 32 (-261313) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x26_27 : Sum (page 389) 832 32 143701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x25_27 : Sum (page 389) 800 64 (-117612) := join (a:=800) (n:=32) (m:=32) (z:=(-261313)) (w:=143701) p389x25_26 p389x26_27
private theorem p389x23_27 : Sum (page 389) 736 128 (-738261) := join (a:=736) (n:=64) (m:=64) (z:=(-620649)) (w:=(-117612)) p389x23_25 p389x25_27
private theorem p389x27_28 : Sum (page 389) 864 32 (-218255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x28_29 : Sum (page 389) 896 32 162790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x27_29 : Sum (page 389) 864 64 (-55465) := join (a:=864) (n:=32) (m:=32) (z:=(-218255)) (w:=162790) p389x27_28 p389x28_29
private theorem p389x29_30 : Sum (page 389) 928 32 752089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x30_31 : Sum (page 389) 960 16 198543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p389x29_31 : Sum (page 389) 928 48 950632 := join (a:=928) (n:=32) (m:=16) (z:=752089) (w:=198543) p389x29_30 p389x30_31
private theorem p389x27_31 : Sum (page 389) 864 112 895167 := join (a:=864) (n:=64) (m:=48) (z:=(-55465)) (w:=950632) p389x27_29 p389x29_31
private theorem p389x23_31 : Sum (page 389) 736 240 156906 := join (a:=736) (n:=128) (m:=112) (z:=(-738261)) (w:=895167) p389x23_27 p389x27_31
private theorem p389x15_31 : Sum (page 389) 480 496 406969 := join (a:=480) (n:=256) (m:=240) (z:=250063) (w:=156906) p389x15_23 p389x23_31
private theorem p389x0_31 : Sum (page 389) 0 976 556642 := join (a:=0) (n:=480) (m:=496) (z:=149673) (w:=406969) p389x0_15 p389x15_31
private theorem r389 : Mixed 389 390 := rect_one (certify (K:=2572) (blocks:=976) (s:=29775) (t:=556642) (by decide +kernel) s389x0_14 p389x0_31 (by decide +kernel))
private theorem g389 : Mixed 390 397 := from_sparse (skip_interval (n:=7) (w:=0x100a02018202202) (by decide +kernel))
private theorem h0_1 : Mixed 151 152 := r151
private theorem h1_2 : Mixed 152 157 := g151
private theorem h0_2 : Mixed 151 157 := mixed_join (b:=152) h0_1 h1_2
private theorem h2_3 : Mixed 157 158 := r157
private theorem h3_4 : Mixed 158 163 := g157
private theorem h4_5 : Mixed 163 164 := r163
private theorem h3_5 : Mixed 158 164 := mixed_join (b:=163) h3_4 h4_5
private theorem h2_5 : Mixed 157 164 := mixed_join (b:=158) h2_3 h3_5
private theorem h0_5 : Mixed 151 164 := mixed_join (b:=157) h0_2 h2_5
private theorem h5_6 : Mixed 164 167 := g163
private theorem h6_7 : Mixed 167 168 := r167
private theorem h7_8 : Mixed 168 169 := g167
private theorem h6_8 : Mixed 167 169 := mixed_join (b:=168) h6_7 h7_8
private theorem h5_8 : Mixed 164 169 := mixed_join (b:=167) h5_6 h6_8
private theorem h8_9 : Mixed 169 170 := r169
private theorem h9_10 : Mixed 170 173 := g169
private theorem h10_11 : Mixed 173 174 := r173
private theorem h9_11 : Mixed 170 174 := mixed_join (b:=173) h9_10 h10_11
private theorem h8_11 : Mixed 169 174 := mixed_join (b:=170) h8_9 h9_11
private theorem h5_11 : Mixed 164 174 := mixed_join (b:=169) h5_8 h8_11
private theorem h0_11 : Mixed 151 174 := mixed_join (b:=164) h0_5 h5_11
private theorem h11_12 : Mixed 174 179 := g173
private theorem h12_13 : Mixed 179 180 := r179
private theorem h13_14 : Mixed 180 181 := g179
private theorem h12_14 : Mixed 179 181 := mixed_join (b:=180) h12_13 h13_14
private theorem h11_14 : Mixed 174 181 := mixed_join (b:=179) h11_12 h12_14
private theorem h14_15 : Mixed 181 182 := r181
private theorem h15_16 : Mixed 182 191 := g181
private theorem h16_17 : Mixed 191 192 := r191
private theorem h15_17 : Mixed 182 192 := mixed_join (b:=191) h15_16 h16_17
private theorem h14_17 : Mixed 181 192 := mixed_join (b:=182) h14_15 h15_17
private theorem h11_17 : Mixed 174 192 := mixed_join (b:=181) h11_14 h14_17
private theorem h17_18 : Mixed 192 193 := g191
private theorem h18_19 : Mixed 193 194 := r193
private theorem h19_20 : Mixed 194 197 := g193
private theorem h18_20 : Mixed 193 197 := mixed_join (b:=194) h18_19 h19_20
private theorem h17_20 : Mixed 192 197 := mixed_join (b:=193) h17_18 h18_20
private theorem h20_21 : Mixed 197 198 := r197
private theorem h21_22 : Mixed 198 199 := g197
private theorem h22_23 : Mixed 199 200 := r199
private theorem h21_23 : Mixed 198 200 := mixed_join (b:=199) h21_22 h22_23
private theorem h20_23 : Mixed 197 200 := mixed_join (b:=198) h20_21 h21_23
private theorem h17_23 : Mixed 192 200 := mixed_join (b:=197) h17_20 h20_23
private theorem h11_23 : Mixed 174 200 := mixed_join (b:=192) h11_17 h17_23
private theorem h0_23 : Mixed 151 200 := mixed_join (b:=174) h0_11 h11_23
private theorem h23_24 : Mixed 200 211 := g199
private theorem h24_25 : Mixed 211 212 := r211
private theorem h25_26 : Mixed 212 223 := g211
private theorem h24_26 : Mixed 211 223 := mixed_join (b:=212) h24_25 h25_26
private theorem h23_26 : Mixed 200 223 := mixed_join (b:=211) h23_24 h24_26
private theorem h26_27 : Mixed 223 224 := r223
private theorem h27_28 : Mixed 224 227 := g223
private theorem h28_29 : Mixed 227 228 := r227
private theorem h27_29 : Mixed 224 228 := mixed_join (b:=227) h27_28 h28_29
private theorem h26_29 : Mixed 223 228 := mixed_join (b:=224) h26_27 h27_29
private theorem h23_29 : Mixed 200 228 := mixed_join (b:=223) h23_26 h26_29
private theorem h29_30 : Mixed 228 229 := g227
private theorem h30_31 : Mixed 229 230 := r229
private theorem h31_32 : Mixed 230 233 := g229
private theorem h30_32 : Mixed 229 233 := mixed_join (b:=230) h30_31 h31_32
private theorem h29_32 : Mixed 228 233 := mixed_join (b:=229) h29_30 h30_32
private theorem h32_33 : Mixed 233 234 := r233
private theorem h33_34 : Mixed 234 239 := g233
private theorem h34_35 : Mixed 239 240 := r239
private theorem h33_35 : Mixed 234 240 := mixed_join (b:=239) h33_34 h34_35
private theorem h32_35 : Mixed 233 240 := mixed_join (b:=234) h32_33 h33_35
private theorem h29_35 : Mixed 228 240 := mixed_join (b:=233) h29_32 h32_35
private theorem h23_35 : Mixed 200 240 := mixed_join (b:=228) h23_29 h29_35
private theorem h35_36 : Mixed 240 241 := g239
private theorem h36_37 : Mixed 241 242 := r241
private theorem h37_38 : Mixed 242 243 := g241
private theorem h36_38 : Mixed 241 243 := mixed_join (b:=242) h36_37 h37_38
private theorem h35_38 : Mixed 240 243 := mixed_join (b:=241) h35_36 h36_38
private theorem h38_39 : Mixed 243 244 := r243
private theorem h39_40 : Mixed 244 251 := g243
private theorem h40_41 : Mixed 251 252 := r251
private theorem h39_41 : Mixed 244 252 := mixed_join (b:=251) h39_40 h40_41
private theorem h38_41 : Mixed 243 252 := mixed_join (b:=244) h38_39 h39_41
private theorem h35_41 : Mixed 240 252 := mixed_join (b:=243) h35_38 h38_41
private theorem h41_42 : Mixed 252 256 := g251
private theorem h42_43 : Mixed 256 257 := r256
private theorem h43_44 : Mixed 257 258 := r257
private theorem h42_44 : Mixed 256 258 := mixed_join (b:=257) h42_43 h43_44
private theorem h41_44 : Mixed 252 258 := mixed_join (b:=256) h41_42 h42_44
private theorem h44_45 : Mixed 258 263 := g257
private theorem h45_46 : Mixed 263 264 := r263
private theorem h46_47 : Mixed 264 269 := g263
private theorem h45_47 : Mixed 263 269 := mixed_join (b:=264) h45_46 h46_47
private theorem h44_47 : Mixed 258 269 := mixed_join (b:=263) h44_45 h45_47
private theorem h41_47 : Mixed 252 269 := mixed_join (b:=258) h41_44 h44_47
private theorem h35_47 : Mixed 240 269 := mixed_join (b:=252) h35_41 h41_47
private theorem h23_47 : Mixed 200 269 := mixed_join (b:=240) h23_35 h35_47
private theorem h0_47 : Mixed 151 269 := mixed_join (b:=200) h0_23 h23_47
private theorem h47_48 : Mixed 269 270 := r269
private theorem h48_49 : Mixed 270 271 := g269
private theorem h49_50 : Mixed 271 272 := r271
private theorem h48_50 : Mixed 270 272 := mixed_join (b:=271) h48_49 h49_50
private theorem h47_50 : Mixed 269 272 := mixed_join (b:=270) h47_48 h48_50
private theorem h50_51 : Mixed 272 277 := g271
private theorem h51_52 : Mixed 277 278 := r277
private theorem h52_53 : Mixed 278 281 := g277
private theorem h51_53 : Mixed 277 281 := mixed_join (b:=278) h51_52 h52_53
private theorem h50_53 : Mixed 272 281 := mixed_join (b:=277) h50_51 h51_53
private theorem h47_53 : Mixed 269 281 := mixed_join (b:=272) h47_50 h50_53
private theorem h53_54 : Mixed 281 282 := r281
private theorem h54_55 : Mixed 282 283 := g281
private theorem h55_56 : Mixed 283 284 := r283
private theorem h54_56 : Mixed 282 284 := mixed_join (b:=283) h54_55 h55_56
private theorem h53_56 : Mixed 281 284 := mixed_join (b:=282) h53_54 h54_56
private theorem h56_57 : Mixed 284 289 := g283
private theorem h57_58 : Mixed 289 290 := r289
private theorem h58_59 : Mixed 290 293 := g289
private theorem h57_59 : Mixed 289 293 := mixed_join (b:=290) h57_58 h58_59
private theorem h56_59 : Mixed 284 293 := mixed_join (b:=289) h56_57 h57_59
private theorem h53_59 : Mixed 281 293 := mixed_join (b:=284) h53_56 h56_59
private theorem h47_59 : Mixed 269 293 := mixed_join (b:=281) h47_53 h53_59
private theorem h59_60 : Mixed 293 294 := r293
private theorem h60_61 : Mixed 294 307 := g293
private theorem h61_62 : Mixed 307 308 := r307
private theorem h60_62 : Mixed 294 308 := mixed_join (b:=307) h60_61 h61_62
private theorem h59_62 : Mixed 293 308 := mixed_join (b:=294) h59_60 h60_62
private theorem h62_63 : Mixed 308 311 := g307
private theorem h63_64 : Mixed 311 312 := r311
private theorem h64_65 : Mixed 312 313 := g311
private theorem h63_65 : Mixed 311 313 := mixed_join (b:=312) h63_64 h64_65
private theorem h62_65 : Mixed 308 313 := mixed_join (b:=311) h62_63 h63_65
private theorem h59_65 : Mixed 293 313 := mixed_join (b:=308) h59_62 h62_65
private theorem h65_66 : Mixed 313 314 := r313
private theorem h66_67 : Mixed 314 317 := g313
private theorem h67_68 : Mixed 317 318 := r317
private theorem h66_68 : Mixed 314 318 := mixed_join (b:=317) h66_67 h67_68
private theorem h65_68 : Mixed 313 318 := mixed_join (b:=314) h65_66 h66_68
private theorem h68_69 : Mixed 318 331 := g317
private theorem h69_70 : Mixed 331 332 := r331
private theorem h70_71 : Mixed 332 337 := g331
private theorem h69_71 : Mixed 331 337 := mixed_join (b:=332) h69_70 h70_71
private theorem h68_71 : Mixed 318 337 := mixed_join (b:=331) h68_69 h69_71
private theorem h65_71 : Mixed 313 337 := mixed_join (b:=318) h65_68 h68_71
private theorem h59_71 : Mixed 293 337 := mixed_join (b:=313) h59_65 h65_71
private theorem h47_71 : Mixed 269 337 := mixed_join (b:=293) h47_59 h59_71
private theorem h71_72 : Mixed 337 338 := r337
private theorem h72_73 : Mixed 338 343 := g337
private theorem h73_74 : Mixed 343 344 := r343
private theorem h72_74 : Mixed 338 344 := mixed_join (b:=343) h72_73 h73_74
private theorem h71_74 : Mixed 337 344 := mixed_join (b:=338) h71_72 h72_74
private theorem h74_75 : Mixed 344 347 := g343
private theorem h75_76 : Mixed 347 348 := r347
private theorem h76_77 : Mixed 348 349 := g347
private theorem h75_77 : Mixed 347 349 := mixed_join (b:=348) h75_76 h76_77
private theorem h74_77 : Mixed 344 349 := mixed_join (b:=347) h74_75 h75_77
private theorem h71_77 : Mixed 337 349 := mixed_join (b:=344) h71_74 h74_77
private theorem h77_78 : Mixed 349 350 := r349
private theorem h78_79 : Mixed 350 353 := g349
private theorem h79_80 : Mixed 353 354 := r353
private theorem h78_80 : Mixed 350 354 := mixed_join (b:=353) h78_79 h79_80
private theorem h77_80 : Mixed 349 354 := mixed_join (b:=350) h77_78 h78_80
private theorem h80_81 : Mixed 354 359 := g353
private theorem h81_82 : Mixed 359 360 := r359
private theorem h82_83 : Mixed 360 361 := g359
private theorem h81_83 : Mixed 359 361 := mixed_join (b:=360) h81_82 h82_83
private theorem h80_83 : Mixed 354 361 := mixed_join (b:=359) h80_81 h81_83
private theorem h77_83 : Mixed 349 361 := mixed_join (b:=354) h77_80 h80_83
private theorem h71_83 : Mixed 337 361 := mixed_join (b:=349) h71_77 h77_83
private theorem h83_84 : Mixed 361 362 := r361
private theorem h84_85 : Mixed 362 367 := g361
private theorem h85_86 : Mixed 367 368 := r367
private theorem h84_86 : Mixed 362 368 := mixed_join (b:=367) h84_85 h85_86
private theorem h83_86 : Mixed 361 368 := mixed_join (b:=362) h83_84 h84_86
private theorem h86_87 : Mixed 368 373 := g367
private theorem h87_88 : Mixed 373 374 := r373
private theorem h88_89 : Mixed 374 379 := g373
private theorem h87_89 : Mixed 373 379 := mixed_join (b:=374) h87_88 h88_89
private theorem h86_89 : Mixed 368 379 := mixed_join (b:=373) h86_87 h87_89
private theorem h83_89 : Mixed 361 379 := mixed_join (b:=368) h83_86 h86_89
private theorem h89_90 : Mixed 379 380 := r379
private theorem h90_91 : Mixed 380 383 := g379
private theorem h91_92 : Mixed 383 384 := r383
private theorem h90_92 : Mixed 380 384 := mixed_join (b:=383) h90_91 h91_92
private theorem h89_92 : Mixed 379 384 := mixed_join (b:=380) h89_90 h90_92
private theorem h92_93 : Mixed 384 389 := g383
private theorem h93_94 : Mixed 389 390 := r389
private theorem h94_95 : Mixed 390 397 := g389
private theorem h93_95 : Mixed 389 397 := mixed_join (b:=390) h93_94 h94_95
private theorem h92_95 : Mixed 384 397 := mixed_join (b:=389) h92_93 h93_95
private theorem h89_95 : Mixed 379 397 := mixed_join (b:=384) h89_92 h92_95
private theorem h83_95 : Mixed 361 397 := mixed_join (b:=379) h83_89 h89_95
private theorem h71_95 : Mixed 337 397 := mixed_join (b:=361) h71_83 h83_95
private theorem h47_95 : Mixed 269 397 := mixed_join (b:=337) h47_71 h71_95
private theorem h0_95 : Mixed 151 397 := mixed_join (b:=269) h0_47 h47_95
public theorem rows : Mixed 151 397 := h0_95
end ButheNumeric.Rect.RectGroup001
