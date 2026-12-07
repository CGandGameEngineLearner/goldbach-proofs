module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup009
private theorem s2729x0_1 : Sum (candidate 2729) 1 192 (-5729) := checked (by decide +kernel)
private theorem s2729x1_2 : Sum (candidate 2729) 193 192 11480 := checked (by decide +kernel)
private theorem s2729x0_2 : Sum (candidate 2729) 1 384 5751 := join (a:=1) (n:=192) (m:=192) (z:=(-5729)) (w:=11480) s2729x0_1 s2729x1_2
private theorem s2729x2_3 : Sum (candidate 2729) 385 192 1096 := checked (by decide +kernel)
private theorem s2729x3_4 : Sum (candidate 2729) 577 192 (-13449) := checked (by decide +kernel)
private theorem s2729x4_5 : Sum (candidate 2729) 769 28 3997 := checked (by decide +kernel)
private theorem s2729x3_5 : Sum (candidate 2729) 577 220 (-9452) := join (a:=577) (n:=192) (m:=28) (z:=(-13449)) (w:=3997) s2729x3_4 s2729x4_5
private theorem s2729x2_5 : Sum (candidate 2729) 385 412 (-8356) := join (a:=385) (n:=192) (m:=220) (z:=1096) (w:=(-9452)) s2729x2_3 s2729x3_5
private theorem s2729x0_5 : Sum (candidate 2729) 1 796 (-2605) := join (a:=1) (n:=384) (m:=412) (z:=5751) (w:=(-8356)) s2729x0_2 s2729x2_5
private theorem p2729x0_1 : Sum (page 2729) 0 32 337636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x1_2 : Sum (page 2729) 32 32 (-272031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x2_3 : Sum (page 2729) 64 32 (-347565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x1_3 : Sum (page 2729) 32 64 (-619596) := join (a:=32) (n:=32) (m:=32) (z:=(-272031)) (w:=(-347565)) p2729x1_2 p2729x2_3
private theorem p2729x0_3 : Sum (page 2729) 0 96 (-281960) := join (a:=0) (n:=32) (m:=64) (z:=337636) (w:=(-619596)) p2729x0_1 p2729x1_3
private theorem p2729x3_4 : Sum (page 2729) 96 32 246528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x4_5 : Sum (page 2729) 128 32 36648 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x3_5 : Sum (page 2729) 96 64 283176 := join (a:=96) (n:=32) (m:=32) (z:=246528) (w:=36648) p2729x3_4 p2729x4_5
private theorem p2729x5_6 : Sum (page 2729) 160 32 11869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x6_7 : Sum (page 2729) 192 32 (-160544) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x5_7 : Sum (page 2729) 160 64 (-148675) := join (a:=160) (n:=32) (m:=32) (z:=11869) (w:=(-160544)) p2729x5_6 p2729x6_7
private theorem p2729x3_7 : Sum (page 2729) 96 128 134501 := join (a:=96) (n:=64) (m:=64) (z:=283176) (w:=(-148675)) p2729x3_5 p2729x5_7
private theorem p2729x0_7 : Sum (page 2729) 0 224 (-147459) := join (a:=0) (n:=96) (m:=128) (z:=(-281960)) (w:=134501) p2729x0_3 p2729x3_7
private theorem p2729x7_8 : Sum (page 2729) 224 32 177191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x8_9 : Sum (page 2729) 256 32 143727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x7_9 : Sum (page 2729) 224 64 320918 := join (a:=224) (n:=32) (m:=32) (z:=177191) (w:=143727) p2729x7_8 p2729x8_9
private theorem p2729x9_10 : Sum (page 2729) 288 32 (-255281) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x10_11 : Sum (page 2729) 320 32 (-82302) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x9_11 : Sum (page 2729) 288 64 (-337583) := join (a:=288) (n:=32) (m:=32) (z:=(-255281)) (w:=(-82302)) p2729x9_10 p2729x10_11
private theorem p2729x7_11 : Sum (page 2729) 224 128 (-16665) := join (a:=224) (n:=64) (m:=64) (z:=320918) (w:=(-337583)) p2729x7_9 p2729x9_11
private theorem p2729x11_12 : Sum (page 2729) 352 32 153371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x12_13 : Sum (page 2729) 384 32 117240 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x11_13 : Sum (page 2729) 352 64 270611 := join (a:=352) (n:=32) (m:=32) (z:=153371) (w:=117240) p2729x11_12 p2729x12_13
private theorem p2729x13_14 : Sum (page 2729) 416 32 (-3622) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x14_15 : Sum (page 2729) 448 1 22325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2729x13_15 : Sum (page 2729) 416 33 18703 := join (a:=416) (n:=32) (m:=1) (z:=(-3622)) (w:=22325) p2729x13_14 p2729x14_15
private theorem p2729x11_15 : Sum (page 2729) 352 97 289314 := join (a:=352) (n:=64) (m:=33) (z:=270611) (w:=18703) p2729x11_13 p2729x13_15
private theorem p2729x7_15 : Sum (page 2729) 224 225 272649 := join (a:=224) (n:=128) (m:=97) (z:=(-16665)) (w:=289314) p2729x7_11 p2729x11_15
private theorem p2729x0_15 : Sum (page 2729) 0 449 125190 := join (a:=0) (n:=224) (m:=225) (z:=(-147459)) (w:=272649) p2729x0_7 p2729x7_15
private theorem r2729 : Mixed 2729 2730 := rect_one (certify (K:=796) (blocks:=449) (s:=(-2605)) (t:=125190) (by decide +kernel) s2729x0_5 p2729x0_15 (by decide +kernel))
private theorem g2729 : Mixed 2730 2731 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s2731x0_1 : Sum (candidate 2731) 1 192 (-5623) := checked (by decide +kernel)
private theorem s2731x1_2 : Sum (candidate 2731) 193 192 11146 := checked (by decide +kernel)
private theorem s2731x0_2 : Sum (candidate 2731) 1 384 5523 := join (a:=1) (n:=192) (m:=192) (z:=(-5623)) (w:=11146) s2731x0_1 s2731x1_2
private theorem s2731x2_3 : Sum (candidate 2731) 385 192 1174 := checked (by decide +kernel)
private theorem s2731x3_4 : Sum (candidate 2731) 577 192 (-13460) := checked (by decide +kernel)
private theorem s2731x4_5 : Sum (candidate 2731) 769 28 4084 := checked (by decide +kernel)
private theorem s2731x3_5 : Sum (candidate 2731) 577 220 (-9376) := join (a:=577) (n:=192) (m:=28) (z:=(-13460)) (w:=4084) s2731x3_4 s2731x4_5
private theorem s2731x2_5 : Sum (candidate 2731) 385 412 (-8202) := join (a:=385) (n:=192) (m:=220) (z:=1174) (w:=(-9376)) s2731x2_3 s2731x3_5
private theorem s2731x0_5 : Sum (candidate 2731) 1 796 (-2679) := join (a:=1) (n:=384) (m:=412) (z:=5523) (w:=(-8202)) s2731x0_2 s2731x2_5
private theorem p2731x0_1 : Sum (page 2731) 0 32 337281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x1_2 : Sum (page 2731) 32 32 (-271779) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x2_3 : Sum (page 2731) 64 32 (-347265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x1_3 : Sum (page 2731) 32 64 (-619044) := join (a:=32) (n:=32) (m:=32) (z:=(-271779)) (w:=(-347265)) p2731x1_2 p2731x2_3
private theorem p2731x0_3 : Sum (page 2731) 0 96 (-281763) := join (a:=0) (n:=32) (m:=64) (z:=337281) (w:=(-619044)) p2731x0_1 p2731x1_3
private theorem p2731x3_4 : Sum (page 2731) 96 32 246291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x4_5 : Sum (page 2731) 128 32 36639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x3_5 : Sum (page 2731) 96 64 282930 := join (a:=96) (n:=32) (m:=32) (z:=246291) (w:=36639) p2731x3_4 p2731x4_5
private theorem p2731x5_6 : Sum (page 2731) 160 32 11860 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x6_7 : Sum (page 2731) 192 32 (-160450) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x5_7 : Sum (page 2731) 160 64 (-148590) := join (a:=160) (n:=32) (m:=32) (z:=11860) (w:=(-160450)) p2731x5_6 p2731x6_7
private theorem p2731x3_7 : Sum (page 2731) 96 128 134340 := join (a:=96) (n:=64) (m:=64) (z:=282930) (w:=(-148590)) p2731x3_5 p2731x5_7
private theorem p2731x0_7 : Sum (page 2731) 0 224 (-147423) := join (a:=0) (n:=96) (m:=128) (z:=(-281763)) (w:=134340) p2731x0_3 p2731x3_7
private theorem p2731x7_8 : Sum (page 2731) 224 32 177098 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x8_9 : Sum (page 2731) 256 32 143662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x7_9 : Sum (page 2731) 224 64 320760 := join (a:=224) (n:=32) (m:=32) (z:=177098) (w:=143662) p2731x7_8 p2731x8_9
private theorem p2731x9_10 : Sum (page 2731) 288 32 (-255038) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x10_11 : Sum (page 2731) 320 32 (-82239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x9_11 : Sum (page 2731) 288 64 (-337277) := join (a:=288) (n:=32) (m:=32) (z:=(-255038)) (w:=(-82239)) p2731x9_10 p2731x10_11
private theorem p2731x7_11 : Sum (page 2731) 224 128 (-16517) := join (a:=224) (n:=64) (m:=64) (z:=320760) (w:=(-337277)) p2731x7_9 p2731x9_11
private theorem p2731x11_12 : Sum (page 2731) 352 32 153373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x12_13 : Sum (page 2731) 384 32 117175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x11_13 : Sum (page 2731) 352 64 270548 := join (a:=352) (n:=32) (m:=32) (z:=153373) (w:=117175) p2731x11_12 p2731x12_13
private theorem p2731x13_14 : Sum (page 2731) 416 32 (-3655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x14_15 : Sum (page 2731) 448 1 22311 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2731x13_15 : Sum (page 2731) 416 33 18656 := join (a:=416) (n:=32) (m:=1) (z:=(-3655)) (w:=22311) p2731x13_14 p2731x14_15
private theorem p2731x11_15 : Sum (page 2731) 352 97 289204 := join (a:=352) (n:=64) (m:=33) (z:=270548) (w:=18656) p2731x11_13 p2731x13_15
private theorem p2731x7_15 : Sum (page 2731) 224 225 272687 := join (a:=224) (n:=128) (m:=97) (z:=(-16517)) (w:=289204) p2731x7_11 p2731x11_15
private theorem p2731x0_15 : Sum (page 2731) 0 449 125264 := join (a:=0) (n:=224) (m:=225) (z:=(-147423)) (w:=272687) p2731x0_7 p2731x7_15
private theorem r2731 : Mixed 2731 2732 := rect_one (certify (K:=796) (blocks:=449) (s:=(-2679)) (t:=125264) (by decide +kernel) s2731x0_5 p2731x0_15 (by decide +kernel))
private theorem g2731 : Mixed 2732 2741 := from_sparse (skip_interval (n:=9) (w:=0x4018080e10028080604) (by decide +kernel))
private theorem s2741x0_1 : Sum (candidate 2741) 1 192 (-5504) := checked (by decide +kernel)
private theorem s2741x1_2 : Sum (candidate 2741) 193 192 11075 := checked (by decide +kernel)
private theorem s2741x0_2 : Sum (candidate 2741) 1 384 5571 := join (a:=1) (n:=192) (m:=192) (z:=(-5504)) (w:=11075) s2741x0_1 s2741x1_2
private theorem s2741x2_3 : Sum (candidate 2741) 385 192 1045 := checked (by decide +kernel)
private theorem s2741x3_4 : Sum (candidate 2741) 577 192 (-13063) := checked (by decide +kernel)
private theorem s2741x4_5 : Sum (candidate 2741) 769 27 4189 := checked (by decide +kernel)
private theorem s2741x3_5 : Sum (candidate 2741) 577 219 (-8874) := join (a:=577) (n:=192) (m:=27) (z:=(-13063)) (w:=4189) s2741x3_4 s2741x4_5
private theorem s2741x2_5 : Sum (candidate 2741) 385 411 (-7829) := join (a:=385) (n:=192) (m:=219) (z:=1045) (w:=(-8874)) s2741x2_3 s2741x3_5
private theorem s2741x0_5 : Sum (candidate 2741) 1 795 (-2258) := join (a:=1) (n:=384) (m:=411) (z:=5571) (w:=(-7829)) s2741x0_2 s2741x2_5
private theorem p2741x0_1 : Sum (page 2741) 0 32 336032 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2741x1_2 : Sum (page 2741) 32 32 (-270770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2741x2_3 : Sum (page 2741) 64 32 (-346062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2741x1_3 : Sum (page 2741) 32 64 (-616832) := join (a:=32) (n:=32) (m:=32) (z:=(-270770)) (w:=(-346062)) p2741x1_2 p2741x2_3
private theorem p2741x0_3 : Sum (page 2741) 0 96 (-280800) := join (a:=0) (n:=32) (m:=64) (z:=336032) (w:=(-616832)) p2741x0_1 p2741x1_3
private theorem p2741x3_4 : Sum (page 2741) 96 32 245412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2741x4_5 : Sum (page 2741) 128 32 36472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2741x3_5 : Sum (page 2741) 96 64 281884 := join (a:=96) (n:=32) (m:=32) (z:=245412) (w:=36472) p2741x3_4 p2741x4_5
private theorem p2741x5_6 : Sum (page 2741) 160 32 11852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2741x6_7 : Sum (page 2741) 192 32 (-159842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2741x5_7 : Sum (page 2741) 160 64 (-147990) := join (a:=160) (n:=32) (m:=32) (z:=11852) (w:=(-159842)) p2741x5_6 p2741x6_7
private theorem p2741x3_7 : Sum (page 2741) 96 128 133894 := join (a:=96) (n:=64) (m:=64) (z:=281884) (w:=(-147990)) p2741x3_5 p2741x5_7
private theorem p2741x0_7 : Sum (page 2741) 0 224 (-146906) := join (a:=0) (n:=96) (m:=128) (z:=(-280800)) (w:=133894) p2741x0_3 p2741x3_7
private theorem p2741x7_8 : Sum (page 2741) 224 32 176397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2741x8_9 : Sum (page 2741) 256 32 143139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2741x9_10 : Sum (page 2741) 288 32 (-254117) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2741x8_10 : Sum (page 2741) 256 64 (-110978) := join (a:=256) (n:=32) (m:=32) (z:=143139) (w:=(-254117)) p2741x8_9 p2741x9_10
private theorem p2741x7_10 : Sum (page 2741) 224 96 65419 := join (a:=224) (n:=32) (m:=64) (z:=176397) (w:=(-110978)) p2741x7_8 p2741x8_10
private theorem p2741x10_11 : Sum (page 2741) 320 32 (-81972) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2741x11_12 : Sum (page 2741) 352 32 152772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2741x10_12 : Sum (page 2741) 320 64 70800 := join (a:=320) (n:=32) (m:=32) (z:=(-81972)) (w:=152772) p2741x10_11 p2741x11_12
private theorem p2741x12_13 : Sum (page 2741) 384 32 116756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2741x13_14 : Sum (page 2741) 416 32 (-3640) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2741x12_14 : Sum (page 2741) 384 64 113116 := join (a:=384) (n:=32) (m:=32) (z:=116756) (w:=(-3640)) p2741x12_13 p2741x13_14
private theorem p2741x10_14 : Sum (page 2741) 320 128 183916 := join (a:=320) (n:=64) (m:=64) (z:=70800) (w:=113116) p2741x10_12 p2741x12_14
private theorem p2741x7_14 : Sum (page 2741) 224 224 249335 := join (a:=224) (n:=96) (m:=128) (z:=65419) (w:=183916) p2741x7_10 p2741x10_14
private theorem p2741x0_14 : Sum (page 2741) 0 448 102429 := join (a:=0) (n:=224) (m:=224) (z:=(-146906)) (w:=249335) p2741x0_7 p2741x7_14
private theorem r2741 : Mixed 2741 2742 := rect_one (certify (K:=795) (blocks:=448) (s:=(-2258)) (t:=102429) (by decide +kernel) s2741x0_5 p2741x0_14 (by decide +kernel))
private theorem g2741 : Mixed 2742 2749 := from_sparse (skip_interval (n:=7) (w:=0x105202048201a02) (by decide +kernel))
private theorem s2749x0_1 : Sum (candidate 2749) 1 192 (-5263) := checked (by decide +kernel)
private theorem s2749x1_2 : Sum (candidate 2749) 193 192 10656 := checked (by decide +kernel)
private theorem s2749x0_2 : Sum (candidate 2749) 1 384 5393 := join (a:=1) (n:=192) (m:=192) (z:=(-5263)) (w:=10656) s2749x0_1 s2749x1_2
private theorem s2749x2_3 : Sum (candidate 2749) 385 192 1271 := checked (by decide +kernel)
private theorem s2749x3_4 : Sum (candidate 2749) 577 192 (-12893) := checked (by decide +kernel)
private theorem s2749x4_5 : Sum (candidate 2749) 769 26 4140 := checked (by decide +kernel)
private theorem s2749x3_5 : Sum (candidate 2749) 577 218 (-8753) := join (a:=577) (n:=192) (m:=26) (z:=(-12893)) (w:=4140) s2749x3_4 s2749x4_5
private theorem s2749x2_5 : Sum (candidate 2749) 385 410 (-7482) := join (a:=385) (n:=192) (m:=218) (z:=1271) (w:=(-8753)) s2749x2_3 s2749x3_5
private theorem s2749x0_5 : Sum (candidate 2749) 1 794 (-2089) := join (a:=1) (n:=384) (m:=410) (z:=5393) (w:=(-7482)) s2749x0_2 s2749x2_5
private theorem p2749x0_1 : Sum (page 2749) 0 32 335128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2749x1_2 : Sum (page 2749) 32 32 (-270041) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2749x2_3 : Sum (page 2749) 64 32 (-344987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2749x1_3 : Sum (page 2749) 32 64 (-615028) := join (a:=32) (n:=32) (m:=32) (z:=(-270041)) (w:=(-344987)) p2749x1_2 p2749x2_3
private theorem p2749x0_3 : Sum (page 2749) 0 96 (-279900) := join (a:=0) (n:=32) (m:=64) (z:=335128) (w:=(-615028)) p2749x0_1 p2749x1_3
private theorem p2749x3_4 : Sum (page 2749) 96 32 244714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2749x4_5 : Sum (page 2749) 128 32 36374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2749x3_5 : Sum (page 2749) 96 64 281088 := join (a:=96) (n:=32) (m:=32) (z:=244714) (w:=36374) p2749x3_4 p2749x4_5
private theorem p2749x5_6 : Sum (page 2749) 160 32 11733 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2749x6_7 : Sum (page 2749) 192 32 (-159395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2749x5_7 : Sum (page 2749) 160 64 (-147662) := join (a:=160) (n:=32) (m:=32) (z:=11733) (w:=(-159395)) p2749x5_6 p2749x6_7
private theorem p2749x3_7 : Sum (page 2749) 96 128 133426 := join (a:=96) (n:=64) (m:=64) (z:=281088) (w:=(-147662)) p2749x3_5 p2749x5_7
private theorem p2749x0_7 : Sum (page 2749) 0 224 (-146474) := join (a:=0) (n:=96) (m:=128) (z:=(-279900)) (w:=133426) p2749x0_3 p2749x3_7
private theorem p2749x7_8 : Sum (page 2749) 224 32 175929 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2749x8_9 : Sum (page 2749) 256 32 142715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2749x9_10 : Sum (page 2749) 288 32 (-253392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2749x8_10 : Sum (page 2749) 256 64 (-110677) := join (a:=256) (n:=32) (m:=32) (z:=142715) (w:=(-253392)) p2749x8_9 p2749x9_10
private theorem p2749x7_10 : Sum (page 2749) 224 96 65252 := join (a:=224) (n:=32) (m:=64) (z:=175929) (w:=(-110677)) p2749x7_8 p2749x8_10
private theorem p2749x10_11 : Sum (page 2749) 320 32 (-81795) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2749x11_12 : Sum (page 2749) 352 32 152301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2749x10_12 : Sum (page 2749) 320 64 70506 := join (a:=320) (n:=32) (m:=32) (z:=(-81795)) (w:=152301) p2749x10_11 p2749x11_12
private theorem p2749x12_13 : Sum (page 2749) 384 32 116408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2749x13_14 : Sum (page 2749) 416 31 (-42464) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2749x12_14 : Sum (page 2749) 384 63 73944 := join (a:=384) (n:=32) (m:=31) (z:=116408) (w:=(-42464)) p2749x12_13 p2749x13_14
private theorem p2749x10_14 : Sum (page 2749) 320 127 144450 := join (a:=320) (n:=64) (m:=63) (z:=70506) (w:=73944) p2749x10_12 p2749x12_14
private theorem p2749x7_14 : Sum (page 2749) 224 223 209702 := join (a:=224) (n:=96) (m:=127) (z:=65252) (w:=144450) p2749x7_10 p2749x10_14
private theorem p2749x0_14 : Sum (page 2749) 0 447 63228 := join (a:=0) (n:=224) (m:=223) (z:=(-146474)) (w:=209702) p2749x0_7 p2749x7_14
private theorem r2749 : Mixed 2749 2750 := rect_one (certify (K:=794) (blocks:=447) (s:=(-2089)) (t:=63228) (by decide +kernel) s2749x0_5 p2749x0_14 (by decide +kernel))
private theorem g2749 : Mixed 2750 2753 := from_sparse (skip_interval (n:=3) (w:=0xac0602) (by decide +kernel))
private theorem s2753x0_1 : Sum (candidate 2753) 1 192 (-5646) := checked (by decide +kernel)
private theorem s2753x1_2 : Sum (candidate 2753) 193 192 10782 := checked (by decide +kernel)
private theorem s2753x0_2 : Sum (candidate 2753) 1 384 5136 := join (a:=1) (n:=192) (m:=192) (z:=(-5646)) (w:=10782) s2753x0_1 s2753x1_2
private theorem s2753x2_3 : Sum (candidate 2753) 385 192 1566 := checked (by decide +kernel)
private theorem s2753x3_4 : Sum (candidate 2753) 577 192 (-12791) := checked (by decide +kernel)
private theorem s2753x4_5 : Sum (candidate 2753) 769 25 4046 := checked (by decide +kernel)
private theorem s2753x3_5 : Sum (candidate 2753) 577 217 (-8745) := join (a:=577) (n:=192) (m:=25) (z:=(-12791)) (w:=4046) s2753x3_4 s2753x4_5
private theorem s2753x2_5 : Sum (candidate 2753) 385 409 (-7179) := join (a:=385) (n:=192) (m:=217) (z:=1566) (w:=(-8745)) s2753x2_3 s2753x3_5
private theorem s2753x0_5 : Sum (candidate 2753) 1 793 (-2043) := join (a:=1) (n:=384) (m:=409) (z:=5136) (w:=(-7179)) s2753x0_2 s2753x2_5
private theorem p2753x0_1 : Sum (page 2753) 0 32 334654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2753x1_2 : Sum (page 2753) 32 32 (-269685) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2753x2_3 : Sum (page 2753) 64 32 (-344490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2753x1_3 : Sum (page 2753) 32 64 (-614175) := join (a:=32) (n:=32) (m:=32) (z:=(-269685)) (w:=(-344490)) p2753x1_2 p2753x2_3
private theorem p2753x0_3 : Sum (page 2753) 0 96 (-279521) := join (a:=0) (n:=32) (m:=64) (z:=334654) (w:=(-614175)) p2753x0_1 p2753x1_3
private theorem p2753x3_4 : Sum (page 2753) 96 32 244393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2753x4_5 : Sum (page 2753) 128 32 36294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2753x3_5 : Sum (page 2753) 96 64 280687 := join (a:=96) (n:=32) (m:=32) (z:=244393) (w:=36294) p2753x3_4 p2753x4_5
private theorem p2753x5_6 : Sum (page 2753) 160 32 11755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2753x6_7 : Sum (page 2753) 192 32 (-159158) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2753x5_7 : Sum (page 2753) 160 64 (-147403) := join (a:=160) (n:=32) (m:=32) (z:=11755) (w:=(-159158)) p2753x5_6 p2753x6_7
private theorem p2753x3_7 : Sum (page 2753) 96 128 133284 := join (a:=96) (n:=64) (m:=64) (z:=280687) (w:=(-147403)) p2753x3_5 p2753x5_7
private theorem p2753x0_7 : Sum (page 2753) 0 224 (-146237) := join (a:=0) (n:=96) (m:=128) (z:=(-279521)) (w:=133284) p2753x0_3 p2753x3_7
private theorem p2753x7_8 : Sum (page 2753) 224 32 175654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2753x8_9 : Sum (page 2753) 256 32 142540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2753x9_10 : Sum (page 2753) 288 32 (-253119) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2753x8_10 : Sum (page 2753) 256 64 (-110579) := join (a:=256) (n:=32) (m:=32) (z:=142540) (w:=(-253119)) p2753x8_9 p2753x9_10
private theorem p2753x7_10 : Sum (page 2753) 224 96 65075 := join (a:=224) (n:=32) (m:=64) (z:=175654) (w:=(-110579)) p2753x7_8 p2753x8_10
private theorem p2753x10_11 : Sum (page 2753) 320 32 (-81605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2753x11_12 : Sum (page 2753) 352 32 152089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2753x10_12 : Sum (page 2753) 320 64 70484 := join (a:=320) (n:=32) (m:=32) (z:=(-81605)) (w:=152089) p2753x10_11 p2753x11_12
private theorem p2753x12_13 : Sum (page 2753) 384 32 116204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2753x13_14 : Sum (page 2753) 416 31 (-42421) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2753x12_14 : Sum (page 2753) 384 63 73783 := join (a:=384) (n:=32) (m:=31) (z:=116204) (w:=(-42421)) p2753x12_13 p2753x13_14
private theorem p2753x10_14 : Sum (page 2753) 320 127 144267 := join (a:=320) (n:=64) (m:=63) (z:=70484) (w:=73783) p2753x10_12 p2753x12_14
private theorem p2753x7_14 : Sum (page 2753) 224 223 209342 := join (a:=224) (n:=96) (m:=127) (z:=65075) (w:=144267) p2753x7_10 p2753x10_14
private theorem p2753x0_14 : Sum (page 2753) 0 447 63105 := join (a:=0) (n:=224) (m:=223) (z:=(-146237)) (w:=209342) p2753x0_7 p2753x7_14
private theorem r2753 : Mixed 2753 2754 := rect_one (certify (K:=793) (blocks:=447) (s:=(-2043)) (t:=63105) (by decide +kernel) s2753x0_5 p2753x0_14 (by decide +kernel))
private theorem g2753 : Mixed 2754 2767 := from_sparse (skip_interval (n:=13) (w:=0x2028101202058203e02018100a02) (by decide +kernel))
private theorem s2767x0_1 : Sum (candidate 2767) 1 192 (-5061) := checked (by decide +kernel)
private theorem s2767x1_2 : Sum (candidate 2767) 193 192 9867 := checked (by decide +kernel)
private theorem s2767x0_2 : Sum (candidate 2767) 1 384 4806 := join (a:=1) (n:=192) (m:=192) (z:=(-5061)) (w:=9867) s2767x0_1 s2767x1_2
private theorem s2767x2_3 : Sum (candidate 2767) 385 192 1693 := checked (by decide +kernel)
private theorem s2767x3_4 : Sum (candidate 2767) 577 192 (-12210) := checked (by decide +kernel)
private theorem s2767x4_5 : Sum (candidate 2767) 769 23 3781 := checked (by decide +kernel)
private theorem s2767x3_5 : Sum (candidate 2767) 577 215 (-8429) := join (a:=577) (n:=192) (m:=23) (z:=(-12210)) (w:=3781) s2767x3_4 s2767x4_5
private theorem s2767x2_5 : Sum (candidate 2767) 385 407 (-6736) := join (a:=385) (n:=192) (m:=215) (z:=1693) (w:=(-8429)) s2767x2_3 s2767x3_5
private theorem s2767x0_5 : Sum (candidate 2767) 1 791 (-1930) := join (a:=1) (n:=384) (m:=407) (z:=4806) (w:=(-6736)) s2767x0_2 s2767x2_5
private theorem p2767x0_1 : Sum (page 2767) 0 32 332942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2767x1_2 : Sum (page 2767) 32 32 (-268245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2767x2_3 : Sum (page 2767) 64 32 (-342810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2767x1_3 : Sum (page 2767) 32 64 (-611055) := join (a:=32) (n:=32) (m:=32) (z:=(-268245)) (w:=(-342810)) p2767x1_2 p2767x2_3
private theorem p2767x0_3 : Sum (page 2767) 0 96 (-278113) := join (a:=0) (n:=32) (m:=64) (z:=332942) (w:=(-611055)) p2767x0_1 p2767x1_3
private theorem p2767x3_4 : Sum (page 2767) 96 32 243135 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2767x4_5 : Sum (page 2767) 128 32 36114 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2767x3_5 : Sum (page 2767) 96 64 279249 := join (a:=96) (n:=32) (m:=32) (z:=243135) (w:=36114) p2767x3_4 p2767x4_5
private theorem p2767x5_6 : Sum (page 2767) 160 32 11716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2767x6_7 : Sum (page 2767) 192 32 (-158383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2767x5_7 : Sum (page 2767) 160 64 (-146667) := join (a:=160) (n:=32) (m:=32) (z:=11716) (w:=(-158383)) p2767x5_6 p2767x6_7
private theorem p2767x3_7 : Sum (page 2767) 96 128 132582 := join (a:=96) (n:=64) (m:=64) (z:=279249) (w:=(-146667)) p2767x3_5 p2767x5_7
private theorem p2767x0_7 : Sum (page 2767) 0 224 (-145531) := join (a:=0) (n:=96) (m:=128) (z:=(-278113)) (w:=132582) p2767x0_3 p2767x3_7
private theorem p2767x7_8 : Sum (page 2767) 224 32 174741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2767x8_9 : Sum (page 2767) 256 32 141812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2767x9_10 : Sum (page 2767) 288 32 (-251843) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2767x8_10 : Sum (page 2767) 256 64 (-110031) := join (a:=256) (n:=32) (m:=32) (z:=141812) (w:=(-251843)) p2767x8_9 p2767x9_10
private theorem p2767x7_10 : Sum (page 2767) 224 96 64710 := join (a:=224) (n:=32) (m:=64) (z:=174741) (w:=(-110031)) p2767x7_8 p2767x8_10
private theorem p2767x10_11 : Sum (page 2767) 320 32 (-81246) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2767x11_12 : Sum (page 2767) 352 32 151358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2767x10_12 : Sum (page 2767) 320 64 70112 := join (a:=320) (n:=32) (m:=32) (z:=(-81246)) (w:=151358) p2767x10_11 p2767x11_12
private theorem p2767x12_13 : Sum (page 2767) 384 32 115772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2767x13_14 : Sum (page 2767) 416 30 (-58045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2767x12_14 : Sum (page 2767) 384 62 57727 := join (a:=384) (n:=32) (m:=30) (z:=115772) (w:=(-58045)) p2767x12_13 p2767x13_14
private theorem p2767x10_14 : Sum (page 2767) 320 126 127839 := join (a:=320) (n:=64) (m:=62) (z:=70112) (w:=57727) p2767x10_12 p2767x12_14
private theorem p2767x7_14 : Sum (page 2767) 224 222 192549 := join (a:=224) (n:=96) (m:=126) (z:=64710) (w:=127839) p2767x7_10 p2767x10_14
private theorem p2767x0_14 : Sum (page 2767) 0 446 47018 := join (a:=0) (n:=224) (m:=222) (z:=(-145531)) (w:=192549) p2767x0_7 p2767x7_14
private theorem r2767 : Mixed 2767 2768 := rect_one (certify (K:=791) (blocks:=446) (s:=(-1930)) (t:=47018) (by decide +kernel) s2767x0_5 p2767x0_14 (by decide +kernel))
private theorem g2767 : Mixed 2768 2777 := from_sparse (skip_interval (n:=9) (w:=0x8018085e04088080610) (by decide +kernel))
private theorem s2777x0_1 : Sum (candidate 2777) 1 192 (-5061) := checked (by decide +kernel)
private theorem s2777x1_2 : Sum (candidate 2777) 193 192 9358 := checked (by decide +kernel)
private theorem s2777x0_2 : Sum (candidate 2777) 1 384 4297 := join (a:=1) (n:=192) (m:=192) (z:=(-5061)) (w:=9358) s2777x0_1 s2777x1_2
private theorem s2777x2_3 : Sum (candidate 2777) 385 192 1761 := checked (by decide +kernel)
private theorem s2777x3_4 : Sum (candidate 2777) 577 192 (-11467) := checked (by decide +kernel)
private theorem s2777x4_5 : Sum (candidate 2777) 769 22 3521 := checked (by decide +kernel)
private theorem s2777x3_5 : Sum (candidate 2777) 577 214 (-7946) := join (a:=577) (n:=192) (m:=22) (z:=(-11467)) (w:=3521) s2777x3_4 s2777x4_5
private theorem s2777x2_5 : Sum (candidate 2777) 385 406 (-6185) := join (a:=385) (n:=192) (m:=214) (z:=1761) (w:=(-7946)) s2777x2_3 s2777x3_5
private theorem s2777x0_5 : Sum (candidate 2777) 1 790 (-1888) := join (a:=1) (n:=384) (m:=406) (z:=4297) (w:=(-6185)) s2777x0_2 s2777x2_5
private theorem p2777x0_1 : Sum (page 2777) 0 32 331692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2777x1_2 : Sum (page 2777) 32 32 (-267267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2777x2_3 : Sum (page 2777) 64 32 (-341548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2777x1_3 : Sum (page 2777) 32 64 (-608815) := join (a:=32) (n:=32) (m:=32) (z:=(-267267)) (w:=(-341548)) p2777x1_2 p2777x2_3
private theorem p2777x0_3 : Sum (page 2777) 0 96 (-277123) := join (a:=0) (n:=32) (m:=64) (z:=331692) (w:=(-608815)) p2777x0_1 p2777x1_3
private theorem p2777x3_4 : Sum (page 2777) 96 32 242230 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2777x4_5 : Sum (page 2777) 128 32 35977 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2777x3_5 : Sum (page 2777) 96 64 278207 := join (a:=96) (n:=32) (m:=32) (z:=242230) (w:=35977) p2777x3_4 p2777x4_5
private theorem p2777x5_6 : Sum (page 2777) 160 32 11705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2777x6_7 : Sum (page 2777) 192 32 (-157792) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2777x5_7 : Sum (page 2777) 160 64 (-146087) := join (a:=160) (n:=32) (m:=32) (z:=11705) (w:=(-157792)) p2777x5_6 p2777x6_7
private theorem p2777x3_7 : Sum (page 2777) 96 128 132120 := join (a:=96) (n:=64) (m:=64) (z:=278207) (w:=(-146087)) p2777x3_5 p2777x5_7
private theorem p2777x0_7 : Sum (page 2777) 0 224 (-145003) := join (a:=0) (n:=96) (m:=128) (z:=(-277123)) (w:=132120) p2777x0_3 p2777x3_7
private theorem p2777x7_8 : Sum (page 2777) 224 32 174169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2777x8_9 : Sum (page 2777) 256 32 141352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2777x9_10 : Sum (page 2777) 288 32 (-250906) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2777x8_10 : Sum (page 2777) 256 64 (-109554) := join (a:=256) (n:=32) (m:=32) (z:=141352) (w:=(-250906)) p2777x8_9 p2777x9_10
private theorem p2777x7_10 : Sum (page 2777) 224 96 64615 := join (a:=224) (n:=32) (m:=64) (z:=174169) (w:=(-109554)) p2777x7_8 p2777x8_10
private theorem p2777x10_11 : Sum (page 2777) 320 32 (-80916) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2777x11_12 : Sum (page 2777) 352 32 150761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2777x10_12 : Sum (page 2777) 320 64 69845 := join (a:=320) (n:=32) (m:=32) (z:=(-80916)) (w:=150761) p2777x10_11 p2777x11_12
private theorem p2777x12_13 : Sum (page 2777) 384 32 115291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2777x13_14 : Sum (page 2777) 416 29 (-76789) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2777x12_14 : Sum (page 2777) 384 61 38502 := join (a:=384) (n:=32) (m:=29) (z:=115291) (w:=(-76789)) p2777x12_13 p2777x13_14
private theorem p2777x10_14 : Sum (page 2777) 320 125 108347 := join (a:=320) (n:=64) (m:=61) (z:=69845) (w:=38502) p2777x10_12 p2777x12_14
private theorem p2777x7_14 : Sum (page 2777) 224 221 172962 := join (a:=224) (n:=96) (m:=125) (z:=64615) (w:=108347) p2777x7_10 p2777x10_14
private theorem p2777x0_14 : Sum (page 2777) 0 445 27959 := join (a:=0) (n:=224) (m:=221) (z:=(-145003)) (w:=172962) p2777x0_7 p2777x7_14
private theorem r2777 : Mixed 2777 2778 := rect_one (certify (K:=790) (blocks:=445) (s:=(-1888)) (t:=27959) (by decide +kernel) s2777x0_5 p2777x0_14 (by decide +kernel))
private theorem g2777 : Mixed 2778 2789 := from_sparse (skip_interval (n:=11) (w:=0x100602028802e020d8100e02) (by decide +kernel))
private theorem s2789x0_1 : Sum (candidate 2789) 1 192 (-4682) := checked (by decide +kernel)
private theorem s2789x1_2 : Sum (candidate 2789) 193 192 8696 := checked (by decide +kernel)
private theorem s2789x0_2 : Sum (candidate 2789) 1 384 4014 := join (a:=1) (n:=192) (m:=192) (z:=(-4682)) (w:=8696) s2789x0_1 s2789x1_2
private theorem s2789x2_3 : Sum (candidate 2789) 385 192 1801 := checked (by decide +kernel)
private theorem s2789x3_4 : Sum (candidate 2789) 577 192 (-10481) := checked (by decide +kernel)
private theorem s2789x4_5 : Sum (candidate 2789) 769 20 2979 := checked (by decide +kernel)
private theorem s2789x3_5 : Sum (candidate 2789) 577 212 (-7502) := join (a:=577) (n:=192) (m:=20) (z:=(-10481)) (w:=2979) s2789x3_4 s2789x4_5
private theorem s2789x2_5 : Sum (candidate 2789) 385 404 (-5701) := join (a:=385) (n:=192) (m:=212) (z:=1801) (w:=(-7502)) s2789x2_3 s2789x3_5
private theorem s2789x0_5 : Sum (candidate 2789) 1 788 (-1687) := join (a:=1) (n:=384) (m:=404) (z:=4014) (w:=(-5701)) s2789x0_2 s2789x2_5
private theorem p2789x0_1 : Sum (page 2789) 0 32 330283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2789x1_2 : Sum (page 2789) 32 32 (-266212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2789x2_3 : Sum (page 2789) 64 32 (-340057) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2789x1_3 : Sum (page 2789) 32 64 (-606269) := join (a:=32) (n:=32) (m:=32) (z:=(-266212)) (w:=(-340057)) p2789x1_2 p2789x2_3
private theorem p2789x0_3 : Sum (page 2789) 0 96 (-275986) := join (a:=0) (n:=32) (m:=64) (z:=330283) (w:=(-606269)) p2789x0_1 p2789x1_3
private theorem p2789x3_4 : Sum (page 2789) 96 32 241178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2789x4_5 : Sum (page 2789) 128 32 35826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2789x3_5 : Sum (page 2789) 96 64 277004 := join (a:=96) (n:=32) (m:=32) (z:=241178) (w:=35826) p2789x3_4 p2789x4_5
private theorem p2789x5_6 : Sum (page 2789) 160 32 11640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2789x6_7 : Sum (page 2789) 192 32 (-157097) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2789x5_7 : Sum (page 2789) 160 64 (-145457) := join (a:=160) (n:=32) (m:=32) (z:=11640) (w:=(-157097)) p2789x5_6 p2789x6_7
private theorem p2789x3_7 : Sum (page 2789) 96 128 131547 := join (a:=96) (n:=64) (m:=64) (z:=277004) (w:=(-145457)) p2789x3_5 p2789x5_7
private theorem p2789x0_7 : Sum (page 2789) 0 224 (-144439) := join (a:=0) (n:=96) (m:=128) (z:=(-275986)) (w:=131547) p2789x0_3 p2789x3_7
private theorem p2789x7_8 : Sum (page 2789) 224 32 173410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2789x8_9 : Sum (page 2789) 256 32 140654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2789x9_10 : Sum (page 2789) 288 32 (-249826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2789x8_10 : Sum (page 2789) 256 64 (-109172) := join (a:=256) (n:=32) (m:=32) (z:=140654) (w:=(-249826)) p2789x8_9 p2789x9_10
private theorem p2789x7_10 : Sum (page 2789) 224 96 64238 := join (a:=224) (n:=32) (m:=64) (z:=173410) (w:=(-109172)) p2789x7_8 p2789x8_10
private theorem p2789x10_11 : Sum (page 2789) 320 32 (-80540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2789x11_12 : Sum (page 2789) 352 32 150107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2789x10_12 : Sum (page 2789) 320 64 69567 := join (a:=320) (n:=32) (m:=32) (z:=(-80540)) (w:=150107) p2789x10_11 p2789x11_12
private theorem p2789x12_13 : Sum (page 2789) 384 32 114803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2789x13_14 : Sum (page 2789) 416 28 (-72537) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2789x12_14 : Sum (page 2789) 384 60 42266 := join (a:=384) (n:=32) (m:=28) (z:=114803) (w:=(-72537)) p2789x12_13 p2789x13_14
private theorem p2789x10_14 : Sum (page 2789) 320 124 111833 := join (a:=320) (n:=64) (m:=60) (z:=69567) (w:=42266) p2789x10_12 p2789x12_14
private theorem p2789x7_14 : Sum (page 2789) 224 220 176071 := join (a:=224) (n:=96) (m:=124) (z:=64238) (w:=111833) p2789x7_10 p2789x10_14
private theorem p2789x0_14 : Sum (page 2789) 0 444 31632 := join (a:=0) (n:=224) (m:=220) (z:=(-144439)) (w:=176071) p2789x0_7 p2789x7_14
private theorem r2789 : Mixed 2789 2790 := rect_one (certify (K:=788) (blocks:=444) (s:=(-1687)) (t:=31632) (by decide +kernel) s2789x0_5 p2789x0_14 (by decide +kernel))
private theorem g2789 : Mixed 2790 2791 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s2791x0_1 : Sum (candidate 2791) 1 192 (-4950) := checked (by decide +kernel)
private theorem s2791x1_2 : Sum (candidate 2791) 193 192 8698 := checked (by decide +kernel)
private theorem s2791x0_2 : Sum (candidate 2791) 1 384 3748 := join (a:=1) (n:=192) (m:=192) (z:=(-4950)) (w:=8698) s2791x0_1 s2791x1_2
private theorem s2791x2_3 : Sum (candidate 2791) 385 192 1691 := checked (by decide +kernel)
private theorem s2791x3_4 : Sum (candidate 2791) 577 192 (-10088) := checked (by decide +kernel)
private theorem s2791x4_5 : Sum (candidate 2791) 769 20 2933 := checked (by decide +kernel)
private theorem s2791x3_5 : Sum (candidate 2791) 577 212 (-7155) := join (a:=577) (n:=192) (m:=20) (z:=(-10088)) (w:=2933) s2791x3_4 s2791x4_5
private theorem s2791x2_5 : Sum (candidate 2791) 385 404 (-5464) := join (a:=385) (n:=192) (m:=212) (z:=1691) (w:=(-7155)) s2791x2_3 s2791x3_5
private theorem s2791x0_5 : Sum (candidate 2791) 1 788 (-1716) := join (a:=1) (n:=384) (m:=404) (z:=3748) (w:=(-5464)) s2791x0_2 s2791x2_5
private theorem p2791x0_1 : Sum (page 2791) 0 32 330070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2791x1_2 : Sum (page 2791) 32 32 (-265932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2791x2_3 : Sum (page 2791) 64 32 (-339794) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2791x1_3 : Sum (page 2791) 32 64 (-605726) := join (a:=32) (n:=32) (m:=32) (z:=(-265932)) (w:=(-339794)) p2791x1_2 p2791x2_3
private theorem p2791x0_3 : Sum (page 2791) 0 96 (-275656) := join (a:=0) (n:=32) (m:=64) (z:=330070) (w:=(-605726)) p2791x0_1 p2791x1_3
private theorem p2791x3_4 : Sum (page 2791) 96 32 240984 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2791x4_5 : Sum (page 2791) 128 32 35777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2791x3_5 : Sum (page 2791) 96 64 276761 := join (a:=96) (n:=32) (m:=32) (z:=240984) (w:=35777) p2791x3_4 p2791x4_5
private theorem p2791x5_6 : Sum (page 2791) 160 32 11595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2791x6_7 : Sum (page 2791) 192 32 (-157003) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2791x5_7 : Sum (page 2791) 160 64 (-145408) := join (a:=160) (n:=32) (m:=32) (z:=11595) (w:=(-157003)) p2791x5_6 p2791x6_7
private theorem p2791x3_7 : Sum (page 2791) 96 128 131353 := join (a:=96) (n:=64) (m:=64) (z:=276761) (w:=(-145408)) p2791x3_5 p2791x5_7
private theorem p2791x0_7 : Sum (page 2791) 0 224 (-144303) := join (a:=0) (n:=96) (m:=128) (z:=(-275656)) (w:=131353) p2791x0_3 p2791x3_7
private theorem p2791x7_8 : Sum (page 2791) 224 32 173267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2791x8_9 : Sum (page 2791) 256 32 140557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2791x9_10 : Sum (page 2791) 288 32 (-249538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2791x8_10 : Sum (page 2791) 256 64 (-108981) := join (a:=256) (n:=32) (m:=32) (z:=140557) (w:=(-249538)) p2791x8_9 p2791x9_10
private theorem p2791x7_10 : Sum (page 2791) 224 96 64286 := join (a:=224) (n:=32) (m:=64) (z:=173267) (w:=(-108981)) p2791x7_8 p2791x8_10
private theorem p2791x10_11 : Sum (page 2791) 320 32 (-80499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2791x11_12 : Sum (page 2791) 352 32 150045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2791x10_12 : Sum (page 2791) 320 64 69546 := join (a:=320) (n:=32) (m:=32) (z:=(-80499)) (w:=150045) p2791x10_11 p2791x11_12
private theorem p2791x12_13 : Sum (page 2791) 384 32 114628 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2791x13_14 : Sum (page 2791) 416 28 (-72496) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2791x12_14 : Sum (page 2791) 384 60 42132 := join (a:=384) (n:=32) (m:=28) (z:=114628) (w:=(-72496)) p2791x12_13 p2791x13_14
private theorem p2791x10_14 : Sum (page 2791) 320 124 111678 := join (a:=320) (n:=64) (m:=60) (z:=69546) (w:=42132) p2791x10_12 p2791x12_14
private theorem p2791x7_14 : Sum (page 2791) 224 220 175964 := join (a:=224) (n:=96) (m:=124) (z:=64286) (w:=111678) p2791x7_10 p2791x10_14
private theorem p2791x0_14 : Sum (page 2791) 0 444 31661 := join (a:=0) (n:=224) (m:=220) (z:=(-144303)) (w:=175964) p2791x0_7 p2791x7_14
private theorem r2791 : Mixed 2791 2792 := rect_one (certify (K:=788) (blocks:=444) (s:=(-1716)) (t:=31661) (by decide +kernel) s2791x0_5 p2791x0_14 (by decide +kernel))
private theorem g2791 : Mixed 2792 2797 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s2797x0_1 : Sum (candidate 2797) 1 192 (-4540) := checked (by decide +kernel)
private theorem s2797x1_2 : Sum (candidate 2797) 193 192 8322 := checked (by decide +kernel)
private theorem s2797x0_2 : Sum (candidate 2797) 1 384 3782 := join (a:=1) (n:=192) (m:=192) (z:=(-4540)) (w:=8322) s2797x0_1 s2797x1_2
private theorem s2797x2_3 : Sum (candidate 2797) 385 192 1722 := checked (by decide +kernel)
private theorem s2797x3_4 : Sum (candidate 2797) 577 192 (-9800) := checked (by decide +kernel)
private theorem s2797x4_5 : Sum (candidate 2797) 769 18 2616 := checked (by decide +kernel)
private theorem s2797x3_5 : Sum (candidate 2797) 577 210 (-7184) := join (a:=577) (n:=192) (m:=18) (z:=(-9800)) (w:=2616) s2797x3_4 s2797x4_5
private theorem s2797x2_5 : Sum (candidate 2797) 385 402 (-5462) := join (a:=385) (n:=192) (m:=210) (z:=1722) (w:=(-7184)) s2797x2_3 s2797x3_5
private theorem s2797x0_5 : Sum (candidate 2797) 1 786 (-1680) := join (a:=1) (n:=384) (m:=402) (z:=3782) (w:=(-5462)) s2797x0_2 s2797x2_5
private theorem p2797x0_1 : Sum (page 2797) 0 32 329381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2797x1_2 : Sum (page 2797) 32 32 (-265393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2797x2_3 : Sum (page 2797) 64 32 (-339128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2797x1_3 : Sum (page 2797) 32 64 (-604521) := join (a:=32) (n:=32) (m:=32) (z:=(-265393)) (w:=(-339128)) p2797x1_2 p2797x2_3
private theorem p2797x0_3 : Sum (page 2797) 0 96 (-275140) := join (a:=0) (n:=32) (m:=64) (z:=329381) (w:=(-604521)) p2797x0_1 p2797x1_3
private theorem p2797x3_4 : Sum (page 2797) 96 32 240511 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2797x4_5 : Sum (page 2797) 128 32 35749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2797x3_5 : Sum (page 2797) 96 64 276260 := join (a:=96) (n:=32) (m:=32) (z:=240511) (w:=35749) p2797x3_4 p2797x4_5
private theorem p2797x5_6 : Sum (page 2797) 160 32 11498 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2797x6_7 : Sum (page 2797) 192 32 (-156646) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2797x5_7 : Sum (page 2797) 160 64 (-145148) := join (a:=160) (n:=32) (m:=32) (z:=11498) (w:=(-156646)) p2797x5_6 p2797x6_7
private theorem p2797x3_7 : Sum (page 2797) 96 128 131112 := join (a:=96) (n:=64) (m:=64) (z:=276260) (w:=(-145148)) p2797x3_5 p2797x5_7
private theorem p2797x0_7 : Sum (page 2797) 0 224 (-144028) := join (a:=0) (n:=96) (m:=128) (z:=(-275140)) (w:=131112) p2797x0_3 p2797x3_7
private theorem p2797x7_8 : Sum (page 2797) 224 32 172856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2797x8_9 : Sum (page 2797) 256 32 140269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2797x9_10 : Sum (page 2797) 288 32 (-249067) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2797x8_10 : Sum (page 2797) 256 64 (-108798) := join (a:=256) (n:=32) (m:=32) (z:=140269) (w:=(-249067)) p2797x8_9 p2797x9_10
private theorem p2797x7_10 : Sum (page 2797) 224 96 64058 := join (a:=224) (n:=32) (m:=64) (z:=172856) (w:=(-108798)) p2797x7_8 p2797x8_10
private theorem p2797x10_11 : Sum (page 2797) 320 32 (-80317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2797x11_12 : Sum (page 2797) 352 32 149763 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2797x10_12 : Sum (page 2797) 320 64 69446 := join (a:=320) (n:=32) (m:=32) (z:=(-80317)) (w:=149763) p2797x10_11 p2797x11_12
private theorem p2797x12_13 : Sum (page 2797) 384 32 114428 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2797x13_14 : Sum (page 2797) 416 28 (-72355) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2797x12_14 : Sum (page 2797) 384 60 42073 := join (a:=384) (n:=32) (m:=28) (z:=114428) (w:=(-72355)) p2797x12_13 p2797x13_14
private theorem p2797x10_14 : Sum (page 2797) 320 124 111519 := join (a:=320) (n:=64) (m:=60) (z:=69446) (w:=42073) p2797x10_12 p2797x12_14
private theorem p2797x7_14 : Sum (page 2797) 224 220 175577 := join (a:=224) (n:=96) (m:=124) (z:=64058) (w:=111519) p2797x7_10 p2797x10_14
private theorem p2797x0_14 : Sum (page 2797) 0 444 31549 := join (a:=0) (n:=224) (m:=220) (z:=(-144028)) (w:=175577) p2797x0_7 p2797x7_14
private theorem r2797 : Mixed 2797 2798 := rect_one (certify (K:=786) (blocks:=444) (s:=(-1680)) (t:=31549) (by decide +kernel) s2797x0_5 p2797x0_14 (by decide +kernel))
private theorem g2797 : Mixed 2798 2801 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s2801x0_1 : Sum (candidate 2801) 1 192 (-4471) := checked (by decide +kernel)
private theorem s2801x1_2 : Sum (candidate 2801) 193 192 8155 := checked (by decide +kernel)
private theorem s2801x0_2 : Sum (candidate 2801) 1 384 3684 := join (a:=1) (n:=192) (m:=192) (z:=(-4471)) (w:=8155) s2801x0_1 s2801x1_2
private theorem s2801x2_3 : Sum (candidate 2801) 385 192 1676 := checked (by decide +kernel)
private theorem s2801x3_4 : Sum (candidate 2801) 577 192 (-9296) := checked (by decide +kernel)
private theorem s2801x4_5 : Sum (candidate 2801) 769 19 2483 := checked (by decide +kernel)
private theorem s2801x3_5 : Sum (candidate 2801) 577 211 (-6813) := join (a:=577) (n:=192) (m:=19) (z:=(-9296)) (w:=2483) s2801x3_4 s2801x4_5
private theorem s2801x2_5 : Sum (candidate 2801) 385 403 (-5137) := join (a:=385) (n:=192) (m:=211) (z:=1676) (w:=(-6813)) s2801x2_3 s2801x3_5
private theorem s2801x0_5 : Sum (candidate 2801) 1 787 (-1453) := join (a:=1) (n:=384) (m:=403) (z:=3684) (w:=(-5137)) s2801x0_2 s2801x2_5
private theorem p2801x0_1 : Sum (page 2801) 0 32 328901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2801x1_2 : Sum (page 2801) 32 32 (-265138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2801x2_3 : Sum (page 2801) 64 32 (-338631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2801x1_3 : Sum (page 2801) 32 64 (-603769) := join (a:=32) (n:=32) (m:=32) (z:=(-265138)) (w:=(-338631)) p2801x1_2 p2801x2_3
private theorem p2801x0_3 : Sum (page 2801) 0 96 (-274868) := join (a:=0) (n:=32) (m:=64) (z:=328901) (w:=(-603769)) p2801x0_1 p2801x1_3
private theorem p2801x3_4 : Sum (page 2801) 96 32 240223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2801x4_5 : Sum (page 2801) 128 32 35626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2801x3_5 : Sum (page 2801) 96 64 275849 := join (a:=96) (n:=32) (m:=32) (z:=240223) (w:=35626) p2801x3_4 p2801x4_5
private theorem p2801x5_6 : Sum (page 2801) 160 32 11527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2801x6_7 : Sum (page 2801) 192 32 (-156395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2801x5_7 : Sum (page 2801) 160 64 (-144868) := join (a:=160) (n:=32) (m:=32) (z:=11527) (w:=(-156395)) p2801x5_6 p2801x6_7
private theorem p2801x3_7 : Sum (page 2801) 96 128 130981 := join (a:=96) (n:=64) (m:=64) (z:=275849) (w:=(-144868)) p2801x3_5 p2801x5_7
private theorem p2801x0_7 : Sum (page 2801) 0 224 (-143887) := join (a:=0) (n:=96) (m:=128) (z:=(-274868)) (w:=130981) p2801x0_3 p2801x3_7
private theorem p2801x7_8 : Sum (page 2801) 224 32 172642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2801x8_9 : Sum (page 2801) 256 32 140203 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2801x9_10 : Sum (page 2801) 288 32 (-248759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2801x8_10 : Sum (page 2801) 256 64 (-108556) := join (a:=256) (n:=32) (m:=32) (z:=140203) (w:=(-248759)) p2801x8_9 p2801x9_10
private theorem p2801x7_10 : Sum (page 2801) 224 96 64086 := join (a:=224) (n:=32) (m:=64) (z:=172642) (w:=(-108556)) p2801x7_8 p2801x8_10
private theorem p2801x10_11 : Sum (page 2801) 320 32 (-80264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2801x11_12 : Sum (page 2801) 352 32 149424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2801x10_12 : Sum (page 2801) 320 64 69160 := join (a:=320) (n:=32) (m:=32) (z:=(-80264)) (w:=149424) p2801x10_11 p2801x11_12
private theorem p2801x12_13 : Sum (page 2801) 384 32 114212 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2801x13_14 : Sum (page 2801) 416 27 (-74572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2801x12_14 : Sum (page 2801) 384 59 39640 := join (a:=384) (n:=32) (m:=27) (z:=114212) (w:=(-74572)) p2801x12_13 p2801x13_14
private theorem p2801x10_14 : Sum (page 2801) 320 123 108800 := join (a:=320) (n:=64) (m:=59) (z:=69160) (w:=39640) p2801x10_12 p2801x12_14
private theorem p2801x7_14 : Sum (page 2801) 224 219 172886 := join (a:=224) (n:=96) (m:=123) (z:=64086) (w:=108800) p2801x7_10 p2801x10_14
private theorem p2801x0_14 : Sum (page 2801) 0 443 28999 := join (a:=0) (n:=224) (m:=219) (z:=(-143887)) (w:=172886) p2801x0_7 p2801x7_14
private theorem r2801 : Mixed 2801 2802 := rect_one (certify (K:=787) (blocks:=443) (s:=(-1453)) (t:=28999) (by decide +kernel) s2801x0_5 p2801x0_14 (by decide +kernel))
private theorem g2801 : Mixed 2802 2803 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s2803x0_1 : Sum (candidate 2803) 1 192 (-5017) := checked (by decide +kernel)
private theorem s2803x1_2 : Sum (candidate 2803) 193 192 8266 := checked (by decide +kernel)
private theorem s2803x0_2 : Sum (candidate 2803) 1 384 3249 := join (a:=1) (n:=192) (m:=192) (z:=(-5017)) (w:=8266) s2803x0_1 s2803x1_2
private theorem s2803x2_3 : Sum (candidate 2803) 385 192 1647 := checked (by decide +kernel)
private theorem s2803x3_4 : Sum (candidate 2803) 577 192 (-9014) := checked (by decide +kernel)
private theorem s2803x4_5 : Sum (candidate 2803) 769 18 2351 := checked (by decide +kernel)
private theorem s2803x3_5 : Sum (candidate 2803) 577 210 (-6663) := join (a:=577) (n:=192) (m:=18) (z:=(-9014)) (w:=2351) s2803x3_4 s2803x4_5
private theorem s2803x2_5 : Sum (candidate 2803) 385 402 (-5016) := join (a:=385) (n:=192) (m:=210) (z:=1647) (w:=(-6663)) s2803x2_3 s2803x3_5
private theorem s2803x0_5 : Sum (candidate 2803) 1 786 (-1767) := join (a:=1) (n:=384) (m:=402) (z:=3249) (w:=(-5016)) s2803x0_2 s2803x2_5
private theorem p2803x0_1 : Sum (page 2803) 0 32 328657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2803x1_2 : Sum (page 2803) 32 32 (-264885) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2803x2_3 : Sum (page 2803) 64 32 (-338350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2803x1_3 : Sum (page 2803) 32 64 (-603235) := join (a:=32) (n:=32) (m:=32) (z:=(-264885)) (w:=(-338350)) p2803x1_2 p2803x2_3
private theorem p2803x0_3 : Sum (page 2803) 0 96 (-274578) := join (a:=0) (n:=32) (m:=64) (z:=328657) (w:=(-603235)) p2803x0_1 p2803x1_3
private theorem p2803x3_4 : Sum (page 2803) 96 32 240034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2803x4_5 : Sum (page 2803) 128 32 35638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2803x3_5 : Sum (page 2803) 96 64 275672 := join (a:=96) (n:=32) (m:=32) (z:=240034) (w:=35638) p2803x3_4 p2803x4_5
private theorem p2803x5_6 : Sum (page 2803) 160 32 11510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2803x6_7 : Sum (page 2803) 192 32 (-156341) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2803x5_7 : Sum (page 2803) 160 64 (-144831) := join (a:=160) (n:=32) (m:=32) (z:=11510) (w:=(-156341)) p2803x5_6 p2803x6_7
private theorem p2803x3_7 : Sum (page 2803) 96 128 130841 := join (a:=96) (n:=64) (m:=64) (z:=275672) (w:=(-144831)) p2803x3_5 p2803x5_7
private theorem p2803x0_7 : Sum (page 2803) 0 224 (-143737) := join (a:=0) (n:=96) (m:=128) (z:=(-274578)) (w:=130841) p2803x0_3 p2803x3_7
private theorem p2803x7_8 : Sum (page 2803) 224 32 172498 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2803x8_9 : Sum (page 2803) 256 32 140033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2803x9_10 : Sum (page 2803) 288 32 (-248478) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2803x8_10 : Sum (page 2803) 256 64 (-108445) := join (a:=256) (n:=32) (m:=32) (z:=140033) (w:=(-248478)) p2803x8_9 p2803x9_10
private theorem p2803x7_10 : Sum (page 2803) 224 96 64053 := join (a:=224) (n:=32) (m:=64) (z:=172498) (w:=(-108445)) p2803x7_8 p2803x8_10
private theorem p2803x10_11 : Sum (page 2803) 320 32 (-80180) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2803x11_12 : Sum (page 2803) 352 32 149421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2803x10_12 : Sum (page 2803) 320 64 69241 := join (a:=320) (n:=32) (m:=32) (z:=(-80180)) (w:=149421) p2803x10_11 p2803x11_12
private theorem p2803x12_13 : Sum (page 2803) 384 32 114252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2803x13_14 : Sum (page 2803) 416 27 (-74531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2803x12_14 : Sum (page 2803) 384 59 39721 := join (a:=384) (n:=32) (m:=27) (z:=114252) (w:=(-74531)) p2803x12_13 p2803x13_14
private theorem p2803x10_14 : Sum (page 2803) 320 123 108962 := join (a:=320) (n:=64) (m:=59) (z:=69241) (w:=39721) p2803x10_12 p2803x12_14
private theorem p2803x7_14 : Sum (page 2803) 224 219 173015 := join (a:=224) (n:=96) (m:=123) (z:=64053) (w:=108962) p2803x7_10 p2803x10_14
private theorem p2803x0_14 : Sum (page 2803) 0 443 29278 := join (a:=0) (n:=224) (m:=219) (z:=(-143737)) (w:=173015) p2803x0_7 p2803x7_14
private theorem r2803 : Mixed 2803 2804 := rect_one (certify (K:=786) (blocks:=443) (s:=(-1767)) (t:=29278) (by decide +kernel) s2803x0_5 p2803x0_14 (by decide +kernel))
private theorem g2803 : Mixed 2804 2809 := from_sparse (skip_interval (n:=5) (w:=0x8038080604) (by decide +kernel))
private theorem s2809x0_1 : Sum (candidate 2809) 1 192 (-4585) := checked (by decide +kernel)
private theorem s2809x1_2 : Sum (candidate 2809) 193 192 7848 := checked (by decide +kernel)
private theorem s2809x0_2 : Sum (candidate 2809) 1 384 3263 := join (a:=1) (n:=192) (m:=192) (z:=(-4585)) (w:=7848) s2809x0_1 s2809x1_2
private theorem s2809x2_3 : Sum (candidate 2809) 385 192 1403 := checked (by decide +kernel)
private theorem s2809x3_4 : Sum (candidate 2809) 577 192 (-8588) := checked (by decide +kernel)
private theorem s2809x4_5 : Sum (candidate 2809) 769 16 1970 := checked (by decide +kernel)
private theorem s2809x3_5 : Sum (candidate 2809) 577 208 (-6618) := join (a:=577) (n:=192) (m:=16) (z:=(-8588)) (w:=1970) s2809x3_4 s2809x4_5
private theorem s2809x2_5 : Sum (candidate 2809) 385 400 (-5215) := join (a:=385) (n:=192) (m:=208) (z:=1403) (w:=(-6618)) s2809x2_3 s2809x3_5
private theorem s2809x0_5 : Sum (candidate 2809) 1 784 (-1952) := join (a:=1) (n:=384) (m:=400) (z:=3263) (w:=(-5215)) s2809x0_2 s2809x2_5
private theorem p2809x0_1 : Sum (page 2809) 0 32 327984 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2809x1_2 : Sum (page 2809) 32 32 (-264329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2809x2_3 : Sum (page 2809) 64 32 (-337687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2809x1_3 : Sum (page 2809) 32 64 (-602016) := join (a:=32) (n:=32) (m:=32) (z:=(-264329)) (w:=(-337687)) p2809x1_2 p2809x2_3
private theorem p2809x0_3 : Sum (page 2809) 0 96 (-274032) := join (a:=0) (n:=32) (m:=64) (z:=327984) (w:=(-602016)) p2809x0_1 p2809x1_3
private theorem p2809x3_4 : Sum (page 2809) 96 32 239489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2809x4_5 : Sum (page 2809) 128 32 35633 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2809x3_5 : Sum (page 2809) 96 64 275122 := join (a:=96) (n:=32) (m:=32) (z:=239489) (w:=35633) p2809x3_4 p2809x4_5
private theorem p2809x5_6 : Sum (page 2809) 160 32 11604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2809x6_7 : Sum (page 2809) 192 32 (-155902) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2809x5_7 : Sum (page 2809) 160 64 (-144298) := join (a:=160) (n:=32) (m:=32) (z:=11604) (w:=(-155902)) p2809x5_6 p2809x6_7
private theorem p2809x3_7 : Sum (page 2809) 96 128 130824 := join (a:=96) (n:=64) (m:=64) (z:=275122) (w:=(-144298)) p2809x3_5 p2809x5_7
private theorem p2809x0_7 : Sum (page 2809) 0 224 (-143208) := join (a:=0) (n:=96) (m:=128) (z:=(-274032)) (w:=130824) p2809x0_3 p2809x3_7
private theorem p2809x7_8 : Sum (page 2809) 224 32 172170 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2809x8_9 : Sum (page 2809) 256 32 139752 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2809x9_10 : Sum (page 2809) 288 32 (-248009) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2809x8_10 : Sum (page 2809) 256 64 (-108257) := join (a:=256) (n:=32) (m:=32) (z:=139752) (w:=(-248009)) p2809x8_9 p2809x9_10
private theorem p2809x7_10 : Sum (page 2809) 224 96 63913 := join (a:=224) (n:=32) (m:=64) (z:=172170) (w:=(-108257)) p2809x7_8 p2809x8_10
private theorem p2809x10_11 : Sum (page 2809) 320 32 (-79989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2809x11_12 : Sum (page 2809) 352 32 149126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2809x10_12 : Sum (page 2809) 320 64 69137 := join (a:=320) (n:=32) (m:=32) (z:=(-79989)) (w:=149126) p2809x10_11 p2809x11_12
private theorem p2809x12_13 : Sum (page 2809) 384 32 113910 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2809x13_14 : Sum (page 2809) 416 27 (-74359) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2809x12_14 : Sum (page 2809) 384 59 39551 := join (a:=384) (n:=32) (m:=27) (z:=113910) (w:=(-74359)) p2809x12_13 p2809x13_14
private theorem p2809x10_14 : Sum (page 2809) 320 123 108688 := join (a:=320) (n:=64) (m:=59) (z:=69137) (w:=39551) p2809x10_12 p2809x12_14
private theorem p2809x7_14 : Sum (page 2809) 224 219 172601 := join (a:=224) (n:=96) (m:=123) (z:=63913) (w:=108688) p2809x7_10 p2809x10_14
private theorem p2809x0_14 : Sum (page 2809) 0 443 29393 := join (a:=0) (n:=224) (m:=219) (z:=(-143208)) (w:=172601) p2809x0_7 p2809x7_14
private theorem r2809 : Mixed 2809 2810 := rect_one (certify (K:=784) (blocks:=443) (s:=(-1952)) (t:=29393) (by decide +kernel) s2809x0_5 p2809x0_14 (by decide +kernel))
private theorem g2809 : Mixed 2810 2819 := from_sparse (skip_interval (n:=9) (w:=0x20482c0a020e8100602) (by decide +kernel))
private theorem s2819x0_1 : Sum (candidate 2819) 1 192 (-4200) := checked (by decide +kernel)
private theorem s2819x1_2 : Sum (candidate 2819) 193 192 6748 := checked (by decide +kernel)
private theorem s2819x0_2 : Sum (candidate 2819) 1 384 2548 := join (a:=1) (n:=192) (m:=192) (z:=(-4200)) (w:=6748) s2819x0_1 s2819x1_2
private theorem s2819x2_3 : Sum (candidate 2819) 385 192 1532 := checked (by decide +kernel)
private theorem s2819x3_4 : Sum (candidate 2819) 577 192 (-7361) := checked (by decide +kernel)
private theorem s2819x4_5 : Sum (candidate 2819) 769 15 1449 := checked (by decide +kernel)
private theorem s2819x3_5 : Sum (candidate 2819) 577 207 (-5912) := join (a:=577) (n:=192) (m:=15) (z:=(-7361)) (w:=1449) s2819x3_4 s2819x4_5
private theorem s2819x2_5 : Sum (candidate 2819) 385 399 (-4380) := join (a:=385) (n:=192) (m:=207) (z:=1532) (w:=(-5912)) s2819x2_3 s2819x3_5
private theorem s2819x0_5 : Sum (candidate 2819) 1 783 (-1832) := join (a:=1) (n:=384) (m:=399) (z:=2548) (w:=(-4380)) s2819x0_2 s2819x2_5
private theorem p2819x0_1 : Sum (page 2819) 0 32 326751 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2819x1_2 : Sum (page 2819) 32 32 (-263242) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2819x2_3 : Sum (page 2819) 64 32 (-336417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2819x1_3 : Sum (page 2819) 32 64 (-599659) := join (a:=32) (n:=32) (m:=32) (z:=(-263242)) (w:=(-336417)) p2819x1_2 p2819x2_3
private theorem p2819x0_3 : Sum (page 2819) 0 96 (-272908) := join (a:=0) (n:=32) (m:=64) (z:=326751) (w:=(-599659)) p2819x0_1 p2819x1_3
private theorem p2819x3_4 : Sum (page 2819) 96 32 238627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2819x4_5 : Sum (page 2819) 128 32 35500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2819x3_5 : Sum (page 2819) 96 64 274127 := join (a:=96) (n:=32) (m:=32) (z:=238627) (w:=35500) p2819x3_4 p2819x4_5
private theorem p2819x5_6 : Sum (page 2819) 160 32 11499 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2819x6_7 : Sum (page 2819) 192 32 (-155444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2819x5_7 : Sum (page 2819) 160 64 (-143945) := join (a:=160) (n:=32) (m:=32) (z:=11499) (w:=(-155444)) p2819x5_6 p2819x6_7
private theorem p2819x3_7 : Sum (page 2819) 96 128 130182 := join (a:=96) (n:=64) (m:=64) (z:=274127) (w:=(-143945)) p2819x3_5 p2819x5_7
private theorem p2819x0_7 : Sum (page 2819) 0 224 (-142726) := join (a:=0) (n:=96) (m:=128) (z:=(-272908)) (w:=130182) p2819x0_3 p2819x3_7
private theorem p2819x7_8 : Sum (page 2819) 224 32 171543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2819x8_9 : Sum (page 2819) 256 32 139221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2819x9_10 : Sum (page 2819) 288 32 (-247079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2819x8_10 : Sum (page 2819) 256 64 (-107858) := join (a:=256) (n:=32) (m:=32) (z:=139221) (w:=(-247079)) p2819x8_9 p2819x9_10
private theorem p2819x7_10 : Sum (page 2819) 224 96 63685 := join (a:=224) (n:=32) (m:=64) (z:=171543) (w:=(-107858)) p2819x7_8 p2819x8_10
private theorem p2819x10_11 : Sum (page 2819) 320 32 (-79721) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2819x11_12 : Sum (page 2819) 352 32 148504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2819x10_12 : Sum (page 2819) 320 64 68783 := join (a:=320) (n:=32) (m:=32) (z:=(-79721)) (w:=148504) p2819x10_11 p2819x11_12
private theorem p2819x12_13 : Sum (page 2819) 384 32 113554 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2819x13_14 : Sum (page 2819) 416 26 (-90501) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2819x12_14 : Sum (page 2819) 384 58 23053 := join (a:=384) (n:=32) (m:=26) (z:=113554) (w:=(-90501)) p2819x12_13 p2819x13_14
private theorem p2819x10_14 : Sum (page 2819) 320 122 91836 := join (a:=320) (n:=64) (m:=58) (z:=68783) (w:=23053) p2819x10_12 p2819x12_14
private theorem p2819x7_14 : Sum (page 2819) 224 218 155521 := join (a:=224) (n:=96) (m:=122) (z:=63685) (w:=91836) p2819x7_10 p2819x10_14
private theorem p2819x0_14 : Sum (page 2819) 0 442 12795 := join (a:=0) (n:=224) (m:=218) (z:=(-142726)) (w:=155521) p2819x0_7 p2819x7_14
private theorem r2819 : Mixed 2819 2820 := rect_one (certify (K:=783) (blocks:=442) (s:=(-1832)) (t:=12795) (by decide +kernel) s2819x0_5 p2819x0_14 (by decide +kernel))
private theorem g2819 : Mixed 2820 2833 := from_sparse (skip_interval (n:=13) (w:=0x10098080604058083208018080e04) (by decide +kernel))
private theorem s2833x0_1 : Sum (candidate 2833) 1 192 (-3957) := checked (by decide +kernel)
private theorem s2833x1_2 : Sum (candidate 2833) 193 192 6326 := checked (by decide +kernel)
private theorem s2833x0_2 : Sum (candidate 2833) 1 384 2369 := join (a:=1) (n:=192) (m:=192) (z:=(-3957)) (w:=6326) s2833x0_1 s2833x1_2
private theorem s2833x2_3 : Sum (candidate 2833) 385 192 1451 := checked (by decide +kernel)
private theorem s2833x3_4 : Sum (candidate 2833) 577 192 (-6024) := checked (by decide +kernel)
private theorem s2833x4_5 : Sum (candidate 2833) 769 13 766 := checked (by decide +kernel)
private theorem s2833x3_5 : Sum (candidate 2833) 577 205 (-5258) := join (a:=577) (n:=192) (m:=13) (z:=(-6024)) (w:=766) s2833x3_4 s2833x4_5
private theorem s2833x2_5 : Sum (candidate 2833) 385 397 (-3807) := join (a:=385) (n:=192) (m:=205) (z:=1451) (w:=(-5258)) s2833x2_3 s2833x3_5
private theorem s2833x0_5 : Sum (candidate 2833) 1 781 (-1438) := join (a:=1) (n:=384) (m:=397) (z:=2369) (w:=(-3807)) s2833x0_2 s2833x2_5
private theorem p2833x0_1 : Sum (page 2833) 0 32 325151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2833x1_2 : Sum (page 2833) 32 32 (-262110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2833x2_3 : Sum (page 2833) 64 32 (-334767) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2833x1_3 : Sum (page 2833) 32 64 (-596877) := join (a:=32) (n:=32) (m:=32) (z:=(-262110)) (w:=(-334767)) p2833x1_2 p2833x2_3
private theorem p2833x0_3 : Sum (page 2833) 0 96 (-271726) := join (a:=0) (n:=32) (m:=64) (z:=325151) (w:=(-596877)) p2833x0_1 p2833x1_3
private theorem p2833x3_4 : Sum (page 2833) 96 32 237449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2833x4_5 : Sum (page 2833) 128 32 35236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2833x3_5 : Sum (page 2833) 96 64 272685 := join (a:=96) (n:=32) (m:=32) (z:=237449) (w:=35236) p2833x3_4 p2833x4_5
private theorem p2833x5_6 : Sum (page 2833) 160 32 11437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2833x6_7 : Sum (page 2833) 192 32 (-154617) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2833x5_7 : Sum (page 2833) 160 64 (-143180) := join (a:=160) (n:=32) (m:=32) (z:=11437) (w:=(-154617)) p2833x5_6 p2833x6_7
private theorem p2833x3_7 : Sum (page 2833) 96 128 129505 := join (a:=96) (n:=64) (m:=64) (z:=272685) (w:=(-143180)) p2833x3_5 p2833x5_7
private theorem p2833x0_7 : Sum (page 2833) 0 224 (-142221) := join (a:=0) (n:=96) (m:=128) (z:=(-271726)) (w:=129505) p2833x0_3 p2833x3_7
private theorem p2833x7_8 : Sum (page 2833) 224 32 170676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2833x8_9 : Sum (page 2833) 256 32 138501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2833x9_10 : Sum (page 2833) 288 32 (-245943) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2833x8_10 : Sum (page 2833) 256 64 (-107442) := join (a:=256) (n:=32) (m:=32) (z:=138501) (w:=(-245943)) p2833x8_9 p2833x9_10
private theorem p2833x7_10 : Sum (page 2833) 224 96 63234 := join (a:=224) (n:=32) (m:=64) (z:=170676) (w:=(-107442)) p2833x7_8 p2833x8_10
private theorem p2833x10_11 : Sum (page 2833) 320 32 (-79303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2833x11_12 : Sum (page 2833) 352 32 147753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2833x10_12 : Sum (page 2833) 320 64 68450 := join (a:=320) (n:=32) (m:=32) (z:=(-79303)) (w:=147753) p2833x10_11 p2833x11_12
private theorem p2833x12_13 : Sum (page 2833) 384 32 112970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2833x13_14 : Sum (page 2833) 416 25 (-72097) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2833x12_14 : Sum (page 2833) 384 57 40873 := join (a:=384) (n:=32) (m:=25) (z:=112970) (w:=(-72097)) p2833x12_13 p2833x13_14
private theorem p2833x10_14 : Sum (page 2833) 320 121 109323 := join (a:=320) (n:=64) (m:=57) (z:=68450) (w:=40873) p2833x10_12 p2833x12_14
private theorem p2833x7_14 : Sum (page 2833) 224 217 172557 := join (a:=224) (n:=96) (m:=121) (z:=63234) (w:=109323) p2833x7_10 p2833x10_14
private theorem p2833x0_14 : Sum (page 2833) 0 441 30336 := join (a:=0) (n:=224) (m:=217) (z:=(-142221)) (w:=172557) p2833x0_7 p2833x7_14
private theorem r2833 : Mixed 2833 2834 := rect_one (certify (K:=781) (blocks:=441) (s:=(-1438)) (t:=30336) (by decide +kernel) s2833x0_5 p2833x0_14 (by decide +kernel))
private theorem g2833 : Mixed 2834 2837 := from_sparse (skip_interval (n:=3) (w:=0x104602) (by decide +kernel))
private theorem s2837x0_1 : Sum (candidate 2837) 1 192 (-4069) := checked (by decide +kernel)
private theorem s2837x1_2 : Sum (candidate 2837) 193 192 5993 := checked (by decide +kernel)
private theorem s2837x0_2 : Sum (candidate 2837) 1 384 1924 := join (a:=1) (n:=192) (m:=192) (z:=(-4069)) (w:=5993) s2837x0_1 s2837x1_2
private theorem s2837x2_3 : Sum (candidate 2837) 385 192 1453 := checked (by decide +kernel)
private theorem s2837x3_4 : Sum (candidate 2837) 577 192 (-5718) := checked (by decide +kernel)
private theorem s2837x4_5 : Sum (candidate 2837) 769 12 633 := checked (by decide +kernel)
private theorem s2837x3_5 : Sum (candidate 2837) 577 204 (-5085) := join (a:=577) (n:=192) (m:=12) (z:=(-5718)) (w:=633) s2837x3_4 s2837x4_5
private theorem s2837x2_5 : Sum (candidate 2837) 385 396 (-3632) := join (a:=385) (n:=192) (m:=204) (z:=1453) (w:=(-5085)) s2837x2_3 s2837x3_5
private theorem s2837x0_5 : Sum (candidate 2837) 1 780 (-1708) := join (a:=1) (n:=384) (m:=396) (z:=1924) (w:=(-3632)) s2837x0_2 s2837x2_5
private theorem p2837x0_1 : Sum (page 2837) 0 32 324706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2837x1_2 : Sum (page 2837) 32 32 (-261662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2837x2_3 : Sum (page 2837) 64 32 (-334381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2837x1_3 : Sum (page 2837) 32 64 (-596043) := join (a:=32) (n:=32) (m:=32) (z:=(-261662)) (w:=(-334381)) p2837x1_2 p2837x2_3
private theorem p2837x0_3 : Sum (page 2837) 0 96 (-271337) := join (a:=0) (n:=32) (m:=64) (z:=324706) (w:=(-596043)) p2837x0_1 p2837x1_3
private theorem p2837x3_4 : Sum (page 2837) 96 32 237139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2837x4_5 : Sum (page 2837) 128 32 35250 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2837x3_5 : Sum (page 2837) 96 64 272389 := join (a:=96) (n:=32) (m:=32) (z:=237139) (w:=35250) p2837x3_4 p2837x4_5
private theorem p2837x5_6 : Sum (page 2837) 160 32 11429 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2837x6_7 : Sum (page 2837) 192 32 (-154437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2837x5_7 : Sum (page 2837) 160 64 (-143008) := join (a:=160) (n:=32) (m:=32) (z:=11429) (w:=(-154437)) p2837x5_6 p2837x6_7
private theorem p2837x3_7 : Sum (page 2837) 96 128 129381 := join (a:=96) (n:=64) (m:=64) (z:=272389) (w:=(-143008)) p2837x3_5 p2837x5_7
private theorem p2837x0_7 : Sum (page 2837) 0 224 (-141956) := join (a:=0) (n:=96) (m:=128) (z:=(-271337)) (w:=129381) p2837x0_3 p2837x3_7
private theorem p2837x7_8 : Sum (page 2837) 224 32 170488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2837x8_9 : Sum (page 2837) 256 32 138312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2837x9_10 : Sum (page 2837) 288 32 (-245556) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2837x8_10 : Sum (page 2837) 256 64 (-107244) := join (a:=256) (n:=32) (m:=32) (z:=138312) (w:=(-245556)) p2837x8_9 p2837x9_10
private theorem p2837x7_10 : Sum (page 2837) 224 96 63244 := join (a:=224) (n:=32) (m:=64) (z:=170488) (w:=(-107244)) p2837x7_8 p2837x8_10
private theorem p2837x10_11 : Sum (page 2837) 320 32 (-79210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2837x11_12 : Sum (page 2837) 352 32 147638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2837x10_12 : Sum (page 2837) 320 64 68428 := join (a:=320) (n:=32) (m:=32) (z:=(-79210)) (w:=147638) p2837x10_11 p2837x11_12
private theorem p2837x12_13 : Sum (page 2837) 384 32 112849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2837x13_14 : Sum (page 2837) 416 25 (-71996) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2837x12_14 : Sum (page 2837) 384 57 40853 := join (a:=384) (n:=32) (m:=25) (z:=112849) (w:=(-71996)) p2837x12_13 p2837x13_14
private theorem p2837x10_14 : Sum (page 2837) 320 121 109281 := join (a:=320) (n:=64) (m:=57) (z:=68428) (w:=40853) p2837x10_12 p2837x12_14
private theorem p2837x7_14 : Sum (page 2837) 224 217 172525 := join (a:=224) (n:=96) (m:=121) (z:=63244) (w:=109281) p2837x7_10 p2837x10_14
private theorem p2837x0_14 : Sum (page 2837) 0 441 30569 := join (a:=0) (n:=224) (m:=217) (z:=(-141956)) (w:=172525) p2837x0_7 p2837x7_14
private theorem r2837 : Mixed 2837 2838 := rect_one (certify (K:=780) (blocks:=441) (s:=(-1708)) (t:=30569) (by decide +kernel) s2837x0_5 p2837x0_14 (by decide +kernel))
private theorem g2837 : Mixed 2838 2843 := from_sparse (skip_interval (n:=5) (w:=0x2018202202) (by decide +kernel))
private theorem s2843x0_1 : Sum (candidate 2843) 1 192 (-3764) := checked (by decide +kernel)
private theorem s2843x1_2 : Sum (candidate 2843) 193 192 5581 := checked (by decide +kernel)
private theorem s2843x0_2 : Sum (candidate 2843) 1 384 1817 := join (a:=1) (n:=192) (m:=192) (z:=(-3764)) (w:=5581) s2843x0_1 s2843x1_2
private theorem s2843x2_3 : Sum (candidate 2843) 385 192 1196 := checked (by decide +kernel)
private theorem s2843x3_4 : Sum (candidate 2843) 577 192 (-5180) := checked (by decide +kernel)
private theorem s2843x4_5 : Sum (candidate 2843) 769 12 459 := checked (by decide +kernel)
private theorem s2843x3_5 : Sum (candidate 2843) 577 204 (-4721) := join (a:=577) (n:=192) (m:=12) (z:=(-5180)) (w:=459) s2843x3_4 s2843x4_5
private theorem s2843x2_5 : Sum (candidate 2843) 385 396 (-3525) := join (a:=385) (n:=192) (m:=204) (z:=1196) (w:=(-4721)) s2843x2_3 s2843x3_5
private theorem s2843x0_5 : Sum (candidate 2843) 1 780 (-1708) := join (a:=1) (n:=384) (m:=396) (z:=1817) (w:=(-3525)) s2843x0_2 s2843x2_5
private theorem p2843x0_1 : Sum (page 2843) 0 32 323995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2843x1_2 : Sum (page 2843) 32 32 (-261078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2843x2_3 : Sum (page 2843) 64 32 (-333544) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2843x1_3 : Sum (page 2843) 32 64 (-594622) := join (a:=32) (n:=32) (m:=32) (z:=(-261078)) (w:=(-333544)) p2843x1_2 p2843x2_3
private theorem p2843x0_3 : Sum (page 2843) 0 96 (-270627) := join (a:=0) (n:=32) (m:=64) (z:=323995) (w:=(-594622)) p2843x0_1 p2843x1_3
private theorem p2843x3_4 : Sum (page 2843) 96 32 236638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2843x4_5 : Sum (page 2843) 128 32 35137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2843x3_5 : Sum (page 2843) 96 64 271775 := join (a:=96) (n:=32) (m:=32) (z:=236638) (w:=35137) p2843x3_4 p2843x4_5
private theorem p2843x5_6 : Sum (page 2843) 160 32 11384 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2843x6_7 : Sum (page 2843) 192 32 (-154141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2843x5_7 : Sum (page 2843) 160 64 (-142757) := join (a:=160) (n:=32) (m:=32) (z:=11384) (w:=(-154141)) p2843x5_6 p2843x6_7
private theorem p2843x3_7 : Sum (page 2843) 96 128 129018 := join (a:=96) (n:=64) (m:=64) (z:=271775) (w:=(-142757)) p2843x3_5 p2843x5_7
private theorem p2843x0_7 : Sum (page 2843) 0 224 (-141609) := join (a:=0) (n:=96) (m:=128) (z:=(-270627)) (w:=129018) p2843x0_3 p2843x3_7
private theorem p2843x7_8 : Sum (page 2843) 224 32 170164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2843x8_9 : Sum (page 2843) 256 32 138014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2843x9_10 : Sum (page 2843) 288 32 (-245080) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2843x8_10 : Sum (page 2843) 256 64 (-107066) := join (a:=256) (n:=32) (m:=32) (z:=138014) (w:=(-245080)) p2843x8_9 p2843x9_10
private theorem p2843x7_10 : Sum (page 2843) 224 96 63098 := join (a:=224) (n:=32) (m:=64) (z:=170164) (w:=(-107066)) p2843x7_8 p2843x8_10
private theorem p2843x10_11 : Sum (page 2843) 320 32 (-78956) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2843x11_12 : Sum (page 2843) 352 32 147303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2843x10_12 : Sum (page 2843) 320 64 68347 := join (a:=320) (n:=32) (m:=32) (z:=(-78956)) (w:=147303) p2843x10_11 p2843x11_12
private theorem p2843x12_13 : Sum (page 2843) 384 32 112556 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2843x13_14 : Sum (page 2843) 416 24 (-67143) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2843x12_14 : Sum (page 2843) 384 56 45413 := join (a:=384) (n:=32) (m:=24) (z:=112556) (w:=(-67143)) p2843x12_13 p2843x13_14
private theorem p2843x10_14 : Sum (page 2843) 320 120 113760 := join (a:=320) (n:=64) (m:=56) (z:=68347) (w:=45413) p2843x10_12 p2843x12_14
private theorem p2843x7_14 : Sum (page 2843) 224 216 176858 := join (a:=224) (n:=96) (m:=120) (z:=63098) (w:=113760) p2843x7_10 p2843x10_14
private theorem p2843x0_14 : Sum (page 2843) 0 440 35249 := join (a:=0) (n:=224) (m:=216) (z:=(-141609)) (w:=176858) p2843x0_7 p2843x7_14
private theorem r2843 : Mixed 2843 2844 := rect_one (certify (K:=780) (blocks:=440) (s:=(-1708)) (t:=35249) (by decide +kernel) s2843x0_5 p2843x0_14 (by decide +kernel))
private theorem g2843 : Mixed 2844 2851 := from_sparse (skip_interval (n:=7) (w:=0x80e20018080a04) (by decide +kernel))
private theorem s2851x0_1 : Sum (candidate 2851) 1 192 (-3585) := checked (by decide +kernel)
private theorem s2851x1_2 : Sum (candidate 2851) 193 192 5267 := checked (by decide +kernel)
private theorem s2851x0_2 : Sum (candidate 2851) 1 384 1682 := join (a:=1) (n:=192) (m:=192) (z:=(-3585)) (w:=5267) s2851x0_1 s2851x1_2
private theorem s2851x2_3 : Sum (candidate 2851) 385 192 1036 := checked (by decide +kernel)
private theorem s2851x3_4 : Sum (candidate 2851) 577 192 (-4660) := checked (by decide +kernel)
private theorem s2851x4_5 : Sum (candidate 2851) 769 12 413 := checked (by decide +kernel)
private theorem s2851x3_5 : Sum (candidate 2851) 577 204 (-4247) := join (a:=577) (n:=192) (m:=12) (z:=(-4660)) (w:=413) s2851x3_4 s2851x4_5
private theorem s2851x2_5 : Sum (candidate 2851) 385 396 (-3211) := join (a:=385) (n:=192) (m:=204) (z:=1036) (w:=(-4247)) s2851x2_3 s2851x3_5
private theorem s2851x0_5 : Sum (candidate 2851) 1 780 (-1529) := join (a:=1) (n:=384) (m:=396) (z:=1682) (w:=(-3211)) s2851x0_2 s2851x2_5
private theorem p2851x0_1 : Sum (page 2851) 0 32 323108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2851x1_2 : Sum (page 2851) 32 32 (-260377) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2851x2_3 : Sum (page 2851) 64 32 (-332643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2851x1_3 : Sum (page 2851) 32 64 (-593020) := join (a:=32) (n:=32) (m:=32) (z:=(-260377)) (w:=(-332643)) p2851x1_2 p2851x2_3
private theorem p2851x0_3 : Sum (page 2851) 0 96 (-269912) := join (a:=0) (n:=32) (m:=64) (z:=323108) (w:=(-593020)) p2851x0_1 p2851x1_3
private theorem p2851x3_4 : Sum (page 2851) 96 32 236005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2851x4_5 : Sum (page 2851) 128 32 35053 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2851x3_5 : Sum (page 2851) 96 64 271058 := join (a:=96) (n:=32) (m:=32) (z:=236005) (w:=35053) p2851x3_4 p2851x4_5
private theorem p2851x5_6 : Sum (page 2851) 160 32 11299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2851x6_7 : Sum (page 2851) 192 32 (-153685) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2851x5_7 : Sum (page 2851) 160 64 (-142386) := join (a:=160) (n:=32) (m:=32) (z:=11299) (w:=(-153685)) p2851x5_6 p2851x6_7
private theorem p2851x3_7 : Sum (page 2851) 96 128 128672 := join (a:=96) (n:=64) (m:=64) (z:=271058) (w:=(-142386)) p2851x3_5 p2851x5_7
private theorem p2851x0_7 : Sum (page 2851) 0 224 (-141240) := join (a:=0) (n:=96) (m:=128) (z:=(-269912)) (w:=128672) p2851x0_3 p2851x3_7
private theorem p2851x7_8 : Sum (page 2851) 224 32 169686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2851x8_9 : Sum (page 2851) 256 32 137587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2851x9_10 : Sum (page 2851) 288 32 (-244342) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2851x8_10 : Sum (page 2851) 256 64 (-106755) := join (a:=256) (n:=32) (m:=32) (z:=137587) (w:=(-244342)) p2851x8_9 p2851x9_10
private theorem p2851x7_10 : Sum (page 2851) 224 96 62931 := join (a:=224) (n:=32) (m:=64) (z:=169686) (w:=(-106755)) p2851x7_8 p2851x8_10
private theorem p2851x10_11 : Sum (page 2851) 320 32 (-78720) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2851x11_12 : Sum (page 2851) 352 32 146805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2851x10_12 : Sum (page 2851) 320 64 68085 := join (a:=320) (n:=32) (m:=32) (z:=(-78720)) (w:=146805) p2851x10_11 p2851x11_12
private theorem p2851x12_13 : Sum (page 2851) 384 32 112279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2851x13_14 : Sum (page 2851) 416 23 (-55285) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2851x12_14 : Sum (page 2851) 384 55 56994 := join (a:=384) (n:=32) (m:=23) (z:=112279) (w:=(-55285)) p2851x12_13 p2851x13_14
private theorem p2851x10_14 : Sum (page 2851) 320 119 125079 := join (a:=320) (n:=64) (m:=55) (z:=68085) (w:=56994) p2851x10_12 p2851x12_14
private theorem p2851x7_14 : Sum (page 2851) 224 215 188010 := join (a:=224) (n:=96) (m:=119) (z:=62931) (w:=125079) p2851x7_10 p2851x10_14
private theorem p2851x0_14 : Sum (page 2851) 0 439 46770 := join (a:=0) (n:=224) (m:=215) (z:=(-141240)) (w:=188010) p2851x0_7 p2851x7_14
private theorem r2851 : Mixed 2851 2852 := rect_one (certify (K:=780) (blocks:=439) (s:=(-1529)) (t:=46770) (by decide +kernel) s2851x0_5 p2851x0_14 (by decide +kernel))
private theorem g2851 : Mixed 2852 2857 := from_sparse (skip_interval (n:=5) (w:=0x8028081204) (by decide +kernel))
private theorem s2857x0_1 : Sum (candidate 2857) 1 192 (-3650) := checked (by decide +kernel)
private theorem s2857x1_2 : Sum (candidate 2857) 193 192 4873 := checked (by decide +kernel)
private theorem s2857x0_2 : Sum (candidate 2857) 1 384 1223 := join (a:=1) (n:=192) (m:=192) (z:=(-3650)) (w:=4873) s2857x0_1 s2857x1_2
private theorem s2857x2_3 : Sum (candidate 2857) 385 192 1255 := checked (by decide +kernel)
private theorem s2857x3_4 : Sum (candidate 2857) 577 192 (-4472) := checked (by decide +kernel)
private theorem s2857x4_5 : Sum (candidate 2857) 769 10 355 := checked (by decide +kernel)
private theorem s2857x3_5 : Sum (candidate 2857) 577 202 (-4117) := join (a:=577) (n:=192) (m:=10) (z:=(-4472)) (w:=355) s2857x3_4 s2857x4_5
private theorem s2857x2_5 : Sum (candidate 2857) 385 394 (-2862) := join (a:=385) (n:=192) (m:=202) (z:=1255) (w:=(-4117)) s2857x2_3 s2857x3_5
private theorem s2857x0_5 : Sum (candidate 2857) 1 778 (-1639) := join (a:=1) (n:=384) (m:=394) (z:=1223) (w:=(-2862)) s2857x0_2 s2857x2_5
private theorem p2857x0_1 : Sum (page 2857) 0 32 322413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2857x1_2 : Sum (page 2857) 32 32 (-259821) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2857x2_3 : Sum (page 2857) 64 32 (-331940) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2857x1_3 : Sum (page 2857) 32 64 (-591761) := join (a:=32) (n:=32) (m:=32) (z:=(-259821)) (w:=(-331940)) p2857x1_2 p2857x2_3
private theorem p2857x0_3 : Sum (page 2857) 0 96 (-269348) := join (a:=0) (n:=32) (m:=64) (z:=322413) (w:=(-591761)) p2857x0_1 p2857x1_3
private theorem p2857x3_4 : Sum (page 2857) 96 32 235501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2857x4_5 : Sum (page 2857) 128 32 34944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2857x3_5 : Sum (page 2857) 96 64 270445 := join (a:=96) (n:=32) (m:=32) (z:=235501) (w:=34944) p2857x3_4 p2857x4_5
private theorem p2857x5_6 : Sum (page 2857) 160 32 11392 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2857x6_7 : Sum (page 2857) 192 32 (-153399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2857x5_7 : Sum (page 2857) 160 64 (-142007) := join (a:=160) (n:=32) (m:=32) (z:=11392) (w:=(-153399)) p2857x5_6 p2857x6_7
private theorem p2857x3_7 : Sum (page 2857) 96 128 128438 := join (a:=96) (n:=64) (m:=64) (z:=270445) (w:=(-142007)) p2857x3_5 p2857x5_7
private theorem p2857x0_7 : Sum (page 2857) 0 224 (-140910) := join (a:=0) (n:=96) (m:=128) (z:=(-269348)) (w:=128438) p2857x0_3 p2857x3_7
private theorem p2857x7_8 : Sum (page 2857) 224 32 169271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2857x8_9 : Sum (page 2857) 256 32 137395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2857x9_10 : Sum (page 2857) 288 32 (-243837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2857x8_10 : Sum (page 2857) 256 64 (-106442) := join (a:=256) (n:=32) (m:=32) (z:=137395) (w:=(-243837)) p2857x8_9 p2857x9_10
private theorem p2857x7_10 : Sum (page 2857) 224 96 62829 := join (a:=224) (n:=32) (m:=64) (z:=169271) (w:=(-106442)) p2857x7_8 p2857x8_10
private theorem p2857x10_11 : Sum (page 2857) 320 32 (-78607) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2857x11_12 : Sum (page 2857) 352 32 146516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2857x10_12 : Sum (page 2857) 320 64 67909 := join (a:=320) (n:=32) (m:=32) (z:=(-78607)) (w:=146516) p2857x10_11 p2857x11_12
private theorem p2857x12_13 : Sum (page 2857) 384 32 112120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2857x13_14 : Sum (page 2857) 416 23 (-55184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2857x12_14 : Sum (page 2857) 384 55 56936 := join (a:=384) (n:=32) (m:=23) (z:=112120) (w:=(-55184)) p2857x12_13 p2857x13_14
private theorem p2857x10_14 : Sum (page 2857) 320 119 124845 := join (a:=320) (n:=64) (m:=55) (z:=67909) (w:=56936) p2857x10_12 p2857x12_14
private theorem p2857x7_14 : Sum (page 2857) 224 215 187674 := join (a:=224) (n:=96) (m:=119) (z:=62829) (w:=124845) p2857x7_10 p2857x10_14
private theorem p2857x0_14 : Sum (page 2857) 0 439 46764 := join (a:=0) (n:=224) (m:=215) (z:=(-140910)) (w:=187674) p2857x0_7 p2857x7_14
private theorem r2857 : Mixed 2857 2858 := rect_one (certify (K:=778) (blocks:=439) (s:=(-1639)) (t:=46764) (by decide +kernel) s2857x0_5 p2857x0_14 (by decide +kernel))
private theorem g2857 : Mixed 2858 2861 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s2861x0_1 : Sum (candidate 2861) 1 192 (-3097) := checked (by decide +kernel)
private theorem s2861x1_2 : Sum (candidate 2861) 193 192 4508 := checked (by decide +kernel)
private theorem s2861x0_2 : Sum (candidate 2861) 1 384 1411 := join (a:=1) (n:=192) (m:=192) (z:=(-3097)) (w:=4508) s2861x0_1 s2861x1_2
private theorem s2861x2_3 : Sum (candidate 2861) 385 192 975 := checked (by decide +kernel)
private theorem s2861x3_4 : Sum (candidate 2861) 577 192 (-4123) := checked (by decide +kernel)
private theorem s2861x4_5 : Sum (candidate 2861) 769 9 300 := checked (by decide +kernel)
private theorem s2861x3_5 : Sum (candidate 2861) 577 201 (-3823) := join (a:=577) (n:=192) (m:=9) (z:=(-4123)) (w:=300) s2861x3_4 s2861x4_5
private theorem s2861x2_5 : Sum (candidate 2861) 385 393 (-2848) := join (a:=385) (n:=192) (m:=201) (z:=975) (w:=(-3823)) s2861x2_3 s2861x3_5
private theorem s2861x0_5 : Sum (candidate 2861) 1 777 (-1437) := join (a:=1) (n:=384) (m:=393) (z:=1411) (w:=(-2848)) s2861x0_2 s2861x2_5
private theorem p2861x0_1 : Sum (page 2861) 0 32 321988 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2861x1_2 : Sum (page 2861) 32 32 (-259426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2861x2_3 : Sum (page 2861) 64 32 (-331524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2861x1_3 : Sum (page 2861) 32 64 (-590950) := join (a:=32) (n:=32) (m:=32) (z:=(-259426)) (w:=(-331524)) p2861x1_2 p2861x2_3
private theorem p2861x0_3 : Sum (page 2861) 0 96 (-268962) := join (a:=0) (n:=32) (m:=64) (z:=321988) (w:=(-590950)) p2861x0_1 p2861x1_3
private theorem p2861x3_4 : Sum (page 2861) 96 32 235077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2861x4_5 : Sum (page 2861) 128 32 34920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2861x3_5 : Sum (page 2861) 96 64 269997 := join (a:=96) (n:=32) (m:=32) (z:=235077) (w:=34920) p2861x3_4 p2861x4_5
private theorem p2861x5_6 : Sum (page 2861) 160 32 11309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2861x6_7 : Sum (page 2861) 192 32 (-153152) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2861x5_7 : Sum (page 2861) 160 64 (-141843) := join (a:=160) (n:=32) (m:=32) (z:=11309) (w:=(-153152)) p2861x5_6 p2861x6_7
private theorem p2861x3_7 : Sum (page 2861) 96 128 128154 := join (a:=96) (n:=64) (m:=64) (z:=269997) (w:=(-141843)) p2861x3_5 p2861x5_7
private theorem p2861x0_7 : Sum (page 2861) 0 224 (-140808) := join (a:=0) (n:=96) (m:=128) (z:=(-268962)) (w:=128154) p2861x0_3 p2861x3_7
private theorem p2861x7_8 : Sum (page 2861) 224 32 169013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2861x8_9 : Sum (page 2861) 256 32 137208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2861x9_10 : Sum (page 2861) 288 32 (-243448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2861x8_10 : Sum (page 2861) 256 64 (-106240) := join (a:=256) (n:=32) (m:=32) (z:=137208) (w:=(-243448)) p2861x8_9 p2861x9_10
private theorem p2861x7_10 : Sum (page 2861) 224 96 62773 := join (a:=224) (n:=32) (m:=64) (z:=169013) (w:=(-106240)) p2861x7_8 p2861x8_10
private theorem p2861x10_11 : Sum (page 2861) 320 32 (-78598) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2861x11_12 : Sum (page 2861) 352 32 146352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2861x10_12 : Sum (page 2861) 320 64 67754 := join (a:=320) (n:=32) (m:=32) (z:=(-78598)) (w:=146352) p2861x10_11 p2861x11_12
private theorem p2861x12_13 : Sum (page 2861) 384 32 111898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2861x13_14 : Sum (page 2861) 416 23 (-55113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2861x12_14 : Sum (page 2861) 384 55 56785 := join (a:=384) (n:=32) (m:=23) (z:=111898) (w:=(-55113)) p2861x12_13 p2861x13_14
private theorem p2861x10_14 : Sum (page 2861) 320 119 124539 := join (a:=320) (n:=64) (m:=55) (z:=67754) (w:=56785) p2861x10_12 p2861x12_14
private theorem p2861x7_14 : Sum (page 2861) 224 215 187312 := join (a:=224) (n:=96) (m:=119) (z:=62773) (w:=124539) p2861x7_10 p2861x10_14
private theorem p2861x0_14 : Sum (page 2861) 0 439 46504 := join (a:=0) (n:=224) (m:=215) (z:=(-140808)) (w:=187312) p2861x0_7 p2861x7_14
private theorem r2861 : Mixed 2861 2862 := rect_one (certify (K:=777) (blocks:=439) (s:=(-1437)) (t:=46504) (by decide +kernel) s2861x0_5 p2861x0_14 (by decide +kernel))
private theorem g2861 : Mixed 2862 2879 := from_sparse (skip_interval (n:=17) (w:=0x2018102e02088201202098105e02018400e02) (by decide +kernel))
private theorem s2879x0_1 : Sum (candidate 2879) 1 192 (-3062) := checked (by decide +kernel)
private theorem s2879x1_2 : Sum (candidate 2879) 193 192 4025 := checked (by decide +kernel)
private theorem s2879x0_2 : Sum (candidate 2879) 1 384 963 := join (a:=1) (n:=192) (m:=192) (z:=(-3062)) (w:=4025) s2879x0_1 s2879x1_2
private theorem s2879x2_3 : Sum (candidate 2879) 385 192 606 := checked (by decide +kernel)
private theorem s2879x3_4 : Sum (candidate 2879) 577 192 (-3095) := checked (by decide +kernel)
private theorem s2879x4_5 : Sum (candidate 2879) 769 8 366 := checked (by decide +kernel)
private theorem s2879x3_5 : Sum (candidate 2879) 577 200 (-2729) := join (a:=577) (n:=192) (m:=8) (z:=(-3095)) (w:=366) s2879x3_4 s2879x4_5
private theorem s2879x2_5 : Sum (candidate 2879) 385 392 (-2123) := join (a:=385) (n:=192) (m:=200) (z:=606) (w:=(-2729)) s2879x2_3 s2879x3_5
private theorem s2879x0_5 : Sum (candidate 2879) 1 776 (-1160) := join (a:=1) (n:=384) (m:=392) (z:=963) (w:=(-2123)) s2879x0_2 s2879x2_5
private theorem p2879x0_1 : Sum (page 2879) 0 32 320014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2879x1_2 : Sum (page 2879) 32 32 (-257890) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2879x2_3 : Sum (page 2879) 64 32 (-329443) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2879x1_3 : Sum (page 2879) 32 64 (-587333) := join (a:=32) (n:=32) (m:=32) (z:=(-257890)) (w:=(-329443)) p2879x1_2 p2879x2_3
private theorem p2879x0_3 : Sum (page 2879) 0 96 (-267319) := join (a:=0) (n:=32) (m:=64) (z:=320014) (w:=(-587333)) p2879x0_1 p2879x1_3
private theorem p2879x3_4 : Sum (page 2879) 96 32 233640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2879x4_5 : Sum (page 2879) 128 32 34695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2879x3_5 : Sum (page 2879) 96 64 268335 := join (a:=96) (n:=32) (m:=32) (z:=233640) (w:=34695) p2879x3_4 p2879x4_5
private theorem p2879x5_6 : Sum (page 2879) 160 32 11268 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2879x6_7 : Sum (page 2879) 192 32 (-152248) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2879x5_7 : Sum (page 2879) 160 64 (-140980) := join (a:=160) (n:=32) (m:=32) (z:=11268) (w:=(-152248)) p2879x5_6 p2879x6_7
private theorem p2879x3_7 : Sum (page 2879) 96 128 127355 := join (a:=96) (n:=64) (m:=64) (z:=268335) (w:=(-140980)) p2879x3_5 p2879x5_7
private theorem p2879x0_7 : Sum (page 2879) 0 224 (-139964) := join (a:=0) (n:=96) (m:=128) (z:=(-267319)) (w:=127355) p2879x0_3 p2879x3_7
private theorem p2879x7_8 : Sum (page 2879) 224 32 167993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2879x8_9 : Sum (page 2879) 256 32 136267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2879x9_10 : Sum (page 2879) 288 32 (-241945) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2879x8_10 : Sum (page 2879) 256 64 (-105678) := join (a:=256) (n:=32) (m:=32) (z:=136267) (w:=(-241945)) p2879x8_9 p2879x9_10
private theorem p2879x7_10 : Sum (page 2879) 224 96 62315 := join (a:=224) (n:=32) (m:=64) (z:=167993) (w:=(-105678)) p2879x7_8 p2879x8_10
private theorem p2879x10_11 : Sum (page 2879) 320 32 (-78039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2879x11_12 : Sum (page 2879) 352 32 145453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2879x10_12 : Sum (page 2879) 320 64 67414 := join (a:=320) (n:=32) (m:=32) (z:=(-78039)) (w:=145453) p2879x10_11 p2879x11_12
private theorem p2879x12_13 : Sum (page 2879) 384 32 111105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2879x13_14 : Sum (page 2879) 416 21 (-87293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2879x12_14 : Sum (page 2879) 384 53 23812 := join (a:=384) (n:=32) (m:=21) (z:=111105) (w:=(-87293)) p2879x12_13 p2879x13_14
private theorem p2879x10_14 : Sum (page 2879) 320 117 91226 := join (a:=320) (n:=64) (m:=53) (z:=67414) (w:=23812) p2879x10_12 p2879x12_14
private theorem p2879x7_14 : Sum (page 2879) 224 213 153541 := join (a:=224) (n:=96) (m:=117) (z:=62315) (w:=91226) p2879x7_10 p2879x10_14
private theorem p2879x0_14 : Sum (page 2879) 0 437 13577 := join (a:=0) (n:=224) (m:=213) (z:=(-139964)) (w:=153541) p2879x0_7 p2879x7_14
private theorem r2879 : Mixed 2879 2880 := rect_one (certify (K:=776) (blocks:=437) (s:=(-1160)) (t:=13577) (by decide +kernel) s2879x0_5 p2879x0_14 (by decide +kernel))
private theorem g2879 : Mixed 2880 2887 := from_sparse (skip_interval (n:=7) (w:=0x80a0401808562d) (by decide +kernel))
private theorem s2887x0_1 : Sum (candidate 2887) 1 192 (-2631) := checked (by decide +kernel)
private theorem s2887x1_2 : Sum (candidate 2887) 193 192 3229 := checked (by decide +kernel)
private theorem s2887x0_2 : Sum (candidate 2887) 1 384 598 := join (a:=1) (n:=192) (m:=192) (z:=(-2631)) (w:=3229) s2887x0_1 s2887x1_2
private theorem s2887x2_3 : Sum (candidate 2887) 385 192 298 := checked (by decide +kernel)
private theorem s2887x3_4 : Sum (candidate 2887) 577 192 (-2488) := checked (by decide +kernel)
private theorem s2887x4_5 : Sum (candidate 2887) 769 6 288 := checked (by decide +kernel)
private theorem s2887x3_5 : Sum (candidate 2887) 577 198 (-2200) := join (a:=577) (n:=192) (m:=6) (z:=(-2488)) (w:=288) s2887x3_4 s2887x4_5
private theorem s2887x2_5 : Sum (candidate 2887) 385 390 (-1902) := join (a:=385) (n:=192) (m:=198) (z:=298) (w:=(-2200)) s2887x2_3 s2887x3_5
private theorem s2887x0_5 : Sum (candidate 2887) 1 774 (-1304) := join (a:=1) (n:=384) (m:=390) (z:=598) (w:=(-1902)) s2887x0_2 s2887x2_5
private theorem p2887x0_1 : Sum (page 2887) 0 32 319120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2887x1_2 : Sum (page 2887) 32 32 (-257080) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2887x2_3 : Sum (page 2887) 64 32 (-328557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2887x1_3 : Sum (page 2887) 32 64 (-585637) := join (a:=32) (n:=32) (m:=32) (z:=(-257080)) (w:=(-328557)) p2887x1_2 p2887x2_3
private theorem p2887x0_3 : Sum (page 2887) 0 96 (-266517) := join (a:=0) (n:=32) (m:=64) (z:=319120) (w:=(-585637)) p2887x0_1 p2887x1_3
private theorem p2887x3_4 : Sum (page 2887) 96 32 233047 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2887x4_5 : Sum (page 2887) 128 32 34580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2887x3_5 : Sum (page 2887) 96 64 267627 := join (a:=96) (n:=32) (m:=32) (z:=233047) (w:=34580) p2887x3_4 p2887x4_5
private theorem p2887x5_6 : Sum (page 2887) 160 32 11228 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2887x6_7 : Sum (page 2887) 192 32 (-151815) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2887x5_7 : Sum (page 2887) 160 64 (-140587) := join (a:=160) (n:=32) (m:=32) (z:=11228) (w:=(-151815)) p2887x5_6 p2887x6_7
private theorem p2887x3_7 : Sum (page 2887) 96 128 127040 := join (a:=96) (n:=64) (m:=64) (z:=267627) (w:=(-140587)) p2887x3_5 p2887x5_7
private theorem p2887x0_7 : Sum (page 2887) 0 224 (-139477) := join (a:=0) (n:=96) (m:=128) (z:=(-266517)) (w:=127040) p2887x0_3 p2887x3_7
private theorem p2887x7_8 : Sum (page 2887) 224 32 167499 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2887x8_9 : Sum (page 2887) 256 32 135971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2887x9_10 : Sum (page 2887) 288 32 (-241326) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2887x8_10 : Sum (page 2887) 256 64 (-105355) := join (a:=256) (n:=32) (m:=32) (z:=135971) (w:=(-241326)) p2887x8_9 p2887x9_10
private theorem p2887x7_10 : Sum (page 2887) 224 96 62144 := join (a:=224) (n:=32) (m:=64) (z:=167499) (w:=(-105355)) p2887x7_8 p2887x8_10
private theorem p2887x10_11 : Sum (page 2887) 320 32 (-77741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2887x11_12 : Sum (page 2887) 352 32 144961 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2887x10_12 : Sum (page 2887) 320 64 67220 := join (a:=320) (n:=32) (m:=32) (z:=(-77741)) (w:=144961) p2887x10_11 p2887x11_12
private theorem p2887x12_13 : Sum (page 2887) 384 32 110898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2887x13_14 : Sum (page 2887) 416 21 (-87096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2887x12_14 : Sum (page 2887) 384 53 23802 := join (a:=384) (n:=32) (m:=21) (z:=110898) (w:=(-87096)) p2887x12_13 p2887x13_14
private theorem p2887x10_14 : Sum (page 2887) 320 117 91022 := join (a:=320) (n:=64) (m:=53) (z:=67220) (w:=23802) p2887x10_12 p2887x12_14
private theorem p2887x7_14 : Sum (page 2887) 224 213 153166 := join (a:=224) (n:=96) (m:=117) (z:=62144) (w:=91022) p2887x7_10 p2887x10_14
private theorem p2887x0_14 : Sum (page 2887) 0 437 13689 := join (a:=0) (n:=224) (m:=213) (z:=(-139477)) (w:=153166) p2887x0_7 p2887x7_14
private theorem r2887 : Mixed 2887 2888 := rect_one (certify (K:=774) (blocks:=437) (s:=(-1304)) (t:=13689) (by decide +kernel) s2887x0_5 p2887x0_14 (by decide +kernel))
private theorem g2887 : Mixed 2888 2897 := from_sparse (skip_interval (n:=9) (w:=0x10018081604188083608) (by decide +kernel))
private theorem s2897x0_1 : Sum (candidate 2897) 1 192 (-2266) := checked (by decide +kernel)
private theorem s2897x1_2 : Sum (candidate 2897) 193 192 2503 := checked (by decide +kernel)
private theorem s2897x0_2 : Sum (candidate 2897) 1 384 237 := join (a:=1) (n:=192) (m:=192) (z:=(-2266)) (w:=2503) s2897x0_1 s2897x1_2
private theorem s2897x2_3 : Sum (candidate 2897) 385 192 460 := checked (by decide +kernel)
private theorem s2897x3_4 : Sum (candidate 2897) 577 192 (-2151) := checked (by decide +kernel)
private theorem s2897x4_5 : Sum (candidate 2897) 769 5 145 := checked (by decide +kernel)
private theorem s2897x3_5 : Sum (candidate 2897) 577 197 (-2006) := join (a:=577) (n:=192) (m:=5) (z:=(-2151)) (w:=145) s2897x3_4 s2897x4_5
private theorem s2897x2_5 : Sum (candidate 2897) 385 389 (-1546) := join (a:=385) (n:=192) (m:=197) (z:=460) (w:=(-2006)) s2897x2_3 s2897x3_5
private theorem s2897x0_5 : Sum (candidate 2897) 1 773 (-1309) := join (a:=1) (n:=384) (m:=389) (z:=237) (w:=(-1546)) s2897x0_2 s2897x2_5
private theorem p2897x0_1 : Sum (page 2897) 0 32 317954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2897x1_2 : Sum (page 2897) 32 32 (-256224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2897x2_3 : Sum (page 2897) 64 32 (-327457) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2897x1_3 : Sum (page 2897) 32 64 (-583681) := join (a:=32) (n:=32) (m:=32) (z:=(-256224)) (w:=(-327457)) p2897x1_2 p2897x2_3
private theorem p2897x0_3 : Sum (page 2897) 0 96 (-265727) := join (a:=0) (n:=32) (m:=64) (z:=317954) (w:=(-583681)) p2897x0_1 p2897x1_3
private theorem p2897x3_4 : Sum (page 2897) 96 32 232182 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2897x4_5 : Sum (page 2897) 128 32 34493 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2897x3_5 : Sum (page 2897) 96 64 266675 := join (a:=96) (n:=32) (m:=32) (z:=232182) (w:=34493) p2897x3_4 p2897x4_5
private theorem p2897x5_6 : Sum (page 2897) 160 32 11207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2897x6_7 : Sum (page 2897) 192 32 (-151241) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2897x5_7 : Sum (page 2897) 160 64 (-140034) := join (a:=160) (n:=32) (m:=32) (z:=11207) (w:=(-151241)) p2897x5_6 p2897x6_7
private theorem p2897x3_7 : Sum (page 2897) 96 128 126641 := join (a:=96) (n:=64) (m:=64) (z:=266675) (w:=(-140034)) p2897x3_5 p2897x5_7
private theorem p2897x0_7 : Sum (page 2897) 0 224 (-139086) := join (a:=0) (n:=96) (m:=128) (z:=(-265727)) (w:=126641) p2897x0_3 p2897x3_7
private theorem p2897x7_8 : Sum (page 2897) 224 32 166955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2897x8_9 : Sum (page 2897) 256 32 135570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2897x9_10 : Sum (page 2897) 288 32 (-240490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2897x8_10 : Sum (page 2897) 256 64 (-104920) := join (a:=256) (n:=32) (m:=32) (z:=135570) (w:=(-240490)) p2897x8_9 p2897x9_10
private theorem p2897x7_10 : Sum (page 2897) 224 96 62035 := join (a:=224) (n:=32) (m:=64) (z:=166955) (w:=(-104920)) p2897x7_8 p2897x8_10
private theorem p2897x10_11 : Sum (page 2897) 320 32 (-77603) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2897x11_12 : Sum (page 2897) 352 32 144532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2897x10_12 : Sum (page 2897) 320 64 66929 := join (a:=320) (n:=32) (m:=32) (z:=(-77603)) (w:=144532) p2897x10_11 p2897x11_12
private theorem p2897x12_13 : Sum (page 2897) 384 32 110524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2897x13_14 : Sum (page 2897) 416 20 (-110687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2897x12_14 : Sum (page 2897) 384 52 (-163) := join (a:=384) (n:=32) (m:=20) (z:=110524) (w:=(-110687)) p2897x12_13 p2897x13_14
private theorem p2897x10_14 : Sum (page 2897) 320 116 66766 := join (a:=320) (n:=64) (m:=52) (z:=66929) (w:=(-163)) p2897x10_12 p2897x12_14
private theorem p2897x7_14 : Sum (page 2897) 224 212 128801 := join (a:=224) (n:=96) (m:=116) (z:=62035) (w:=66766) p2897x7_10 p2897x10_14
private theorem p2897x0_14 : Sum (page 2897) 0 436 (-10285) := join (a:=0) (n:=224) (m:=212) (z:=(-139086)) (w:=128801) p2897x0_7 p2897x7_14
private theorem r2897 : Mixed 2897 2898 := rect_one (certify (K:=773) (blocks:=436) (s:=(-1309)) (t:=(-10285)) (by decide +kernel) s2897x0_5 p2897x0_14 (by decide +kernel))
private theorem g2897 : Mixed 2898 2903 := from_sparse (skip_interval (n:=5) (w:=0x2018101a02) (by decide +kernel))
private theorem s2903x0_1 : Sum (candidate 2903) 1 192 (-2219) := checked (by decide +kernel)
private theorem s2903x1_2 : Sum (candidate 2903) 193 192 2381 := checked (by decide +kernel)
private theorem s2903x0_2 : Sum (candidate 2903) 1 384 162 := join (a:=1) (n:=192) (m:=192) (z:=(-2219)) (w:=2381) s2903x0_1 s2903x1_2
private theorem s2903x2_3 : Sum (candidate 2903) 385 192 455 := checked (by decide +kernel)
private theorem s2903x3_4 : Sum (candidate 2903) 577 192 (-1606) := checked (by decide +kernel)
private theorem s2903x4_5 : Sum (candidate 2903) 769 5 8 := checked (by decide +kernel)
private theorem s2903x3_5 : Sum (candidate 2903) 577 197 (-1598) := join (a:=577) (n:=192) (m:=5) (z:=(-1606)) (w:=8) s2903x3_4 s2903x4_5
private theorem s2903x2_5 : Sum (candidate 2903) 385 389 (-1143) := join (a:=385) (n:=192) (m:=197) (z:=455) (w:=(-1598)) s2903x2_3 s2903x3_5
private theorem s2903x0_5 : Sum (candidate 2903) 1 773 (-981) := join (a:=1) (n:=384) (m:=389) (z:=162) (w:=(-1143)) s2903x0_2 s2903x2_5
private theorem p2903x0_1 : Sum (page 2903) 0 32 317365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2903x1_2 : Sum (page 2903) 32 32 (-255770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2903x2_3 : Sum (page 2903) 64 32 (-326781) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2903x1_3 : Sum (page 2903) 32 64 (-582551) := join (a:=32) (n:=32) (m:=32) (z:=(-255770)) (w:=(-326781)) p2903x1_2 p2903x2_3
private theorem p2903x0_3 : Sum (page 2903) 0 96 (-265186) := join (a:=0) (n:=32) (m:=64) (z:=317365) (w:=(-582551)) p2903x0_1 p2903x1_3
private theorem p2903x3_4 : Sum (page 2903) 96 32 231720 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2903x4_5 : Sum (page 2903) 128 32 34364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2903x3_5 : Sum (page 2903) 96 64 266084 := join (a:=96) (n:=32) (m:=32) (z:=231720) (w:=34364) p2903x3_4 p2903x4_5
private theorem p2903x5_6 : Sum (page 2903) 160 32 11141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2903x6_7 : Sum (page 2903) 192 32 (-150917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2903x5_7 : Sum (page 2903) 160 64 (-139776) := join (a:=160) (n:=32) (m:=32) (z:=11141) (w:=(-150917)) p2903x5_6 p2903x6_7
private theorem p2903x3_7 : Sum (page 2903) 96 128 126308 := join (a:=96) (n:=64) (m:=64) (z:=266084) (w:=(-139776)) p2903x3_5 p2903x5_7
private theorem p2903x0_7 : Sum (page 2903) 0 224 (-138878) := join (a:=0) (n:=96) (m:=128) (z:=(-265186)) (w:=126308) p2903x0_3 p2903x3_7
private theorem p2903x7_8 : Sum (page 2903) 224 32 166545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2903x8_9 : Sum (page 2903) 256 32 135161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2903x9_10 : Sum (page 2903) 288 32 (-239954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2903x8_10 : Sum (page 2903) 256 64 (-104793) := join (a:=256) (n:=32) (m:=32) (z:=135161) (w:=(-239954)) p2903x8_9 p2903x9_10
private theorem p2903x7_10 : Sum (page 2903) 224 96 61752 := join (a:=224) (n:=32) (m:=64) (z:=166545) (w:=(-104793)) p2903x7_8 p2903x8_10
private theorem p2903x10_11 : Sum (page 2903) 320 32 (-77457) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2903x11_12 : Sum (page 2903) 352 32 144214 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2903x10_12 : Sum (page 2903) 320 64 66757 := join (a:=320) (n:=32) (m:=32) (z:=(-77457)) (w:=144214) p2903x10_11 p2903x11_12
private theorem p2903x12_13 : Sum (page 2903) 384 32 110240 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2903x13_14 : Sum (page 2903) 416 19 (-122852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2903x12_14 : Sum (page 2903) 384 51 (-12612) := join (a:=384) (n:=32) (m:=19) (z:=110240) (w:=(-122852)) p2903x12_13 p2903x13_14
private theorem p2903x10_14 : Sum (page 2903) 320 115 54145 := join (a:=320) (n:=64) (m:=51) (z:=66757) (w:=(-12612)) p2903x10_12 p2903x12_14
private theorem p2903x7_14 : Sum (page 2903) 224 211 115897 := join (a:=224) (n:=96) (m:=115) (z:=61752) (w:=54145) p2903x7_10 p2903x10_14
private theorem p2903x0_14 : Sum (page 2903) 0 435 (-22981) := join (a:=0) (n:=224) (m:=211) (z:=(-138878)) (w:=115897) p2903x0_7 p2903x7_14
private theorem r2903 : Mixed 2903 2904 := rect_one (certify (K:=773) (blocks:=435) (s:=(-981)) (t:=(-22981)) (by decide +kernel) s2903x0_5 p2903x0_14 (by decide +kernel))
private theorem g2903 : Mixed 2904 2909 := from_sparse (skip_interval (n:=5) (w:=0x4048080a08) (by decide +kernel))
private theorem s2909x0_1 : Sum (candidate 2909) 1 192 (-1742) := checked (by decide +kernel)
private theorem s2909x1_2 : Sum (candidate 2909) 193 192 1675 := checked (by decide +kernel)
private theorem s2909x0_2 : Sum (candidate 2909) 1 384 (-67) := join (a:=1) (n:=192) (m:=192) (z:=(-1742)) (w:=1675) s2909x0_1 s2909x1_2
private theorem s2909x2_3 : Sum (candidate 2909) 385 192 297 := checked (by decide +kernel)
private theorem s2909x3_4 : Sum (candidate 2909) 577 192 (-1347) := checked (by decide +kernel)
private theorem s2909x4_5 : Sum (candidate 2909) 769 3 (-43) := checked (by decide +kernel)
private theorem s2909x3_5 : Sum (candidate 2909) 577 195 (-1390) := join (a:=577) (n:=192) (m:=3) (z:=(-1347)) (w:=(-43)) s2909x3_4 s2909x4_5
private theorem s2909x2_5 : Sum (candidate 2909) 385 387 (-1093) := join (a:=385) (n:=192) (m:=195) (z:=297) (w:=(-1390)) s2909x2_3 s2909x3_5
private theorem s2909x0_5 : Sum (candidate 2909) 1 771 (-1160) := join (a:=1) (n:=384) (m:=387) (z:=(-67)) (w:=(-1093)) s2909x0_2 s2909x2_5
private theorem p2909x0_1 : Sum (page 2909) 0 32 316669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2909x1_2 : Sum (page 2909) 32 32 (-255155) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2909x2_3 : Sum (page 2909) 64 32 (-326056) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2909x1_3 : Sum (page 2909) 32 64 (-581211) := join (a:=32) (n:=32) (m:=32) (z:=(-255155)) (w:=(-326056)) p2909x1_2 p2909x2_3
private theorem p2909x0_3 : Sum (page 2909) 0 96 (-264542) := join (a:=0) (n:=32) (m:=64) (z:=316669) (w:=(-581211)) p2909x0_1 p2909x1_3
private theorem p2909x3_4 : Sum (page 2909) 96 32 231288 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2909x4_5 : Sum (page 2909) 128 32 34364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2909x3_5 : Sum (page 2909) 96 64 265652 := join (a:=96) (n:=32) (m:=32) (z:=231288) (w:=34364) p2909x3_4 p2909x4_5
private theorem p2909x5_6 : Sum (page 2909) 160 32 11160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2909x6_7 : Sum (page 2909) 192 32 (-150600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2909x5_7 : Sum (page 2909) 160 64 (-139440) := join (a:=160) (n:=32) (m:=32) (z:=11160) (w:=(-150600)) p2909x5_6 p2909x6_7
private theorem p2909x3_7 : Sum (page 2909) 96 128 126212 := join (a:=96) (n:=64) (m:=64) (z:=265652) (w:=(-139440)) p2909x3_5 p2909x5_7
private theorem p2909x0_7 : Sum (page 2909) 0 224 (-138330) := join (a:=0) (n:=96) (m:=128) (z:=(-264542)) (w:=126212) p2909x0_3 p2909x3_7
private theorem p2909x7_8 : Sum (page 2909) 224 32 166186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2909x8_9 : Sum (page 2909) 256 32 134903 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2909x9_10 : Sum (page 2909) 288 32 (-239528) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2909x8_10 : Sum (page 2909) 256 64 (-104625) := join (a:=256) (n:=32) (m:=32) (z:=134903) (w:=(-239528)) p2909x8_9 p2909x9_10
private theorem p2909x7_10 : Sum (page 2909) 224 96 61561 := join (a:=224) (n:=32) (m:=64) (z:=166186) (w:=(-104625)) p2909x7_8 p2909x8_10
private theorem p2909x10_11 : Sum (page 2909) 320 32 (-77288) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2909x11_12 : Sum (page 2909) 352 32 143865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2909x10_12 : Sum (page 2909) 320 64 66577 := join (a:=320) (n:=32) (m:=32) (z:=(-77288)) (w:=143865) p2909x10_11 p2909x11_12
private theorem p2909x12_13 : Sum (page 2909) 384 32 110053 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2909x13_14 : Sum (page 2909) 416 19 (-122601) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2909x12_14 : Sum (page 2909) 384 51 (-12548) := join (a:=384) (n:=32) (m:=19) (z:=110053) (w:=(-122601)) p2909x12_13 p2909x13_14
private theorem p2909x10_14 : Sum (page 2909) 320 115 54029 := join (a:=320) (n:=64) (m:=51) (z:=66577) (w:=(-12548)) p2909x10_12 p2909x12_14
private theorem p2909x7_14 : Sum (page 2909) 224 211 115590 := join (a:=224) (n:=96) (m:=115) (z:=61561) (w:=54029) p2909x7_10 p2909x10_14
private theorem p2909x0_14 : Sum (page 2909) 0 435 (-22740) := join (a:=0) (n:=224) (m:=211) (z:=(-138330)) (w:=115590) p2909x0_7 p2909x7_14
private theorem r2909 : Mixed 2909 2910 := rect_one (certify (K:=771) (blocks:=435) (s:=(-1160)) (t:=(-22740)) (by decide +kernel) s2909x0_5 p2909x0_14 (by decide +kernel))
private theorem g2909 : Mixed 2910 2917 := from_sparse (skip_interval (n:=7) (w:=0x100a02018805202) (by decide +kernel))
private theorem s2917x0_1 : Sum (candidate 2917) 1 192 (-1554) := checked (by decide +kernel)
private theorem s2917x1_2 : Sum (candidate 2917) 193 192 1396 := checked (by decide +kernel)
private theorem s2917x0_2 : Sum (candidate 2917) 1 384 (-158) := join (a:=1) (n:=192) (m:=192) (z:=(-1554)) (w:=1396) s2917x0_1 s2917x1_2
private theorem s2917x2_3 : Sum (candidate 2917) 385 192 (-149) := checked (by decide +kernel)
private theorem s2917x3_4 : Sum (candidate 2917) 577 192 (-912) := checked (by decide +kernel)
private theorem s2917x4_5 : Sum (candidate 2917) 769 3 (-140) := checked (by decide +kernel)
private theorem s2917x3_5 : Sum (candidate 2917) 577 195 (-1052) := join (a:=577) (n:=192) (m:=3) (z:=(-912)) (w:=(-140)) s2917x3_4 s2917x4_5
private theorem s2917x2_5 : Sum (candidate 2917) 385 387 (-1201) := join (a:=385) (n:=192) (m:=195) (z:=(-149)) (w:=(-1052)) s2917x2_3 s2917x3_5
private theorem s2917x0_5 : Sum (candidate 2917) 1 771 (-1359) := join (a:=1) (n:=384) (m:=387) (z:=(-158)) (w:=(-1201)) s2917x0_2 s2917x2_5
private theorem p2917x0_1 : Sum (page 2917) 0 32 315833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2917x1_2 : Sum (page 2917) 32 32 (-254486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2917x2_3 : Sum (page 2917) 64 32 (-325139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2917x1_3 : Sum (page 2917) 32 64 (-579625) := join (a:=32) (n:=32) (m:=32) (z:=(-254486)) (w:=(-325139)) p2917x1_2 p2917x2_3
private theorem p2917x0_3 : Sum (page 2917) 0 96 (-263792) := join (a:=0) (n:=32) (m:=64) (z:=315833) (w:=(-579625)) p2917x0_1 p2917x1_3
private theorem p2917x3_4 : Sum (page 2917) 96 32 230605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2917x4_5 : Sum (page 2917) 128 32 34288 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2917x3_5 : Sum (page 2917) 96 64 264893 := join (a:=96) (n:=32) (m:=32) (z:=230605) (w:=34288) p2917x3_4 p2917x4_5
private theorem p2917x5_6 : Sum (page 2917) 160 32 11155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2917x6_7 : Sum (page 2917) 192 32 (-150217) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2917x5_7 : Sum (page 2917) 160 64 (-139062) := join (a:=160) (n:=32) (m:=32) (z:=11155) (w:=(-150217)) p2917x5_6 p2917x6_7
private theorem p2917x3_7 : Sum (page 2917) 96 128 125831 := join (a:=96) (n:=64) (m:=64) (z:=264893) (w:=(-139062)) p2917x3_5 p2917x5_7
private theorem p2917x0_7 : Sum (page 2917) 0 224 (-137961) := join (a:=0) (n:=96) (m:=128) (z:=(-263792)) (w:=125831) p2917x0_3 p2917x3_7
private theorem p2917x7_8 : Sum (page 2917) 224 32 165740 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2917x8_9 : Sum (page 2917) 256 32 134467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2917x9_10 : Sum (page 2917) 288 32 (-238860) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2917x8_10 : Sum (page 2917) 256 64 (-104393) := join (a:=256) (n:=32) (m:=32) (z:=134467) (w:=(-238860)) p2917x8_9 p2917x9_10
private theorem p2917x7_10 : Sum (page 2917) 224 96 61347 := join (a:=224) (n:=32) (m:=64) (z:=165740) (w:=(-104393)) p2917x7_8 p2917x8_10
private theorem p2917x10_11 : Sum (page 2917) 320 32 (-77009) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2917x11_12 : Sum (page 2917) 352 32 143538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2917x10_12 : Sum (page 2917) 320 64 66529 := join (a:=320) (n:=32) (m:=32) (z:=(-77009)) (w:=143538) p2917x10_11 p2917x11_12
private theorem p2917x12_13 : Sum (page 2917) 384 32 109759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2917x13_14 : Sum (page 2917) 416 18 (-122215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2917x12_14 : Sum (page 2917) 384 50 (-12456) := join (a:=384) (n:=32) (m:=18) (z:=109759) (w:=(-122215)) p2917x12_13 p2917x13_14
private theorem p2917x10_14 : Sum (page 2917) 320 114 54073 := join (a:=320) (n:=64) (m:=50) (z:=66529) (w:=(-12456)) p2917x10_12 p2917x12_14
private theorem p2917x7_14 : Sum (page 2917) 224 210 115420 := join (a:=224) (n:=96) (m:=114) (z:=61347) (w:=54073) p2917x7_10 p2917x10_14
private theorem p2917x0_14 : Sum (page 2917) 0 434 (-22541) := join (a:=0) (n:=224) (m:=210) (z:=(-137961)) (w:=115420) p2917x0_7 p2917x7_14
private theorem r2917 : Mixed 2917 2918 := rect_one (certify (K:=771) (blocks:=434) (s:=(-1359)) (t:=(-22541)) (by decide +kernel) s2917x0_5 p2917x0_14 (by decide +kernel))
private theorem g2917 : Mixed 2918 2927 := from_sparse (skip_interval (n:=9) (w:=0x2048104a020b8200602) (by decide +kernel))
private theorem s2927x0_1 : Sum (candidate 2927) 1 192 (-1667) := checked (by decide +kernel)
private theorem s2927x1_2 : Sum (candidate 2927) 193 192 1269 := checked (by decide +kernel)
private theorem s2927x0_2 : Sum (candidate 2927) 1 384 (-398) := join (a:=1) (n:=192) (m:=192) (z:=(-1667)) (w:=1269) s2927x0_1 s2927x1_2
private theorem s2927x2_3 : Sum (candidate 2927) 385 192 65 := checked (by decide +kernel)
private theorem s2927x3_4 : Sum (candidate 2927) 577 192 (-858) := checked (by decide +kernel)
private theorem s2927x2_4 : Sum (candidate 2927) 385 384 (-793) := join (a:=385) (n:=192) (m:=192) (z:=65) (w:=(-858)) s2927x2_3 s2927x3_4
private theorem s2927x0_4 : Sum (candidate 2927) 1 768 (-1191) := join (a:=1) (n:=384) (m:=384) (z:=(-398)) (w:=(-793)) s2927x0_2 s2927x2_4
private theorem p2927x0_1 : Sum (page 2927) 0 32 314743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2927x1_2 : Sum (page 2927) 32 32 (-253613) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2927x2_3 : Sum (page 2927) 64 32 (-324074) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2927x1_3 : Sum (page 2927) 32 64 (-577687) := join (a:=32) (n:=32) (m:=32) (z:=(-253613)) (w:=(-324074)) p2927x1_2 p2927x2_3
private theorem p2927x0_3 : Sum (page 2927) 0 96 (-262944) := join (a:=0) (n:=32) (m:=64) (z:=314743) (w:=(-577687)) p2927x0_1 p2927x1_3
private theorem p2927x3_4 : Sum (page 2927) 96 32 229846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2927x4_5 : Sum (page 2927) 128 32 34112 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2927x3_5 : Sum (page 2927) 96 64 263958 := join (a:=96) (n:=32) (m:=32) (z:=229846) (w:=34112) p2927x3_4 p2927x4_5
private theorem p2927x5_6 : Sum (page 2927) 160 32 11100 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2927x6_7 : Sum (page 2927) 192 32 (-149722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2927x5_7 : Sum (page 2927) 160 64 (-138622) := join (a:=160) (n:=32) (m:=32) (z:=11100) (w:=(-149722)) p2927x5_6 p2927x6_7
private theorem p2927x3_7 : Sum (page 2927) 96 128 125336 := join (a:=96) (n:=64) (m:=64) (z:=263958) (w:=(-138622)) p2927x3_5 p2927x5_7
private theorem p2927x0_7 : Sum (page 2927) 0 224 (-137608) := join (a:=0) (n:=96) (m:=128) (z:=(-262944)) (w:=125336) p2927x0_3 p2927x3_7
private theorem p2927x7_8 : Sum (page 2927) 224 32 165176 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2927x8_9 : Sum (page 2927) 256 32 134052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2927x9_10 : Sum (page 2927) 288 32 (-238027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2927x8_10 : Sum (page 2927) 256 64 (-103975) := join (a:=256) (n:=32) (m:=32) (z:=134052) (w:=(-238027)) p2927x8_9 p2927x9_10
private theorem p2927x7_10 : Sum (page 2927) 224 96 61201 := join (a:=224) (n:=32) (m:=64) (z:=165176) (w:=(-103975)) p2927x7_8 p2927x8_10
private theorem p2927x10_11 : Sum (page 2927) 320 32 (-76828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2927x11_12 : Sum (page 2927) 352 32 143046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2927x10_12 : Sum (page 2927) 320 64 66218 := join (a:=320) (n:=32) (m:=32) (z:=(-76828)) (w:=143046) p2927x10_11 p2927x11_12
private theorem p2927x12_13 : Sum (page 2927) 384 32 109410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2927x13_14 : Sum (page 2927) 416 18 (-121837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2927x12_14 : Sum (page 2927) 384 50 (-12427) := join (a:=384) (n:=32) (m:=18) (z:=109410) (w:=(-121837)) p2927x12_13 p2927x13_14
private theorem p2927x10_14 : Sum (page 2927) 320 114 53791 := join (a:=320) (n:=64) (m:=50) (z:=66218) (w:=(-12427)) p2927x10_12 p2927x12_14
private theorem p2927x7_14 : Sum (page 2927) 224 210 114992 := join (a:=224) (n:=96) (m:=114) (z:=61201) (w:=53791) p2927x7_10 p2927x10_14
private theorem p2927x0_14 : Sum (page 2927) 0 434 (-22616) := join (a:=0) (n:=224) (m:=210) (z:=(-137608)) (w:=114992) p2927x0_7 p2927x7_14
private theorem r2927 : Mixed 2927 2928 := rect_one (certify (K:=768) (blocks:=434) (s:=(-1191)) (t:=(-22616)) (by decide +kernel) s2927x0_4 p2927x0_14 (by decide +kernel))
private theorem g2927 : Mixed 2928 2939 := from_sparse (skip_interval (n:=11) (w:=0x80608028080e04018083a10) (by decide +kernel))
private theorem s2939x0_1 : Sum (candidate 2939) 1 192 (-631) := checked (by decide +kernel)
private theorem s2939x1_2 : Sum (candidate 2939) 193 192 214 := checked (by decide +kernel)
private theorem s2939x0_2 : Sum (candidate 2939) 1 384 (-417) := join (a:=1) (n:=192) (m:=192) (z:=(-631)) (w:=214) s2939x0_1 s2939x1_2
private theorem s2939x2_3 : Sum (candidate 2939) 385 192 (-273) := checked (by decide +kernel)
private theorem s2939x3_4 : Sum (candidate 2939) 577 191 (-552) := checked (by decide +kernel)
private theorem s2939x2_4 : Sum (candidate 2939) 385 383 (-825) := join (a:=385) (n:=192) (m:=191) (z:=(-273)) (w:=(-552)) s2939x2_3 s2939x3_4
private theorem s2939x0_4 : Sum (candidate 2939) 1 767 (-1242) := join (a:=1) (n:=384) (m:=383) (z:=(-417)) (w:=(-825)) s2939x0_2 s2939x2_4
private theorem p2939x0_1 : Sum (page 2939) 0 32 313421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2939x1_2 : Sum (page 2939) 32 32 (-252618) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2939x2_3 : Sum (page 2939) 64 32 (-322756) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2939x1_3 : Sum (page 2939) 32 64 (-575374) := join (a:=32) (n:=32) (m:=32) (z:=(-252618)) (w:=(-322756)) p2939x1_2 p2939x2_3
private theorem p2939x0_3 : Sum (page 2939) 0 96 (-261953) := join (a:=0) (n:=32) (m:=64) (z:=313421) (w:=(-575374)) p2939x0_1 p2939x1_3
private theorem p2939x3_4 : Sum (page 2939) 96 32 228938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2939x4_5 : Sum (page 2939) 128 32 33975 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2939x3_5 : Sum (page 2939) 96 64 262913 := join (a:=96) (n:=32) (m:=32) (z:=228938) (w:=33975) p2939x3_4 p2939x4_5
private theorem p2939x5_6 : Sum (page 2939) 160 32 11010 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2939x6_7 : Sum (page 2939) 192 32 (-149083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2939x5_7 : Sum (page 2939) 160 64 (-138073) := join (a:=160) (n:=32) (m:=32) (z:=11010) (w:=(-149083)) p2939x5_6 p2939x6_7
private theorem p2939x3_7 : Sum (page 2939) 96 128 124840 := join (a:=96) (n:=64) (m:=64) (z:=262913) (w:=(-138073)) p2939x3_5 p2939x5_7
private theorem p2939x0_7 : Sum (page 2939) 0 224 (-137113) := join (a:=0) (n:=96) (m:=128) (z:=(-261953)) (w:=124840) p2939x0_3 p2939x3_7
private theorem p2939x7_8 : Sum (page 2939) 224 32 164558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2939x8_9 : Sum (page 2939) 256 32 133500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2939x9_10 : Sum (page 2939) 288 32 (-237102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2939x8_10 : Sum (page 2939) 256 64 (-103602) := join (a:=256) (n:=32) (m:=32) (z:=133500) (w:=(-237102)) p2939x8_9 p2939x9_10
private theorem p2939x7_10 : Sum (page 2939) 224 96 60956 := join (a:=224) (n:=32) (m:=64) (z:=164558) (w:=(-103602)) p2939x7_8 p2939x8_10
private theorem p2939x10_11 : Sum (page 2939) 320 32 (-76505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2939x11_12 : Sum (page 2939) 352 32 142484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2939x10_12 : Sum (page 2939) 320 64 65979 := join (a:=320) (n:=32) (m:=32) (z:=(-76505)) (w:=142484) p2939x10_11 p2939x11_12
private theorem p2939x12_13 : Sum (page 2939) 384 32 108872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2939x13_14 : Sum (page 2939) 416 17 (-124296) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2939x12_14 : Sum (page 2939) 384 49 (-15424) := join (a:=384) (n:=32) (m:=17) (z:=108872) (w:=(-124296)) p2939x12_13 p2939x13_14
private theorem p2939x10_14 : Sum (page 2939) 320 113 50555 := join (a:=320) (n:=64) (m:=49) (z:=65979) (w:=(-15424)) p2939x10_12 p2939x12_14
private theorem p2939x7_14 : Sum (page 2939) 224 209 111511 := join (a:=224) (n:=96) (m:=113) (z:=60956) (w:=50555) p2939x7_10 p2939x10_14
private theorem p2939x0_14 : Sum (page 2939) 0 433 (-25602) := join (a:=0) (n:=224) (m:=209) (z:=(-137113)) (w:=111511) p2939x0_7 p2939x7_14
private theorem r2939 : Mixed 2939 2940 := rect_one (certify (K:=767) (blocks:=433) (s:=(-1242)) (t:=(-25602)) (by decide +kernel) s2939x0_4 p2939x0_14 (by decide +kernel))
private theorem g2939 : Mixed 2940 2953 := from_sparse (skip_interval (n:=13) (w:=0x8068080604038080a170d8082204) (by decide +kernel))
private theorem s2953x0_1 : Sum (candidate 2953) 1 192 (-174) := checked (by decide +kernel)
private theorem s2953x1_2 : Sum (candidate 2953) 193 192 (-653) := checked (by decide +kernel)
private theorem s2953x0_2 : Sum (candidate 2953) 1 384 (-827) := join (a:=1) (n:=192) (m:=192) (z:=(-174)) (w:=(-653)) s2953x0_1 s2953x1_2
private theorem s2953x2_3 : Sum (candidate 2953) 385 192 (-406) := checked (by decide +kernel)
private theorem s2953x3_4 : Sum (candidate 2953) 577 189 (-232) := checked (by decide +kernel)
private theorem s2953x2_4 : Sum (candidate 2953) 385 381 (-638) := join (a:=385) (n:=192) (m:=189) (z:=(-406)) (w:=(-232)) s2953x2_3 s2953x3_4
private theorem s2953x0_4 : Sum (candidate 2953) 1 765 (-1465) := join (a:=1) (n:=384) (m:=381) (z:=(-827)) (w:=(-638)) s2953x0_2 s2953x2_4
private theorem p2953x0_1 : Sum (page 2953) 0 32 312033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2953x1_2 : Sum (page 2953) 32 32 (-251454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2953x2_3 : Sum (page 2953) 64 32 (-321269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2953x1_3 : Sum (page 2953) 32 64 (-572723) := join (a:=32) (n:=32) (m:=32) (z:=(-251454)) (w:=(-321269)) p2953x1_2 p2953x2_3
private theorem p2953x0_3 : Sum (page 2953) 0 96 (-260690) := join (a:=0) (n:=32) (m:=64) (z:=312033) (w:=(-572723)) p2953x0_1 p2953x1_3
private theorem p2953x3_4 : Sum (page 2953) 96 32 227862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2953x4_5 : Sum (page 2953) 128 32 33813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2953x3_5 : Sum (page 2953) 96 64 261675 := join (a:=96) (n:=32) (m:=32) (z:=227862) (w:=33813) p2953x3_4 p2953x4_5
private theorem p2953x5_6 : Sum (page 2953) 160 32 11018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2953x6_7 : Sum (page 2953) 192 32 (-148423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2953x5_7 : Sum (page 2953) 160 64 (-137405) := join (a:=160) (n:=32) (m:=32) (z:=11018) (w:=(-148423)) p2953x5_6 p2953x6_7
private theorem p2953x3_7 : Sum (page 2953) 96 128 124270 := join (a:=96) (n:=64) (m:=64) (z:=261675) (w:=(-137405)) p2953x3_5 p2953x5_7
private theorem p2953x0_7 : Sum (page 2953) 0 224 (-136420) := join (a:=0) (n:=96) (m:=128) (z:=(-260690)) (w:=124270) p2953x0_3 p2953x3_7
private theorem p2953x7_8 : Sum (page 2953) 224 32 163821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2953x8_9 : Sum (page 2953) 256 32 132890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2953x9_10 : Sum (page 2953) 288 32 (-235899) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2953x8_10 : Sum (page 2953) 256 64 (-103009) := join (a:=256) (n:=32) (m:=32) (z:=132890) (w:=(-235899)) p2953x8_9 p2953x9_10
private theorem p2953x7_10 : Sum (page 2953) 224 96 60812 := join (a:=224) (n:=32) (m:=64) (z:=163821) (w:=(-103009)) p2953x7_8 p2953x8_10
private theorem p2953x10_11 : Sum (page 2953) 320 32 (-76085) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2953x11_12 : Sum (page 2953) 352 32 141781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2953x10_12 : Sum (page 2953) 320 64 65696 := join (a:=320) (n:=32) (m:=32) (z:=(-76085)) (w:=141781) p2953x10_11 p2953x11_12
private theorem p2953x12_13 : Sum (page 2953) 384 32 108372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2953x13_14 : Sum (page 2953) 416 16 (-119179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2953x12_14 : Sum (page 2953) 384 48 (-10807) := join (a:=384) (n:=32) (m:=16) (z:=108372) (w:=(-119179)) p2953x12_13 p2953x13_14
private theorem p2953x10_14 : Sum (page 2953) 320 112 54889 := join (a:=320) (n:=64) (m:=48) (z:=65696) (w:=(-10807)) p2953x10_12 p2953x12_14
private theorem p2953x7_14 : Sum (page 2953) 224 208 115701 := join (a:=224) (n:=96) (m:=112) (z:=60812) (w:=54889) p2953x7_10 p2953x10_14
private theorem p2953x0_14 : Sum (page 2953) 0 432 (-20719) := join (a:=0) (n:=224) (m:=208) (z:=(-136420)) (w:=115701) p2953x0_7 p2953x7_14
private theorem r2953 : Mixed 2953 2954 := rect_one (certify (K:=765) (blocks:=432) (s:=(-1465)) (t:=(-20719)) (by decide +kernel) s2953x0_4 p2953x0_14 (by decide +kernel))
private theorem g2953 : Mixed 2954 2957 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s2957x0_1 : Sum (candidate 2957) 1 192 (-567) := checked (by decide +kernel)
private theorem s2957x1_2 : Sum (candidate 2957) 193 192 (-329) := checked (by decide +kernel)
private theorem s2957x0_2 : Sum (candidate 2957) 1 384 (-896) := join (a:=1) (n:=192) (m:=192) (z:=(-567)) (w:=(-329)) s2957x0_1 s2957x1_2
private theorem s2957x2_3 : Sum (candidate 2957) 385 192 (-434) := checked (by decide +kernel)
private theorem s2957x3_4 : Sum (candidate 2957) 577 190 (-121) := checked (by decide +kernel)
private theorem s2957x2_4 : Sum (candidate 2957) 385 382 (-555) := join (a:=385) (n:=192) (m:=190) (z:=(-434)) (w:=(-121)) s2957x2_3 s2957x3_4
private theorem s2957x0_4 : Sum (candidate 2957) 1 766 (-1451) := join (a:=1) (n:=384) (m:=382) (z:=(-896)) (w:=(-555)) s2957x0_2 s2957x2_4
private theorem p2957x0_1 : Sum (page 2957) 0 32 311488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2957x1_2 : Sum (page 2957) 32 32 (-251037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2957x2_3 : Sum (page 2957) 64 32 (-320744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2957x1_3 : Sum (page 2957) 32 64 (-571781) := join (a:=32) (n:=32) (m:=32) (z:=(-251037)) (w:=(-320744)) p2957x1_2 p2957x2_3
private theorem p2957x0_3 : Sum (page 2957) 0 96 (-260293) := join (a:=0) (n:=32) (m:=64) (z:=311488) (w:=(-571781)) p2957x0_1 p2957x1_3
private theorem p2957x3_4 : Sum (page 2957) 96 32 227519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2957x4_5 : Sum (page 2957) 128 32 33783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2957x3_5 : Sum (page 2957) 96 64 261302 := join (a:=96) (n:=32) (m:=32) (z:=227519) (w:=33783) p2957x3_4 p2957x4_5
private theorem p2957x5_6 : Sum (page 2957) 160 32 10997 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2957x6_7 : Sum (page 2957) 192 32 (-148164) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2957x5_7 : Sum (page 2957) 160 64 (-137167) := join (a:=160) (n:=32) (m:=32) (z:=10997) (w:=(-148164)) p2957x5_6 p2957x6_7
private theorem p2957x3_7 : Sum (page 2957) 96 128 124135 := join (a:=96) (n:=64) (m:=64) (z:=261302) (w:=(-137167)) p2957x3_5 p2957x5_7
private theorem p2957x0_7 : Sum (page 2957) 0 224 (-136158) := join (a:=0) (n:=96) (m:=128) (z:=(-260293)) (w:=124135) p2957x0_3 p2957x3_7
private theorem p2957x7_8 : Sum (page 2957) 224 32 163602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2957x8_9 : Sum (page 2957) 256 32 132680 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2957x9_10 : Sum (page 2957) 288 32 (-235596) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2957x8_10 : Sum (page 2957) 256 64 (-102916) := join (a:=256) (n:=32) (m:=32) (z:=132680) (w:=(-235596)) p2957x8_9 p2957x9_10
private theorem p2957x7_10 : Sum (page 2957) 224 96 60686 := join (a:=224) (n:=32) (m:=64) (z:=163602) (w:=(-102916)) p2957x7_8 p2957x8_10
private theorem p2957x10_11 : Sum (page 2957) 320 32 (-75987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2957x11_12 : Sum (page 2957) 352 32 141553 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2957x10_12 : Sum (page 2957) 320 64 65566 := join (a:=320) (n:=32) (m:=32) (z:=(-75987)) (w:=141553) p2957x10_11 p2957x11_12
private theorem p2957x12_13 : Sum (page 2957) 384 32 108223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2957x13_14 : Sum (page 2957) 416 15 (-107589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2957x12_14 : Sum (page 2957) 384 47 634 := join (a:=384) (n:=32) (m:=15) (z:=108223) (w:=(-107589)) p2957x12_13 p2957x13_14
private theorem p2957x10_14 : Sum (page 2957) 320 111 66200 := join (a:=320) (n:=64) (m:=47) (z:=65566) (w:=634) p2957x10_12 p2957x12_14
private theorem p2957x7_14 : Sum (page 2957) 224 207 126886 := join (a:=224) (n:=96) (m:=111) (z:=60686) (w:=66200) p2957x7_10 p2957x10_14
private theorem p2957x0_14 : Sum (page 2957) 0 431 (-9272) := join (a:=0) (n:=224) (m:=207) (z:=(-136158)) (w:=126886) p2957x0_7 p2957x7_14
private theorem r2957 : Mixed 2957 2958 := rect_one (certify (K:=766) (blocks:=431) (s:=(-1451)) (t:=(-9272)) (by decide +kernel) s2957x0_4 p2957x0_14 (by decide +kernel))
private theorem g2957 : Mixed 2958 2963 := from_sparse (skip_interval (n:=5) (w:=0x2048401602) (by decide +kernel))
private theorem s2963x0_1 : Sum (candidate 2963) 1 192 (-486) := checked (by decide +kernel)
private theorem s2963x1_2 : Sum (candidate 2963) 193 192 (-367) := checked (by decide +kernel)
private theorem s2963x0_2 : Sum (candidate 2963) 1 384 (-853) := join (a:=1) (n:=192) (m:=192) (z:=(-486)) (w:=(-367)) s2963x0_1 s2963x1_2
private theorem s2963x2_3 : Sum (candidate 2963) 385 192 (-466) := checked (by decide +kernel)
private theorem s2963x3_4 : Sum (candidate 2963) 577 188 (-93) := checked (by decide +kernel)
private theorem s2963x2_4 : Sum (candidate 2963) 385 380 (-559) := join (a:=385) (n:=192) (m:=188) (z:=(-466)) (w:=(-93)) s2963x2_3 s2963x3_4
private theorem s2963x0_4 : Sum (candidate 2963) 1 764 (-1412) := join (a:=1) (n:=384) (m:=380) (z:=(-853)) (w:=(-559)) s2963x0_2 s2963x2_4
private theorem p2963x0_1 : Sum (page 2963) 0 32 310898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2963x1_2 : Sum (page 2963) 32 32 (-250566) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2963x2_3 : Sum (page 2963) 64 32 (-320149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2963x1_3 : Sum (page 2963) 32 64 (-570715) := join (a:=32) (n:=32) (m:=32) (z:=(-250566)) (w:=(-320149)) p2963x1_2 p2963x2_3
private theorem p2963x0_3 : Sum (page 2963) 0 96 (-259817) := join (a:=0) (n:=32) (m:=64) (z:=310898) (w:=(-570715)) p2963x0_1 p2963x1_3
private theorem p2963x3_4 : Sum (page 2963) 96 32 227033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2963x4_5 : Sum (page 2963) 128 32 33670 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2963x3_5 : Sum (page 2963) 96 64 260703 := join (a:=96) (n:=32) (m:=32) (z:=227033) (w:=33670) p2963x3_4 p2963x4_5
private theorem p2963x5_6 : Sum (page 2963) 160 32 10897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2963x6_7 : Sum (page 2963) 192 32 (-147893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2963x5_7 : Sum (page 2963) 160 64 (-136996) := join (a:=160) (n:=32) (m:=32) (z:=10897) (w:=(-147893)) p2963x5_6 p2963x6_7
private theorem p2963x3_7 : Sum (page 2963) 96 128 123707 := join (a:=96) (n:=64) (m:=64) (z:=260703) (w:=(-136996)) p2963x3_5 p2963x5_7
private theorem p2963x0_7 : Sum (page 2963) 0 224 (-136110) := join (a:=0) (n:=96) (m:=128) (z:=(-259817)) (w:=123707) p2963x0_3 p2963x3_7
private theorem p2963x7_8 : Sum (page 2963) 224 32 163189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2963x8_9 : Sum (page 2963) 256 32 132462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2963x9_10 : Sum (page 2963) 288 32 (-235116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2963x8_10 : Sum (page 2963) 256 64 (-102654) := join (a:=256) (n:=32) (m:=32) (z:=132462) (w:=(-235116)) p2963x8_9 p2963x9_10
private theorem p2963x7_10 : Sum (page 2963) 224 96 60535 := join (a:=224) (n:=32) (m:=64) (z:=163189) (w:=(-102654)) p2963x7_8 p2963x8_10
private theorem p2963x10_11 : Sum (page 2963) 320 32 (-75803) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2963x11_12 : Sum (page 2963) 352 32 141355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2963x10_12 : Sum (page 2963) 320 64 65552 := join (a:=320) (n:=32) (m:=32) (z:=(-75803)) (w:=141355) p2963x10_11 p2963x11_12
private theorem p2963x12_13 : Sum (page 2963) 384 32 108094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2963x13_14 : Sum (page 2963) 416 15 (-107354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2963x12_14 : Sum (page 2963) 384 47 740 := join (a:=384) (n:=32) (m:=15) (z:=108094) (w:=(-107354)) p2963x12_13 p2963x13_14
private theorem p2963x10_14 : Sum (page 2963) 320 111 66292 := join (a:=320) (n:=64) (m:=47) (z:=65552) (w:=740) p2963x10_12 p2963x12_14
private theorem p2963x7_14 : Sum (page 2963) 224 207 126827 := join (a:=224) (n:=96) (m:=111) (z:=60535) (w:=66292) p2963x7_10 p2963x10_14
private theorem p2963x0_14 : Sum (page 2963) 0 431 (-9283) := join (a:=0) (n:=224) (m:=207) (z:=(-136110)) (w:=126827) p2963x0_7 p2963x7_14
private theorem r2963 : Mixed 2963 2964 := rect_one (certify (K:=764) (blocks:=431) (s:=(-1412)) (t:=(-9283)) (by decide +kernel) s2963x0_4 p2963x0_14 (by decide +kernel))
private theorem g2963 : Mixed 2964 2969 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s2969x0_1 : Sum (candidate 2969) 1 192 27 := checked (by decide +kernel)
private theorem s2969x1_2 : Sum (candidate 2969) 193 192 (-1227) := checked (by decide +kernel)
private theorem s2969x0_2 : Sum (candidate 2969) 1 384 (-1200) := join (a:=1) (n:=192) (m:=192) (z:=27) (w:=(-1227)) s2969x0_1 s2969x1_2
private theorem s2969x2_3 : Sum (candidate 2969) 385 192 (-408) := checked (by decide +kernel)
private theorem s2969x3_4 : Sum (candidate 2969) 577 187 184 := checked (by decide +kernel)
private theorem s2969x2_4 : Sum (candidate 2969) 385 379 (-224) := join (a:=385) (n:=192) (m:=187) (z:=(-408)) (w:=184) s2969x2_3 s2969x3_4
private theorem s2969x0_4 : Sum (candidate 2969) 1 763 (-1424) := join (a:=1) (n:=384) (m:=379) (z:=(-1200)) (w:=(-224)) s2969x0_2 s2969x2_4
private theorem p2969x0_1 : Sum (page 2969) 0 32 310264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2969x1_2 : Sum (page 2969) 32 32 (-250001) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2969x2_3 : Sum (page 2969) 64 32 (-319447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2969x1_3 : Sum (page 2969) 32 64 (-569448) := join (a:=32) (n:=32) (m:=32) (z:=(-250001)) (w:=(-319447)) p2969x1_2 p2969x2_3
private theorem p2969x0_3 : Sum (page 2969) 0 96 (-259184) := join (a:=0) (n:=32) (m:=64) (z:=310264) (w:=(-569448)) p2969x0_1 p2969x1_3
private theorem p2969x3_4 : Sum (page 2969) 96 32 226536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2969x4_5 : Sum (page 2969) 128 32 33658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2969x3_5 : Sum (page 2969) 96 64 260194 := join (a:=96) (n:=32) (m:=32) (z:=226536) (w:=33658) p2969x3_4 p2969x4_5
private theorem p2969x5_6 : Sum (page 2969) 160 32 10919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2969x6_7 : Sum (page 2969) 192 32 (-147534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2969x5_7 : Sum (page 2969) 160 64 (-136615) := join (a:=160) (n:=32) (m:=32) (z:=10919) (w:=(-147534)) p2969x5_6 p2969x6_7
private theorem p2969x3_7 : Sum (page 2969) 96 128 123579 := join (a:=96) (n:=64) (m:=64) (z:=260194) (w:=(-136615)) p2969x3_5 p2969x5_7
private theorem p2969x0_7 : Sum (page 2969) 0 224 (-135605) := join (a:=0) (n:=96) (m:=128) (z:=(-259184)) (w:=123579) p2969x0_3 p2969x3_7
private theorem p2969x7_8 : Sum (page 2969) 224 32 162859 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2969x8_9 : Sum (page 2969) 256 32 132137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2969x9_10 : Sum (page 2969) 288 32 (-234645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2969x8_10 : Sum (page 2969) 256 64 (-102508) := join (a:=256) (n:=32) (m:=32) (z:=132137) (w:=(-234645)) p2969x8_9 p2969x9_10
private theorem p2969x7_10 : Sum (page 2969) 224 96 60351 := join (a:=224) (n:=32) (m:=64) (z:=162859) (w:=(-102508)) p2969x7_8 p2969x8_10
private theorem p2969x10_11 : Sum (page 2969) 320 32 (-75631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2969x11_12 : Sum (page 2969) 352 32 140999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2969x10_12 : Sum (page 2969) 320 64 65368 := join (a:=320) (n:=32) (m:=32) (z:=(-75631)) (w:=140999) p2969x10_11 p2969x11_12
private theorem p2969x12_13 : Sum (page 2969) 384 32 107743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2969x13_14 : Sum (page 2969) 416 15 (-107114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2969x12_14 : Sum (page 2969) 384 47 629 := join (a:=384) (n:=32) (m:=15) (z:=107743) (w:=(-107114)) p2969x12_13 p2969x13_14
private theorem p2969x10_14 : Sum (page 2969) 320 111 65997 := join (a:=320) (n:=64) (m:=47) (z:=65368) (w:=629) p2969x10_12 p2969x12_14
private theorem p2969x7_14 : Sum (page 2969) 224 207 126348 := join (a:=224) (n:=96) (m:=111) (z:=60351) (w:=65997) p2969x7_10 p2969x10_14
private theorem p2969x0_14 : Sum (page 2969) 0 431 (-9257) := join (a:=0) (n:=224) (m:=207) (z:=(-135605)) (w:=126348) p2969x0_7 p2969x7_14
private theorem r2969 : Mixed 2969 2970 := rect_one (certify (K:=763) (blocks:=431) (s:=(-1424)) (t:=(-9257)) (by decide +kernel) s2969x0_4 p2969x0_14 (by decide +kernel))
private theorem g2969 : Mixed 2970 2971 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s2971x0_1 : Sum (candidate 2971) 1 192 (-75) := checked (by decide +kernel)
private theorem s2971x1_2 : Sum (candidate 2971) 193 192 (-1094) := checked (by decide +kernel)
private theorem s2971x0_2 : Sum (candidate 2971) 1 384 (-1169) := join (a:=1) (n:=192) (m:=192) (z:=(-75)) (w:=(-1094)) s2971x0_1 s2971x1_2
private theorem s2971x2_3 : Sum (candidate 2971) 385 192 (-449) := checked (by decide +kernel)
private theorem s2971x3_4 : Sum (candidate 2971) 577 188 108 := checked (by decide +kernel)
private theorem s2971x2_4 : Sum (candidate 2971) 385 380 (-341) := join (a:=385) (n:=192) (m:=188) (z:=(-449)) (w:=108) s2971x2_3 s2971x3_4
private theorem s2971x0_4 : Sum (candidate 2971) 1 764 (-1510) := join (a:=1) (n:=384) (m:=380) (z:=(-1169)) (w:=(-341)) s2971x0_2 s2971x2_4
private theorem p2971x0_1 : Sum (page 2971) 0 32 310038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2971x1_2 : Sum (page 2971) 32 32 (-249813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2971x2_3 : Sum (page 2971) 64 32 (-319240) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2971x1_3 : Sum (page 2971) 32 64 (-569053) := join (a:=32) (n:=32) (m:=32) (z:=(-249813)) (w:=(-319240)) p2971x1_2 p2971x2_3
private theorem p2971x0_3 : Sum (page 2971) 0 96 (-259015) := join (a:=0) (n:=32) (m:=64) (z:=310038) (w:=(-569053)) p2971x0_1 p2971x1_3
private theorem p2971x3_4 : Sum (page 2971) 96 32 226396 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2971x4_5 : Sum (page 2971) 128 32 33677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2971x3_5 : Sum (page 2971) 96 64 260073 := join (a:=96) (n:=32) (m:=32) (z:=226396) (w:=33677) p2971x3_4 p2971x4_5
private theorem p2971x5_6 : Sum (page 2971) 160 32 10862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2971x6_7 : Sum (page 2971) 192 32 (-147425) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2971x5_7 : Sum (page 2971) 160 64 (-136563) := join (a:=160) (n:=32) (m:=32) (z:=10862) (w:=(-147425)) p2971x5_6 p2971x6_7
private theorem p2971x3_7 : Sum (page 2971) 96 128 123510 := join (a:=96) (n:=64) (m:=64) (z:=260073) (w:=(-136563)) p2971x3_5 p2971x5_7
private theorem p2971x0_7 : Sum (page 2971) 0 224 (-135505) := join (a:=0) (n:=96) (m:=128) (z:=(-259015)) (w:=123510) p2971x0_3 p2971x3_7
private theorem p2971x7_8 : Sum (page 2971) 224 32 162785 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2971x8_9 : Sum (page 2971) 256 32 132101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2971x9_10 : Sum (page 2971) 288 32 (-234418) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2971x8_10 : Sum (page 2971) 256 64 (-102317) := join (a:=256) (n:=32) (m:=32) (z:=132101) (w:=(-234418)) p2971x8_9 p2971x9_10
private theorem p2971x7_10 : Sum (page 2971) 224 96 60468 := join (a:=224) (n:=32) (m:=64) (z:=162785) (w:=(-102317)) p2971x7_8 p2971x8_10
private theorem p2971x10_11 : Sum (page 2971) 320 32 (-75678) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2971x11_12 : Sum (page 2971) 352 32 140908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2971x10_12 : Sum (page 2971) 320 64 65230 := join (a:=320) (n:=32) (m:=32) (z:=(-75678)) (w:=140908) p2971x10_11 p2971x11_12
private theorem p2971x12_13 : Sum (page 2971) 384 32 107708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2971x13_14 : Sum (page 2971) 416 14 (-104794) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2971x12_14 : Sum (page 2971) 384 46 2914 := join (a:=384) (n:=32) (m:=14) (z:=107708) (w:=(-104794)) p2971x12_13 p2971x13_14
private theorem p2971x10_14 : Sum (page 2971) 320 110 68144 := join (a:=320) (n:=64) (m:=46) (z:=65230) (w:=2914) p2971x10_12 p2971x12_14
private theorem p2971x7_14 : Sum (page 2971) 224 206 128612 := join (a:=224) (n:=96) (m:=110) (z:=60468) (w:=68144) p2971x7_10 p2971x10_14
private theorem p2971x0_14 : Sum (page 2971) 0 430 (-6893) := join (a:=0) (n:=224) (m:=206) (z:=(-135505)) (w:=128612) p2971x0_7 p2971x7_14
private theorem r2971 : Mixed 2971 2972 := rect_one (certify (K:=764) (blocks:=430) (s:=(-1510)) (t:=(-6893)) (by decide +kernel) s2971x0_4 p2971x0_14 (by decide +kernel))
private theorem g2971 : Mixed 2972 2999 := from_sparse (skip_interval (n:=27) (w:=0x84a040280852100180862040e8080608098081604048081a200c8080604) (by decide +kernel))
private theorem s2999x0_1 : Sum (candidate 2999) 1 192 522 := checked (by decide +kernel)
private theorem s2999x1_2 : Sum (candidate 2999) 193 192 (-1806) := checked (by decide +kernel)
private theorem s2999x0_2 : Sum (candidate 2999) 1 384 (-1284) := join (a:=1) (n:=192) (m:=192) (z:=522) (w:=(-1806)) s2999x0_1 s2999x1_2
private theorem s2999x2_3 : Sum (candidate 2999) 385 192 (-429) := checked (by decide +kernel)
private theorem s2999x3_4 : Sum (candidate 2999) 577 184 463 := checked (by decide +kernel)
private theorem s2999x2_4 : Sum (candidate 2999) 385 376 34 := join (a:=385) (n:=192) (m:=184) (z:=(-429)) (w:=463) s2999x2_3 s2999x3_4
private theorem s2999x0_4 : Sum (candidate 2999) 1 760 (-1250) := join (a:=1) (n:=384) (m:=376) (z:=(-1284)) (w:=34) s2999x0_2 s2999x2_4
private theorem p2999x0_1 : Sum (page 2999) 0 32 307196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2999x1_2 : Sum (page 2999) 32 32 (-247534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2999x2_3 : Sum (page 2999) 64 32 (-316276) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2999x1_3 : Sum (page 2999) 32 64 (-563810) := join (a:=32) (n:=32) (m:=32) (z:=(-247534)) (w:=(-316276)) p2999x1_2 p2999x2_3
private theorem p2999x0_3 : Sum (page 2999) 0 96 (-256614) := join (a:=0) (n:=32) (m:=64) (z:=307196) (w:=(-563810)) p2999x0_1 p2999x1_3
private theorem p2999x3_4 : Sum (page 2999) 96 32 224324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2999x4_5 : Sum (page 2999) 128 32 33239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2999x3_5 : Sum (page 2999) 96 64 257563 := join (a:=96) (n:=32) (m:=32) (z:=224324) (w:=33239) p2999x3_4 p2999x4_5
private theorem p2999x5_6 : Sum (page 2999) 160 32 10812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2999x6_7 : Sum (page 2999) 192 32 (-146083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2999x5_7 : Sum (page 2999) 160 64 (-135271) := join (a:=160) (n:=32) (m:=32) (z:=10812) (w:=(-146083)) p2999x5_6 p2999x6_7
private theorem p2999x3_7 : Sum (page 2999) 96 128 122292 := join (a:=96) (n:=64) (m:=64) (z:=257563) (w:=(-135271)) p2999x3_5 p2999x5_7
private theorem p2999x0_7 : Sum (page 2999) 0 224 (-134322) := join (a:=0) (n:=96) (m:=128) (z:=(-256614)) (w:=122292) p2999x0_3 p2999x3_7
private theorem p2999x7_8 : Sum (page 2999) 224 32 161191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2999x8_9 : Sum (page 2999) 256 32 130837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2999x9_10 : Sum (page 2999) 288 32 (-232296) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2999x8_10 : Sum (page 2999) 256 64 (-101459) := join (a:=256) (n:=32) (m:=32) (z:=130837) (w:=(-232296)) p2999x8_9 p2999x9_10
private theorem p2999x7_10 : Sum (page 2999) 224 96 59732 := join (a:=224) (n:=32) (m:=64) (z:=161191) (w:=(-101459)) p2999x7_8 p2999x8_10
private theorem p2999x10_11 : Sum (page 2999) 320 32 (-74991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2999x11_12 : Sum (page 2999) 352 32 139558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2999x10_12 : Sum (page 2999) 320 64 64567 := join (a:=320) (n:=32) (m:=32) (z:=(-74991)) (w:=139558) p2999x10_11 p2999x11_12
private theorem p2999x12_13 : Sum (page 2999) 384 32 106758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2999x13_14 : Sum (page 2999) 416 12 (-108404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2999x12_14 : Sum (page 2999) 384 44 (-1646) := join (a:=384) (n:=32) (m:=12) (z:=106758) (w:=(-108404)) p2999x12_13 p2999x13_14
private theorem p2999x10_14 : Sum (page 2999) 320 108 62921 := join (a:=320) (n:=64) (m:=44) (z:=64567) (w:=(-1646)) p2999x10_12 p2999x12_14
private theorem p2999x7_14 : Sum (page 2999) 224 204 122653 := join (a:=224) (n:=96) (m:=108) (z:=59732) (w:=62921) p2999x7_10 p2999x10_14
private theorem p2999x0_14 : Sum (page 2999) 0 428 (-11669) := join (a:=0) (n:=224) (m:=204) (z:=(-134322)) (w:=122653) p2999x0_7 p2999x7_14
private theorem r2999 : Mixed 2999 3000 := rect_one (certify (K:=760) (blocks:=428) (s:=(-1250)) (t:=(-11669)) (by decide +kernel) s2999x0_4 p2999x0_14 (by decide +kernel))
private theorem g2999 : Mixed 3000 3001 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s3001x0_1 : Sum (candidate 3001) 1 192 270 := checked (by decide +kernel)
private theorem s3001x1_2 : Sum (candidate 3001) 193 192 (-2076) := checked (by decide +kernel)
private theorem s3001x0_2 : Sum (candidate 3001) 1 384 (-1806) := join (a:=1) (n:=192) (m:=192) (z:=270) (w:=(-2076)) s3001x0_1 s3001x1_2
private theorem s3001x2_3 : Sum (candidate 3001) 385 192 (-307) := checked (by decide +kernel)
private theorem s3001x3_4 : Sum (candidate 3001) 577 184 536 := checked (by decide +kernel)
private theorem s3001x2_4 : Sum (candidate 3001) 385 376 229 := join (a:=385) (n:=192) (m:=184) (z:=(-307)) (w:=536) s3001x2_3 s3001x3_4
private theorem s3001x0_4 : Sum (candidate 3001) 1 760 (-1577) := join (a:=1) (n:=384) (m:=376) (z:=(-1806)) (w:=229) s3001x0_2 s3001x2_4
private theorem p3001x0_1 : Sum (page 3001) 0 32 307023 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3001x1_2 : Sum (page 3001) 32 32 (-247382) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3001x2_3 : Sum (page 3001) 64 32 (-316067) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3001x1_3 : Sum (page 3001) 32 64 (-563449) := join (a:=32) (n:=32) (m:=32) (z:=(-247382)) (w:=(-316067)) p3001x1_2 p3001x2_3
private theorem p3001x0_3 : Sum (page 3001) 0 96 (-256426) := join (a:=0) (n:=32) (m:=64) (z:=307023) (w:=(-563449)) p3001x0_1 p3001x1_3
private theorem p3001x3_4 : Sum (page 3001) 96 32 224199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3001x4_5 : Sum (page 3001) 128 32 33380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3001x3_5 : Sum (page 3001) 96 64 257579 := join (a:=96) (n:=32) (m:=32) (z:=224199) (w:=33380) p3001x3_4 p3001x4_5
private theorem p3001x5_6 : Sum (page 3001) 160 32 10802 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3001x6_7 : Sum (page 3001) 192 32 (-146024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3001x5_7 : Sum (page 3001) 160 64 (-135222) := join (a:=160) (n:=32) (m:=32) (z:=10802) (w:=(-146024)) p3001x5_6 p3001x6_7
private theorem p3001x3_7 : Sum (page 3001) 96 128 122357 := join (a:=96) (n:=64) (m:=64) (z:=257579) (w:=(-135222)) p3001x3_5 p3001x5_7
private theorem p3001x0_7 : Sum (page 3001) 0 224 (-134069) := join (a:=0) (n:=96) (m:=128) (z:=(-256426)) (w:=122357) p3001x0_3 p3001x3_7
private theorem p3001x7_8 : Sum (page 3001) 224 32 161145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3001x8_9 : Sum (page 3001) 256 32 130690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3001x9_10 : Sum (page 3001) 288 32 (-232136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3001x8_10 : Sum (page 3001) 256 64 (-101446) := join (a:=256) (n:=32) (m:=32) (z:=130690) (w:=(-232136)) p3001x8_9 p3001x9_10
private theorem p3001x7_10 : Sum (page 3001) 224 96 59699 := join (a:=224) (n:=32) (m:=64) (z:=161145) (w:=(-101446)) p3001x7_8 p3001x8_10
private theorem p3001x10_11 : Sum (page 3001) 320 32 (-74847) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3001x11_12 : Sum (page 3001) 352 32 139534 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3001x10_12 : Sum (page 3001) 320 64 64687 := join (a:=320) (n:=32) (m:=32) (z:=(-74847)) (w:=139534) p3001x10_11 p3001x11_12
private theorem p3001x12_13 : Sum (page 3001) 384 32 106682 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3001x13_14 : Sum (page 3001) 416 12 (-108341) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3001x12_14 : Sum (page 3001) 384 44 (-1659) := join (a:=384) (n:=32) (m:=12) (z:=106682) (w:=(-108341)) p3001x12_13 p3001x13_14
private theorem p3001x10_14 : Sum (page 3001) 320 108 63028 := join (a:=320) (n:=64) (m:=44) (z:=64687) (w:=(-1659)) p3001x10_12 p3001x12_14
private theorem p3001x7_14 : Sum (page 3001) 224 204 122727 := join (a:=224) (n:=96) (m:=108) (z:=59699) (w:=63028) p3001x7_10 p3001x10_14
private theorem p3001x0_14 : Sum (page 3001) 0 428 (-11342) := join (a:=0) (n:=224) (m:=204) (z:=(-134069)) (w:=122727) p3001x0_7 p3001x7_14
private theorem r3001 : Mixed 3001 3002 := rect_one (certify (K:=760) (blocks:=428) (s:=(-1577)) (t:=(-11342)) (by decide +kernel) s3001x0_4 p3001x0_14 (by decide +kernel))
private theorem g3001 : Mixed 3002 3011 := from_sparse (skip_interval (n:=9) (w:=0x2018bc3e02028100602) (by decide +kernel))
private theorem s3011x0_1 : Sum (candidate 3011) 1 192 980 := checked (by decide +kernel)
private theorem s3011x1_2 : Sum (candidate 3011) 193 192 (-2664) := checked (by decide +kernel)
private theorem s3011x0_2 : Sum (candidate 3011) 1 384 (-1684) := join (a:=1) (n:=192) (m:=192) (z:=980) (w:=(-2664)) s3011x0_1 s3011x1_2
private theorem s3011x2_3 : Sum (candidate 3011) 385 192 (-363) := checked (by decide +kernel)
private theorem s3011x3_4 : Sum (candidate 3011) 577 181 642 := checked (by decide +kernel)
private theorem s3011x2_4 : Sum (candidate 3011) 385 373 279 := join (a:=385) (n:=192) (m:=181) (z:=(-363)) (w:=642) s3011x2_3 s3011x3_4
private theorem s3011x0_4 : Sum (candidate 3011) 1 757 (-1405) := join (a:=1) (n:=384) (m:=373) (z:=(-1684)) (w:=279) s3011x0_2 s3011x2_4
private theorem p3011x0_1 : Sum (page 3011) 0 32 305930 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3011x1_2 : Sum (page 3011) 32 32 (-246475) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3011x2_3 : Sum (page 3011) 64 32 (-315018) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3011x1_3 : Sum (page 3011) 32 64 (-561493) := join (a:=32) (n:=32) (m:=32) (z:=(-246475)) (w:=(-315018)) p3011x1_2 p3011x2_3
private theorem p3011x0_3 : Sum (page 3011) 0 96 (-255563) := join (a:=0) (n:=32) (m:=64) (z:=305930) (w:=(-561493)) p3011x0_1 p3011x1_3
private theorem p3011x3_4 : Sum (page 3011) 96 32 223405 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3011x4_5 : Sum (page 3011) 128 32 33217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3011x3_5 : Sum (page 3011) 96 64 256622 := join (a:=96) (n:=32) (m:=32) (z:=223405) (w:=33217) p3011x3_4 p3011x4_5
private theorem p3011x5_6 : Sum (page 3011) 160 32 10792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3011x6_7 : Sum (page 3011) 192 32 (-145466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3011x5_7 : Sum (page 3011) 160 64 (-134674) := join (a:=160) (n:=32) (m:=32) (z:=10792) (w:=(-145466)) p3011x5_6 p3011x6_7
private theorem p3011x3_7 : Sum (page 3011) 96 128 121948 := join (a:=96) (n:=64) (m:=64) (z:=256622) (w:=(-134674)) p3011x3_5 p3011x5_7
private theorem p3011x0_7 : Sum (page 3011) 0 224 (-133615) := join (a:=0) (n:=96) (m:=128) (z:=(-255563)) (w:=121948) p3011x0_3 p3011x3_7
private theorem p3011x7_8 : Sum (page 3011) 224 32 160607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3011x8_9 : Sum (page 3011) 256 32 130280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3011x9_10 : Sum (page 3011) 288 32 (-231409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3011x8_10 : Sum (page 3011) 256 64 (-101129) := join (a:=256) (n:=32) (m:=32) (z:=130280) (w:=(-231409)) p3011x8_9 p3011x9_10
private theorem p3011x7_10 : Sum (page 3011) 224 96 59478 := join (a:=224) (n:=32) (m:=64) (z:=160607) (w:=(-101129)) p3011x7_8 p3011x8_10
private theorem p3011x10_11 : Sum (page 3011) 320 32 (-74713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3011x11_12 : Sum (page 3011) 352 32 139069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3011x10_12 : Sum (page 3011) 320 64 64356 := join (a:=320) (n:=32) (m:=32) (z:=(-74713)) (w:=139069) p3011x10_11 p3011x11_12
private theorem p3011x12_13 : Sum (page 3011) 384 32 106265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3011x13_14 : Sum (page 3011) 416 12 (-107947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3011x12_14 : Sum (page 3011) 384 44 (-1682) := join (a:=384) (n:=32) (m:=12) (z:=106265) (w:=(-107947)) p3011x12_13 p3011x13_14
private theorem p3011x10_14 : Sum (page 3011) 320 108 62674 := join (a:=320) (n:=64) (m:=44) (z:=64356) (w:=(-1682)) p3011x10_12 p3011x12_14
private theorem p3011x7_14 : Sum (page 3011) 224 204 122152 := join (a:=224) (n:=96) (m:=108) (z:=59478) (w:=62674) p3011x7_10 p3011x10_14
private theorem p3011x0_14 : Sum (page 3011) 0 428 (-11463) := join (a:=0) (n:=224) (m:=204) (z:=(-133615)) (w:=122152) p3011x0_7 p3011x7_14
private theorem r3011 : Mixed 3011 3012 := rect_one (certify (K:=757) (blocks:=428) (s:=(-1405)) (t:=(-11463)) (by decide +kernel) s3011x0_4 p3011x0_14 (by decide +kernel))
private theorem g3011 : Mixed 3012 3019 := from_sparse (skip_interval (n:=7) (w:=0x80e08048082e04) (by decide +kernel))
private theorem s3019x0_1 : Sum (candidate 3019) 1 192 639 := checked (by decide +kernel)
private theorem s3019x1_2 : Sum (candidate 3019) 193 192 (-2423) := checked (by decide +kernel)
private theorem s3019x0_2 : Sum (candidate 3019) 1 384 (-1784) := join (a:=1) (n:=192) (m:=192) (z:=639) (w:=(-2423)) s3019x0_1 s3019x1_2
private theorem s3019x2_3 : Sum (candidate 3019) 385 192 (-342) := checked (by decide +kernel)
private theorem s3019x3_4 : Sum (candidate 3019) 577 181 505 := checked (by decide +kernel)
private theorem s3019x2_4 : Sum (candidate 3019) 385 373 163 := join (a:=385) (n:=192) (m:=181) (z:=(-342)) (w:=505) s3019x2_3 s3019x3_4
private theorem s3019x0_4 : Sum (candidate 3019) 1 757 (-1621) := join (a:=1) (n:=384) (m:=373) (z:=(-1784)) (w:=163) s3019x0_2 s3019x2_4
private theorem p3019x0_1 : Sum (page 3019) 0 32 305153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3019x1_2 : Sum (page 3019) 32 32 (-245933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3019x2_3 : Sum (page 3019) 64 32 (-314107) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3019x1_3 : Sum (page 3019) 32 64 (-560040) := join (a:=32) (n:=32) (m:=32) (z:=(-245933)) (w:=(-314107)) p3019x1_2 p3019x2_3
private theorem p3019x0_3 : Sum (page 3019) 0 96 (-254887) := join (a:=0) (n:=32) (m:=64) (z:=305153) (w:=(-560040)) p3019x0_1 p3019x1_3
private theorem p3019x3_4 : Sum (page 3019) 96 32 222827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3019x4_5 : Sum (page 3019) 128 32 33119 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3019x3_5 : Sum (page 3019) 96 64 255946 := join (a:=96) (n:=32) (m:=32) (z:=222827) (w:=33119) p3019x3_4 p3019x4_5
private theorem p3019x5_6 : Sum (page 3019) 160 32 10635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3019x6_7 : Sum (page 3019) 192 32 (-145135) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3019x5_7 : Sum (page 3019) 160 64 (-134500) := join (a:=160) (n:=32) (m:=32) (z:=10635) (w:=(-145135)) p3019x5_6 p3019x6_7
private theorem p3019x3_7 : Sum (page 3019) 96 128 121446 := join (a:=96) (n:=64) (m:=64) (z:=255946) (w:=(-134500)) p3019x3_5 p3019x5_7
private theorem p3019x0_7 : Sum (page 3019) 0 224 (-133441) := join (a:=0) (n:=96) (m:=128) (z:=(-254887)) (w:=121446) p3019x0_3 p3019x3_7
private theorem p3019x7_8 : Sum (page 3019) 224 32 160238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3019x8_9 : Sum (page 3019) 256 32 129962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3019x9_10 : Sum (page 3019) 288 32 (-230740) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3019x8_10 : Sum (page 3019) 256 64 (-100778) := join (a:=256) (n:=32) (m:=32) (z:=129962) (w:=(-230740)) p3019x8_9 p3019x9_10
private theorem p3019x7_10 : Sum (page 3019) 224 96 59460 := join (a:=224) (n:=32) (m:=64) (z:=160238) (w:=(-100778)) p3019x7_8 p3019x8_10
private theorem p3019x10_11 : Sum (page 3019) 320 32 (-74392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3019x11_12 : Sum (page 3019) 352 32 138668 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3019x10_12 : Sum (page 3019) 320 64 64276 := join (a:=320) (n:=32) (m:=32) (z:=(-74392)) (w:=138668) p3019x10_11 p3019x11_12
private theorem p3019x12_13 : Sum (page 3019) 384 32 106032 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3019x13_14 : Sum (page 3019) 416 11 (-130284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3019x12_14 : Sum (page 3019) 384 43 (-24252) := join (a:=384) (n:=32) (m:=11) (z:=106032) (w:=(-130284)) p3019x12_13 p3019x13_14
private theorem p3019x10_14 : Sum (page 3019) 320 107 40024 := join (a:=320) (n:=64) (m:=43) (z:=64276) (w:=(-24252)) p3019x10_12 p3019x12_14
private theorem p3019x7_14 : Sum (page 3019) 224 203 99484 := join (a:=224) (n:=96) (m:=107) (z:=59460) (w:=40024) p3019x7_10 p3019x10_14
private theorem p3019x0_14 : Sum (page 3019) 0 427 (-33957) := join (a:=0) (n:=224) (m:=203) (z:=(-133441)) (w:=99484) p3019x0_7 p3019x7_14
private theorem r3019 : Mixed 3019 3020 := rect_one (certify (K:=757) (blocks:=427) (s:=(-1621)) (t:=(-33957)) (by decide +kernel) s3019x0_4 p3019x0_14 (by decide +kernel))
private theorem g3019 : Mixed 3020 3023 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s3023x0_1 : Sum (candidate 3023) 1 192 814 := checked (by decide +kernel)
private theorem s3023x1_2 : Sum (candidate 3023) 193 192 (-2818) := checked (by decide +kernel)
private theorem s3023x0_2 : Sum (candidate 3023) 1 384 (-2004) := join (a:=1) (n:=192) (m:=192) (z:=814) (w:=(-2818)) s3023x0_1 s3023x1_2
private theorem s3023x2_3 : Sum (candidate 3023) 385 192 (-121) := checked (by decide +kernel)
private theorem s3023x3_4 : Sum (candidate 3023) 577 180 603 := checked (by decide +kernel)
private theorem s3023x2_4 : Sum (candidate 3023) 385 372 482 := join (a:=385) (n:=192) (m:=180) (z:=(-121)) (w:=603) s3023x2_3 s3023x3_4
private theorem s3023x0_4 : Sum (candidate 3023) 1 756 (-1522) := join (a:=1) (n:=384) (m:=372) (z:=(-2004)) (w:=482) s3023x0_2 s3023x2_4
private theorem p3023x0_1 : Sum (page 3023) 0 32 304736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3023x1_2 : Sum (page 3023) 32 32 (-245594) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3023x2_3 : Sum (page 3023) 64 32 (-313775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3023x1_3 : Sum (page 3023) 32 64 (-559369) := join (a:=32) (n:=32) (m:=32) (z:=(-245594)) (w:=(-313775)) p3023x1_2 p3023x2_3
private theorem p3023x0_3 : Sum (page 3023) 0 96 (-254633) := join (a:=0) (n:=32) (m:=64) (z:=304736) (w:=(-559369)) p3023x0_1 p3023x1_3
private theorem p3023x3_4 : Sum (page 3023) 96 32 222599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3023x4_5 : Sum (page 3023) 128 32 33017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3023x3_5 : Sum (page 3023) 96 64 255616 := join (a:=96) (n:=32) (m:=32) (z:=222599) (w:=33017) p3023x3_4 p3023x4_5
private theorem p3023x5_6 : Sum (page 3023) 160 32 10794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3023x6_7 : Sum (page 3023) 192 32 (-144924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3023x5_7 : Sum (page 3023) 160 64 (-134130) := join (a:=160) (n:=32) (m:=32) (z:=10794) (w:=(-144924)) p3023x5_6 p3023x6_7
private theorem p3023x3_7 : Sum (page 3023) 96 128 121486 := join (a:=96) (n:=64) (m:=64) (z:=255616) (w:=(-134130)) p3023x3_5 p3023x5_7
private theorem p3023x0_7 : Sum (page 3023) 0 224 (-133147) := join (a:=0) (n:=96) (m:=128) (z:=(-254633)) (w:=121486) p3023x0_3 p3023x3_7
private theorem p3023x7_8 : Sum (page 3023) 224 32 160002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3023x8_9 : Sum (page 3023) 256 32 129767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3023x9_10 : Sum (page 3023) 288 32 (-230444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3023x8_10 : Sum (page 3023) 256 64 (-100677) := join (a:=256) (n:=32) (m:=32) (z:=129767) (w:=(-230444)) p3023x8_9 p3023x9_10
private theorem p3023x7_10 : Sum (page 3023) 224 96 59325 := join (a:=224) (n:=32) (m:=64) (z:=160002) (w:=(-100677)) p3023x7_8 p3023x8_10
private theorem p3023x10_11 : Sum (page 3023) 320 32 (-74322) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3023x11_12 : Sum (page 3023) 352 32 138366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3023x10_12 : Sum (page 3023) 320 64 64044 := join (a:=320) (n:=32) (m:=32) (z:=(-74322)) (w:=138366) p3023x10_11 p3023x11_12
private theorem p3023x12_13 : Sum (page 3023) 384 32 105879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3023x13_14 : Sum (page 3023) 416 11 (-130110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3023x12_14 : Sum (page 3023) 384 43 (-24231) := join (a:=384) (n:=32) (m:=11) (z:=105879) (w:=(-130110)) p3023x12_13 p3023x13_14
private theorem p3023x10_14 : Sum (page 3023) 320 107 39813 := join (a:=320) (n:=64) (m:=43) (z:=64044) (w:=(-24231)) p3023x10_12 p3023x12_14
private theorem p3023x7_14 : Sum (page 3023) 224 203 99138 := join (a:=224) (n:=96) (m:=107) (z:=59325) (w:=39813) p3023x7_10 p3023x10_14
private theorem p3023x0_14 : Sum (page 3023) 0 427 (-34009) := join (a:=0) (n:=224) (m:=203) (z:=(-133147)) (w:=99138) p3023x0_7 p3023x7_14
private theorem r3023 : Mixed 3023 3024 := rect_one (certify (K:=756) (blocks:=427) (s:=(-1522)) (t:=(-34009)) (by decide +kernel) s3023x0_4 p3023x0_14 (by decide +kernel))
private theorem g3023 : Mixed 3024 3037 := from_sparse (skip_interval (n:=13) (w:=0x4028081208038081a04018083210) (by decide +kernel))
private theorem s3037x0_1 : Sum (candidate 3037) 1 192 1315 := checked (by decide +kernel)
private theorem s3037x1_2 : Sum (candidate 3037) 193 192 (-3447) := checked (by decide +kernel)
private theorem s3037x0_2 : Sum (candidate 3037) 1 384 (-2132) := join (a:=1) (n:=192) (m:=192) (z:=1315) (w:=(-3447)) s3037x0_1 s3037x1_2
private theorem s3037x2_3 : Sum (candidate 3037) 385 192 63 := checked (by decide +kernel)
private theorem s3037x3_4 : Sum (candidate 3037) 577 178 663 := checked (by decide +kernel)
private theorem s3037x2_4 : Sum (candidate 3037) 385 370 726 := join (a:=385) (n:=192) (m:=178) (z:=63) (w:=663) s3037x2_3 s3037x3_4
private theorem s3037x0_4 : Sum (candidate 3037) 1 754 (-1406) := join (a:=1) (n:=384) (m:=370) (z:=(-2132)) (w:=726) s3037x0_2 s3037x2_4
private theorem p3037x0_1 : Sum (page 3037) 0 32 303276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3037x1_2 : Sum (page 3037) 32 32 (-244413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3037x2_3 : Sum (page 3037) 64 32 (-312343) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3037x1_3 : Sum (page 3037) 32 64 (-556756) := join (a:=32) (n:=32) (m:=32) (z:=(-244413)) (w:=(-312343)) p3037x1_2 p3037x2_3
private theorem p3037x0_3 : Sum (page 3037) 0 96 (-253480) := join (a:=0) (n:=32) (m:=64) (z:=303276) (w:=(-556756)) p3037x0_1 p3037x1_3
private theorem p3037x3_4 : Sum (page 3037) 96 32 221417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3037x4_5 : Sum (page 3037) 128 32 32952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3037x3_5 : Sum (page 3037) 96 64 254369 := join (a:=96) (n:=32) (m:=32) (z:=221417) (w:=32952) p3037x3_4 p3037x4_5
private theorem p3037x5_6 : Sum (page 3037) 160 32 10677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3037x6_7 : Sum (page 3037) 192 32 (-144271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3037x5_7 : Sum (page 3037) 160 64 (-133594) := join (a:=160) (n:=32) (m:=32) (z:=10677) (w:=(-144271)) p3037x5_6 p3037x6_7
private theorem p3037x3_7 : Sum (page 3037) 96 128 120775 := join (a:=96) (n:=64) (m:=64) (z:=254369) (w:=(-133594)) p3037x3_5 p3037x5_7
private theorem p3037x0_7 : Sum (page 3037) 0 224 (-132705) := join (a:=0) (n:=96) (m:=128) (z:=(-253480)) (w:=120775) p3037x0_3 p3037x3_7
private theorem p3037x7_8 : Sum (page 3037) 224 32 159208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3037x8_9 : Sum (page 3037) 256 32 129247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3037x9_10 : Sum (page 3037) 288 32 (-229417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3037x8_10 : Sum (page 3037) 256 64 (-100170) := join (a:=256) (n:=32) (m:=32) (z:=129247) (w:=(-229417)) p3037x8_9 p3037x9_10
private theorem p3037x7_10 : Sum (page 3037) 224 96 59038 := join (a:=224) (n:=32) (m:=64) (z:=159208) (w:=(-100170)) p3037x7_8 p3037x8_10
private theorem p3037x10_11 : Sum (page 3037) 320 32 (-73987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3037x11_12 : Sum (page 3037) 352 32 137828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3037x10_12 : Sum (page 3037) 320 64 63841 := join (a:=320) (n:=32) (m:=32) (z:=(-73987)) (w:=137828) p3037x10_11 p3037x11_12
private theorem p3037x12_13 : Sum (page 3037) 384 32 105385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3037x13_14 : Sum (page 3037) 416 10 (-136376) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3037x12_14 : Sum (page 3037) 384 42 (-30991) := join (a:=384) (n:=32) (m:=10) (z:=105385) (w:=(-136376)) p3037x12_13 p3037x13_14
private theorem p3037x10_14 : Sum (page 3037) 320 106 32850 := join (a:=320) (n:=64) (m:=42) (z:=63841) (w:=(-30991)) p3037x10_12 p3037x12_14
private theorem p3037x7_14 : Sum (page 3037) 224 202 91888 := join (a:=224) (n:=96) (m:=106) (z:=59038) (w:=32850) p3037x7_10 p3037x10_14
private theorem p3037x0_14 : Sum (page 3037) 0 426 (-40817) := join (a:=0) (n:=224) (m:=202) (z:=(-132705)) (w:=91888) p3037x0_7 p3037x7_14
private theorem r3037 : Mixed 3037 3038 := rect_one (certify (K:=754) (blocks:=426) (s:=(-1406)) (t:=(-40817)) (by decide +kernel) s3037x0_4 p3037x0_14 (by decide +kernel))
private theorem g3037 : Mixed 3038 3041 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s3041x0_1 : Sum (candidate 3041) 1 192 766 := checked (by decide +kernel)
private theorem s3041x1_2 : Sum (candidate 3041) 193 192 (-2856) := checked (by decide +kernel)
private theorem s3041x0_2 : Sum (candidate 3041) 1 384 (-2090) := join (a:=1) (n:=192) (m:=192) (z:=766) (w:=(-2856)) s3041x0_1 s3041x1_2
private theorem s3041x2_3 : Sum (candidate 3041) 385 192 (-95) := checked (by decide +kernel)
private theorem s3041x3_4 : Sum (candidate 3041) 577 179 507 := checked (by decide +kernel)
private theorem s3041x2_4 : Sum (candidate 3041) 385 371 412 := join (a:=385) (n:=192) (m:=179) (z:=(-95)) (w:=507) s3041x2_3 s3041x3_4
private theorem s3041x0_4 : Sum (candidate 3041) 1 755 (-1678) := join (a:=1) (n:=384) (m:=371) (z:=(-2090)) (w:=412) s3041x0_2 s3041x2_4
private theorem p3041x0_1 : Sum (page 3041) 0 32 302889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3041x1_2 : Sum (page 3041) 32 32 (-244092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3041x2_3 : Sum (page 3041) 64 32 (-311820) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3041x1_3 : Sum (page 3041) 32 64 (-555912) := join (a:=32) (n:=32) (m:=32) (z:=(-244092)) (w:=(-311820)) p3041x1_2 p3041x2_3
private theorem p3041x0_3 : Sum (page 3041) 0 96 (-253023) := join (a:=0) (n:=32) (m:=64) (z:=302889) (w:=(-555912)) p3041x0_1 p3041x1_3
private theorem p3041x3_4 : Sum (page 3041) 96 32 221176 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3041x4_5 : Sum (page 3041) 128 32 32869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3041x3_5 : Sum (page 3041) 96 64 254045 := join (a:=96) (n:=32) (m:=32) (z:=221176) (w:=32869) p3041x3_4 p3041x4_5
private theorem p3041x5_6 : Sum (page 3041) 160 32 10675 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3041x6_7 : Sum (page 3041) 192 32 (-144092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3041x5_7 : Sum (page 3041) 160 64 (-133417) := join (a:=160) (n:=32) (m:=32) (z:=10675) (w:=(-144092)) p3041x5_6 p3041x6_7
private theorem p3041x3_7 : Sum (page 3041) 96 128 120628 := join (a:=96) (n:=64) (m:=64) (z:=254045) (w:=(-133417)) p3041x3_5 p3041x5_7
private theorem p3041x0_7 : Sum (page 3041) 0 224 (-132395) := join (a:=0) (n:=96) (m:=128) (z:=(-253023)) (w:=120628) p3041x0_3 p3041x3_7
private theorem p3041x7_8 : Sum (page 3041) 224 32 159029 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3041x8_9 : Sum (page 3041) 256 32 129108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3041x9_10 : Sum (page 3041) 288 32 (-229033) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3041x8_10 : Sum (page 3041) 256 64 (-99925) := join (a:=256) (n:=32) (m:=32) (z:=129108) (w:=(-229033)) p3041x8_9 p3041x9_10
private theorem p3041x7_10 : Sum (page 3041) 224 96 59104 := join (a:=224) (n:=32) (m:=64) (z:=159029) (w:=(-99925)) p3041x7_8 p3041x8_10
private theorem p3041x10_11 : Sum (page 3041) 320 32 (-73939) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3041x11_12 : Sum (page 3041) 352 32 137607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3041x10_12 : Sum (page 3041) 320 64 63668 := join (a:=320) (n:=32) (m:=32) (z:=(-73939)) (w:=137607) p3041x10_11 p3041x11_12
private theorem p3041x12_13 : Sum (page 3041) 384 32 105221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3041x13_14 : Sum (page 3041) 416 9 (-111284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3041x12_14 : Sum (page 3041) 384 41 (-6063) := join (a:=384) (n:=32) (m:=9) (z:=105221) (w:=(-111284)) p3041x12_13 p3041x13_14
private theorem p3041x10_14 : Sum (page 3041) 320 105 57605 := join (a:=320) (n:=64) (m:=41) (z:=63668) (w:=(-6063)) p3041x10_12 p3041x12_14
private theorem p3041x7_14 : Sum (page 3041) 224 201 116709 := join (a:=224) (n:=96) (m:=105) (z:=59104) (w:=57605) p3041x7_10 p3041x10_14
private theorem p3041x0_14 : Sum (page 3041) 0 425 (-15686) := join (a:=0) (n:=224) (m:=201) (z:=(-132395)) (w:=116709) p3041x0_7 p3041x7_14
private theorem r3041 : Mixed 3041 3042 := rect_one (certify (K:=755) (blocks:=425) (s:=(-1678)) (t:=(-15686)) (by decide +kernel) s3041x0_4 p3041x0_14 (by decide +kernel))
private theorem g3041 : Mixed 3042 3049 := from_sparse (skip_interval (n:=7) (w:=0x201602018102202) (by decide +kernel))
private theorem s3049x0_1 : Sum (candidate 3049) 1 192 461 := checked (by decide +kernel)
private theorem s3049x1_2 : Sum (candidate 3049) 193 192 (-3194) := checked (by decide +kernel)
private theorem s3049x0_2 : Sum (candidate 3049) 1 384 (-2733) := join (a:=1) (n:=192) (m:=192) (z:=461) (w:=(-3194)) s3049x0_1 s3049x1_2
private theorem s3049x2_3 : Sum (candidate 3049) 385 192 297 := checked (by decide +kernel)
private theorem s3049x3_4 : Sum (candidate 3049) 577 177 488 := checked (by decide +kernel)
private theorem s3049x2_4 : Sum (candidate 3049) 385 369 785 := join (a:=385) (n:=192) (m:=177) (z:=297) (w:=488) s3049x2_3 s3049x3_4
private theorem s3049x0_4 : Sum (candidate 3049) 1 753 (-1948) := join (a:=1) (n:=384) (m:=369) (z:=(-2733)) (w:=785) s3049x0_2 s3049x2_4
private theorem p3049x0_1 : Sum (page 3049) 0 32 302074 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3049x1_2 : Sum (page 3049) 32 32 (-243436) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3049x2_3 : Sum (page 3049) 64 32 (-311013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3049x1_3 : Sum (page 3049) 32 64 (-554449) := join (a:=32) (n:=32) (m:=32) (z:=(-243436)) (w:=(-311013)) p3049x1_2 p3049x2_3
private theorem p3049x0_3 : Sum (page 3049) 0 96 (-252375) := join (a:=0) (n:=32) (m:=64) (z:=302074) (w:=(-554449)) p3049x0_1 p3049x1_3
private theorem p3049x3_4 : Sum (page 3049) 96 32 220650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3049x4_5 : Sum (page 3049) 128 32 32806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3049x3_5 : Sum (page 3049) 96 64 253456 := join (a:=96) (n:=32) (m:=32) (z:=220650) (w:=32806) p3049x3_4 p3049x4_5
private theorem p3049x5_6 : Sum (page 3049) 160 32 10629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3049x6_7 : Sum (page 3049) 192 32 (-143673) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3049x5_7 : Sum (page 3049) 160 64 (-133044) := join (a:=160) (n:=32) (m:=32) (z:=10629) (w:=(-143673)) p3049x5_6 p3049x6_7
private theorem p3049x3_7 : Sum (page 3049) 96 128 120412 := join (a:=96) (n:=64) (m:=64) (z:=253456) (w:=(-133044)) p3049x3_5 p3049x5_7
private theorem p3049x0_7 : Sum (page 3049) 0 224 (-131963) := join (a:=0) (n:=96) (m:=128) (z:=(-252375)) (w:=120412) p3049x0_3 p3049x3_7
private theorem p3049x7_8 : Sum (page 3049) 224 32 158648 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3049x8_9 : Sum (page 3049) 256 32 128769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3049x9_10 : Sum (page 3049) 288 32 (-228451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3049x8_10 : Sum (page 3049) 256 64 (-99682) := join (a:=256) (n:=32) (m:=32) (z:=128769) (w:=(-228451)) p3049x8_9 p3049x9_10
private theorem p3049x7_10 : Sum (page 3049) 224 96 58966 := join (a:=224) (n:=32) (m:=64) (z:=158648) (w:=(-99682)) p3049x7_8 p3049x8_10
private theorem p3049x10_11 : Sum (page 3049) 320 32 (-73609) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3049x11_12 : Sum (page 3049) 352 32 137329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3049x10_12 : Sum (page 3049) 320 64 63720 := join (a:=320) (n:=32) (m:=32) (z:=(-73609)) (w:=137329) p3049x10_11 p3049x11_12
private theorem p3049x12_13 : Sum (page 3049) 384 32 104897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3049x13_14 : Sum (page 3049) 416 9 (-110990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3049x12_14 : Sum (page 3049) 384 41 (-6093) := join (a:=384) (n:=32) (m:=9) (z:=104897) (w:=(-110990)) p3049x12_13 p3049x13_14
private theorem p3049x10_14 : Sum (page 3049) 320 105 57627 := join (a:=320) (n:=64) (m:=41) (z:=63720) (w:=(-6093)) p3049x10_12 p3049x12_14
private theorem p3049x7_14 : Sum (page 3049) 224 201 116593 := join (a:=224) (n:=96) (m:=105) (z:=58966) (w:=57627) p3049x7_10 p3049x10_14
private theorem p3049x0_14 : Sum (page 3049) 0 425 (-15370) := join (a:=0) (n:=224) (m:=201) (z:=(-131963)) (w:=116593) p3049x0_7 p3049x7_14
private theorem r3049 : Mixed 3049 3050 := rect_one (certify (K:=753) (blocks:=425) (s:=(-1948)) (t:=(-15370)) (by decide +kernel) s3049x0_4 p3049x0_14 (by decide +kernel))
private theorem g3049 : Mixed 3050 3061 := from_sparse (skip_interval (n:=11) (w:=0x100e02018400a02158103602) (by decide +kernel))
private theorem s3061x0_1 : Sum (candidate 3061) 1 192 1011 := checked (by decide +kernel)
private theorem s3061x1_2 : Sum (candidate 3061) 193 192 (-3507) := checked (by decide +kernel)
private theorem s3061x0_2 : Sum (candidate 3061) 1 384 (-2496) := join (a:=1) (n:=192) (m:=192) (z:=1011) (w:=(-3507)) s3061x0_1 s3061x1_2
private theorem s3061x2_3 : Sum (candidate 3061) 385 192 397 := checked (by decide +kernel)
private theorem s3061x3_4 : Sum (candidate 3061) 577 176 531 := checked (by decide +kernel)
private theorem s3061x2_4 : Sum (candidate 3061) 385 368 928 := join (a:=385) (n:=192) (m:=176) (z:=397) (w:=531) s3061x2_3 s3061x3_4
private theorem s3061x0_4 : Sum (candidate 3061) 1 752 (-1568) := join (a:=1) (n:=384) (m:=368) (z:=(-2496)) (w:=928) s3061x0_2 s3061x2_4
private theorem p3061x0_1 : Sum (page 3061) 0 32 300998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3061x1_2 : Sum (page 3061) 32 32 (-242510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3061x2_3 : Sum (page 3061) 64 32 (-309939) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3061x1_3 : Sum (page 3061) 32 64 (-552449) := join (a:=32) (n:=32) (m:=32) (z:=(-242510)) (w:=(-309939)) p3061x1_2 p3061x2_3
private theorem p3061x0_3 : Sum (page 3061) 0 96 (-251451) := join (a:=0) (n:=32) (m:=64) (z:=300998) (w:=(-552449)) p3061x0_1 p3061x1_3
private theorem p3061x3_4 : Sum (page 3061) 96 32 219783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3061x4_5 : Sum (page 3061) 128 32 32648 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3061x3_5 : Sum (page 3061) 96 64 252431 := join (a:=96) (n:=32) (m:=32) (z:=219783) (w:=32648) p3061x3_4 p3061x4_5
private theorem p3061x5_6 : Sum (page 3061) 160 32 10641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3061x6_7 : Sum (page 3061) 192 32 (-143147) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3061x5_7 : Sum (page 3061) 160 64 (-132506) := join (a:=160) (n:=32) (m:=32) (z:=10641) (w:=(-143147)) p3061x5_6 p3061x6_7
private theorem p3061x3_7 : Sum (page 3061) 96 128 119925 := join (a:=96) (n:=64) (m:=64) (z:=252431) (w:=(-132506)) p3061x3_5 p3061x5_7
private theorem p3061x0_7 : Sum (page 3061) 0 224 (-131526) := join (a:=0) (n:=96) (m:=128) (z:=(-251451)) (w:=119925) p3061x0_3 p3061x3_7
private theorem p3061x7_8 : Sum (page 3061) 224 32 157939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3061x8_9 : Sum (page 3061) 256 32 128103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3061x9_10 : Sum (page 3061) 288 32 (-227567) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3061x8_10 : Sum (page 3061) 256 64 (-99464) := join (a:=256) (n:=32) (m:=32) (z:=128103) (w:=(-227567)) p3061x8_9 p3061x9_10
private theorem p3061x7_10 : Sum (page 3061) 224 96 58475 := join (a:=224) (n:=32) (m:=64) (z:=157939) (w:=(-99464)) p3061x7_8 p3061x8_10
private theorem p3061x10_11 : Sum (page 3061) 320 32 (-73451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3061x11_12 : Sum (page 3061) 352 32 136782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3061x10_12 : Sum (page 3061) 320 64 63331 := join (a:=320) (n:=32) (m:=32) (z:=(-73451)) (w:=136782) p3061x10_11 p3061x11_12
private theorem p3061x12_13 : Sum (page 3061) 384 32 104560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3061x13_14 : Sum (page 3061) 416 8 (-98535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3061x12_14 : Sum (page 3061) 384 40 6025 := join (a:=384) (n:=32) (m:=8) (z:=104560) (w:=(-98535)) p3061x12_13 p3061x13_14
private theorem p3061x10_14 : Sum (page 3061) 320 104 69356 := join (a:=320) (n:=64) (m:=40) (z:=63331) (w:=6025) p3061x10_12 p3061x12_14
private theorem p3061x7_14 : Sum (page 3061) 224 200 127831 := join (a:=224) (n:=96) (m:=104) (z:=58475) (w:=69356) p3061x7_10 p3061x10_14
private theorem p3061x0_14 : Sum (page 3061) 0 424 (-3695) := join (a:=0) (n:=224) (m:=200) (z:=(-131526)) (w:=127831) p3061x0_7 p3061x7_14
private theorem r3061 : Mixed 3061 3062 := rect_one (certify (K:=752) (blocks:=424) (s:=(-1568)) (t:=(-3695)) (by decide +kernel) s3061x0_4 p3061x0_14 (by decide +kernel))
private theorem g3061 : Mixed 3062 3067 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s3067x0_1 : Sum (candidate 3067) 1 192 1559 := checked (by decide +kernel)
private theorem s3067x1_2 : Sum (candidate 3067) 193 192 (-4202) := checked (by decide +kernel)
private theorem s3067x0_2 : Sum (candidate 3067) 1 384 (-2643) := join (a:=1) (n:=192) (m:=192) (z:=1559) (w:=(-4202)) s3067x0_1 s3067x1_2
private theorem s3067x2_3 : Sum (candidate 3067) 385 192 553 := checked (by decide +kernel)
private theorem s3067x3_4 : Sum (candidate 3067) 577 174 456 := checked (by decide +kernel)
private theorem s3067x2_4 : Sum (candidate 3067) 385 366 1009 := join (a:=385) (n:=192) (m:=174) (z:=553) (w:=456) s3067x2_3 s3067x3_4
private theorem s3067x0_4 : Sum (candidate 3067) 1 750 (-1634) := join (a:=1) (n:=384) (m:=366) (z:=(-2643)) (w:=1009) s3067x0_2 s3067x2_4
private theorem p3067x0_1 : Sum (page 3067) 0 32 300303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3067x1_2 : Sum (page 3067) 32 32 (-242056) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3067x2_3 : Sum (page 3067) 64 32 (-309172) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3067x1_3 : Sum (page 3067) 32 64 (-551228) := join (a:=32) (n:=32) (m:=32) (z:=(-242056)) (w:=(-309172)) p3067x1_2 p3067x2_3
private theorem p3067x0_3 : Sum (page 3067) 0 96 (-250925) := join (a:=0) (n:=32) (m:=64) (z:=300303) (w:=(-551228)) p3067x0_1 p3067x1_3
private theorem p3067x3_4 : Sum (page 3067) 96 32 219376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3067x4_5 : Sum (page 3067) 128 32 32496 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3067x3_5 : Sum (page 3067) 96 64 251872 := join (a:=96) (n:=32) (m:=32) (z:=219376) (w:=32496) p3067x3_4 p3067x4_5
private theorem p3067x5_6 : Sum (page 3067) 160 32 10565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3067x6_7 : Sum (page 3067) 192 32 (-142881) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3067x5_7 : Sum (page 3067) 160 64 (-132316) := join (a:=160) (n:=32) (m:=32) (z:=10565) (w:=(-142881)) p3067x5_6 p3067x6_7
private theorem p3067x3_7 : Sum (page 3067) 96 128 119556 := join (a:=96) (n:=64) (m:=64) (z:=251872) (w:=(-132316)) p3067x3_5 p3067x5_7
private theorem p3067x0_7 : Sum (page 3067) 0 224 (-131369) := join (a:=0) (n:=96) (m:=128) (z:=(-250925)) (w:=119556) p3067x0_3 p3067x3_7
private theorem p3067x7_8 : Sum (page 3067) 224 32 157655 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3067x8_9 : Sum (page 3067) 256 32 128003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3067x9_10 : Sum (page 3067) 288 32 (-227136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3067x8_10 : Sum (page 3067) 256 64 (-99133) := join (a:=256) (n:=32) (m:=32) (z:=128003) (w:=(-227136)) p3067x8_9 p3067x9_10
private theorem p3067x7_10 : Sum (page 3067) 224 96 58522 := join (a:=224) (n:=32) (m:=64) (z:=157655) (w:=(-99133)) p3067x7_8 p3067x8_10
private theorem p3067x10_11 : Sum (page 3067) 320 32 (-73339) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3067x11_12 : Sum (page 3067) 352 32 136501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3067x10_12 : Sum (page 3067) 320 64 63162 := join (a:=320) (n:=32) (m:=32) (z:=(-73339)) (w:=136501) p3067x10_11 p3067x11_12
private theorem p3067x12_13 : Sum (page 3067) 384 32 104349 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3067x13_14 : Sum (page 3067) 416 8 (-98279) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3067x12_14 : Sum (page 3067) 384 40 6070 := join (a:=384) (n:=32) (m:=8) (z:=104349) (w:=(-98279)) p3067x12_13 p3067x13_14
private theorem p3067x10_14 : Sum (page 3067) 320 104 69232 := join (a:=320) (n:=64) (m:=40) (z:=63162) (w:=6070) p3067x10_12 p3067x12_14
private theorem p3067x7_14 : Sum (page 3067) 224 200 127754 := join (a:=224) (n:=96) (m:=104) (z:=58522) (w:=69232) p3067x7_10 p3067x10_14
private theorem p3067x0_14 : Sum (page 3067) 0 424 (-3615) := join (a:=0) (n:=224) (m:=200) (z:=(-131369)) (w:=127754) p3067x0_7 p3067x7_14
private theorem r3067 : Mixed 3067 3068 := rect_one (certify (K:=750) (blocks:=424) (s:=(-1634)) (t:=(-3615)) (by decide +kernel) s3067x0_4 p3067x0_14 (by decide +kernel))
private theorem g3067 : Mixed 3068 3079 := from_sparse (skip_interval (n:=11) (w:=0x82204018080e03128081204) (by decide +kernel))
private theorem s3079x0_1 : Sum (candidate 3079) 1 192 1492 := checked (by decide +kernel)
private theorem s3079x1_2 : Sum (candidate 3079) 193 192 (-4428) := checked (by decide +kernel)
private theorem s3079x0_2 : Sum (candidate 3079) 1 384 (-2936) := join (a:=1) (n:=192) (m:=192) (z:=1492) (w:=(-4428)) s3079x0_1 s3079x1_2
private theorem s3079x2_3 : Sum (candidate 3079) 385 192 801 := checked (by decide +kernel)
private theorem s3079x3_4 : Sum (candidate 3079) 577 173 455 := checked (by decide +kernel)
private theorem s3079x2_4 : Sum (candidate 3079) 385 365 1256 := join (a:=385) (n:=192) (m:=173) (z:=801) (w:=455) s3079x2_3 s3079x3_4
private theorem s3079x0_4 : Sum (candidate 3079) 1 749 (-1680) := join (a:=1) (n:=384) (m:=365) (z:=(-2936)) (w:=1256) s3079x0_2 s3079x2_4
private theorem p3079x0_1 : Sum (page 3079) 0 32 299145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3079x1_2 : Sum (page 3079) 32 32 (-241012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3079x2_3 : Sum (page 3079) 64 32 (-308030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3079x1_3 : Sum (page 3079) 32 64 (-549042) := join (a:=32) (n:=32) (m:=32) (z:=(-241012)) (w:=(-308030)) p3079x1_2 p3079x2_3
private theorem p3079x0_3 : Sum (page 3079) 0 96 (-249897) := join (a:=0) (n:=32) (m:=64) (z:=299145) (w:=(-549042)) p3079x0_1 p3079x1_3
private theorem p3079x3_4 : Sum (page 3079) 96 32 218413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3079x4_5 : Sum (page 3079) 128 32 32443 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3079x3_5 : Sum (page 3079) 96 64 250856 := join (a:=96) (n:=32) (m:=32) (z:=218413) (w:=32443) p3079x3_4 p3079x4_5
private theorem p3079x5_6 : Sum (page 3079) 160 32 10526 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3079x6_7 : Sum (page 3079) 192 32 (-142287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3079x5_7 : Sum (page 3079) 160 64 (-131761) := join (a:=160) (n:=32) (m:=32) (z:=10526) (w:=(-142287)) p3079x5_6 p3079x6_7
private theorem p3079x3_7 : Sum (page 3079) 96 128 119095 := join (a:=96) (n:=64) (m:=64) (z:=250856) (w:=(-131761)) p3079x3_5 p3079x5_7
private theorem p3079x0_7 : Sum (page 3079) 0 224 (-130802) := join (a:=0) (n:=96) (m:=128) (z:=(-249897)) (w:=119095) p3079x0_3 p3079x3_7
private theorem p3079x7_8 : Sum (page 3079) 224 32 157061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3079x8_9 : Sum (page 3079) 256 32 127459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3079x9_10 : Sum (page 3079) 288 32 (-226245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3079x8_10 : Sum (page 3079) 256 64 (-98786) := join (a:=256) (n:=32) (m:=32) (z:=127459) (w:=(-226245)) p3079x8_9 p3079x9_10
private theorem p3079x7_10 : Sum (page 3079) 224 96 58275 := join (a:=224) (n:=32) (m:=64) (z:=157061) (w:=(-98786)) p3079x7_8 p3079x8_10
private theorem p3079x10_11 : Sum (page 3079) 320 32 (-73057) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3079x11_12 : Sum (page 3079) 352 32 136028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3079x10_12 : Sum (page 3079) 320 64 62971 := join (a:=320) (n:=32) (m:=32) (z:=(-73057)) (w:=136028) p3079x10_11 p3079x11_12
private theorem p3079x12_13 : Sum (page 3079) 384 32 103912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3079x13_14 : Sum (page 3079) 416 7 (-90428) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3079x12_14 : Sum (page 3079) 384 39 13484 := join (a:=384) (n:=32) (m:=7) (z:=103912) (w:=(-90428)) p3079x12_13 p3079x13_14
private theorem p3079x10_14 : Sum (page 3079) 320 103 76455 := join (a:=320) (n:=64) (m:=39) (z:=62971) (w:=13484) p3079x10_12 p3079x12_14
private theorem p3079x7_14 : Sum (page 3079) 224 199 134730 := join (a:=224) (n:=96) (m:=103) (z:=58275) (w:=76455) p3079x7_10 p3079x10_14
private theorem p3079x0_14 : Sum (page 3079) 0 423 3928 := join (a:=0) (n:=224) (m:=199) (z:=(-130802)) (w:=134730) p3079x0_7 p3079x7_14
private theorem r3079 : Mixed 3079 3080 := rect_one (certify (K:=749) (blocks:=423) (s:=(-1680)) (t:=3928) (by decide +kernel) s3079x0_4 p3079x0_14 (by decide +kernel))
private theorem g3079 : Mixed 3080 3083 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s3083x0_1 : Sum (candidate 3083) 1 192 1455 := checked (by decide +kernel)
private theorem s3083x1_2 : Sum (candidate 3083) 193 192 (-4310) := checked (by decide +kernel)
private theorem s3083x0_2 : Sum (candidate 3083) 1 384 (-2855) := join (a:=1) (n:=192) (m:=192) (z:=1455) (w:=(-4310)) s3083x0_1 s3083x1_2
private theorem s3083x2_3 : Sum (candidate 3083) 385 192 887 := checked (by decide +kernel)
private theorem s3083x3_4 : Sum (candidate 3083) 577 172 306 := checked (by decide +kernel)
private theorem s3083x2_4 : Sum (candidate 3083) 385 364 1193 := join (a:=385) (n:=192) (m:=172) (z:=887) (w:=306) s3083x2_3 s3083x3_4
private theorem s3083x0_4 : Sum (candidate 3083) 1 748 (-1662) := join (a:=1) (n:=384) (m:=364) (z:=(-2855)) (w:=1193) s3083x0_2 s3083x2_4
private theorem p3083x0_1 : Sum (page 3083) 0 32 298818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3083x1_2 : Sum (page 3083) 32 32 (-240817) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3083x2_3 : Sum (page 3083) 64 32 (-307714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3083x1_3 : Sum (page 3083) 32 64 (-548531) := join (a:=32) (n:=32) (m:=32) (z:=(-240817)) (w:=(-307714)) p3083x1_2 p3083x2_3
private theorem p3083x0_3 : Sum (page 3083) 0 96 (-249713) := join (a:=0) (n:=32) (m:=64) (z:=298818) (w:=(-548531)) p3083x0_1 p3083x1_3
private theorem p3083x3_4 : Sum (page 3083) 96 32 218205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3083x4_5 : Sum (page 3083) 128 32 32448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3083x3_5 : Sum (page 3083) 96 64 250653 := join (a:=96) (n:=32) (m:=32) (z:=218205) (w:=32448) p3083x3_4 p3083x4_5
private theorem p3083x5_6 : Sum (page 3083) 160 32 10563 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3083x6_7 : Sum (page 3083) 192 32 (-142141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3083x5_7 : Sum (page 3083) 160 64 (-131578) := join (a:=160) (n:=32) (m:=32) (z:=10563) (w:=(-142141)) p3083x5_6 p3083x6_7
private theorem p3083x3_7 : Sum (page 3083) 96 128 119075 := join (a:=96) (n:=64) (m:=64) (z:=250653) (w:=(-131578)) p3083x3_5 p3083x5_7
private theorem p3083x0_7 : Sum (page 3083) 0 224 (-130638) := join (a:=0) (n:=96) (m:=128) (z:=(-249713)) (w:=119075) p3083x0_3 p3083x3_7
private theorem p3083x7_8 : Sum (page 3083) 224 32 156836 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3083x8_9 : Sum (page 3083) 256 32 127287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3083x9_10 : Sum (page 3083) 288 32 (-225915) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3083x8_10 : Sum (page 3083) 256 64 (-98628) := join (a:=256) (n:=32) (m:=32) (z:=127287) (w:=(-225915)) p3083x8_9 p3083x9_10
private theorem p3083x7_10 : Sum (page 3083) 224 96 58208 := join (a:=224) (n:=32) (m:=64) (z:=156836) (w:=(-98628)) p3083x7_8 p3083x8_10
private theorem p3083x10_11 : Sum (page 3083) 320 32 (-72904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3083x11_12 : Sum (page 3083) 352 32 135790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3083x10_12 : Sum (page 3083) 320 64 62886 := join (a:=320) (n:=32) (m:=32) (z:=(-72904)) (w:=135790) p3083x10_11 p3083x11_12
private theorem p3083x12_13 : Sum (page 3083) 384 32 103767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3083x13_14 : Sum (page 3083) 416 7 (-90316) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3083x12_14 : Sum (page 3083) 384 39 13451 := join (a:=384) (n:=32) (m:=7) (z:=103767) (w:=(-90316)) p3083x12_13 p3083x13_14
private theorem p3083x10_14 : Sum (page 3083) 320 103 76337 := join (a:=320) (n:=64) (m:=39) (z:=62886) (w:=13451) p3083x10_12 p3083x12_14
private theorem p3083x7_14 : Sum (page 3083) 224 199 134545 := join (a:=224) (n:=96) (m:=103) (z:=58208) (w:=76337) p3083x7_10 p3083x10_14
private theorem p3083x0_14 : Sum (page 3083) 0 423 3907 := join (a:=0) (n:=224) (m:=199) (z:=(-130638)) (w:=134545) p3083x0_7 p3083x7_14
private theorem r3083 : Mixed 3083 3084 := rect_one (certify (K:=748) (blocks:=423) (s:=(-1662)) (t:=3907) (by decide +kernel) s3083x0_4 p3083x0_14 (by decide +kernel))
private theorem g3083 : Mixed 3084 3089 := from_sparse (skip_interval (n:=5) (w:=0x10048080a04) (by decide +kernel))
private theorem s3089x0_1 : Sum (candidate 3089) 1 192 1161 := checked (by decide +kernel)
private theorem s3089x1_2 : Sum (candidate 3089) 193 192 (-4309) := checked (by decide +kernel)
private theorem s3089x0_2 : Sum (candidate 3089) 1 384 (-3148) := join (a:=1) (n:=192) (m:=192) (z:=1161) (w:=(-4309)) s3089x0_1 s3089x1_2
private theorem s3089x2_3 : Sum (candidate 3089) 385 192 1140 := checked (by decide +kernel)
private theorem s3089x3_4 : Sum (candidate 3089) 577 173 348 := checked (by decide +kernel)
private theorem s3089x2_4 : Sum (candidate 3089) 385 365 1488 := join (a:=385) (n:=192) (m:=173) (z:=1140) (w:=348) s3089x2_3 s3089x3_4
private theorem s3089x0_4 : Sum (candidate 3089) 1 749 (-1660) := join (a:=1) (n:=384) (m:=365) (z:=(-3148)) (w:=1488) s3089x0_2 s3089x2_4
private theorem p3089x0_1 : Sum (page 3089) 0 32 298222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3089x1_2 : Sum (page 3089) 32 32 (-240393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3089x2_3 : Sum (page 3089) 64 32 (-307022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3089x1_3 : Sum (page 3089) 32 64 (-547415) := join (a:=32) (n:=32) (m:=32) (z:=(-240393)) (w:=(-307022)) p3089x1_2 p3089x2_3
private theorem p3089x0_3 : Sum (page 3089) 0 96 (-249193) := join (a:=0) (n:=32) (m:=64) (z:=298222) (w:=(-547415)) p3089x0_1 p3089x1_3
private theorem p3089x3_4 : Sum (page 3089) 96 32 217761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3089x4_5 : Sum (page 3089) 128 32 32307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3089x3_5 : Sum (page 3089) 96 64 250068 := join (a:=96) (n:=32) (m:=32) (z:=217761) (w:=32307) p3089x3_4 p3089x4_5
private theorem p3089x5_6 : Sum (page 3089) 160 32 10506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3089x6_7 : Sum (page 3089) 192 32 (-141838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3089x5_7 : Sum (page 3089) 160 64 (-131332) := join (a:=160) (n:=32) (m:=32) (z:=10506) (w:=(-141838)) p3089x5_6 p3089x6_7
private theorem p3089x3_7 : Sum (page 3089) 96 128 118736 := join (a:=96) (n:=64) (m:=64) (z:=250068) (w:=(-131332)) p3089x3_5 p3089x5_7
private theorem p3089x0_7 : Sum (page 3089) 0 224 (-130457) := join (a:=0) (n:=96) (m:=128) (z:=(-249193)) (w:=118736) p3089x0_3 p3089x3_7
private theorem p3089x7_8 : Sum (page 3089) 224 32 156596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3089x8_9 : Sum (page 3089) 256 32 127105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3089x9_10 : Sum (page 3089) 288 32 (-225483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3089x8_10 : Sum (page 3089) 256 64 (-98378) := join (a:=256) (n:=32) (m:=32) (z:=127105) (w:=(-225483)) p3089x8_9 p3089x9_10
private theorem p3089x7_10 : Sum (page 3089) 224 96 58218 := join (a:=224) (n:=32) (m:=64) (z:=156596) (w:=(-98378)) p3089x7_8 p3089x8_10
private theorem p3089x10_11 : Sum (page 3089) 320 32 (-72874) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3089x11_12 : Sum (page 3089) 352 32 135610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3089x10_12 : Sum (page 3089) 320 64 62736 := join (a:=320) (n:=32) (m:=32) (z:=(-72874)) (w:=135610) p3089x10_11 p3089x11_12
private theorem p3089x12_13 : Sum (page 3089) 384 32 103559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3089x13_14 : Sum (page 3089) 416 6 (-64682) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3089x12_14 : Sum (page 3089) 384 38 38877 := join (a:=384) (n:=32) (m:=6) (z:=103559) (w:=(-64682)) p3089x12_13 p3089x13_14
private theorem p3089x10_14 : Sum (page 3089) 320 102 101613 := join (a:=320) (n:=64) (m:=38) (z:=62736) (w:=38877) p3089x10_12 p3089x12_14
private theorem p3089x7_14 : Sum (page 3089) 224 198 159831 := join (a:=224) (n:=96) (m:=102) (z:=58218) (w:=101613) p3089x7_10 p3089x10_14
private theorem p3089x0_14 : Sum (page 3089) 0 422 29374 := join (a:=0) (n:=224) (m:=198) (z:=(-130457)) (w:=159831) p3089x0_7 p3089x7_14
private theorem r3089 : Mixed 3089 3090 := rect_one (certify (K:=749) (blocks:=422) (s:=(-1660)) (t:=29374) (by decide +kernel) s3089x0_4 p3089x0_14 (by decide +kernel))
private theorem g3089 : Mixed 3090 3109 := from_sparse (skip_interval (n:=19) (w:=0x101a020d8803a02038100602098200a02018101602) (by decide +kernel))
private theorem s3109x0_1 : Sum (candidate 3109) 1 192 1466 := checked (by decide +kernel)
private theorem s3109x1_2 : Sum (candidate 3109) 193 192 (-5234) := checked (by decide +kernel)
private theorem s3109x0_2 : Sum (candidate 3109) 1 384 (-3768) := join (a:=1) (n:=192) (m:=192) (z:=1466) (w:=(-5234)) s3109x0_1 s3109x1_2
private theorem s3109x2_3 : Sum (candidate 3109) 385 192 1704 := checked (by decide +kernel)
private theorem s3109x3_4 : Sum (candidate 3109) 577 170 567 := checked (by decide +kernel)
private theorem s3109x2_4 : Sum (candidate 3109) 385 362 2271 := join (a:=385) (n:=192) (m:=170) (z:=1704) (w:=567) s3109x2_3 s3109x3_4
private theorem s3109x0_4 : Sum (candidate 3109) 1 746 (-1497) := join (a:=1) (n:=384) (m:=362) (z:=(-3768)) (w:=2271) s3109x0_2 s3109x2_4
private theorem p3109x0_1 : Sum (page 3109) 0 32 296305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3109x1_2 : Sum (page 3109) 32 32 (-238751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3109x2_3 : Sum (page 3109) 64 32 (-305133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3109x1_3 : Sum (page 3109) 32 64 (-543884) := join (a:=32) (n:=32) (m:=32) (z:=(-238751)) (w:=(-305133)) p3109x1_2 p3109x2_3
private theorem p3109x0_3 : Sum (page 3109) 0 96 (-247579) := join (a:=0) (n:=32) (m:=64) (z:=296305) (w:=(-543884)) p3109x0_1 p3109x1_3
private theorem p3109x3_4 : Sum (page 3109) 96 32 216340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3109x4_5 : Sum (page 3109) 128 32 32106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3109x3_5 : Sum (page 3109) 96 64 248446 := join (a:=96) (n:=32) (m:=32) (z:=216340) (w:=32106) p3109x3_4 p3109x4_5
private theorem p3109x5_6 : Sum (page 3109) 160 32 10410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3109x6_7 : Sum (page 3109) 192 32 (-140862) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3109x5_7 : Sum (page 3109) 160 64 (-130452) := join (a:=160) (n:=32) (m:=32) (z:=10410) (w:=(-140862)) p3109x5_6 p3109x6_7
private theorem p3109x3_7 : Sum (page 3109) 96 128 117994 := join (a:=96) (n:=64) (m:=64) (z:=248446) (w:=(-130452)) p3109x3_5 p3109x5_7
private theorem p3109x0_7 : Sum (page 3109) 0 224 (-129585) := join (a:=0) (n:=96) (m:=128) (z:=(-247579)) (w:=117994) p3109x0_3 p3109x3_7
private theorem p3109x7_8 : Sum (page 3109) 224 32 155490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3109x8_9 : Sum (page 3109) 256 32 126269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3109x9_10 : Sum (page 3109) 288 32 (-224019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3109x8_10 : Sum (page 3109) 256 64 (-97750) := join (a:=256) (n:=32) (m:=32) (z:=126269) (w:=(-224019)) p3109x8_9 p3109x9_10
private theorem p3109x7_10 : Sum (page 3109) 224 96 57740 := join (a:=224) (n:=32) (m:=64) (z:=155490) (w:=(-97750)) p3109x7_8 p3109x8_10
private theorem p3109x10_11 : Sum (page 3109) 320 32 (-72291) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3109x11_12 : Sum (page 3109) 352 32 134668 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3109x10_12 : Sum (page 3109) 320 64 62377 := join (a:=320) (n:=32) (m:=32) (z:=(-72291)) (w:=134668) p3109x10_11 p3109x11_12
private theorem p3109x12_13 : Sum (page 3109) 384 32 102880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3109x13_14 : Sum (page 3109) 416 5 (-38202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3109x12_14 : Sum (page 3109) 384 37 64678 := join (a:=384) (n:=32) (m:=5) (z:=102880) (w:=(-38202)) p3109x12_13 p3109x13_14
private theorem p3109x10_14 : Sum (page 3109) 320 101 127055 := join (a:=320) (n:=64) (m:=37) (z:=62377) (w:=64678) p3109x10_12 p3109x12_14
private theorem p3109x7_14 : Sum (page 3109) 224 197 184795 := join (a:=224) (n:=96) (m:=101) (z:=57740) (w:=127055) p3109x7_10 p3109x10_14
private theorem p3109x0_14 : Sum (page 3109) 0 421 55210 := join (a:=0) (n:=224) (m:=197) (z:=(-129585)) (w:=184795) p3109x0_7 p3109x7_14
private theorem r3109 : Mixed 3109 3110 := rect_one (certify (K:=746) (blocks:=421) (s:=(-1497)) (t:=55210) (by decide +kernel) s3109x0_4 p3109x0_14 (by decide +kernel))
private theorem g3109 : Mixed 3110 3119 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02058200602) (by decide +kernel))
private theorem s3119x0_1 : Sum (candidate 3119) 1 192 1685 := checked (by decide +kernel)
private theorem s3119x1_2 : Sum (candidate 3119) 193 192 (-5106) := checked (by decide +kernel)
private theorem s3119x0_2 : Sum (candidate 3119) 1 384 (-3421) := join (a:=1) (n:=192) (m:=192) (z:=1685) (w:=(-5106)) s3119x0_1 s3119x1_2
private theorem s3119x2_3 : Sum (candidate 3119) 385 192 1592 := checked (by decide +kernel)
private theorem s3119x3_4 : Sum (candidate 3119) 577 169 356 := checked (by decide +kernel)
private theorem s3119x2_4 : Sum (candidate 3119) 385 361 1948 := join (a:=385) (n:=192) (m:=169) (z:=1592) (w:=356) s3119x2_3 s3119x3_4
private theorem s3119x0_4 : Sum (candidate 3119) 1 745 (-1473) := join (a:=1) (n:=384) (m:=361) (z:=(-3421)) (w:=1948) s3119x0_2 s3119x2_4
private theorem p3119x0_1 : Sum (page 3119) 0 32 295371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3119x1_2 : Sum (page 3119) 32 32 (-238062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3119x2_3 : Sum (page 3119) 64 32 (-304101) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3119x1_3 : Sum (page 3119) 32 64 (-542163) := join (a:=32) (n:=32) (m:=32) (z:=(-238062)) (w:=(-304101)) p3119x1_2 p3119x2_3
private theorem p3119x0_3 : Sum (page 3119) 0 96 (-246792) := join (a:=0) (n:=32) (m:=64) (z:=295371) (w:=(-542163)) p3119x0_1 p3119x1_3
private theorem p3119x3_4 : Sum (page 3119) 96 32 215664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3119x4_5 : Sum (page 3119) 128 32 32068 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3119x3_5 : Sum (page 3119) 96 64 247732 := join (a:=96) (n:=32) (m:=32) (z:=215664) (w:=32068) p3119x3_4 p3119x4_5
private theorem p3119x5_6 : Sum (page 3119) 160 32 10381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3119x6_7 : Sum (page 3119) 192 32 (-140451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3119x5_7 : Sum (page 3119) 160 64 (-130070) := join (a:=160) (n:=32) (m:=32) (z:=10381) (w:=(-140451)) p3119x5_6 p3119x6_7
private theorem p3119x3_7 : Sum (page 3119) 96 128 117662 := join (a:=96) (n:=64) (m:=64) (z:=247732) (w:=(-130070)) p3119x3_5 p3119x5_7
private theorem p3119x0_7 : Sum (page 3119) 0 224 (-129130) := join (a:=0) (n:=96) (m:=128) (z:=(-246792)) (w:=117662) p3119x0_3 p3119x3_7
private theorem p3119x7_8 : Sum (page 3119) 224 32 155027 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3119x8_9 : Sum (page 3119) 256 32 125860 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3119x9_10 : Sum (page 3119) 288 32 (-223394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3119x8_10 : Sum (page 3119) 256 64 (-97534) := join (a:=256) (n:=32) (m:=32) (z:=125860) (w:=(-223394)) p3119x8_9 p3119x9_10
private theorem p3119x7_10 : Sum (page 3119) 224 96 57493 := join (a:=224) (n:=32) (m:=64) (z:=155027) (w:=(-97534)) p3119x7_8 p3119x8_10
private theorem p3119x10_11 : Sum (page 3119) 320 32 (-72050) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3119x11_12 : Sum (page 3119) 352 32 134245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3119x10_12 : Sum (page 3119) 320 64 62195 := join (a:=320) (n:=32) (m:=32) (z:=(-72050)) (w:=134245) p3119x10_11 p3119x11_12
private theorem p3119x12_13 : Sum (page 3119) 384 32 102624 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3119x13_14 : Sum (page 3119) 416 4 (-59673) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3119x12_14 : Sum (page 3119) 384 36 42951 := join (a:=384) (n:=32) (m:=4) (z:=102624) (w:=(-59673)) p3119x12_13 p3119x13_14
private theorem p3119x10_14 : Sum (page 3119) 320 100 105146 := join (a:=320) (n:=64) (m:=36) (z:=62195) (w:=42951) p3119x10_12 p3119x12_14
private theorem p3119x7_14 : Sum (page 3119) 224 196 162639 := join (a:=224) (n:=96) (m:=100) (z:=57493) (w:=105146) p3119x7_10 p3119x10_14
private theorem p3119x0_14 : Sum (page 3119) 0 420 33509 := join (a:=0) (n:=224) (m:=196) (z:=(-129130)) (w:=162639) p3119x0_7 p3119x7_14
private theorem r3119 : Mixed 3119 3120 := rect_one (certify (K:=745) (blocks:=420) (s:=(-1473)) (t:=33509) (by decide +kernel) s3119x0_4 p3119x0_14 (by decide +kernel))
private theorem g3119 : Mixed 3120 3121 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem h0_1 : Mixed 2729 2730 := r2729
private theorem h1_2 : Mixed 2730 2731 := g2729
private theorem h2_3 : Mixed 2731 2732 := r2731
private theorem h1_3 : Mixed 2730 2732 := mixed_join (b:=2731) h1_2 h2_3
private theorem h0_3 : Mixed 2729 2732 := mixed_join (b:=2730) h0_1 h1_3
private theorem h3_4 : Mixed 2732 2741 := g2731
private theorem h4_5 : Mixed 2741 2742 := r2741
private theorem h5_6 : Mixed 2742 2749 := g2741
private theorem h4_6 : Mixed 2741 2749 := mixed_join (b:=2742) h4_5 h5_6
private theorem h3_6 : Mixed 2732 2749 := mixed_join (b:=2741) h3_4 h4_6
private theorem h0_6 : Mixed 2729 2749 := mixed_join (b:=2732) h0_3 h3_6
private theorem h6_7 : Mixed 2749 2750 := r2749
private theorem h7_8 : Mixed 2750 2753 := g2749
private theorem h8_9 : Mixed 2753 2754 := r2753
private theorem h7_9 : Mixed 2750 2754 := mixed_join (b:=2753) h7_8 h8_9
private theorem h6_9 : Mixed 2749 2754 := mixed_join (b:=2750) h6_7 h7_9
private theorem h9_10 : Mixed 2754 2767 := g2753
private theorem h10_11 : Mixed 2767 2768 := r2767
private theorem h11_12 : Mixed 2768 2777 := g2767
private theorem h10_12 : Mixed 2767 2777 := mixed_join (b:=2768) h10_11 h11_12
private theorem h9_12 : Mixed 2754 2777 := mixed_join (b:=2767) h9_10 h10_12
private theorem h6_12 : Mixed 2749 2777 := mixed_join (b:=2754) h6_9 h9_12
private theorem h0_12 : Mixed 2729 2777 := mixed_join (b:=2749) h0_6 h6_12
private theorem h12_13 : Mixed 2777 2778 := r2777
private theorem h13_14 : Mixed 2778 2789 := g2777
private theorem h14_15 : Mixed 2789 2790 := r2789
private theorem h13_15 : Mixed 2778 2790 := mixed_join (b:=2789) h13_14 h14_15
private theorem h12_15 : Mixed 2777 2790 := mixed_join (b:=2778) h12_13 h13_15
private theorem h15_16 : Mixed 2790 2791 := g2789
private theorem h16_17 : Mixed 2791 2792 := r2791
private theorem h17_18 : Mixed 2792 2797 := g2791
private theorem h16_18 : Mixed 2791 2797 := mixed_join (b:=2792) h16_17 h17_18
private theorem h15_18 : Mixed 2790 2797 := mixed_join (b:=2791) h15_16 h16_18
private theorem h12_18 : Mixed 2777 2797 := mixed_join (b:=2790) h12_15 h15_18
private theorem h18_19 : Mixed 2797 2798 := r2797
private theorem h19_20 : Mixed 2798 2801 := g2797
private theorem h20_21 : Mixed 2801 2802 := r2801
private theorem h19_21 : Mixed 2798 2802 := mixed_join (b:=2801) h19_20 h20_21
private theorem h18_21 : Mixed 2797 2802 := mixed_join (b:=2798) h18_19 h19_21
private theorem h21_22 : Mixed 2802 2803 := g2801
private theorem h22_23 : Mixed 2803 2804 := r2803
private theorem h23_24 : Mixed 2804 2809 := g2803
private theorem h22_24 : Mixed 2803 2809 := mixed_join (b:=2804) h22_23 h23_24
private theorem h21_24 : Mixed 2802 2809 := mixed_join (b:=2803) h21_22 h22_24
private theorem h18_24 : Mixed 2797 2809 := mixed_join (b:=2802) h18_21 h21_24
private theorem h12_24 : Mixed 2777 2809 := mixed_join (b:=2797) h12_18 h18_24
private theorem h0_24 : Mixed 2729 2809 := mixed_join (b:=2777) h0_12 h12_24
private theorem h24_25 : Mixed 2809 2810 := r2809
private theorem h25_26 : Mixed 2810 2819 := g2809
private theorem h26_27 : Mixed 2819 2820 := r2819
private theorem h25_27 : Mixed 2810 2820 := mixed_join (b:=2819) h25_26 h26_27
private theorem h24_27 : Mixed 2809 2820 := mixed_join (b:=2810) h24_25 h25_27
private theorem h27_28 : Mixed 2820 2833 := g2819
private theorem h28_29 : Mixed 2833 2834 := r2833
private theorem h29_30 : Mixed 2834 2837 := g2833
private theorem h28_30 : Mixed 2833 2837 := mixed_join (b:=2834) h28_29 h29_30
private theorem h27_30 : Mixed 2820 2837 := mixed_join (b:=2833) h27_28 h28_30
private theorem h24_30 : Mixed 2809 2837 := mixed_join (b:=2820) h24_27 h27_30
private theorem h30_31 : Mixed 2837 2838 := r2837
private theorem h31_32 : Mixed 2838 2843 := g2837
private theorem h32_33 : Mixed 2843 2844 := r2843
private theorem h31_33 : Mixed 2838 2844 := mixed_join (b:=2843) h31_32 h32_33
private theorem h30_33 : Mixed 2837 2844 := mixed_join (b:=2838) h30_31 h31_33
private theorem h33_34 : Mixed 2844 2851 := g2843
private theorem h34_35 : Mixed 2851 2852 := r2851
private theorem h35_36 : Mixed 2852 2857 := g2851
private theorem h34_36 : Mixed 2851 2857 := mixed_join (b:=2852) h34_35 h35_36
private theorem h33_36 : Mixed 2844 2857 := mixed_join (b:=2851) h33_34 h34_36
private theorem h30_36 : Mixed 2837 2857 := mixed_join (b:=2844) h30_33 h33_36
private theorem h24_36 : Mixed 2809 2857 := mixed_join (b:=2837) h24_30 h30_36
private theorem h36_37 : Mixed 2857 2858 := r2857
private theorem h37_38 : Mixed 2858 2861 := g2857
private theorem h38_39 : Mixed 2861 2862 := r2861
private theorem h37_39 : Mixed 2858 2862 := mixed_join (b:=2861) h37_38 h38_39
private theorem h36_39 : Mixed 2857 2862 := mixed_join (b:=2858) h36_37 h37_39
private theorem h39_40 : Mixed 2862 2879 := g2861
private theorem h40_41 : Mixed 2879 2880 := r2879
private theorem h41_42 : Mixed 2880 2887 := g2879
private theorem h40_42 : Mixed 2879 2887 := mixed_join (b:=2880) h40_41 h41_42
private theorem h39_42 : Mixed 2862 2887 := mixed_join (b:=2879) h39_40 h40_42
private theorem h36_42 : Mixed 2857 2887 := mixed_join (b:=2862) h36_39 h39_42
private theorem h42_43 : Mixed 2887 2888 := r2887
private theorem h43_44 : Mixed 2888 2897 := g2887
private theorem h44_45 : Mixed 2897 2898 := r2897
private theorem h43_45 : Mixed 2888 2898 := mixed_join (b:=2897) h43_44 h44_45
private theorem h42_45 : Mixed 2887 2898 := mixed_join (b:=2888) h42_43 h43_45
private theorem h45_46 : Mixed 2898 2903 := g2897
private theorem h46_47 : Mixed 2903 2904 := r2903
private theorem h47_48 : Mixed 2904 2909 := g2903
private theorem h46_48 : Mixed 2903 2909 := mixed_join (b:=2904) h46_47 h47_48
private theorem h45_48 : Mixed 2898 2909 := mixed_join (b:=2903) h45_46 h46_48
private theorem h42_48 : Mixed 2887 2909 := mixed_join (b:=2898) h42_45 h45_48
private theorem h36_48 : Mixed 2857 2909 := mixed_join (b:=2887) h36_42 h42_48
private theorem h24_48 : Mixed 2809 2909 := mixed_join (b:=2857) h24_36 h36_48
private theorem h0_48 : Mixed 2729 2909 := mixed_join (b:=2809) h0_24 h24_48
private theorem h48_49 : Mixed 2909 2910 := r2909
private theorem h49_50 : Mixed 2910 2917 := g2909
private theorem h50_51 : Mixed 2917 2918 := r2917
private theorem h49_51 : Mixed 2910 2918 := mixed_join (b:=2917) h49_50 h50_51
private theorem h48_51 : Mixed 2909 2918 := mixed_join (b:=2910) h48_49 h49_51
private theorem h51_52 : Mixed 2918 2927 := g2917
private theorem h52_53 : Mixed 2927 2928 := r2927
private theorem h53_54 : Mixed 2928 2939 := g2927
private theorem h52_54 : Mixed 2927 2939 := mixed_join (b:=2928) h52_53 h53_54
private theorem h51_54 : Mixed 2918 2939 := mixed_join (b:=2927) h51_52 h52_54
private theorem h48_54 : Mixed 2909 2939 := mixed_join (b:=2918) h48_51 h51_54
private theorem h54_55 : Mixed 2939 2940 := r2939
private theorem h55_56 : Mixed 2940 2953 := g2939
private theorem h56_57 : Mixed 2953 2954 := r2953
private theorem h55_57 : Mixed 2940 2954 := mixed_join (b:=2953) h55_56 h56_57
private theorem h54_57 : Mixed 2939 2954 := mixed_join (b:=2940) h54_55 h55_57
private theorem h57_58 : Mixed 2954 2957 := g2953
private theorem h58_59 : Mixed 2957 2958 := r2957
private theorem h59_60 : Mixed 2958 2963 := g2957
private theorem h58_60 : Mixed 2957 2963 := mixed_join (b:=2958) h58_59 h59_60
private theorem h57_60 : Mixed 2954 2963 := mixed_join (b:=2957) h57_58 h58_60
private theorem h54_60 : Mixed 2939 2963 := mixed_join (b:=2954) h54_57 h57_60
private theorem h48_60 : Mixed 2909 2963 := mixed_join (b:=2939) h48_54 h54_60
private theorem h60_61 : Mixed 2963 2964 := r2963
private theorem h61_62 : Mixed 2964 2969 := g2963
private theorem h62_63 : Mixed 2969 2970 := r2969
private theorem h61_63 : Mixed 2964 2970 := mixed_join (b:=2969) h61_62 h62_63
private theorem h60_63 : Mixed 2963 2970 := mixed_join (b:=2964) h60_61 h61_63
private theorem h63_64 : Mixed 2970 2971 := g2969
private theorem h64_65 : Mixed 2971 2972 := r2971
private theorem h65_66 : Mixed 2972 2999 := g2971
private theorem h64_66 : Mixed 2971 2999 := mixed_join (b:=2972) h64_65 h65_66
private theorem h63_66 : Mixed 2970 2999 := mixed_join (b:=2971) h63_64 h64_66
private theorem h60_66 : Mixed 2963 2999 := mixed_join (b:=2970) h60_63 h63_66
private theorem h66_67 : Mixed 2999 3000 := r2999
private theorem h67_68 : Mixed 3000 3001 := g2999
private theorem h68_69 : Mixed 3001 3002 := r3001
private theorem h67_69 : Mixed 3000 3002 := mixed_join (b:=3001) h67_68 h68_69
private theorem h66_69 : Mixed 2999 3002 := mixed_join (b:=3000) h66_67 h67_69
private theorem h69_70 : Mixed 3002 3011 := g3001
private theorem h70_71 : Mixed 3011 3012 := r3011
private theorem h71_72 : Mixed 3012 3019 := g3011
private theorem h70_72 : Mixed 3011 3019 := mixed_join (b:=3012) h70_71 h71_72
private theorem h69_72 : Mixed 3002 3019 := mixed_join (b:=3011) h69_70 h70_72
private theorem h66_72 : Mixed 2999 3019 := mixed_join (b:=3002) h66_69 h69_72
private theorem h60_72 : Mixed 2963 3019 := mixed_join (b:=2999) h60_66 h66_72
private theorem h48_72 : Mixed 2909 3019 := mixed_join (b:=2963) h48_60 h60_72
private theorem h72_73 : Mixed 3019 3020 := r3019
private theorem h73_74 : Mixed 3020 3023 := g3019
private theorem h74_75 : Mixed 3023 3024 := r3023
private theorem h73_75 : Mixed 3020 3024 := mixed_join (b:=3023) h73_74 h74_75
private theorem h72_75 : Mixed 3019 3024 := mixed_join (b:=3020) h72_73 h73_75
private theorem h75_76 : Mixed 3024 3037 := g3023
private theorem h76_77 : Mixed 3037 3038 := r3037
private theorem h77_78 : Mixed 3038 3041 := g3037
private theorem h76_78 : Mixed 3037 3041 := mixed_join (b:=3038) h76_77 h77_78
private theorem h75_78 : Mixed 3024 3041 := mixed_join (b:=3037) h75_76 h76_78
private theorem h72_78 : Mixed 3019 3041 := mixed_join (b:=3024) h72_75 h75_78
private theorem h78_79 : Mixed 3041 3042 := r3041
private theorem h79_80 : Mixed 3042 3049 := g3041
private theorem h80_81 : Mixed 3049 3050 := r3049
private theorem h79_81 : Mixed 3042 3050 := mixed_join (b:=3049) h79_80 h80_81
private theorem h78_81 : Mixed 3041 3050 := mixed_join (b:=3042) h78_79 h79_81
private theorem h81_82 : Mixed 3050 3061 := g3049
private theorem h82_83 : Mixed 3061 3062 := r3061
private theorem h83_84 : Mixed 3062 3067 := g3061
private theorem h82_84 : Mixed 3061 3067 := mixed_join (b:=3062) h82_83 h83_84
private theorem h81_84 : Mixed 3050 3067 := mixed_join (b:=3061) h81_82 h82_84
private theorem h78_84 : Mixed 3041 3067 := mixed_join (b:=3050) h78_81 h81_84
private theorem h72_84 : Mixed 3019 3067 := mixed_join (b:=3041) h72_78 h78_84
private theorem h84_85 : Mixed 3067 3068 := r3067
private theorem h85_86 : Mixed 3068 3079 := g3067
private theorem h86_87 : Mixed 3079 3080 := r3079
private theorem h85_87 : Mixed 3068 3080 := mixed_join (b:=3079) h85_86 h86_87
private theorem h84_87 : Mixed 3067 3080 := mixed_join (b:=3068) h84_85 h85_87
private theorem h87_88 : Mixed 3080 3083 := g3079
private theorem h88_89 : Mixed 3083 3084 := r3083
private theorem h89_90 : Mixed 3084 3089 := g3083
private theorem h88_90 : Mixed 3083 3089 := mixed_join (b:=3084) h88_89 h89_90
private theorem h87_90 : Mixed 3080 3089 := mixed_join (b:=3083) h87_88 h88_90
private theorem h84_90 : Mixed 3067 3089 := mixed_join (b:=3080) h84_87 h87_90
private theorem h90_91 : Mixed 3089 3090 := r3089
private theorem h91_92 : Mixed 3090 3109 := g3089
private theorem h92_93 : Mixed 3109 3110 := r3109
private theorem h91_93 : Mixed 3090 3110 := mixed_join (b:=3109) h91_92 h92_93
private theorem h90_93 : Mixed 3089 3110 := mixed_join (b:=3090) h90_91 h91_93
private theorem h93_94 : Mixed 3110 3119 := g3109
private theorem h94_95 : Mixed 3119 3120 := r3119
private theorem h95_96 : Mixed 3120 3121 := g3119
private theorem h94_96 : Mixed 3119 3121 := mixed_join (b:=3120) h94_95 h95_96
private theorem h93_96 : Mixed 3110 3121 := mixed_join (b:=3119) h93_94 h94_96
private theorem h90_96 : Mixed 3089 3121 := mixed_join (b:=3110) h90_93 h93_96
private theorem h84_96 : Mixed 3067 3121 := mixed_join (b:=3089) h84_90 h90_96
private theorem h72_96 : Mixed 3019 3121 := mixed_join (b:=3067) h72_84 h84_96
private theorem h48_96 : Mixed 2909 3121 := mixed_join (b:=3019) h48_72 h72_96
private theorem h0_96 : Mixed 2729 3121 := mixed_join (b:=2909) h0_48 h48_96
public theorem rows : Mixed 2729 3121 := h0_96
end ButheNumeric.Rect.RectGroup009
