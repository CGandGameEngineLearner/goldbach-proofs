module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup049
private theorem s20231x0_1 : Sum (candidate 20231) 1 192 391 := checked (by decide +kernel)
private theorem s20231x1_2 : Sum (candidate 20231) 193 100 538 := checked (by decide +kernel)
private theorem s20231x0_2 : Sum (candidate 20231) 1 292 929 := join (a:=1) (n:=192) (m:=100) (z:=391) (w:=538) s20231x0_1 s20231x1_2
private theorem p20231x0_1 : Sum (page 20231) 0 32 45564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20231x1_2 : Sum (page 20231) 32 32 (-36744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20231x2_3 : Sum (page 20231) 64 32 (-46875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20231x1_3 : Sum (page 20231) 32 64 (-83619) := join (a:=32) (n:=32) (m:=32) (z:=(-36744)) (w:=(-46875)) p20231x1_2 p20231x2_3
private theorem p20231x0_3 : Sum (page 20231) 0 96 (-38055) := join (a:=0) (n:=32) (m:=64) (z:=45564) (w:=(-83619)) p20231x0_1 p20231x1_3
private theorem p20231x3_4 : Sum (page 20231) 96 32 33263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20231x4_5 : Sum (page 20231) 128 32 4959 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20231x5_6 : Sum (page 20231) 160 5 31901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20231x4_6 : Sum (page 20231) 128 37 36860 := join (a:=128) (n:=32) (m:=5) (z:=4959) (w:=31901) p20231x4_5 p20231x5_6
private theorem p20231x3_6 : Sum (page 20231) 96 69 70123 := join (a:=96) (n:=32) (m:=37) (z:=33263) (w:=36860) p20231x3_4 p20231x4_6
private theorem p20231x0_6 : Sum (page 20231) 0 165 32068 := join (a:=0) (n:=96) (m:=69) (z:=(-38055)) (w:=70123) p20231x0_3 p20231x3_6
private theorem r20231 : Mixed 20231 20232 := rect_one (certify (K:=292) (blocks:=165) (s:=929) (t:=32068) (by decide +kernel) s20231x0_2 p20231x0_6 (by decide +kernel))
private theorem g20231 : Mixed 20232 20233 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s20233x0_1 : Sum (candidate 20233) 1 192 427 := checked (by decide +kernel)
private theorem s20233x1_2 : Sum (candidate 20233) 193 100 495 := checked (by decide +kernel)
private theorem s20233x0_2 : Sum (candidate 20233) 1 292 922 := join (a:=1) (n:=192) (m:=100) (z:=427) (w:=495) s20233x0_1 s20233x1_2
private theorem p20233x0_1 : Sum (page 20233) 0 32 45540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20233x1_2 : Sum (page 20233) 32 32 (-36700) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20233x2_3 : Sum (page 20233) 64 32 (-46837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20233x1_3 : Sum (page 20233) 32 64 (-83537) := join (a:=32) (n:=32) (m:=32) (z:=(-36700)) (w:=(-46837)) p20233x1_2 p20233x2_3
private theorem p20233x0_3 : Sum (page 20233) 0 96 (-37997) := join (a:=0) (n:=32) (m:=64) (z:=45540) (w:=(-83537)) p20233x0_1 p20233x1_3
private theorem p20233x3_4 : Sum (page 20233) 96 32 33228 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20233x4_5 : Sum (page 20233) 128 32 4951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20233x5_6 : Sum (page 20233) 160 5 31893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20233x4_6 : Sum (page 20233) 128 37 36844 := join (a:=128) (n:=32) (m:=5) (z:=4951) (w:=31893) p20233x4_5 p20233x5_6
private theorem p20233x3_6 : Sum (page 20233) 96 69 70072 := join (a:=96) (n:=32) (m:=37) (z:=33228) (w:=36844) p20233x3_4 p20233x4_6
private theorem p20233x0_6 : Sum (page 20233) 0 165 32075 := join (a:=0) (n:=96) (m:=69) (z:=(-37997)) (w:=70072) p20233x0_3 p20233x3_6
private theorem r20233 : Mixed 20233 20234 := rect_one (certify (K:=292) (blocks:=165) (s:=922) (t:=32075) (by decide +kernel) s20233x0_2 p20233x0_6 (by decide +kernel))
private theorem g20233 : Mixed 20234 20249 := from_sparse (skip_interval (n:=15) (w:=0x200602028103e02048404a021d8100602) (by decide +kernel))
private theorem s20249x0_1 : Sum (candidate 20249) 1 192 466 := checked (by decide +kernel)
private theorem s20249x1_2 : Sum (candidate 20249) 193 100 508 := checked (by decide +kernel)
private theorem s20249x0_2 : Sum (candidate 20249) 1 292 974 := join (a:=1) (n:=192) (m:=100) (z:=466) (w:=508) s20249x0_1 s20249x1_2
private theorem p20249x0_1 : Sum (page 20249) 0 32 45456 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20249x1_2 : Sum (page 20249) 32 32 (-36620) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20249x2_3 : Sum (page 20249) 64 32 (-46772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20249x1_3 : Sum (page 20249) 32 64 (-83392) := join (a:=32) (n:=32) (m:=32) (z:=(-36620)) (w:=(-46772)) p20249x1_2 p20249x2_3
private theorem p20249x0_3 : Sum (page 20249) 0 96 (-37936) := join (a:=0) (n:=32) (m:=64) (z:=45456) (w:=(-83392)) p20249x0_1 p20249x1_3
private theorem p20249x3_4 : Sum (page 20249) 96 32 33204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20249x4_5 : Sum (page 20249) 128 32 4882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20249x5_6 : Sum (page 20249) 160 5 31873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20249x4_6 : Sum (page 20249) 128 37 36755 := join (a:=128) (n:=32) (m:=5) (z:=4882) (w:=31873) p20249x4_5 p20249x5_6
private theorem p20249x3_6 : Sum (page 20249) 96 69 69959 := join (a:=96) (n:=32) (m:=37) (z:=33204) (w:=36755) p20249x3_4 p20249x4_6
private theorem p20249x0_6 : Sum (page 20249) 0 165 32023 := join (a:=0) (n:=96) (m:=69) (z:=(-37936)) (w:=69959) p20249x0_3 p20249x3_6
private theorem r20249 : Mixed 20249 20250 := rect_one (certify (K:=292) (blocks:=165) (s:=974) (t:=32023) (by decide +kernel) s20249x0_2 p20249x0_6 (by decide +kernel))
private theorem g20249 : Mixed 20250 20261 := from_sparse (skip_interval (n:=11) (w:=0x101202178800a02018100e02) (by decide +kernel))
private theorem s20261x0_1 : Sum (candidate 20261) 1 192 384 := checked (by decide +kernel)
private theorem s20261x1_2 : Sum (candidate 20261) 193 100 576 := checked (by decide +kernel)
private theorem s20261x0_2 : Sum (candidate 20261) 1 292 960 := join (a:=1) (n:=192) (m:=100) (z:=384) (w:=576) s20261x0_1 s20261x1_2
private theorem p20261x0_1 : Sum (page 20261) 0 32 45495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20261x1_2 : Sum (page 20261) 32 32 (-36636) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20261x2_3 : Sum (page 20261) 64 32 (-46753) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20261x1_3 : Sum (page 20261) 32 64 (-83389) := join (a:=32) (n:=32) (m:=32) (z:=(-36636)) (w:=(-46753)) p20261x1_2 p20261x2_3
private theorem p20261x0_3 : Sum (page 20261) 0 96 (-37894) := join (a:=0) (n:=32) (m:=64) (z:=45495) (w:=(-83389)) p20261x0_1 p20261x1_3
private theorem p20261x3_4 : Sum (page 20261) 96 32 33186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20261x4_5 : Sum (page 20261) 128 32 4891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20261x5_6 : Sum (page 20261) 160 5 31854 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20261x4_6 : Sum (page 20261) 128 37 36745 := join (a:=128) (n:=32) (m:=5) (z:=4891) (w:=31854) p20261x4_5 p20261x5_6
private theorem p20261x3_6 : Sum (page 20261) 96 69 69931 := join (a:=96) (n:=32) (m:=37) (z:=33186) (w:=36745) p20261x3_4 p20261x4_6
private theorem p20261x0_6 : Sum (page 20261) 0 165 32037 := join (a:=0) (n:=96) (m:=69) (z:=(-37894)) (w:=69931) p20261x0_3 p20261x3_6
private theorem r20261 : Mixed 20261 20262 := rect_one (certify (K:=292) (blocks:=165) (s:=960) (t:=32037) (by decide +kernel) s20261x0_2 p20261x0_6 (by decide +kernel))
private theorem g20261 : Mixed 20262 20269 := from_sparse (skip_interval (n:=7) (w:=0x101a02018202e02) (by decide +kernel))
private theorem s20269x0_1 : Sum (candidate 20269) 1 192 448 := checked (by decide +kernel)
private theorem s20269x1_2 : Sum (candidate 20269) 193 100 593 := checked (by decide +kernel)
private theorem s20269x0_2 : Sum (candidate 20269) 1 292 1041 := join (a:=1) (n:=192) (m:=100) (z:=448) (w:=593) s20269x0_1 s20269x1_2
private theorem p20269x0_1 : Sum (page 20269) 0 32 45450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20269x1_2 : Sum (page 20269) 32 32 (-36577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20269x2_3 : Sum (page 20269) 64 32 (-46781) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20269x1_3 : Sum (page 20269) 32 64 (-83358) := join (a:=32) (n:=32) (m:=32) (z:=(-36577)) (w:=(-46781)) p20269x1_2 p20269x2_3
private theorem p20269x0_3 : Sum (page 20269) 0 96 (-37908) := join (a:=0) (n:=32) (m:=64) (z:=45450) (w:=(-83358)) p20269x0_1 p20269x1_3
private theorem p20269x3_4 : Sum (page 20269) 96 32 33146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20269x4_5 : Sum (page 20269) 128 32 4912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20269x5_6 : Sum (page 20269) 160 5 31806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20269x4_6 : Sum (page 20269) 128 37 36718 := join (a:=128) (n:=32) (m:=5) (z:=4912) (w:=31806) p20269x4_5 p20269x5_6
private theorem p20269x3_6 : Sum (page 20269) 96 69 69864 := join (a:=96) (n:=32) (m:=37) (z:=33146) (w:=36718) p20269x3_4 p20269x4_6
private theorem p20269x0_6 : Sum (page 20269) 0 165 31956 := join (a:=0) (n:=96) (m:=69) (z:=(-37908)) (w:=69864) p20269x0_3 p20269x3_6
private theorem r20269 : Mixed 20269 20270 := rect_one (certify (K:=292) (blocks:=165) (s:=1041) (t:=31956) (by decide +kernel) s20269x0_2 p20269x0_6 (by decide +kernel))
private theorem g20269 : Mixed 20270 20287 := from_sparse (skip_interval (n:=17) (w:=0x2028100602088200e020d8103202058400602) (by decide +kernel))
private theorem s20287x0_1 : Sum (candidate 20287) 1 192 364 := checked (by decide +kernel)
private theorem s20287x1_2 : Sum (candidate 20287) 193 99 480 := checked (by decide +kernel)
private theorem s20287x0_2 : Sum (candidate 20287) 1 291 844 := join (a:=1) (n:=192) (m:=99) (z:=364) (w:=480) s20287x0_1 s20287x1_2
private theorem p20287x0_1 : Sum (page 20287) 0 32 45357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20287x1_2 : Sum (page 20287) 32 32 (-36569) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20287x2_3 : Sum (page 20287) 64 32 (-46647) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20287x1_3 : Sum (page 20287) 32 64 (-83216) := join (a:=32) (n:=32) (m:=32) (z:=(-36569)) (w:=(-46647)) p20287x1_2 p20287x2_3
private theorem p20287x0_3 : Sum (page 20287) 0 96 (-37859) := join (a:=0) (n:=32) (m:=64) (z:=45357) (w:=(-83216)) p20287x0_1 p20287x1_3
private theorem p20287x3_4 : Sum (page 20287) 96 32 33142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20287x4_5 : Sum (page 20287) 128 32 4978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20287x5_6 : Sum (page 20287) 160 5 31779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20287x4_6 : Sum (page 20287) 128 37 36757 := join (a:=128) (n:=32) (m:=5) (z:=4978) (w:=31779) p20287x4_5 p20287x5_6
private theorem p20287x3_6 : Sum (page 20287) 96 69 69899 := join (a:=96) (n:=32) (m:=37) (z:=33142) (w:=36757) p20287x3_4 p20287x4_6
private theorem p20287x0_6 : Sum (page 20287) 0 165 32040 := join (a:=0) (n:=96) (m:=69) (z:=(-37859)) (w:=69899) p20287x0_3 p20287x3_6
private theorem r20287 : Mixed 20287 20288 := rect_one (certify (K:=291) (blocks:=165) (s:=844) (t:=32040) (by decide +kernel) s20287x0_2 p20287x0_6 (by decide +kernel))
private theorem g20287 : Mixed 20288 20297 := from_sparse (skip_interval (n:=9) (w:=0x8048080e04338080640) (by decide +kernel))
private theorem s20297x0_1 : Sum (candidate 20297) 1 192 331 := checked (by decide +kernel)
private theorem s20297x1_2 : Sum (candidate 20297) 193 99 612 := checked (by decide +kernel)
private theorem s20297x0_2 : Sum (candidate 20297) 1 291 943 := join (a:=1) (n:=192) (m:=99) (z:=331) (w:=612) s20297x0_1 s20297x1_2
private theorem p20297x0_1 : Sum (page 20297) 0 32 45333 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20297x1_2 : Sum (page 20297) 32 32 (-36532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20297x2_3 : Sum (page 20297) 64 32 (-46737) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20297x1_3 : Sum (page 20297) 32 64 (-83269) := join (a:=32) (n:=32) (m:=32) (z:=(-36532)) (w:=(-46737)) p20297x1_2 p20297x2_3
private theorem p20297x0_3 : Sum (page 20297) 0 96 (-37936) := join (a:=0) (n:=32) (m:=64) (z:=45333) (w:=(-83269)) p20297x0_1 p20297x1_3
private theorem p20297x3_4 : Sum (page 20297) 96 32 33133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20297x4_5 : Sum (page 20297) 128 32 4940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20297x5_6 : Sum (page 20297) 160 5 31804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20297x4_6 : Sum (page 20297) 128 37 36744 := join (a:=128) (n:=32) (m:=5) (z:=4940) (w:=31804) p20297x4_5 p20297x5_6
private theorem p20297x3_6 : Sum (page 20297) 96 69 69877 := join (a:=96) (n:=32) (m:=37) (z:=33133) (w:=36744) p20297x3_4 p20297x4_6
private theorem p20297x0_6 : Sum (page 20297) 0 165 31941 := join (a:=0) (n:=96) (m:=69) (z:=(-37936)) (w:=69877) p20297x0_3 p20297x3_6
private theorem r20297 : Mixed 20297 20298 := rect_one (certify (K:=291) (blocks:=165) (s:=943) (t:=31941) (by decide +kernel) s20297x0_2 p20297x0_6 (by decide +kernel))
private theorem g20297 : Mixed 20298 20323 := from_sparse (skip_interval (n:=25) (w:=0x2038800602058100a020482026020b8100602028409e02018106a02) (by decide +kernel))
private theorem s20323x0_1 : Sum (candidate 20323) 1 192 329 := checked (by decide +kernel)
private theorem s20323x1_2 : Sum (candidate 20323) 193 99 635 := checked (by decide +kernel)
private theorem s20323x0_2 : Sum (candidate 20323) 1 291 964 := join (a:=1) (n:=192) (m:=99) (z:=329) (w:=635) s20323x0_1 s20323x1_2
private theorem p20323x0_1 : Sum (page 20323) 0 32 45369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20323x1_2 : Sum (page 20323) 32 32 (-36472) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20323x2_3 : Sum (page 20323) 64 32 (-46632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20323x1_3 : Sum (page 20323) 32 64 (-83104) := join (a:=32) (n:=32) (m:=32) (z:=(-36472)) (w:=(-46632)) p20323x1_2 p20323x2_3
private theorem p20323x0_3 : Sum (page 20323) 0 96 (-37735) := join (a:=0) (n:=32) (m:=64) (z:=45369) (w:=(-83104)) p20323x0_1 p20323x1_3
private theorem p20323x3_4 : Sum (page 20323) 96 32 33027 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20323x4_5 : Sum (page 20323) 128 32 4879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20323x5_6 : Sum (page 20323) 160 5 31749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20323x4_6 : Sum (page 20323) 128 37 36628 := join (a:=128) (n:=32) (m:=5) (z:=4879) (w:=31749) p20323x4_5 p20323x5_6
private theorem p20323x3_6 : Sum (page 20323) 96 69 69655 := join (a:=96) (n:=32) (m:=37) (z:=33027) (w:=36628) p20323x3_4 p20323x4_6
private theorem p20323x0_6 : Sum (page 20323) 0 165 31920 := join (a:=0) (n:=96) (m:=69) (z:=(-37735)) (w:=69655) p20323x0_3 p20323x3_6
private theorem r20323 : Mixed 20323 20324 := rect_one (certify (K:=291) (blocks:=165) (s:=964) (t:=31920) (by decide +kernel) s20323x0_2 p20323x0_6 (by decide +kernel))
private theorem g20323 : Mixed 20324 20327 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s20327x0_1 : Sum (candidate 20327) 1 192 405 := checked (by decide +kernel)
private theorem s20327x1_2 : Sum (candidate 20327) 193 99 679 := checked (by decide +kernel)
private theorem s20327x0_2 : Sum (candidate 20327) 1 291 1084 := join (a:=1) (n:=192) (m:=99) (z:=405) (w:=679) s20327x0_1 s20327x1_2
private theorem p20327x0_1 : Sum (page 20327) 0 32 45279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20327x1_2 : Sum (page 20327) 32 32 (-36477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20327x2_3 : Sum (page 20327) 64 32 (-46658) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20327x1_3 : Sum (page 20327) 32 64 (-83135) := join (a:=32) (n:=32) (m:=32) (z:=(-36477)) (w:=(-46658)) p20327x1_2 p20327x2_3
private theorem p20327x0_3 : Sum (page 20327) 0 96 (-37856) := join (a:=0) (n:=32) (m:=64) (z:=45279) (w:=(-83135)) p20327x0_1 p20327x1_3
private theorem p20327x3_4 : Sum (page 20327) 96 32 33040 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20327x4_5 : Sum (page 20327) 128 32 4884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20327x5_6 : Sum (page 20327) 160 5 31732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20327x4_6 : Sum (page 20327) 128 37 36616 := join (a:=128) (n:=32) (m:=5) (z:=4884) (w:=31732) p20327x4_5 p20327x5_6
private theorem p20327x3_6 : Sum (page 20327) 96 69 69656 := join (a:=96) (n:=32) (m:=37) (z:=33040) (w:=36616) p20327x3_4 p20327x4_6
private theorem p20327x0_6 : Sum (page 20327) 0 165 31800 := join (a:=0) (n:=96) (m:=69) (z:=(-37856)) (w:=69656) p20327x0_3 p20327x3_6
private theorem r20327 : Mixed 20327 20328 := rect_one (certify (K:=291) (blocks:=165) (s:=1084) (t:=31800) (by decide +kernel) s20327x0_2 p20327x0_6 (by decide +kernel))
private theorem g20327 : Mixed 20328 20333 := from_sparse (skip_interval (n:=5) (w:=0x4288083a08) (by decide +kernel))
private theorem s20333x0_1 : Sum (candidate 20333) 1 192 501 := checked (by decide +kernel)
private theorem s20333x1_2 : Sum (candidate 20333) 193 99 597 := checked (by decide +kernel)
private theorem s20333x0_2 : Sum (candidate 20333) 1 291 1098 := join (a:=1) (n:=192) (m:=99) (z:=501) (w:=597) s20333x0_1 s20333x1_2
private theorem p20333x0_1 : Sum (page 20333) 0 32 45351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20333x1_2 : Sum (page 20333) 32 32 (-36558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20333x2_3 : Sum (page 20333) 64 32 (-46674) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20333x1_3 : Sum (page 20333) 32 64 (-83232) := join (a:=32) (n:=32) (m:=32) (z:=(-36558)) (w:=(-46674)) p20333x1_2 p20333x2_3
private theorem p20333x0_3 : Sum (page 20333) 0 96 (-37881) := join (a:=0) (n:=32) (m:=64) (z:=45351) (w:=(-83232)) p20333x0_1 p20333x1_3
private theorem p20333x3_4 : Sum (page 20333) 96 32 33011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20333x4_5 : Sum (page 20333) 128 32 4926 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20333x5_6 : Sum (page 20333) 160 5 31730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20333x4_6 : Sum (page 20333) 128 37 36656 := join (a:=128) (n:=32) (m:=5) (z:=4926) (w:=31730) p20333x4_5 p20333x5_6
private theorem p20333x3_6 : Sum (page 20333) 96 69 69667 := join (a:=96) (n:=32) (m:=37) (z:=33011) (w:=36656) p20333x3_4 p20333x4_6
private theorem p20333x0_6 : Sum (page 20333) 0 165 31786 := join (a:=0) (n:=96) (m:=69) (z:=(-37881)) (w:=69667) p20333x0_3 p20333x3_6
private theorem r20333 : Mixed 20333 20334 := rect_one (certify (K:=291) (blocks:=165) (s:=1098) (t:=31786) (by decide +kernel) s20333x0_2 p20333x0_6 (by decide +kernel))
private theorem g20333 : Mixed 20334 20341 := from_sparse (skip_interval (n:=7) (w:=0x101602018400a02) (by decide +kernel))
private theorem s20341x0_1 : Sum (candidate 20341) 1 192 315 := checked (by decide +kernel)
private theorem s20341x1_2 : Sum (candidate 20341) 193 98 532 := checked (by decide +kernel)
private theorem s20341x0_2 : Sum (candidate 20341) 1 290 847 := join (a:=1) (n:=192) (m:=98) (z:=315) (w:=532) s20341x0_1 s20341x1_2
private theorem p20341x0_1 : Sum (page 20341) 0 32 45265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20341x1_2 : Sum (page 20341) 32 32 (-36472) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20341x2_3 : Sum (page 20341) 64 32 (-46541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20341x1_3 : Sum (page 20341) 32 64 (-83013) := join (a:=32) (n:=32) (m:=32) (z:=(-36472)) (w:=(-46541)) p20341x1_2 p20341x2_3
private theorem p20341x0_3 : Sum (page 20341) 0 96 (-37748) := join (a:=0) (n:=32) (m:=64) (z:=45265) (w:=(-83013)) p20341x0_1 p20341x1_3
private theorem p20341x3_4 : Sum (page 20341) 96 32 33057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20341x4_5 : Sum (page 20341) 128 32 4922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20341x5_6 : Sum (page 20341) 160 5 31693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20341x4_6 : Sum (page 20341) 128 37 36615 := join (a:=128) (n:=32) (m:=5) (z:=4922) (w:=31693) p20341x4_5 p20341x5_6
private theorem p20341x3_6 : Sum (page 20341) 96 69 69672 := join (a:=96) (n:=32) (m:=37) (z:=33057) (w:=36615) p20341x3_4 p20341x4_6
private theorem p20341x0_6 : Sum (page 20341) 0 165 31924 := join (a:=0) (n:=96) (m:=69) (z:=(-37748)) (w:=69672) p20341x0_3 p20341x3_6
private theorem r20341 : Mixed 20341 20342 := rect_one (certify (K:=290) (blocks:=165) (s:=847) (t:=31924) (by decide +kernel) s20341x0_2 p20341x0_6 (by decide +kernel))
private theorem g20341 : Mixed 20342 20347 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s20347x0_1 : Sum (candidate 20347) 1 192 369 := checked (by decide +kernel)
private theorem s20347x1_2 : Sum (candidate 20347) 193 98 473 := checked (by decide +kernel)
private theorem s20347x0_2 : Sum (candidate 20347) 1 290 842 := join (a:=1) (n:=192) (m:=98) (z:=369) (w:=473) s20347x0_1 s20347x1_2
private theorem p20347x0_1 : Sum (page 20347) 0 32 45273 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20347x1_2 : Sum (page 20347) 32 32 (-36491) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20347x2_3 : Sum (page 20347) 64 32 (-46533) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20347x1_3 : Sum (page 20347) 32 64 (-83024) := join (a:=32) (n:=32) (m:=32) (z:=(-36491)) (w:=(-46533)) p20347x1_2 p20347x2_3
private theorem p20347x0_3 : Sum (page 20347) 0 96 (-37751) := join (a:=0) (n:=32) (m:=64) (z:=45273) (w:=(-83024)) p20347x0_1 p20347x1_3
private theorem p20347x3_4 : Sum (page 20347) 96 32 33054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20347x4_5 : Sum (page 20347) 128 32 4927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20347x5_6 : Sum (page 20347) 160 5 31699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20347x4_6 : Sum (page 20347) 128 37 36626 := join (a:=128) (n:=32) (m:=5) (z:=4927) (w:=31699) p20347x4_5 p20347x5_6
private theorem p20347x3_6 : Sum (page 20347) 96 69 69680 := join (a:=96) (n:=32) (m:=37) (z:=33054) (w:=36626) p20347x3_4 p20347x4_6
private theorem p20347x0_6 : Sum (page 20347) 0 165 31929 := join (a:=0) (n:=96) (m:=69) (z:=(-37751)) (w:=69680) p20347x0_3 p20347x3_6
private theorem r20347 : Mixed 20347 20348 := rect_one (certify (K:=290) (blocks:=165) (s:=842) (t:=31929) (by decide +kernel) s20347x0_2 p20347x0_6 (by decide +kernel))
private theorem g20347 : Mixed 20348 20353 := from_sparse (skip_interval (n:=5) (w:=0x80178081204) (by decide +kernel))
private theorem s20353x0_1 : Sum (candidate 20353) 1 192 344 := checked (by decide +kernel)
private theorem s20353x1_2 : Sum (candidate 20353) 193 98 565 := checked (by decide +kernel)
private theorem s20353x0_2 : Sum (candidate 20353) 1 290 909 := join (a:=1) (n:=192) (m:=98) (z:=344) (w:=565) s20353x0_1 s20353x1_2
private theorem p20353x0_1 : Sum (page 20353) 0 32 45252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20353x1_2 : Sum (page 20353) 32 32 (-36497) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20353x2_3 : Sum (page 20353) 64 32 (-46605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20353x1_3 : Sum (page 20353) 32 64 (-83102) := join (a:=32) (n:=32) (m:=32) (z:=(-36497)) (w:=(-46605)) p20353x1_2 p20353x2_3
private theorem p20353x0_3 : Sum (page 20353) 0 96 (-37850) := join (a:=0) (n:=32) (m:=64) (z:=45252) (w:=(-83102)) p20353x0_1 p20353x1_3
private theorem p20353x3_4 : Sum (page 20353) 96 32 33048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20353x4_5 : Sum (page 20353) 128 32 4977 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20353x5_6 : Sum (page 20353) 160 5 31687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20353x4_6 : Sum (page 20353) 128 37 36664 := join (a:=128) (n:=32) (m:=5) (z:=4977) (w:=31687) p20353x4_5 p20353x5_6
private theorem p20353x3_6 : Sum (page 20353) 96 69 69712 := join (a:=96) (n:=32) (m:=37) (z:=33048) (w:=36664) p20353x3_4 p20353x4_6
private theorem p20353x0_6 : Sum (page 20353) 0 165 31862 := join (a:=0) (n:=96) (m:=69) (z:=(-37850)) (w:=69712) p20353x0_3 p20353x3_6
private theorem r20353 : Mixed 20353 20354 := rect_one (certify (K:=290) (blocks:=165) (s:=909) (t:=31862) (by decide +kernel) s20353x0_2 p20353x0_6 (by decide +kernel))
private theorem g20353 : Mixed 20354 20357 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s20357x0_1 : Sum (candidate 20357) 1 192 421 := checked (by decide +kernel)
private theorem s20357x1_2 : Sum (candidate 20357) 193 98 536 := checked (by decide +kernel)
private theorem s20357x0_2 : Sum (candidate 20357) 1 290 957 := join (a:=1) (n:=192) (m:=98) (z:=421) (w:=536) s20357x0_1 s20357x1_2
private theorem p20357x0_1 : Sum (page 20357) 0 32 45249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20357x1_2 : Sum (page 20357) 32 32 (-36462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20357x2_3 : Sum (page 20357) 64 32 (-46558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20357x1_3 : Sum (page 20357) 32 64 (-83020) := join (a:=32) (n:=32) (m:=32) (z:=(-36462)) (w:=(-46558)) p20357x1_2 p20357x2_3
private theorem p20357x0_3 : Sum (page 20357) 0 96 (-37771) := join (a:=0) (n:=32) (m:=64) (z:=45249) (w:=(-83020)) p20357x0_1 p20357x1_3
private theorem p20357x3_4 : Sum (page 20357) 96 32 33015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20357x4_5 : Sum (page 20357) 128 32 4906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20357x5_6 : Sum (page 20357) 160 5 31664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20357x4_6 : Sum (page 20357) 128 37 36570 := join (a:=128) (n:=32) (m:=5) (z:=4906) (w:=31664) p20357x4_5 p20357x5_6
private theorem p20357x3_6 : Sum (page 20357) 96 69 69585 := join (a:=96) (n:=32) (m:=37) (z:=33015) (w:=36570) p20357x3_4 p20357x4_6
private theorem p20357x0_6 : Sum (page 20357) 0 165 31814 := join (a:=0) (n:=96) (m:=69) (z:=(-37771)) (w:=69585) p20357x0_3 p20357x3_6
private theorem r20357 : Mixed 20357 20358 := rect_one (certify (K:=290) (blocks:=165) (s:=957) (t:=31814) (by decide +kernel) s20357x0_2 p20357x0_6 (by decide +kernel))
private theorem g20357 : Mixed 20358 20359 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s20359x0_1 : Sum (candidate 20359) 1 192 389 := checked (by decide +kernel)
private theorem s20359x1_2 : Sum (candidate 20359) 193 98 574 := checked (by decide +kernel)
private theorem s20359x0_2 : Sum (candidate 20359) 1 290 963 := join (a:=1) (n:=192) (m:=98) (z:=389) (w:=574) s20359x0_1 s20359x1_2
private theorem p20359x0_1 : Sum (page 20359) 0 32 45224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20359x1_2 : Sum (page 20359) 32 32 (-36411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20359x2_3 : Sum (page 20359) 64 32 (-46571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20359x1_3 : Sum (page 20359) 32 64 (-82982) := join (a:=32) (n:=32) (m:=32) (z:=(-36411)) (w:=(-46571)) p20359x1_2 p20359x2_3
private theorem p20359x0_3 : Sum (page 20359) 0 96 (-37758) := join (a:=0) (n:=32) (m:=64) (z:=45224) (w:=(-82982)) p20359x0_1 p20359x1_3
private theorem p20359x3_4 : Sum (page 20359) 96 32 32994 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20359x4_5 : Sum (page 20359) 128 32 4905 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20359x5_6 : Sum (page 20359) 160 5 31667 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20359x4_6 : Sum (page 20359) 128 37 36572 := join (a:=128) (n:=32) (m:=5) (z:=4905) (w:=31667) p20359x4_5 p20359x5_6
private theorem p20359x3_6 : Sum (page 20359) 96 69 69566 := join (a:=96) (n:=32) (m:=37) (z:=32994) (w:=36572) p20359x3_4 p20359x4_6
private theorem p20359x0_6 : Sum (page 20359) 0 165 31808 := join (a:=0) (n:=96) (m:=69) (z:=(-37758)) (w:=69566) p20359x0_3 p20359x3_6
private theorem r20359 : Mixed 20359 20360 := rect_one (certify (K:=290) (blocks:=165) (s:=963) (t:=31808) (by decide +kernel) s20359x0_2 p20359x0_6 (by decide +kernel))
private theorem g20359 : Mixed 20360 20369 := from_sparse (skip_interval (n:=9) (w:=0x10048080a04038080608) (by decide +kernel))
private theorem s20369x0_1 : Sum (candidate 20369) 1 192 321 := checked (by decide +kernel)
private theorem s20369x1_2 : Sum (candidate 20369) 193 98 690 := checked (by decide +kernel)
private theorem s20369x0_2 : Sum (candidate 20369) 1 290 1011 := join (a:=1) (n:=192) (m:=98) (z:=321) (w:=690) s20369x0_1 s20369x1_2
private theorem p20369x0_1 : Sum (page 20369) 0 32 45218 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20369x1_2 : Sum (page 20369) 32 32 (-36478) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20369x2_3 : Sum (page 20369) 64 32 (-46500) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20369x1_3 : Sum (page 20369) 32 64 (-82978) := join (a:=32) (n:=32) (m:=32) (z:=(-36478)) (w:=(-46500)) p20369x1_2 p20369x2_3
private theorem p20369x0_3 : Sum (page 20369) 0 96 (-37760) := join (a:=0) (n:=32) (m:=64) (z:=45218) (w:=(-82978)) p20369x0_1 p20369x1_3
private theorem p20369x3_4 : Sum (page 20369) 96 32 33024 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20369x4_5 : Sum (page 20369) 128 32 4815 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20369x5_6 : Sum (page 20369) 160 5 31681 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20369x4_6 : Sum (page 20369) 128 37 36496 := join (a:=128) (n:=32) (m:=5) (z:=4815) (w:=31681) p20369x4_5 p20369x5_6
private theorem p20369x3_6 : Sum (page 20369) 96 69 69520 := join (a:=96) (n:=32) (m:=37) (z:=33024) (w:=36496) p20369x3_4 p20369x4_6
private theorem p20369x0_6 : Sum (page 20369) 0 165 31760 := join (a:=0) (n:=96) (m:=69) (z:=(-37760)) (w:=69520) p20369x0_3 p20369x3_6
private theorem r20369 : Mixed 20369 20370 := rect_one (certify (K:=290) (blocks:=165) (s:=1011) (t:=31760) (by decide +kernel) s20369x0_2 p20369x0_6 (by decide +kernel))
private theorem g20369 : Mixed 20370 20389 := from_sparse (skip_interval (n:=19) (w:=0x1026020d88016022c810060203820fa02018101a02) (by decide +kernel))
private theorem s20389x0_1 : Sum (candidate 20389) 1 192 382 := checked (by decide +kernel)
private theorem s20389x1_2 : Sum (candidate 20389) 193 98 638 := checked (by decide +kernel)
private theorem s20389x0_2 : Sum (candidate 20389) 1 290 1020 := join (a:=1) (n:=192) (m:=98) (z:=382) (w:=638) s20389x0_1 s20389x1_2
private theorem p20389x0_1 : Sum (page 20389) 0 32 45177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20389x1_2 : Sum (page 20389) 32 32 (-36422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20389x2_3 : Sum (page 20389) 64 32 (-46496) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20389x1_3 : Sum (page 20389) 32 64 (-82918) := join (a:=32) (n:=32) (m:=32) (z:=(-36422)) (w:=(-46496)) p20389x1_2 p20389x2_3
private theorem p20389x0_3 : Sum (page 20389) 0 96 (-37741) := join (a:=0) (n:=32) (m:=64) (z:=45177) (w:=(-82918)) p20389x0_1 p20389x1_3
private theorem p20389x3_4 : Sum (page 20389) 96 32 32958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20389x4_5 : Sum (page 20389) 128 32 4873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20389x5_6 : Sum (page 20389) 160 5 31661 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20389x4_6 : Sum (page 20389) 128 37 36534 := join (a:=128) (n:=32) (m:=5) (z:=4873) (w:=31661) p20389x4_5 p20389x5_6
private theorem p20389x3_6 : Sum (page 20389) 96 69 69492 := join (a:=96) (n:=32) (m:=37) (z:=32958) (w:=36534) p20389x3_4 p20389x4_6
private theorem p20389x0_6 : Sum (page 20389) 0 165 31751 := join (a:=0) (n:=96) (m:=69) (z:=(-37741)) (w:=69492) p20389x0_3 p20389x3_6
private theorem r20389 : Mixed 20389 20390 := rect_one (certify (K:=290) (blocks:=165) (s:=1020) (t:=31751) (by decide +kernel) s20389x0_2 p20389x0_6 (by decide +kernel))
private theorem g20389 : Mixed 20390 20393 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s20393x0_1 : Sum (candidate 20393) 1 192 349 := checked (by decide +kernel)
private theorem s20393x1_2 : Sum (candidate 20393) 193 98 616 := checked (by decide +kernel)
private theorem s20393x0_2 : Sum (candidate 20393) 1 290 965 := join (a:=1) (n:=192) (m:=98) (z:=349) (w:=616) s20393x0_1 s20393x1_2
private theorem p20393x0_1 : Sum (page 20393) 0 32 45195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20393x1_2 : Sum (page 20393) 32 32 (-36494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20393x2_3 : Sum (page 20393) 64 32 (-46481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20393x1_3 : Sum (page 20393) 32 64 (-82975) := join (a:=32) (n:=32) (m:=32) (z:=(-36494)) (w:=(-46481)) p20393x1_2 p20393x2_3
private theorem p20393x0_3 : Sum (page 20393) 0 96 (-37780) := join (a:=0) (n:=32) (m:=64) (z:=45195) (w:=(-82975)) p20393x0_1 p20393x1_3
private theorem p20393x3_4 : Sum (page 20393) 96 32 33020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20393x4_5 : Sum (page 20393) 128 32 4930 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20393x5_6 : Sum (page 20393) 160 5 31636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20393x4_6 : Sum (page 20393) 128 37 36566 := join (a:=128) (n:=32) (m:=5) (z:=4930) (w:=31636) p20393x4_5 p20393x5_6
private theorem p20393x3_6 : Sum (page 20393) 96 69 69586 := join (a:=96) (n:=32) (m:=37) (z:=33020) (w:=36566) p20393x3_4 p20393x4_6
private theorem p20393x0_6 : Sum (page 20393) 0 165 31806 := join (a:=0) (n:=96) (m:=69) (z:=(-37780)) (w:=69586) p20393x0_3 p20393x3_6
private theorem r20393 : Mixed 20393 20394 := rect_one (certify (K:=290) (blocks:=165) (s:=965) (t:=31806) (by decide +kernel) s20393x0_2 p20393x0_6 (by decide +kernel))
private theorem g20393 : Mixed 20394 20399 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s20399x0_1 : Sum (candidate 20399) 1 192 296 := checked (by decide +kernel)
private theorem s20399x1_2 : Sum (candidate 20399) 193 98 597 := checked (by decide +kernel)
private theorem s20399x0_2 : Sum (candidate 20399) 1 290 893 := join (a:=1) (n:=192) (m:=98) (z:=296) (w:=597) s20399x0_1 s20399x1_2
private theorem p20399x0_1 : Sum (page 20399) 0 32 45166 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20399x1_2 : Sum (page 20399) 32 32 (-36310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20399x2_3 : Sum (page 20399) 64 32 (-46466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20399x1_3 : Sum (page 20399) 32 64 (-82776) := join (a:=32) (n:=32) (m:=32) (z:=(-36310)) (w:=(-46466)) p20399x1_2 p20399x2_3
private theorem p20399x0_3 : Sum (page 20399) 0 96 (-37610) := join (a:=0) (n:=32) (m:=64) (z:=45166) (w:=(-82776)) p20399x0_1 p20399x1_3
private theorem p20399x3_4 : Sum (page 20399) 96 32 32932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20399x4_5 : Sum (page 20399) 128 32 4934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20399x5_6 : Sum (page 20399) 160 5 31622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20399x4_6 : Sum (page 20399) 128 37 36556 := join (a:=128) (n:=32) (m:=5) (z:=4934) (w:=31622) p20399x4_5 p20399x5_6
private theorem p20399x3_6 : Sum (page 20399) 96 69 69488 := join (a:=96) (n:=32) (m:=37) (z:=32932) (w:=36556) p20399x3_4 p20399x4_6
private theorem p20399x0_6 : Sum (page 20399) 0 165 31878 := join (a:=0) (n:=96) (m:=69) (z:=(-37610)) (w:=69488) p20399x0_3 p20399x3_6
private theorem r20399 : Mixed 20399 20400 := rect_one (certify (K:=290) (blocks:=165) (s:=893) (t:=31878) (by decide +kernel) s20399x0_2 p20399x0_6 (by decide +kernel))
private theorem g20399 : Mixed 20400 20407 := from_sparse (skip_interval (n:=7) (w:=0x80a04048082e10) (by decide +kernel))
private theorem s20407x0_1 : Sum (candidate 20407) 1 192 408 := checked (by decide +kernel)
private theorem s20407x1_2 : Sum (candidate 20407) 193 98 656 := checked (by decide +kernel)
private theorem s20407x0_2 : Sum (candidate 20407) 1 290 1064 := join (a:=1) (n:=192) (m:=98) (z:=408) (w:=656) s20407x0_1 s20407x1_2
private theorem p20407x0_1 : Sum (page 20407) 0 32 45114 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20407x1_2 : Sum (page 20407) 32 32 (-36383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20407x2_3 : Sum (page 20407) 64 32 (-46436) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20407x1_3 : Sum (page 20407) 32 64 (-82819) := join (a:=32) (n:=32) (m:=32) (z:=(-36383)) (w:=(-46436)) p20407x1_2 p20407x2_3
private theorem p20407x0_3 : Sum (page 20407) 0 96 (-37705) := join (a:=0) (n:=32) (m:=64) (z:=45114) (w:=(-82819)) p20407x0_1 p20407x1_3
private theorem p20407x3_4 : Sum (page 20407) 96 32 32905 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20407x4_5 : Sum (page 20407) 128 32 4918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20407x5_6 : Sum (page 20407) 160 5 31589 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20407x4_6 : Sum (page 20407) 128 37 36507 := join (a:=128) (n:=32) (m:=5) (z:=4918) (w:=31589) p20407x4_5 p20407x5_6
private theorem p20407x3_6 : Sum (page 20407) 96 69 69412 := join (a:=96) (n:=32) (m:=37) (z:=32905) (w:=36507) p20407x3_4 p20407x4_6
private theorem p20407x0_6 : Sum (page 20407) 0 165 31707 := join (a:=0) (n:=96) (m:=69) (z:=(-37705)) (w:=69412) p20407x0_3 p20407x3_6
private theorem r20407 : Mixed 20407 20408 := rect_one (certify (K:=290) (blocks:=165) (s:=1064) (t:=31707) (by decide +kernel) s20407x0_2 p20407x0_6 (by decide +kernel))
private theorem g20407 : Mixed 20408 20411 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s20411x0_1 : Sum (candidate 20411) 1 192 393 := checked (by decide +kernel)
private theorem s20411x1_2 : Sum (candidate 20411) 193 97 472 := checked (by decide +kernel)
private theorem s20411x0_2 : Sum (candidate 20411) 1 289 865 := join (a:=1) (n:=192) (m:=97) (z:=393) (w:=472) s20411x0_1 s20411x1_2
private theorem p20411x0_1 : Sum (page 20411) 0 32 45138 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20411x1_2 : Sum (page 20411) 32 32 (-36424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20411x2_3 : Sum (page 20411) 64 32 (-46392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20411x1_3 : Sum (page 20411) 32 64 (-82816) := join (a:=32) (n:=32) (m:=32) (z:=(-36424)) (w:=(-46392)) p20411x1_2 p20411x2_3
private theorem p20411x0_3 : Sum (page 20411) 0 96 (-37678) := join (a:=0) (n:=32) (m:=64) (z:=45138) (w:=(-82816)) p20411x0_1 p20411x1_3
private theorem p20411x3_4 : Sum (page 20411) 96 32 32967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20411x4_5 : Sum (page 20411) 128 32 4918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20411x5_6 : Sum (page 20411) 160 5 31586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20411x4_6 : Sum (page 20411) 128 37 36504 := join (a:=128) (n:=32) (m:=5) (z:=4918) (w:=31586) p20411x4_5 p20411x5_6
private theorem p20411x3_6 : Sum (page 20411) 96 69 69471 := join (a:=96) (n:=32) (m:=37) (z:=32967) (w:=36504) p20411x3_4 p20411x4_6
private theorem p20411x0_6 : Sum (page 20411) 0 165 31793 := join (a:=0) (n:=96) (m:=69) (z:=(-37678)) (w:=69471) p20411x0_3 p20411x3_6
private theorem r20411 : Mixed 20411 20412 := rect_one (certify (K:=289) (blocks:=165) (s:=865) (t:=31793) (by decide +kernel) s20411x0_2 p20411x0_6 (by decide +kernel))
private theorem g20411 : Mixed 20412 20431 := from_sparse (skip_interval (n:=19) (w:=0x83e04018083208068081204038082240018091204) (by decide +kernel))
private theorem s20431x0_1 : Sum (candidate 20431) 1 192 449 := checked (by decide +kernel)
private theorem s20431x1_2 : Sum (candidate 20431) 193 99 705 := checked (by decide +kernel)
private theorem s20431x0_2 : Sum (candidate 20431) 1 291 1154 := join (a:=1) (n:=192) (m:=99) (z:=449) (w:=705) s20431x0_1 s20431x1_2
private theorem p20431x0_1 : Sum (page 20431) 0 32 45107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20431x1_2 : Sum (page 20431) 32 32 (-36270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20431x2_3 : Sum (page 20431) 64 32 (-46422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20431x1_3 : Sum (page 20431) 32 64 (-82692) := join (a:=32) (n:=32) (m:=32) (z:=(-36270)) (w:=(-46422)) p20431x1_2 p20431x2_3
private theorem p20431x0_3 : Sum (page 20431) 0 96 (-37585) := join (a:=0) (n:=32) (m:=64) (z:=45107) (w:=(-82692)) p20431x0_1 p20431x1_3
private theorem p20431x3_4 : Sum (page 20431) 96 32 32865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20431x4_5 : Sum (page 20431) 128 32 4828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20431x5_6 : Sum (page 20431) 160 4 13580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20431x4_6 : Sum (page 20431) 128 36 18408 := join (a:=128) (n:=32) (m:=4) (z:=4828) (w:=13580) p20431x4_5 p20431x5_6
private theorem p20431x3_6 : Sum (page 20431) 96 68 51273 := join (a:=96) (n:=32) (m:=36) (z:=32865) (w:=18408) p20431x3_4 p20431x4_6
private theorem p20431x0_6 : Sum (page 20431) 0 164 13688 := join (a:=0) (n:=96) (m:=68) (z:=(-37585)) (w:=51273) p20431x0_3 p20431x3_6
private theorem r20431 : Mixed 20431 20432 := rect_one (certify (K:=291) (blocks:=164) (s:=1154) (t:=13688) (by decide +kernel) s20431x0_2 p20431x0_6 (by decide +kernel))
private theorem g20431 : Mixed 20432 20441 := from_sparse (skip_interval (n:=9) (w:=0x80d808d604028080610) (by decide +kernel))
private theorem s20441x0_1 : Sum (candidate 20441) 1 192 397 := checked (by decide +kernel)
private theorem s20441x1_2 : Sum (candidate 20441) 193 99 817 := checked (by decide +kernel)
private theorem s20441x0_2 : Sum (candidate 20441) 1 291 1214 := join (a:=1) (n:=192) (m:=99) (z:=397) (w:=817) s20441x0_1 s20441x1_2
private theorem p20441x0_1 : Sum (page 20441) 0 32 45028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20441x1_2 : Sum (page 20441) 32 32 (-36417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20441x2_3 : Sum (page 20441) 64 32 (-46345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20441x1_3 : Sum (page 20441) 32 64 (-82762) := join (a:=32) (n:=32) (m:=32) (z:=(-36417)) (w:=(-46345)) p20441x1_2 p20441x2_3
private theorem p20441x0_3 : Sum (page 20441) 0 96 (-37734) := join (a:=0) (n:=32) (m:=64) (z:=45028) (w:=(-82762)) p20441x0_1 p20441x1_3
private theorem p20441x3_4 : Sum (page 20441) 96 32 32941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20441x4_5 : Sum (page 20441) 128 32 4819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20441x5_6 : Sum (page 20441) 160 4 13602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20441x4_6 : Sum (page 20441) 128 36 18421 := join (a:=128) (n:=32) (m:=4) (z:=4819) (w:=13602) p20441x4_5 p20441x5_6
private theorem p20441x3_6 : Sum (page 20441) 96 68 51362 := join (a:=96) (n:=32) (m:=36) (z:=32941) (w:=18421) p20441x3_4 p20441x4_6
private theorem p20441x0_6 : Sum (page 20441) 0 164 13628 := join (a:=0) (n:=96) (m:=68) (z:=(-37734)) (w:=51362) p20441x0_3 p20441x3_6
private theorem r20441 : Mixed 20441 20442 := rect_one (certify (K:=291) (blocks:=164) (s:=1214) (t:=13628) (by decide +kernel) s20441x0_2 p20441x0_6 (by decide +kernel))
private theorem g20441 : Mixed 20442 20443 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s20443x0_1 : Sum (candidate 20443) 1 192 283 := checked (by decide +kernel)
private theorem s20443x1_2 : Sum (candidate 20443) 193 99 902 := checked (by decide +kernel)
private theorem s20443x0_2 : Sum (candidate 20443) 1 291 1185 := join (a:=1) (n:=192) (m:=99) (z:=283) (w:=902) s20443x0_1 s20443x1_2
private theorem p20443x0_1 : Sum (page 20443) 0 32 45068 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20443x1_2 : Sum (page 20443) 32 32 (-36434) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20443x2_3 : Sum (page 20443) 64 32 (-46355) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20443x1_3 : Sum (page 20443) 32 64 (-82789) := join (a:=32) (n:=32) (m:=32) (z:=(-36434)) (w:=(-46355)) p20443x1_2 p20443x2_3
private theorem p20443x0_3 : Sum (page 20443) 0 96 (-37721) := join (a:=0) (n:=32) (m:=64) (z:=45068) (w:=(-82789)) p20443x0_1 p20443x1_3
private theorem p20443x3_4 : Sum (page 20443) 96 32 32922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20443x4_5 : Sum (page 20443) 128 32 4859 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20443x5_6 : Sum (page 20443) 160 4 13597 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20443x4_6 : Sum (page 20443) 128 36 18456 := join (a:=128) (n:=32) (m:=4) (z:=4859) (w:=13597) p20443x4_5 p20443x5_6
private theorem p20443x3_6 : Sum (page 20443) 96 68 51378 := join (a:=96) (n:=32) (m:=36) (z:=32922) (w:=18456) p20443x3_4 p20443x4_6
private theorem p20443x0_6 : Sum (page 20443) 0 164 13657 := join (a:=0) (n:=96) (m:=68) (z:=(-37721)) (w:=51378) p20443x0_3 p20443x3_6
private theorem r20443 : Mixed 20443 20444 := rect_one (certify (K:=291) (blocks:=164) (s:=1185) (t:=13657) (by decide +kernel) s20443x0_2 p20443x0_6 (by decide +kernel))
private theorem g20443 : Mixed 20444 20477 := from_sparse (skip_interval (n:=33) (w:=0x4048087608058080604308080a10018080e0414808120802808e20401808f220038080604) (by decide +kernel))
private theorem s20477x0_1 : Sum (candidate 20477) 1 192 233 := checked (by decide +kernel)
private theorem s20477x1_2 : Sum (candidate 20477) 193 98 761 := checked (by decide +kernel)
private theorem s20477x0_2 : Sum (candidate 20477) 1 290 994 := join (a:=1) (n:=192) (m:=98) (z:=233) (w:=761) s20477x0_1 s20477x1_2
private theorem p20477x0_1 : Sum (page 20477) 0 32 44965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20477x1_2 : Sum (page 20477) 32 32 (-36145) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20477x2_3 : Sum (page 20477) 64 32 (-46271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20477x1_3 : Sum (page 20477) 32 64 (-82416) := join (a:=32) (n:=32) (m:=32) (z:=(-36145)) (w:=(-46271)) p20477x1_2 p20477x2_3
private theorem p20477x0_3 : Sum (page 20477) 0 96 (-37451) := join (a:=0) (n:=32) (m:=64) (z:=44965) (w:=(-82416)) p20477x0_1 p20477x1_3
private theorem p20477x3_4 : Sum (page 20477) 96 32 32826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20477x4_5 : Sum (page 20477) 128 32 4882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20477x5_6 : Sum (page 20477) 160 4 13540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20477x4_6 : Sum (page 20477) 128 36 18422 := join (a:=128) (n:=32) (m:=4) (z:=4882) (w:=13540) p20477x4_5 p20477x5_6
private theorem p20477x3_6 : Sum (page 20477) 96 68 51248 := join (a:=96) (n:=32) (m:=36) (z:=32826) (w:=18422) p20477x3_4 p20477x4_6
private theorem p20477x0_6 : Sum (page 20477) 0 164 13797 := join (a:=0) (n:=96) (m:=68) (z:=(-37451)) (w:=51248) p20477x0_3 p20477x3_6
private theorem r20477 : Mixed 20477 20478 := rect_one (certify (K:=290) (blocks:=164) (s:=994) (t:=13797) (by decide +kernel) s20477x0_2 p20477x0_6 (by decide +kernel))
private theorem g20477 : Mixed 20478 20479 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s20479x0_1 : Sum (candidate 20479) 1 192 225 := checked (by decide +kernel)
private theorem s20479x1_2 : Sum (candidate 20479) 193 98 769 := checked (by decide +kernel)
private theorem s20479x0_2 : Sum (candidate 20479) 1 290 994 := join (a:=1) (n:=192) (m:=98) (z:=225) (w:=769) s20479x0_1 s20479x1_2
private theorem p20479x0_1 : Sum (page 20479) 0 32 44945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20479x1_2 : Sum (page 20479) 32 32 (-36230) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20479x2_3 : Sum (page 20479) 64 32 (-46230) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20479x1_3 : Sum (page 20479) 32 64 (-82460) := join (a:=32) (n:=32) (m:=32) (z:=(-36230)) (w:=(-46230)) p20479x1_2 p20479x2_3
private theorem p20479x0_3 : Sum (page 20479) 0 96 (-37515) := join (a:=0) (n:=32) (m:=64) (z:=44945) (w:=(-82460)) p20479x0_1 p20479x1_3
private theorem p20479x3_4 : Sum (page 20479) 96 32 32851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20479x4_5 : Sum (page 20479) 128 32 4918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20479x5_6 : Sum (page 20479) 160 4 13543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20479x4_6 : Sum (page 20479) 128 36 18461 := join (a:=128) (n:=32) (m:=4) (z:=4918) (w:=13543) p20479x4_5 p20479x5_6
private theorem p20479x3_6 : Sum (page 20479) 96 68 51312 := join (a:=96) (n:=32) (m:=36) (z:=32851) (w:=18461) p20479x3_4 p20479x4_6
private theorem p20479x0_6 : Sum (page 20479) 0 164 13797 := join (a:=0) (n:=96) (m:=68) (z:=(-37515)) (w:=51312) p20479x0_3 p20479x3_6
private theorem r20479 : Mixed 20479 20480 := rect_one (certify (K:=290) (blocks:=164) (s:=994) (t:=13797) (by decide +kernel) s20479x0_2 p20479x0_6 (by decide +kernel))
private theorem g20479 : Mixed 20480 20483 := from_sparse (skip_interval (n:=3) (w:=0x80605) (by decide +kernel))
private theorem s20483x0_1 : Sum (candidate 20483) 1 192 262 := checked (by decide +kernel)
private theorem s20483x1_2 : Sum (candidate 20483) 193 98 728 := checked (by decide +kernel)
private theorem s20483x0_2 : Sum (candidate 20483) 1 290 990 := join (a:=1) (n:=192) (m:=98) (z:=262) (w:=728) s20483x0_1 s20483x1_2
private theorem p20483x0_1 : Sum (page 20483) 0 32 44992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20483x1_2 : Sum (page 20483) 32 32 (-36184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20483x2_3 : Sum (page 20483) 64 32 (-46302) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20483x1_3 : Sum (page 20483) 32 64 (-82486) := join (a:=32) (n:=32) (m:=32) (z:=(-36184)) (w:=(-46302)) p20483x1_2 p20483x2_3
private theorem p20483x0_3 : Sum (page 20483) 0 96 (-37494) := join (a:=0) (n:=32) (m:=64) (z:=44992) (w:=(-82486)) p20483x0_1 p20483x1_3
private theorem p20483x3_4 : Sum (page 20483) 96 32 32833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20483x4_5 : Sum (page 20483) 128 32 4915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20483x5_6 : Sum (page 20483) 160 4 13547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20483x4_6 : Sum (page 20483) 128 36 18462 := join (a:=128) (n:=32) (m:=4) (z:=4915) (w:=13547) p20483x4_5 p20483x5_6
private theorem p20483x3_6 : Sum (page 20483) 96 68 51295 := join (a:=96) (n:=32) (m:=36) (z:=32833) (w:=18462) p20483x3_4 p20483x4_6
private theorem p20483x0_6 : Sum (page 20483) 0 164 13801 := join (a:=0) (n:=96) (m:=68) (z:=(-37494)) (w:=51295) p20483x0_3 p20483x3_6
private theorem r20483 : Mixed 20483 20484 := rect_one (certify (K:=290) (blocks:=164) (s:=990) (t:=13801) (by decide +kernel) s20483x0_2 p20483x0_6 (by decide +kernel))
private theorem g20483 : Mixed 20484 20507 := from_sparse (skip_interval (n:=23) (w:=0x80608038081a0401808ce1002808a2040f8080e08018080a04) (by decide +kernel))
private theorem s20507x0_1 : Sum (candidate 20507) 1 192 355 := checked (by decide +kernel)
private theorem s20507x1_2 : Sum (candidate 20507) 193 98 723 := checked (by decide +kernel)
private theorem s20507x0_2 : Sum (candidate 20507) 1 290 1078 := join (a:=1) (n:=192) (m:=98) (z:=355) (w:=723) s20507x0_1 s20507x1_2
private theorem p20507x0_1 : Sum (page 20507) 0 32 44905 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20507x1_2 : Sum (page 20507) 32 32 (-36186) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20507x2_3 : Sum (page 20507) 64 32 (-46197) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20507x1_3 : Sum (page 20507) 32 64 (-82383) := join (a:=32) (n:=32) (m:=32) (z:=(-36186)) (w:=(-46197)) p20507x1_2 p20507x2_3
private theorem p20507x0_3 : Sum (page 20507) 0 96 (-37478) := join (a:=0) (n:=32) (m:=64) (z:=44905) (w:=(-82383)) p20507x0_1 p20507x1_3
private theorem p20507x3_4 : Sum (page 20507) 96 32 32780 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20507x4_5 : Sum (page 20507) 128 32 4856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20507x5_6 : Sum (page 20507) 160 4 13555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20507x4_6 : Sum (page 20507) 128 36 18411 := join (a:=128) (n:=32) (m:=4) (z:=4856) (w:=13555) p20507x4_5 p20507x5_6
private theorem p20507x3_6 : Sum (page 20507) 96 68 51191 := join (a:=96) (n:=32) (m:=36) (z:=32780) (w:=18411) p20507x3_4 p20507x4_6
private theorem p20507x0_6 : Sum (page 20507) 0 164 13713 := join (a:=0) (n:=96) (m:=68) (z:=(-37478)) (w:=51191) p20507x0_3 p20507x3_6
private theorem r20507 : Mixed 20507 20508 := rect_one (certify (K:=290) (blocks:=164) (s:=1078) (t:=13713) (by decide +kernel) s20507x0_2 p20507x0_6 (by decide +kernel))
private theorem g20507 : Mixed 20508 20509 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s20509x0_1 : Sum (candidate 20509) 1 192 199 := checked (by decide +kernel)
private theorem s20509x1_2 : Sum (candidate 20509) 193 98 816 := checked (by decide +kernel)
private theorem s20509x0_2 : Sum (candidate 20509) 1 290 1015 := join (a:=1) (n:=192) (m:=98) (z:=199) (w:=816) s20509x0_1 s20509x1_2
private theorem p20509x0_1 : Sum (page 20509) 0 32 44940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20509x1_2 : Sum (page 20509) 32 32 (-36234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20509x2_3 : Sum (page 20509) 64 32 (-46205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20509x1_3 : Sum (page 20509) 32 64 (-82439) := join (a:=32) (n:=32) (m:=32) (z:=(-36234)) (w:=(-46205)) p20509x1_2 p20509x2_3
private theorem p20509x0_3 : Sum (page 20509) 0 96 (-37499) := join (a:=0) (n:=32) (m:=64) (z:=44940) (w:=(-82439)) p20509x0_1 p20509x1_3
private theorem p20509x3_4 : Sum (page 20509) 96 32 32827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20509x4_5 : Sum (page 20509) 128 32 4889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20509x5_6 : Sum (page 20509) 160 4 13559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20509x4_6 : Sum (page 20509) 128 36 18448 := join (a:=128) (n:=32) (m:=4) (z:=4889) (w:=13559) p20509x4_5 p20509x5_6
private theorem p20509x3_6 : Sum (page 20509) 96 68 51275 := join (a:=96) (n:=32) (m:=36) (z:=32827) (w:=18448) p20509x3_4 p20509x4_6
private theorem p20509x0_6 : Sum (page 20509) 0 164 13776 := join (a:=0) (n:=96) (m:=68) (z:=(-37499)) (w:=51275) p20509x0_3 p20509x3_6
private theorem r20509 : Mixed 20509 20510 := rect_one (certify (K:=290) (blocks:=164) (s:=1015) (t:=13776) (by decide +kernel) s20509x0_2 p20509x0_6 (by decide +kernel))
private theorem g20509 : Mixed 20510 20521 := from_sparse (skip_interval (n:=11) (w:=0x208e02018100a02248801202) (by decide +kernel))
private theorem s20521x0_1 : Sum (candidate 20521) 1 192 217 := checked (by decide +kernel)
private theorem s20521x1_2 : Sum (candidate 20521) 193 98 787 := checked (by decide +kernel)
private theorem s20521x0_2 : Sum (candidate 20521) 1 290 1004 := join (a:=1) (n:=192) (m:=98) (z:=217) (w:=787) s20521x0_1 s20521x1_2
private theorem p20521x0_1 : Sum (page 20521) 0 32 44864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20521x1_2 : Sum (page 20521) 32 32 (-36123) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20521x2_3 : Sum (page 20521) 64 32 (-46245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20521x1_3 : Sum (page 20521) 32 64 (-82368) := join (a:=32) (n:=32) (m:=32) (z:=(-36123)) (w:=(-46245)) p20521x1_2 p20521x2_3
private theorem p20521x0_3 : Sum (page 20521) 0 96 (-37504) := join (a:=0) (n:=32) (m:=64) (z:=44864) (w:=(-82368)) p20521x0_1 p20521x1_3
private theorem p20521x3_4 : Sum (page 20521) 96 32 32876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20521x4_5 : Sum (page 20521) 128 32 4878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20521x5_6 : Sum (page 20521) 160 4 13537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20521x4_6 : Sum (page 20521) 128 36 18415 := join (a:=128) (n:=32) (m:=4) (z:=4878) (w:=13537) p20521x4_5 p20521x5_6
private theorem p20521x3_6 : Sum (page 20521) 96 68 51291 := join (a:=96) (n:=32) (m:=36) (z:=32876) (w:=18415) p20521x3_4 p20521x4_6
private theorem p20521x0_6 : Sum (page 20521) 0 164 13787 := join (a:=0) (n:=96) (m:=68) (z:=(-37504)) (w:=51291) p20521x0_3 p20521x3_6
private theorem r20521 : Mixed 20521 20522 := rect_one (certify (K:=290) (blocks:=164) (s:=1004) (t:=13787) (by decide +kernel) s20521x0_2 p20521x0_6 (by decide +kernel))
private theorem g20521 : Mixed 20522 20533 := from_sparse (skip_interval (n:=11) (w:=0x106202048401a020c8100602) (by decide +kernel))
private theorem s20533x0_1 : Sum (candidate 20533) 1 192 209 := checked (by decide +kernel)
private theorem s20533x1_2 : Sum (candidate 20533) 193 98 862 := checked (by decide +kernel)
private theorem s20533x0_2 : Sum (candidate 20533) 1 290 1071 := join (a:=1) (n:=192) (m:=98) (z:=209) (w:=862) s20533x0_1 s20533x1_2
private theorem p20533x0_1 : Sum (page 20533) 0 32 44819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20533x1_2 : Sum (page 20533) 32 32 (-36127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20533x2_3 : Sum (page 20533) 64 32 (-46076) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20533x1_3 : Sum (page 20533) 32 64 (-82203) := join (a:=32) (n:=32) (m:=32) (z:=(-36127)) (w:=(-46076)) p20533x1_2 p20533x2_3
private theorem p20533x0_3 : Sum (page 20533) 0 96 (-37384) := join (a:=0) (n:=32) (m:=64) (z:=44819) (w:=(-82203)) p20533x0_1 p20533x1_3
private theorem p20533x3_4 : Sum (page 20533) 96 32 32719 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20533x4_5 : Sum (page 20533) 128 32 4847 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20533x5_6 : Sum (page 20533) 160 4 13538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20533x4_6 : Sum (page 20533) 128 36 18385 := join (a:=128) (n:=32) (m:=4) (z:=4847) (w:=13538) p20533x4_5 p20533x5_6
private theorem p20533x3_6 : Sum (page 20533) 96 68 51104 := join (a:=96) (n:=32) (m:=36) (z:=32719) (w:=18385) p20533x3_4 p20533x4_6
private theorem p20533x0_6 : Sum (page 20533) 0 164 13720 := join (a:=0) (n:=96) (m:=68) (z:=(-37384)) (w:=51104) p20533x0_3 p20533x3_6
private theorem r20533 : Mixed 20533 20534 := rect_one (certify (K:=290) (blocks:=164) (s:=1071) (t:=13720) (by decide +kernel) s20533x0_2 p20533x0_6 (by decide +kernel))
private theorem g20533 : Mixed 20534 20543 := from_sparse (skip_interval (n:=9) (w:=0x2018102602058200602) (by decide +kernel))
private theorem s20543x0_1 : Sum (candidate 20543) 1 192 339 := checked (by decide +kernel)
private theorem s20543x1_2 : Sum (candidate 20543) 193 97 799 := checked (by decide +kernel)
private theorem s20543x0_2 : Sum (candidate 20543) 1 289 1138 := join (a:=1) (n:=192) (m:=97) (z:=339) (w:=799) s20543x0_1 s20543x1_2
private theorem p20543x0_1 : Sum (page 20543) 0 32 44778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20543x1_2 : Sum (page 20543) 32 32 (-36132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20543x2_3 : Sum (page 20543) 64 32 (-46054) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20543x1_3 : Sum (page 20543) 32 64 (-82186) := join (a:=32) (n:=32) (m:=32) (z:=(-36132)) (w:=(-46054)) p20543x1_2 p20543x2_3
private theorem p20543x0_3 : Sum (page 20543) 0 96 (-37408) := join (a:=0) (n:=32) (m:=64) (z:=44778) (w:=(-82186)) p20543x0_1 p20543x1_3
private theorem p20543x3_4 : Sum (page 20543) 96 32 32621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20543x4_5 : Sum (page 20543) 128 32 4880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20543x5_6 : Sum (page 20543) 160 4 13509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20543x4_6 : Sum (page 20543) 128 36 18389 := join (a:=128) (n:=32) (m:=4) (z:=4880) (w:=13509) p20543x4_5 p20543x5_6
private theorem p20543x3_6 : Sum (page 20543) 96 68 51010 := join (a:=96) (n:=32) (m:=36) (z:=32621) (w:=18389) p20543x3_4 p20543x4_6
private theorem p20543x0_6 : Sum (page 20543) 0 164 13602 := join (a:=0) (n:=96) (m:=68) (z:=(-37408)) (w:=51010) p20543x0_3 p20543x3_6
private theorem r20543 : Mixed 20543 20544 := rect_one (certify (K:=289) (blocks:=164) (s:=1138) (t:=13602) (by decide +kernel) s20543x0_2 p20543x0_6 (by decide +kernel))
private theorem g20543 : Mixed 20544 20549 := from_sparse (skip_interval (n:=5) (w:=0x40d8080a40) (by decide +kernel))
private theorem s20549x0_1 : Sum (candidate 20549) 1 192 283 := checked (by decide +kernel)
private theorem s20549x1_2 : Sum (candidate 20549) 193 97 792 := checked (by decide +kernel)
private theorem s20549x0_2 : Sum (candidate 20549) 1 289 1075 := join (a:=1) (n:=192) (m:=97) (z:=283) (w:=792) s20549x0_1 s20549x1_2
private theorem p20549x0_1 : Sum (page 20549) 0 32 44834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20549x1_2 : Sum (page 20549) 32 32 (-36064) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20549x2_3 : Sum (page 20549) 64 32 (-46139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20549x1_3 : Sum (page 20549) 32 64 (-82203) := join (a:=32) (n:=32) (m:=32) (z:=(-36064)) (w:=(-46139)) p20549x1_2 p20549x2_3
private theorem p20549x0_3 : Sum (page 20549) 0 96 (-37369) := join (a:=0) (n:=32) (m:=64) (z:=44834) (w:=(-82203)) p20549x0_1 p20549x1_3
private theorem p20549x3_4 : Sum (page 20549) 96 32 32639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20549x4_5 : Sum (page 20549) 128 32 4895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20549x5_6 : Sum (page 20549) 160 4 13500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20549x4_6 : Sum (page 20549) 128 36 18395 := join (a:=128) (n:=32) (m:=4) (z:=4895) (w:=13500) p20549x4_5 p20549x5_6
private theorem p20549x3_6 : Sum (page 20549) 96 68 51034 := join (a:=96) (n:=32) (m:=36) (z:=32639) (w:=18395) p20549x3_4 p20549x4_6
private theorem p20549x0_6 : Sum (page 20549) 0 164 13665 := join (a:=0) (n:=96) (m:=68) (z:=(-37369)) (w:=51034) p20549x0_3 p20549x3_6
private theorem r20549 : Mixed 20549 20550 := rect_one (certify (K:=289) (blocks:=164) (s:=1075) (t:=13665) (by decide +kernel) s20549x0_2 p20549x0_6 (by decide +kernel))
private theorem g20549 : Mixed 20550 20551 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s20551x0_1 : Sum (candidate 20551) 1 192 324 := checked (by decide +kernel)
private theorem s20551x1_2 : Sum (candidate 20551) 193 97 793 := checked (by decide +kernel)
private theorem s20551x0_2 : Sum (candidate 20551) 1 289 1117 := join (a:=1) (n:=192) (m:=97) (z:=324) (w:=793) s20551x0_1 s20551x1_2
private theorem p20551x0_1 : Sum (page 20551) 0 32 44870 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20551x1_2 : Sum (page 20551) 32 32 (-36108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20551x2_3 : Sum (page 20551) 64 32 (-46180) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20551x1_3 : Sum (page 20551) 32 64 (-82288) := join (a:=32) (n:=32) (m:=32) (z:=(-36108)) (w:=(-46180)) p20551x1_2 p20551x2_3
private theorem p20551x0_3 : Sum (page 20551) 0 96 (-37418) := join (a:=0) (n:=32) (m:=64) (z:=44870) (w:=(-82288)) p20551x0_1 p20551x1_3
private theorem p20551x3_4 : Sum (page 20551) 96 32 32682 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20551x4_5 : Sum (page 20551) 128 32 4857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20551x5_6 : Sum (page 20551) 160 4 13502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20551x4_6 : Sum (page 20551) 128 36 18359 := join (a:=128) (n:=32) (m:=4) (z:=4857) (w:=13502) p20551x4_5 p20551x5_6
private theorem p20551x3_6 : Sum (page 20551) 96 68 51041 := join (a:=96) (n:=32) (m:=36) (z:=32682) (w:=18359) p20551x3_4 p20551x4_6
private theorem p20551x0_6 : Sum (page 20551) 0 164 13623 := join (a:=0) (n:=96) (m:=68) (z:=(-37418)) (w:=51041) p20551x0_3 p20551x3_6
private theorem r20551 : Mixed 20551 20552 := rect_one (certify (K:=289) (blocks:=164) (s:=1117) (t:=13623) (by decide +kernel) s20551x0_2 p20551x0_6 (by decide +kernel))
private theorem g20551 : Mixed 20552 20563 := from_sparse (skip_interval (n:=11) (w:=0x83a10018087a04028080608) (by decide +kernel))
private theorem s20563x0_1 : Sum (candidate 20563) 1 192 280 := checked (by decide +kernel)
private theorem s20563x1_2 : Sum (candidate 20563) 193 97 745 := checked (by decide +kernel)
private theorem s20563x0_2 : Sum (candidate 20563) 1 289 1025 := join (a:=1) (n:=192) (m:=97) (z:=280) (w:=745) s20563x0_1 s20563x1_2
private theorem p20563x0_1 : Sum (page 20563) 0 32 44770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20563x1_2 : Sum (page 20563) 32 32 (-36093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20563x2_3 : Sum (page 20563) 64 32 (-46054) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20563x1_3 : Sum (page 20563) 32 64 (-82147) := join (a:=32) (n:=32) (m:=32) (z:=(-36093)) (w:=(-46054)) p20563x1_2 p20563x2_3
private theorem p20563x0_3 : Sum (page 20563) 0 96 (-37377) := join (a:=0) (n:=32) (m:=64) (z:=44770) (w:=(-82147)) p20563x0_1 p20563x1_3
private theorem p20563x3_4 : Sum (page 20563) 96 32 32774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20563x4_5 : Sum (page 20563) 128 32 4834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20563x5_6 : Sum (page 20563) 160 4 13484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20563x4_6 : Sum (page 20563) 128 36 18318 := join (a:=128) (n:=32) (m:=4) (z:=4834) (w:=13484) p20563x4_5 p20563x5_6
private theorem p20563x3_6 : Sum (page 20563) 96 68 51092 := join (a:=96) (n:=32) (m:=36) (z:=32774) (w:=18318) p20563x3_4 p20563x4_6
private theorem p20563x0_6 : Sum (page 20563) 0 164 13715 := join (a:=0) (n:=96) (m:=68) (z:=(-37377)) (w:=51092) p20563x0_3 p20563x3_6
private theorem r20563 : Mixed 20563 20564 := rect_one (certify (K:=289) (blocks:=164) (s:=1025) (t:=13715) (by decide +kernel) s20563x0_2 p20563x0_6 (by decide +kernel))
private theorem g20563 : Mixed 20564 20593 := from_sparse (skip_interval (n:=29) (w:=0x101d8080604038080a080480816040680806200c8080e04018088608418081204) (by decide +kernel))
private theorem s20593x0_1 : Sum (candidate 20593) 1 192 317 := checked (by decide +kernel)
private theorem s20593x1_2 : Sum (candidate 20593) 193 97 839 := checked (by decide +kernel)
private theorem s20593x0_2 : Sum (candidate 20593) 1 289 1156 := join (a:=1) (n:=192) (m:=97) (z:=317) (w:=839) s20593x0_1 s20593x1_2
private theorem p20593x0_1 : Sum (page 20593) 0 32 44714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20593x1_2 : Sum (page 20593) 32 32 (-36024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20593x2_3 : Sum (page 20593) 64 32 (-46023) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20593x1_3 : Sum (page 20593) 32 64 (-82047) := join (a:=32) (n:=32) (m:=32) (z:=(-36024)) (w:=(-46023)) p20593x1_2 p20593x2_3
private theorem p20593x0_3 : Sum (page 20593) 0 96 (-37333) := join (a:=0) (n:=32) (m:=64) (z:=44714) (w:=(-82047)) p20593x0_1 p20593x1_3
private theorem p20593x3_4 : Sum (page 20593) 96 32 32538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20593x4_5 : Sum (page 20593) 128 32 4890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20593x5_6 : Sum (page 20593) 160 4 13489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20593x4_6 : Sum (page 20593) 128 36 18379 := join (a:=128) (n:=32) (m:=4) (z:=4890) (w:=13489) p20593x4_5 p20593x5_6
private theorem p20593x3_6 : Sum (page 20593) 96 68 50917 := join (a:=96) (n:=32) (m:=36) (z:=32538) (w:=18379) p20593x3_4 p20593x4_6
private theorem p20593x0_6 : Sum (page 20593) 0 164 13584 := join (a:=0) (n:=96) (m:=68) (z:=(-37333)) (w:=50917) p20593x0_3 p20593x3_6
private theorem r20593 : Mixed 20593 20594 := rect_one (certify (K:=289) (blocks:=164) (s:=1156) (t:=13584) (by decide +kernel) s20593x0_2 p20593x0_6 (by decide +kernel))
private theorem g20593 : Mixed 20594 20599 := from_sparse (skip_interval (n:=5) (w:=0x2158100602) (by decide +kernel))
private theorem s20599x0_1 : Sum (candidate 20599) 1 192 239 := checked (by decide +kernel)
private theorem s20599x1_2 : Sum (candidate 20599) 193 97 895 := checked (by decide +kernel)
private theorem s20599x0_2 : Sum (candidate 20599) 1 289 1134 := join (a:=1) (n:=192) (m:=97) (z:=239) (w:=895) s20599x0_1 s20599x1_2
private theorem p20599x0_1 : Sum (page 20599) 0 32 44741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20599x1_2 : Sum (page 20599) 32 32 (-36089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20599x2_3 : Sum (page 20599) 64 32 (-45963) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20599x1_3 : Sum (page 20599) 32 64 (-82052) := join (a:=32) (n:=32) (m:=32) (z:=(-36089)) (w:=(-45963)) p20599x1_2 p20599x2_3
private theorem p20599x0_3 : Sum (page 20599) 0 96 (-37311) := join (a:=0) (n:=32) (m:=64) (z:=44741) (w:=(-82052)) p20599x0_1 p20599x1_3
private theorem p20599x3_4 : Sum (page 20599) 96 32 32566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20599x4_5 : Sum (page 20599) 128 32 4851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20599x5_6 : Sum (page 20599) 160 4 13500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20599x4_6 : Sum (page 20599) 128 36 18351 := join (a:=128) (n:=32) (m:=4) (z:=4851) (w:=13500) p20599x4_5 p20599x5_6
private theorem p20599x3_6 : Sum (page 20599) 96 68 50917 := join (a:=96) (n:=32) (m:=36) (z:=32566) (w:=18351) p20599x3_4 p20599x4_6
private theorem p20599x0_6 : Sum (page 20599) 0 164 13606 := join (a:=0) (n:=96) (m:=68) (z:=(-37311)) (w:=50917) p20599x0_3 p20599x3_6
private theorem r20599 : Mixed 20599 20600 := rect_one (certify (K:=289) (blocks:=164) (s:=1134) (t:=13606) (by decide +kernel) s20599x0_2 p20599x0_6 (by decide +kernel))
private theorem g20599 : Mixed 20600 20611 := from_sparse (skip_interval (n:=11) (w:=0x84a80018080a04058083608) (by decide +kernel))
private theorem s20611x0_1 : Sum (candidate 20611) 1 192 197 := checked (by decide +kernel)
private theorem s20611x1_2 : Sum (candidate 20611) 193 96 832 := checked (by decide +kernel)
private theorem s20611x0_2 : Sum (candidate 20611) 1 288 1029 := join (a:=1) (n:=192) (m:=96) (z:=197) (w:=832) s20611x0_1 s20611x1_2
private theorem p20611x0_1 : Sum (page 20611) 0 32 44638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20611x1_2 : Sum (page 20611) 32 32 (-35991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20611x2_3 : Sum (page 20611) 64 32 (-45958) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20611x1_3 : Sum (page 20611) 32 64 (-81949) := join (a:=32) (n:=32) (m:=32) (z:=(-35991)) (w:=(-45958)) p20611x1_2 p20611x2_3
private theorem p20611x0_3 : Sum (page 20611) 0 96 (-37311) := join (a:=0) (n:=32) (m:=64) (z:=44638) (w:=(-81949)) p20611x0_1 p20611x1_3
private theorem p20611x3_4 : Sum (page 20611) 96 32 32692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20611x4_5 : Sum (page 20611) 128 32 4811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20611x5_6 : Sum (page 20611) 160 4 13468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20611x4_6 : Sum (page 20611) 128 36 18279 := join (a:=128) (n:=32) (m:=4) (z:=4811) (w:=13468) p20611x4_5 p20611x5_6
private theorem p20611x3_6 : Sum (page 20611) 96 68 50971 := join (a:=96) (n:=32) (m:=36) (z:=32692) (w:=18279) p20611x3_4 p20611x4_6
private theorem p20611x0_6 : Sum (page 20611) 0 164 13660 := join (a:=0) (n:=96) (m:=68) (z:=(-37311)) (w:=50971) p20611x0_3 p20611x3_6
private theorem r20611 : Mixed 20611 20612 := rect_one (certify (K:=288) (blocks:=164) (s:=1029) (t:=13660) (by decide +kernel) s20611x0_2 p20611x0_6 (by decide +kernel))
private theorem g20611 : Mixed 20612 20627 := from_sparse (skip_interval (n:=15) (w:=0x80610148082204048086a08028080604) (by decide +kernel))
private theorem s20627x0_1 : Sum (candidate 20627) 1 192 324 := checked (by decide +kernel)
private theorem s20627x1_2 : Sum (candidate 20627) 193 96 750 := checked (by decide +kernel)
private theorem s20627x0_2 : Sum (candidate 20627) 1 288 1074 := join (a:=1) (n:=192) (m:=96) (z:=324) (w:=750) s20627x0_1 s20627x1_2
private theorem p20627x0_1 : Sum (page 20627) 0 32 44671 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20627x1_2 : Sum (page 20627) 32 32 (-36016) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20627x2_3 : Sum (page 20627) 64 32 (-45928) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20627x1_3 : Sum (page 20627) 32 64 (-81944) := join (a:=32) (n:=32) (m:=32) (z:=(-36016)) (w:=(-45928)) p20627x1_2 p20627x2_3
private theorem p20627x0_3 : Sum (page 20627) 0 96 (-37273) := join (a:=0) (n:=32) (m:=64) (z:=44671) (w:=(-81944)) p20627x0_1 p20627x1_3
private theorem p20627x3_4 : Sum (page 20627) 96 32 32602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20627x4_5 : Sum (page 20627) 128 32 4818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20627x5_6 : Sum (page 20627) 160 4 13468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20627x4_6 : Sum (page 20627) 128 36 18286 := join (a:=128) (n:=32) (m:=4) (z:=4818) (w:=13468) p20627x4_5 p20627x5_6
private theorem p20627x3_6 : Sum (page 20627) 96 68 50888 := join (a:=96) (n:=32) (m:=36) (z:=32602) (w:=18286) p20627x3_4 p20627x4_6
private theorem p20627x0_6 : Sum (page 20627) 0 164 13615 := join (a:=0) (n:=96) (m:=68) (z:=(-37273)) (w:=50888) p20627x0_3 p20627x3_6
private theorem r20627 : Mixed 20627 20628 := rect_one (certify (K:=288) (blocks:=164) (s:=1074) (t:=13615) (by decide +kernel) s20627x0_2 p20627x0_6 (by decide +kernel))
private theorem g20627 : Mixed 20628 20639 := from_sparse (skip_interval (n:=11) (w:=0x81204028085e08018086204) (by decide +kernel))
private theorem s20639x0_1 : Sum (candidate 20639) 1 192 382 := checked (by decide +kernel)
private theorem s20639x1_2 : Sum (candidate 20639) 193 96 836 := checked (by decide +kernel)
private theorem s20639x0_2 : Sum (candidate 20639) 1 288 1218 := join (a:=1) (n:=192) (m:=96) (z:=382) (w:=836) s20639x0_1 s20639x1_2
private theorem p20639x0_1 : Sum (page 20639) 0 32 44632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20639x1_2 : Sum (page 20639) 32 32 (-36042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20639x2_3 : Sum (page 20639) 64 32 (-45881) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20639x1_3 : Sum (page 20639) 32 64 (-81923) := join (a:=32) (n:=32) (m:=32) (z:=(-36042)) (w:=(-45881)) p20639x1_2 p20639x2_3
private theorem p20639x0_3 : Sum (page 20639) 0 96 (-37291) := join (a:=0) (n:=32) (m:=64) (z:=44632) (w:=(-81923)) p20639x0_1 p20639x1_3
private theorem p20639x3_4 : Sum (page 20639) 96 32 32511 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20639x4_5 : Sum (page 20639) 128 32 4814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20639x5_6 : Sum (page 20639) 160 4 13437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20639x4_6 : Sum (page 20639) 128 36 18251 := join (a:=128) (n:=32) (m:=4) (z:=4814) (w:=13437) p20639x4_5 p20639x5_6
private theorem p20639x3_6 : Sum (page 20639) 96 68 50762 := join (a:=96) (n:=32) (m:=36) (z:=32511) (w:=18251) p20639x3_4 p20639x4_6
private theorem p20639x0_6 : Sum (page 20639) 0 164 13471 := join (a:=0) (n:=96) (m:=68) (z:=(-37291)) (w:=50762) p20639x0_3 p20639x3_6
private theorem r20639 : Mixed 20639 20640 := rect_one (certify (K:=288) (blocks:=164) (s:=1218) (t:=13471) (by decide +kernel) s20639x0_2 p20639x0_6 (by decide +kernel))
private theorem g20639 : Mixed 20640 20641 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s20641x0_1 : Sum (candidate 20641) 1 192 381 := checked (by decide +kernel)
private theorem s20641x1_2 : Sum (candidate 20641) 193 96 776 := checked (by decide +kernel)
private theorem s20641x0_2 : Sum (candidate 20641) 1 288 1157 := join (a:=1) (n:=192) (m:=96) (z:=381) (w:=776) s20641x0_1 s20641x1_2
private theorem p20641x0_1 : Sum (page 20641) 0 32 44629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20641x1_2 : Sum (page 20641) 32 32 (-35981) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20641x2_3 : Sum (page 20641) 64 32 (-45868) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20641x1_3 : Sum (page 20641) 32 64 (-81849) := join (a:=32) (n:=32) (m:=32) (z:=(-35981)) (w:=(-45868)) p20641x1_2 p20641x2_3
private theorem p20641x0_3 : Sum (page 20641) 0 96 (-37220) := join (a:=0) (n:=32) (m:=64) (z:=44629) (w:=(-81849)) p20641x0_1 p20641x1_3
private theorem p20641x3_4 : Sum (page 20641) 96 32 32507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20641x4_5 : Sum (page 20641) 128 32 4803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20641x5_6 : Sum (page 20641) 160 4 13442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20641x4_6 : Sum (page 20641) 128 36 18245 := join (a:=128) (n:=32) (m:=4) (z:=4803) (w:=13442) p20641x4_5 p20641x5_6
private theorem p20641x3_6 : Sum (page 20641) 96 68 50752 := join (a:=96) (n:=32) (m:=36) (z:=32507) (w:=18245) p20641x3_4 p20641x4_6
private theorem p20641x0_6 : Sum (page 20641) 0 164 13532 := join (a:=0) (n:=96) (m:=68) (z:=(-37220)) (w:=50752) p20641x0_3 p20641x3_6
private theorem r20641 : Mixed 20641 20642 := rect_one (certify (K:=288) (blocks:=164) (s:=1157) (t:=13532) (by decide +kernel) s20641x0_2 p20641x0_6 (by decide +kernel))
private theorem g20641 : Mixed 20642 20663 := from_sparse (skip_interval (n:=21) (w:=0x201810920203840aa0209810d602018201602028100602) (by decide +kernel))
private theorem s20663x0_1 : Sum (candidate 20663) 1 192 209 := checked (by decide +kernel)
private theorem s20663x1_2 : Sum (candidate 20663) 193 96 811 := checked (by decide +kernel)
private theorem s20663x0_2 : Sum (candidate 20663) 1 288 1020 := join (a:=1) (n:=192) (m:=96) (z:=209) (w:=811) s20663x0_1 s20663x1_2
private theorem p20663x0_1 : Sum (page 20663) 0 32 44568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20663x1_2 : Sum (page 20663) 32 32 (-35947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20663x2_3 : Sum (page 20663) 64 32 (-45837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20663x1_3 : Sum (page 20663) 32 64 (-81784) := join (a:=32) (n:=32) (m:=32) (z:=(-35947)) (w:=(-45837)) p20663x1_2 p20663x2_3
private theorem p20663x0_3 : Sum (page 20663) 0 96 (-37216) := join (a:=0) (n:=32) (m:=64) (z:=44568) (w:=(-81784)) p20663x0_1 p20663x1_3
private theorem p20663x3_4 : Sum (page 20663) 96 32 32591 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20663x4_5 : Sum (page 20663) 128 32 4846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20663x5_6 : Sum (page 20663) 160 4 13448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20663x4_6 : Sum (page 20663) 128 36 18294 := join (a:=128) (n:=32) (m:=4) (z:=4846) (w:=13448) p20663x4_5 p20663x5_6
private theorem p20663x3_6 : Sum (page 20663) 96 68 50885 := join (a:=96) (n:=32) (m:=36) (z:=32591) (w:=18294) p20663x3_4 p20663x4_6
private theorem p20663x0_6 : Sum (page 20663) 0 164 13669 := join (a:=0) (n:=96) (m:=68) (z:=(-37216)) (w:=50885) p20663x0_3 p20663x3_6
private theorem r20663 : Mixed 20663 20664 := rect_one (certify (K:=288) (blocks:=164) (s:=1020) (t:=13669) (by decide +kernel) s20663x0_2 p20663x0_6 (by decide +kernel))
private theorem g20663 : Mixed 20664 20681 := from_sparse (skip_interval (n:=17) (w:=0x8018082e040c8081240038081604018080a08) (by decide +kernel))
private theorem s20681x0_1 : Sum (candidate 20681) 1 192 186 := checked (by decide +kernel)
private theorem s20681x1_2 : Sum (candidate 20681) 193 97 914 := checked (by decide +kernel)
private theorem s20681x0_2 : Sum (candidate 20681) 1 289 1100 := join (a:=1) (n:=192) (m:=97) (z:=186) (w:=914) s20681x0_1 s20681x1_2
private theorem p20681x0_1 : Sum (page 20681) 0 32 44570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20681x1_2 : Sum (page 20681) 32 32 (-35900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20681x2_3 : Sum (page 20681) 64 32 (-45814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20681x1_3 : Sum (page 20681) 32 64 (-81714) := join (a:=32) (n:=32) (m:=32) (z:=(-35900)) (w:=(-45814)) p20681x1_2 p20681x2_3
private theorem p20681x0_3 : Sum (page 20681) 0 96 (-37144) := join (a:=0) (n:=32) (m:=64) (z:=44570) (w:=(-81714)) p20681x0_1 p20681x1_3
private theorem p20681x3_4 : Sum (page 20681) 96 32 32485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20681x4_5 : Sum (page 20681) 128 32 4856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20681x5_6 : Sum (page 20681) 160 3 8241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20681x4_6 : Sum (page 20681) 128 35 13097 := join (a:=128) (n:=32) (m:=3) (z:=4856) (w:=8241) p20681x4_5 p20681x5_6
private theorem p20681x3_6 : Sum (page 20681) 96 67 45582 := join (a:=96) (n:=32) (m:=35) (z:=32485) (w:=13097) p20681x3_4 p20681x4_6
private theorem p20681x0_6 : Sum (page 20681) 0 163 8438 := join (a:=0) (n:=96) (m:=67) (z:=(-37144)) (w:=45582) p20681x0_3 p20681x3_6
private theorem r20681 : Mixed 20681 20682 := rect_one (certify (K:=289) (blocks:=163) (s:=1100) (t:=8438) (by decide +kernel) s20681x0_2 p20681x0_6 (by decide +kernel))
private theorem g20681 : Mixed 20682 20693 := from_sparse (skip_interval (n:=11) (w:=0x101202088411202018101a02) (by decide +kernel))
private theorem s20693x0_1 : Sum (candidate 20693) 1 192 278 := checked (by decide +kernel)
private theorem s20693x1_2 : Sum (candidate 20693) 193 97 978 := checked (by decide +kernel)
private theorem s20693x0_2 : Sum (candidate 20693) 1 289 1256 := join (a:=1) (n:=192) (m:=97) (z:=278) (w:=978) s20693x0_1 s20693x1_2
private theorem p20693x0_1 : Sum (page 20693) 0 32 44472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20693x1_2 : Sum (page 20693) 32 32 (-35851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20693x2_3 : Sum (page 20693) 64 32 (-45793) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20693x1_3 : Sum (page 20693) 32 64 (-81644) := join (a:=32) (n:=32) (m:=32) (z:=(-35851)) (w:=(-45793)) p20693x1_2 p20693x2_3
private theorem p20693x0_3 : Sum (page 20693) 0 96 (-37172) := join (a:=0) (n:=32) (m:=64) (z:=44472) (w:=(-81644)) p20693x0_1 p20693x1_3
private theorem p20693x3_4 : Sum (page 20693) 96 32 32444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20693x4_5 : Sum (page 20693) 128 32 4775 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20693x5_6 : Sum (page 20693) 160 3 8235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20693x4_6 : Sum (page 20693) 128 35 13010 := join (a:=128) (n:=32) (m:=3) (z:=4775) (w:=8235) p20693x4_5 p20693x5_6
private theorem p20693x3_6 : Sum (page 20693) 96 67 45454 := join (a:=96) (n:=32) (m:=35) (z:=32444) (w:=13010) p20693x3_4 p20693x4_6
private theorem p20693x0_6 : Sum (page 20693) 0 163 8282 := join (a:=0) (n:=96) (m:=67) (z:=(-37172)) (w:=45454) p20693x0_3 p20693x3_6
private theorem r20693 : Mixed 20693 20694 := rect_one (certify (K:=289) (blocks:=163) (s:=1256) (t:=8282) (by decide +kernel) s20693x0_2 p20693x0_6 (by decide +kernel))
private theorem g20693 : Mixed 20694 20707 := from_sparse (skip_interval (n:=13) (w:=0x20288006023f8100e02018200a02) (by decide +kernel))
private theorem s20707x0_1 : Sum (candidate 20707) 1 192 270 := checked (by decide +kernel)
private theorem s20707x1_2 : Sum (candidate 20707) 193 97 785 := checked (by decide +kernel)
private theorem s20707x0_2 : Sum (candidate 20707) 1 289 1055 := join (a:=1) (n:=192) (m:=97) (z:=270) (w:=785) s20707x0_1 s20707x1_2
private theorem p20707x0_1 : Sum (page 20707) 0 32 44479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20707x1_2 : Sum (page 20707) 32 32 (-35820) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20707x2_3 : Sum (page 20707) 64 32 (-45730) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20707x1_3 : Sum (page 20707) 32 64 (-81550) := join (a:=32) (n:=32) (m:=32) (z:=(-35820)) (w:=(-45730)) p20707x1_2 p20707x2_3
private theorem p20707x0_3 : Sum (page 20707) 0 96 (-37071) := join (a:=0) (n:=32) (m:=64) (z:=44479) (w:=(-81550)) p20707x0_1 p20707x1_3
private theorem p20707x3_4 : Sum (page 20707) 96 32 32482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20707x4_5 : Sum (page 20707) 128 32 4835 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20707x5_6 : Sum (page 20707) 160 3 8237 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20707x4_6 : Sum (page 20707) 128 35 13072 := join (a:=128) (n:=32) (m:=3) (z:=4835) (w:=8237) p20707x4_5 p20707x5_6
private theorem p20707x3_6 : Sum (page 20707) 96 67 45554 := join (a:=96) (n:=32) (m:=35) (z:=32482) (w:=13072) p20707x3_4 p20707x4_6
private theorem p20707x0_6 : Sum (page 20707) 0 163 8483 := join (a:=0) (n:=96) (m:=67) (z:=(-37071)) (w:=45554) p20707x0_3 p20707x3_6
private theorem r20707 : Mixed 20707 20708 := rect_one (certify (K:=289) (blocks:=163) (s:=1055) (t:=8483) (by decide +kernel) s20707x0_2 p20707x0_6 (by decide +kernel))
private theorem g20707 : Mixed 20708 20717 := from_sparse (skip_interval (n:=9) (w:=0x4018080e08458083604) (by decide +kernel))
private theorem s20717x0_1 : Sum (candidate 20717) 1 192 280 := checked (by decide +kernel)
private theorem s20717x1_2 : Sum (candidate 20717) 193 97 778 := checked (by decide +kernel)
private theorem s20717x0_2 : Sum (candidate 20717) 1 289 1058 := join (a:=1) (n:=192) (m:=97) (z:=280) (w:=778) s20717x0_1 s20717x1_2
private theorem p20717x0_1 : Sum (page 20717) 0 32 44524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20717x1_2 : Sum (page 20717) 32 32 (-35905) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20717x2_3 : Sum (page 20717) 64 32 (-45734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20717x1_3 : Sum (page 20717) 32 64 (-81639) := join (a:=32) (n:=32) (m:=32) (z:=(-35905)) (w:=(-45734)) p20717x1_2 p20717x2_3
private theorem p20717x0_3 : Sum (page 20717) 0 96 (-37115) := join (a:=0) (n:=32) (m:=64) (z:=44524) (w:=(-81639)) p20717x0_1 p20717x1_3
private theorem p20717x3_4 : Sum (page 20717) 96 32 32474 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20717x4_5 : Sum (page 20717) 128 32 4886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20717x5_6 : Sum (page 20717) 160 3 8235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20717x4_6 : Sum (page 20717) 128 35 13121 := join (a:=128) (n:=32) (m:=3) (z:=4886) (w:=8235) p20717x4_5 p20717x5_6
private theorem p20717x3_6 : Sum (page 20717) 96 67 45595 := join (a:=96) (n:=32) (m:=35) (z:=32474) (w:=13121) p20717x3_4 p20717x4_6
private theorem p20717x0_6 : Sum (page 20717) 0 163 8480 := join (a:=0) (n:=96) (m:=67) (z:=(-37115)) (w:=45595) p20717x0_3 p20717x3_6
private theorem r20717 : Mixed 20717 20718 := rect_one (certify (K:=289) (blocks:=163) (s:=1058) (t:=8480) (by decide +kernel) s20717x0_2 p20717x0_6 (by decide +kernel))
private theorem g20717 : Mixed 20718 20719 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s20719x0_1 : Sum (candidate 20719) 1 192 292 := checked (by decide +kernel)
private theorem s20719x1_2 : Sum (candidate 20719) 193 97 846 := checked (by decide +kernel)
private theorem s20719x0_2 : Sum (candidate 20719) 1 289 1138 := join (a:=1) (n:=192) (m:=97) (z:=292) (w:=846) s20719x0_1 s20719x1_2
private theorem p20719x0_1 : Sum (page 20719) 0 32 44417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20719x1_2 : Sum (page 20719) 32 32 (-35867) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20719x2_3 : Sum (page 20719) 64 32 (-45756) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20719x1_3 : Sum (page 20719) 32 64 (-81623) := join (a:=32) (n:=32) (m:=32) (z:=(-35867)) (w:=(-45756)) p20719x1_2 p20719x2_3
private theorem p20719x0_3 : Sum (page 20719) 0 96 (-37206) := join (a:=0) (n:=32) (m:=64) (z:=44417) (w:=(-81623)) p20719x0_1 p20719x1_3
private theorem p20719x3_4 : Sum (page 20719) 96 32 32471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20719x4_5 : Sum (page 20719) 128 32 4895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20719x5_6 : Sum (page 20719) 160 3 8240 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20719x4_6 : Sum (page 20719) 128 35 13135 := join (a:=128) (n:=32) (m:=3) (z:=4895) (w:=8240) p20719x4_5 p20719x5_6
private theorem p20719x3_6 : Sum (page 20719) 96 67 45606 := join (a:=96) (n:=32) (m:=35) (z:=32471) (w:=13135) p20719x3_4 p20719x4_6
private theorem p20719x0_6 : Sum (page 20719) 0 163 8400 := join (a:=0) (n:=96) (m:=67) (z:=(-37206)) (w:=45606) p20719x0_3 p20719x3_6
private theorem r20719 : Mixed 20719 20720 := rect_one (certify (K:=289) (blocks:=163) (s:=1138) (t:=8400) (by decide +kernel) s20719x0_2 p20719x0_6 (by decide +kernel))
private theorem g20719 : Mixed 20720 20731 := from_sparse (skip_interval (n:=11) (w:=0x82608048083204088080610) (by decide +kernel))
private theorem s20731x0_1 : Sum (candidate 20731) 1 192 423 := checked (by decide +kernel)
private theorem s20731x1_2 : Sum (candidate 20731) 193 96 792 := checked (by decide +kernel)
private theorem s20731x0_2 : Sum (candidate 20731) 1 288 1215 := join (a:=1) (n:=192) (m:=96) (z:=423) (w:=792) s20731x0_1 s20731x1_2
private theorem p20731x0_1 : Sum (page 20731) 0 32 44382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20731x1_2 : Sum (page 20731) 32 32 (-35794) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20731x2_3 : Sum (page 20731) 64 32 (-45723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20731x1_3 : Sum (page 20731) 32 64 (-81517) := join (a:=32) (n:=32) (m:=32) (z:=(-35794)) (w:=(-45723)) p20731x1_2 p20731x2_3
private theorem p20731x0_3 : Sum (page 20731) 0 96 (-37135) := join (a:=0) (n:=32) (m:=64) (z:=44382) (w:=(-81517)) p20731x0_1 p20731x1_3
private theorem p20731x3_4 : Sum (page 20731) 96 32 32381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20731x4_5 : Sum (page 20731) 128 32 4806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20731x5_6 : Sum (page 20731) 160 3 8238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p20731x4_6 : Sum (page 20731) 128 35 13044 := join (a:=128) (n:=32) (m:=3) (z:=4806) (w:=8238) p20731x4_5 p20731x5_6
private theorem p20731x3_6 : Sum (page 20731) 96 67 45425 := join (a:=96) (n:=32) (m:=35) (z:=32381) (w:=13044) p20731x3_4 p20731x4_6
private theorem p20731x0_6 : Sum (page 20731) 0 163 8290 := join (a:=0) (n:=96) (m:=67) (z:=(-37135)) (w:=45425) p20731x0_3 p20731x3_6
private theorem r20731 : Mixed 20731 20732 := rect_one (certify (K:=288) (blocks:=163) (s:=1215) (t:=8290) (by decide +kernel) s20731x0_2 p20731x0_6 (by decide +kernel))
private theorem g20731 : Mixed 20732 20743 := from_sparse (skip_interval (n:=11) (w:=0x80e0401808b251028080604) (by decide +kernel))
private theorem h0_1 : Mixed 20231 20232 := r20231
private theorem h1_2 : Mixed 20232 20233 := g20231
private theorem h2_3 : Mixed 20233 20234 := r20233
private theorem h1_3 : Mixed 20232 20234 := mixed_join (b:=20233) h1_2 h2_3
private theorem h0_3 : Mixed 20231 20234 := mixed_join (b:=20232) h0_1 h1_3
private theorem h3_4 : Mixed 20234 20249 := g20233
private theorem h4_5 : Mixed 20249 20250 := r20249
private theorem h5_6 : Mixed 20250 20261 := g20249
private theorem h4_6 : Mixed 20249 20261 := mixed_join (b:=20250) h4_5 h5_6
private theorem h3_6 : Mixed 20234 20261 := mixed_join (b:=20249) h3_4 h4_6
private theorem h0_6 : Mixed 20231 20261 := mixed_join (b:=20234) h0_3 h3_6
private theorem h6_7 : Mixed 20261 20262 := r20261
private theorem h7_8 : Mixed 20262 20269 := g20261
private theorem h8_9 : Mixed 20269 20270 := r20269
private theorem h7_9 : Mixed 20262 20270 := mixed_join (b:=20269) h7_8 h8_9
private theorem h6_9 : Mixed 20261 20270 := mixed_join (b:=20262) h6_7 h7_9
private theorem h9_10 : Mixed 20270 20287 := g20269
private theorem h10_11 : Mixed 20287 20288 := r20287
private theorem h11_12 : Mixed 20288 20297 := g20287
private theorem h10_12 : Mixed 20287 20297 := mixed_join (b:=20288) h10_11 h11_12
private theorem h9_12 : Mixed 20270 20297 := mixed_join (b:=20287) h9_10 h10_12
private theorem h6_12 : Mixed 20261 20297 := mixed_join (b:=20270) h6_9 h9_12
private theorem h0_12 : Mixed 20231 20297 := mixed_join (b:=20261) h0_6 h6_12
private theorem h12_13 : Mixed 20297 20298 := r20297
private theorem h13_14 : Mixed 20298 20323 := g20297
private theorem h14_15 : Mixed 20323 20324 := r20323
private theorem h13_15 : Mixed 20298 20324 := mixed_join (b:=20323) h13_14 h14_15
private theorem h12_15 : Mixed 20297 20324 := mixed_join (b:=20298) h12_13 h13_15
private theorem h15_16 : Mixed 20324 20327 := g20323
private theorem h16_17 : Mixed 20327 20328 := r20327
private theorem h17_18 : Mixed 20328 20333 := g20327
private theorem h16_18 : Mixed 20327 20333 := mixed_join (b:=20328) h16_17 h17_18
private theorem h15_18 : Mixed 20324 20333 := mixed_join (b:=20327) h15_16 h16_18
private theorem h12_18 : Mixed 20297 20333 := mixed_join (b:=20324) h12_15 h15_18
private theorem h18_19 : Mixed 20333 20334 := r20333
private theorem h19_20 : Mixed 20334 20341 := g20333
private theorem h20_21 : Mixed 20341 20342 := r20341
private theorem h19_21 : Mixed 20334 20342 := mixed_join (b:=20341) h19_20 h20_21
private theorem h18_21 : Mixed 20333 20342 := mixed_join (b:=20334) h18_19 h19_21
private theorem h21_22 : Mixed 20342 20347 := g20341
private theorem h22_23 : Mixed 20347 20348 := r20347
private theorem h23_24 : Mixed 20348 20353 := g20347
private theorem h22_24 : Mixed 20347 20353 := mixed_join (b:=20348) h22_23 h23_24
private theorem h21_24 : Mixed 20342 20353 := mixed_join (b:=20347) h21_22 h22_24
private theorem h18_24 : Mixed 20333 20353 := mixed_join (b:=20342) h18_21 h21_24
private theorem h12_24 : Mixed 20297 20353 := mixed_join (b:=20333) h12_18 h18_24
private theorem h0_24 : Mixed 20231 20353 := mixed_join (b:=20297) h0_12 h12_24
private theorem h24_25 : Mixed 20353 20354 := r20353
private theorem h25_26 : Mixed 20354 20357 := g20353
private theorem h26_27 : Mixed 20357 20358 := r20357
private theorem h25_27 : Mixed 20354 20358 := mixed_join (b:=20357) h25_26 h26_27
private theorem h24_27 : Mixed 20353 20358 := mixed_join (b:=20354) h24_25 h25_27
private theorem h27_28 : Mixed 20358 20359 := g20357
private theorem h28_29 : Mixed 20359 20360 := r20359
private theorem h29_30 : Mixed 20360 20369 := g20359
private theorem h28_30 : Mixed 20359 20369 := mixed_join (b:=20360) h28_29 h29_30
private theorem h27_30 : Mixed 20358 20369 := mixed_join (b:=20359) h27_28 h28_30
private theorem h24_30 : Mixed 20353 20369 := mixed_join (b:=20358) h24_27 h27_30
private theorem h30_31 : Mixed 20369 20370 := r20369
private theorem h31_32 : Mixed 20370 20389 := g20369
private theorem h32_33 : Mixed 20389 20390 := r20389
private theorem h31_33 : Mixed 20370 20390 := mixed_join (b:=20389) h31_32 h32_33
private theorem h30_33 : Mixed 20369 20390 := mixed_join (b:=20370) h30_31 h31_33
private theorem h33_34 : Mixed 20390 20393 := g20389
private theorem h34_35 : Mixed 20393 20394 := r20393
private theorem h35_36 : Mixed 20394 20399 := g20393
private theorem h34_36 : Mixed 20393 20399 := mixed_join (b:=20394) h34_35 h35_36
private theorem h33_36 : Mixed 20390 20399 := mixed_join (b:=20393) h33_34 h34_36
private theorem h30_36 : Mixed 20369 20399 := mixed_join (b:=20390) h30_33 h33_36
private theorem h24_36 : Mixed 20353 20399 := mixed_join (b:=20369) h24_30 h30_36
private theorem h36_37 : Mixed 20399 20400 := r20399
private theorem h37_38 : Mixed 20400 20407 := g20399
private theorem h38_39 : Mixed 20407 20408 := r20407
private theorem h37_39 : Mixed 20400 20408 := mixed_join (b:=20407) h37_38 h38_39
private theorem h36_39 : Mixed 20399 20408 := mixed_join (b:=20400) h36_37 h37_39
private theorem h39_40 : Mixed 20408 20411 := g20407
private theorem h40_41 : Mixed 20411 20412 := r20411
private theorem h41_42 : Mixed 20412 20431 := g20411
private theorem h40_42 : Mixed 20411 20431 := mixed_join (b:=20412) h40_41 h41_42
private theorem h39_42 : Mixed 20408 20431 := mixed_join (b:=20411) h39_40 h40_42
private theorem h36_42 : Mixed 20399 20431 := mixed_join (b:=20408) h36_39 h39_42
private theorem h42_43 : Mixed 20431 20432 := r20431
private theorem h43_44 : Mixed 20432 20441 := g20431
private theorem h44_45 : Mixed 20441 20442 := r20441
private theorem h43_45 : Mixed 20432 20442 := mixed_join (b:=20441) h43_44 h44_45
private theorem h42_45 : Mixed 20431 20442 := mixed_join (b:=20432) h42_43 h43_45
private theorem h45_46 : Mixed 20442 20443 := g20441
private theorem h46_47 : Mixed 20443 20444 := r20443
private theorem h47_48 : Mixed 20444 20477 := g20443
private theorem h46_48 : Mixed 20443 20477 := mixed_join (b:=20444) h46_47 h47_48
private theorem h45_48 : Mixed 20442 20477 := mixed_join (b:=20443) h45_46 h46_48
private theorem h42_48 : Mixed 20431 20477 := mixed_join (b:=20442) h42_45 h45_48
private theorem h36_48 : Mixed 20399 20477 := mixed_join (b:=20431) h36_42 h42_48
private theorem h24_48 : Mixed 20353 20477 := mixed_join (b:=20399) h24_36 h36_48
private theorem h0_48 : Mixed 20231 20477 := mixed_join (b:=20353) h0_24 h24_48
private theorem h48_49 : Mixed 20477 20478 := r20477
private theorem h49_50 : Mixed 20478 20479 := g20477
private theorem h50_51 : Mixed 20479 20480 := r20479
private theorem h49_51 : Mixed 20478 20480 := mixed_join (b:=20479) h49_50 h50_51
private theorem h48_51 : Mixed 20477 20480 := mixed_join (b:=20478) h48_49 h49_51
private theorem h51_52 : Mixed 20480 20483 := g20479
private theorem h52_53 : Mixed 20483 20484 := r20483
private theorem h53_54 : Mixed 20484 20507 := g20483
private theorem h52_54 : Mixed 20483 20507 := mixed_join (b:=20484) h52_53 h53_54
private theorem h51_54 : Mixed 20480 20507 := mixed_join (b:=20483) h51_52 h52_54
private theorem h48_54 : Mixed 20477 20507 := mixed_join (b:=20480) h48_51 h51_54
private theorem h54_55 : Mixed 20507 20508 := r20507
private theorem h55_56 : Mixed 20508 20509 := g20507
private theorem h56_57 : Mixed 20509 20510 := r20509
private theorem h55_57 : Mixed 20508 20510 := mixed_join (b:=20509) h55_56 h56_57
private theorem h54_57 : Mixed 20507 20510 := mixed_join (b:=20508) h54_55 h55_57
private theorem h57_58 : Mixed 20510 20521 := g20509
private theorem h58_59 : Mixed 20521 20522 := r20521
private theorem h59_60 : Mixed 20522 20533 := g20521
private theorem h58_60 : Mixed 20521 20533 := mixed_join (b:=20522) h58_59 h59_60
private theorem h57_60 : Mixed 20510 20533 := mixed_join (b:=20521) h57_58 h58_60
private theorem h54_60 : Mixed 20507 20533 := mixed_join (b:=20510) h54_57 h57_60
private theorem h48_60 : Mixed 20477 20533 := mixed_join (b:=20507) h48_54 h54_60
private theorem h60_61 : Mixed 20533 20534 := r20533
private theorem h61_62 : Mixed 20534 20543 := g20533
private theorem h62_63 : Mixed 20543 20544 := r20543
private theorem h61_63 : Mixed 20534 20544 := mixed_join (b:=20543) h61_62 h62_63
private theorem h60_63 : Mixed 20533 20544 := mixed_join (b:=20534) h60_61 h61_63
private theorem h63_64 : Mixed 20544 20549 := g20543
private theorem h64_65 : Mixed 20549 20550 := r20549
private theorem h65_66 : Mixed 20550 20551 := g20549
private theorem h64_66 : Mixed 20549 20551 := mixed_join (b:=20550) h64_65 h65_66
private theorem h63_66 : Mixed 20544 20551 := mixed_join (b:=20549) h63_64 h64_66
private theorem h60_66 : Mixed 20533 20551 := mixed_join (b:=20544) h60_63 h63_66
private theorem h66_67 : Mixed 20551 20552 := r20551
private theorem h67_68 : Mixed 20552 20563 := g20551
private theorem h68_69 : Mixed 20563 20564 := r20563
private theorem h67_69 : Mixed 20552 20564 := mixed_join (b:=20563) h67_68 h68_69
private theorem h66_69 : Mixed 20551 20564 := mixed_join (b:=20552) h66_67 h67_69
private theorem h69_70 : Mixed 20564 20593 := g20563
private theorem h70_71 : Mixed 20593 20594 := r20593
private theorem h71_72 : Mixed 20594 20599 := g20593
private theorem h70_72 : Mixed 20593 20599 := mixed_join (b:=20594) h70_71 h71_72
private theorem h69_72 : Mixed 20564 20599 := mixed_join (b:=20593) h69_70 h70_72
private theorem h66_72 : Mixed 20551 20599 := mixed_join (b:=20564) h66_69 h69_72
private theorem h60_72 : Mixed 20533 20599 := mixed_join (b:=20551) h60_66 h66_72
private theorem h48_72 : Mixed 20477 20599 := mixed_join (b:=20533) h48_60 h60_72
private theorem h72_73 : Mixed 20599 20600 := r20599
private theorem h73_74 : Mixed 20600 20611 := g20599
private theorem h74_75 : Mixed 20611 20612 := r20611
private theorem h73_75 : Mixed 20600 20612 := mixed_join (b:=20611) h73_74 h74_75
private theorem h72_75 : Mixed 20599 20612 := mixed_join (b:=20600) h72_73 h73_75
private theorem h75_76 : Mixed 20612 20627 := g20611
private theorem h76_77 : Mixed 20627 20628 := r20627
private theorem h77_78 : Mixed 20628 20639 := g20627
private theorem h76_78 : Mixed 20627 20639 := mixed_join (b:=20628) h76_77 h77_78
private theorem h75_78 : Mixed 20612 20639 := mixed_join (b:=20627) h75_76 h76_78
private theorem h72_78 : Mixed 20599 20639 := mixed_join (b:=20612) h72_75 h75_78
private theorem h78_79 : Mixed 20639 20640 := r20639
private theorem h79_80 : Mixed 20640 20641 := g20639
private theorem h80_81 : Mixed 20641 20642 := r20641
private theorem h79_81 : Mixed 20640 20642 := mixed_join (b:=20641) h79_80 h80_81
private theorem h78_81 : Mixed 20639 20642 := mixed_join (b:=20640) h78_79 h79_81
private theorem h81_82 : Mixed 20642 20663 := g20641
private theorem h82_83 : Mixed 20663 20664 := r20663
private theorem h83_84 : Mixed 20664 20681 := g20663
private theorem h82_84 : Mixed 20663 20681 := mixed_join (b:=20664) h82_83 h83_84
private theorem h81_84 : Mixed 20642 20681 := mixed_join (b:=20663) h81_82 h82_84
private theorem h78_84 : Mixed 20639 20681 := mixed_join (b:=20642) h78_81 h81_84
private theorem h72_84 : Mixed 20599 20681 := mixed_join (b:=20639) h72_78 h78_84
private theorem h84_85 : Mixed 20681 20682 := r20681
private theorem h85_86 : Mixed 20682 20693 := g20681
private theorem h86_87 : Mixed 20693 20694 := r20693
private theorem h85_87 : Mixed 20682 20694 := mixed_join (b:=20693) h85_86 h86_87
private theorem h84_87 : Mixed 20681 20694 := mixed_join (b:=20682) h84_85 h85_87
private theorem h87_88 : Mixed 20694 20707 := g20693
private theorem h88_89 : Mixed 20707 20708 := r20707
private theorem h89_90 : Mixed 20708 20717 := g20707
private theorem h88_90 : Mixed 20707 20717 := mixed_join (b:=20708) h88_89 h89_90
private theorem h87_90 : Mixed 20694 20717 := mixed_join (b:=20707) h87_88 h88_90
private theorem h84_90 : Mixed 20681 20717 := mixed_join (b:=20694) h84_87 h87_90
private theorem h90_91 : Mixed 20717 20718 := r20717
private theorem h91_92 : Mixed 20718 20719 := g20717
private theorem h92_93 : Mixed 20719 20720 := r20719
private theorem h91_93 : Mixed 20718 20720 := mixed_join (b:=20719) h91_92 h92_93
private theorem h90_93 : Mixed 20717 20720 := mixed_join (b:=20718) h90_91 h91_93
private theorem h93_94 : Mixed 20720 20731 := g20719
private theorem h94_95 : Mixed 20731 20732 := r20731
private theorem h95_96 : Mixed 20732 20743 := g20731
private theorem h94_96 : Mixed 20731 20743 := mixed_join (b:=20732) h94_95 h95_96
private theorem h93_96 : Mixed 20720 20743 := mixed_join (b:=20731) h93_94 h94_96
private theorem h90_96 : Mixed 20717 20743 := mixed_join (b:=20720) h90_93 h93_96
private theorem h84_96 : Mixed 20681 20743 := mixed_join (b:=20717) h84_90 h90_96
private theorem h72_96 : Mixed 20599 20743 := mixed_join (b:=20681) h72_84 h84_96
private theorem h48_96 : Mixed 20477 20743 := mixed_join (b:=20599) h48_72 h72_96
private theorem h0_96 : Mixed 20231 20743 := mixed_join (b:=20477) h0_48 h48_96
public theorem rows : Mixed 20231 20743 := h0_96
end ButheNumeric.Rect.RectGroup049
