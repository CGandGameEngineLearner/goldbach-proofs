module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup212
private theorem s105517x0_1 : Sum (candidate 105517) 1 126 (-441) := checked (by decide +kernel)
private theorem p105517x0_1 : Sum (page 105517) 0 32 8730 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105517x1_2 : Sum (page 105517) 32 32 (-7017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105517x2_3 : Sum (page 105517) 64 9 4399 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105517x1_3 : Sum (page 105517) 32 41 (-2618) := join (a:=32) (n:=32) (m:=9) (z:=(-7017)) (w:=4399) p105517x1_2 p105517x2_3
private theorem p105517x0_3 : Sum (page 105517) 0 73 6112 := join (a:=0) (n:=32) (m:=41) (z:=8730) (w:=(-2618)) p105517x0_1 p105517x1_3
private theorem r105517 : Mixed 105517 105518 := rect_one (certify (K:=126) (blocks:=73) (s:=(-441)) (t:=6112) (by decide +kernel) s105517x0_1 p105517x0_3 (by decide +kernel))
private theorem g105517 : Mixed 105518 105527 := from_sparse (skip_interval (n:=9) (w:=0x2048101602068400602) (by decide +kernel))
private theorem s105527x0_1 : Sum (candidate 105527) 1 126 (-428) := checked (by decide +kernel)
private theorem p105527x0_1 : Sum (page 105527) 0 32 8721 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105527x1_2 : Sum (page 105527) 32 32 (-7019) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105527x2_3 : Sum (page 105527) 64 9 4397 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105527x1_3 : Sum (page 105527) 32 41 (-2622) := join (a:=32) (n:=32) (m:=9) (z:=(-7019)) (w:=4397) p105527x1_2 p105527x2_3
private theorem p105527x0_3 : Sum (page 105527) 0 73 6099 := join (a:=0) (n:=32) (m:=41) (z:=8721) (w:=(-2622)) p105527x0_1 p105527x1_3
private theorem r105527 : Mixed 105527 105528 := rect_one (certify (K:=126) (blocks:=73) (s:=(-428)) (t:=6099) (by decide +kernel) s105527x0_1 p105527x0_3 (by decide +kernel))
private theorem g105527 : Mixed 105528 105529 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s105529x0_1 : Sum (candidate 105529) 1 126 (-429) := checked (by decide +kernel)
private theorem p105529x0_1 : Sum (page 105529) 0 32 8727 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105529x1_2 : Sum (page 105529) 32 32 (-7033) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105529x2_3 : Sum (page 105529) 64 9 4406 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105529x1_3 : Sum (page 105529) 32 41 (-2627) := join (a:=32) (n:=32) (m:=9) (z:=(-7033)) (w:=4406) p105529x1_2 p105529x2_3
private theorem p105529x0_3 : Sum (page 105529) 0 73 6100 := join (a:=0) (n:=32) (m:=41) (z:=8727) (w:=(-2627)) p105529x0_1 p105529x1_3
private theorem r105529 : Mixed 105529 105530 := rect_one (certify (K:=126) (blocks:=73) (s:=(-429)) (t:=6100) (by decide +kernel) s105529x0_1 p105529x0_3 (by decide +kernel))
private theorem g105529 : Mixed 105530 105533 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s105533x0_1 : Sum (candidate 105533) 1 126 (-421) := checked (by decide +kernel)
private theorem p105533x0_1 : Sum (page 105533) 0 32 8737 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105533x1_2 : Sum (page 105533) 32 32 (-7042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105533x2_3 : Sum (page 105533) 64 9 4397 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105533x1_3 : Sum (page 105533) 32 41 (-2645) := join (a:=32) (n:=32) (m:=9) (z:=(-7042)) (w:=4397) p105533x1_2 p105533x2_3
private theorem p105533x0_3 : Sum (page 105533) 0 73 6092 := join (a:=0) (n:=32) (m:=41) (z:=8737) (w:=(-2645)) p105533x0_1 p105533x1_3
private theorem r105533 : Mixed 105533 105534 := rect_one (certify (K:=126) (blocks:=73) (s:=(-421)) (t:=6092) (by decide +kernel) s105533x0_1 p105533x0_3 (by decide +kernel))
private theorem g105533 : Mixed 105534 105541 := from_sparse (skip_interval (n:=7) (w:=0x100e02019000a02) (by decide +kernel))
private theorem s105541x0_1 : Sum (candidate 105541) 1 126 (-419) := checked (by decide +kernel)
private theorem p105541x0_1 : Sum (page 105541) 0 32 8750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105541x1_2 : Sum (page 105541) 32 32 (-7064) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105541x2_3 : Sum (page 105541) 64 9 4404 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105541x1_3 : Sum (page 105541) 32 41 (-2660) := join (a:=32) (n:=32) (m:=9) (z:=(-7064)) (w:=4404) p105541x1_2 p105541x2_3
private theorem p105541x0_3 : Sum (page 105541) 0 73 6090 := join (a:=0) (n:=32) (m:=41) (z:=8750) (w:=(-2660)) p105541x0_1 p105541x1_3
private theorem r105541 : Mixed 105541 105542 := rect_one (certify (K:=126) (blocks:=73) (s:=(-419)) (t:=6090) (by decide +kernel) s105541x0_1 p105541x0_3 (by decide +kernel))
private theorem g105541 : Mixed 105542 105557 := from_sparse (skip_interval (n:=15) (w:=0x100602038407602018101a0202820a202) (by decide +kernel))
private theorem s105557x0_1 : Sum (candidate 105557) 1 126 (-452) := checked (by decide +kernel)
private theorem p105557x0_1 : Sum (page 105557) 0 32 8721 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105557x1_2 : Sum (page 105557) 32 32 (-7007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105557x2_3 : Sum (page 105557) 64 9 4409 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105557x1_3 : Sum (page 105557) 32 41 (-2598) := join (a:=32) (n:=32) (m:=9) (z:=(-7007)) (w:=4409) p105557x1_2 p105557x2_3
private theorem p105557x0_3 : Sum (page 105557) 0 73 6123 := join (a:=0) (n:=32) (m:=41) (z:=8721) (w:=(-2598)) p105557x0_1 p105557x1_3
private theorem r105557 : Mixed 105557 105558 := rect_one (certify (K:=126) (blocks:=73) (s:=(-452)) (t:=6123) (by decide +kernel) s105557x0_1 p105557x0_3 (by decide +kernel))
private theorem g105557 : Mixed 105558 105563 := from_sparse (skip_interval (n:=5) (w:=0x2048223602) (by decide +kernel))
private theorem s105563x0_1 : Sum (candidate 105563) 1 126 (-443) := checked (by decide +kernel)
private theorem p105563x0_1 : Sum (page 105563) 0 32 8750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105563x1_2 : Sum (page 105563) 32 32 (-7039) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105563x2_3 : Sum (page 105563) 64 9 4403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105563x1_3 : Sum (page 105563) 32 41 (-2636) := join (a:=32) (n:=32) (m:=9) (z:=(-7039)) (w:=4403) p105563x1_2 p105563x2_3
private theorem p105563x0_3 : Sum (page 105563) 0 73 6114 := join (a:=0) (n:=32) (m:=41) (z:=8750) (w:=(-2636)) p105563x0_1 p105563x1_3
private theorem r105563 : Mixed 105563 105564 := rect_one (certify (K:=126) (blocks:=73) (s:=(-443)) (t:=6114) (by decide +kernel) s105563x0_1 p105563x0_3 (by decide +kernel))
private theorem g105563 : Mixed 105564 105601 := from_sparse (skip_interval (n:=37) (w:=0x80068083604028082e08018081604088080610098080e04048088e080c808060460809ca20018080a04) (by decide +kernel))
private theorem s105601x0_1 : Sum (candidate 105601) 1 126 (-416) := checked (by decide +kernel)
private theorem p105601x0_1 : Sum (page 105601) 0 32 8752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105601x1_2 : Sum (page 105601) 32 32 (-7048) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105601x2_3 : Sum (page 105601) 64 9 4383 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105601x1_3 : Sum (page 105601) 32 41 (-2665) := join (a:=32) (n:=32) (m:=9) (z:=(-7048)) (w:=4383) p105601x1_2 p105601x2_3
private theorem p105601x0_3 : Sum (page 105601) 0 73 6087 := join (a:=0) (n:=32) (m:=41) (z:=8752) (w:=(-2665)) p105601x0_1 p105601x1_3
private theorem r105601 : Mixed 105601 105602 := rect_one (certify (K:=126) (blocks:=73) (s:=(-416)) (t:=6087) (by decide +kernel) s105601x0_1 p105601x0_3 (by decide +kernel))
private theorem g105601 : Mixed 105602 105607 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s105607x0_1 : Sum (candidate 105607) 1 126 (-398) := checked (by decide +kernel)
private theorem p105607x0_1 : Sum (page 105607) 0 32 8733 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105607x1_2 : Sum (page 105607) 32 32 (-7048) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105607x2_3 : Sum (page 105607) 64 9 4384 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105607x1_3 : Sum (page 105607) 32 41 (-2664) := join (a:=32) (n:=32) (m:=9) (z:=(-7048)) (w:=4384) p105607x1_2 p105607x2_3
private theorem p105607x0_3 : Sum (page 105607) 0 73 6069 := join (a:=0) (n:=32) (m:=41) (z:=8733) (w:=(-2664)) p105607x0_1 p105607x1_3
private theorem r105607 : Mixed 105607 105608 := rect_one (certify (K:=126) (blocks:=73) (s:=(-398)) (t:=6069) (by decide +kernel) s105607x0_1 p105607x0_3 (by decide +kernel))
private theorem g105607 : Mixed 105608 105613 := from_sparse (skip_interval (n:=5) (w:=0x4058080608) (by decide +kernel))
private theorem s105613x0_1 : Sum (candidate 105613) 1 126 (-394) := checked (by decide +kernel)
private theorem p105613x0_1 : Sum (page 105613) 0 32 8724 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105613x1_2 : Sum (page 105613) 32 32 (-7041) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105613x2_3 : Sum (page 105613) 64 9 4382 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105613x1_3 : Sum (page 105613) 32 41 (-2659) := join (a:=32) (n:=32) (m:=9) (z:=(-7041)) (w:=4382) p105613x1_2 p105613x2_3
private theorem p105613x0_3 : Sum (page 105613) 0 73 6065 := join (a:=0) (n:=32) (m:=41) (z:=8724) (w:=(-2659)) p105613x0_1 p105613x1_3
private theorem r105613 : Mixed 105613 105614 := rect_one (certify (K:=126) (blocks:=73) (s:=(-394)) (t:=6065) (by decide +kernel) s105613x0_1 p105613x0_3 (by decide +kernel))
private theorem g105613 : Mixed 105614 105619 := from_sparse (skip_interval (n:=5) (w:=0x20f8401202) (by decide +kernel))
private theorem s105619x0_1 : Sum (candidate 105619) 1 126 (-366) := checked (by decide +kernel)
private theorem p105619x0_1 : Sum (page 105619) 0 32 8700 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105619x1_2 : Sum (page 105619) 32 32 (-7041) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105619x2_3 : Sum (page 105619) 64 9 4378 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105619x1_3 : Sum (page 105619) 32 41 (-2663) := join (a:=32) (n:=32) (m:=9) (z:=(-7041)) (w:=4378) p105619x1_2 p105619x2_3
private theorem p105619x0_3 : Sum (page 105619) 0 73 6037 := join (a:=0) (n:=32) (m:=41) (z:=8700) (w:=(-2663)) p105619x0_1 p105619x1_3
private theorem r105619 : Mixed 105619 105620 := rect_one (certify (K:=126) (blocks:=73) (s:=(-366)) (t:=6037) (by decide +kernel) s105619x0_1 p105619x0_3 (by decide +kernel))
private theorem g105619 : Mixed 105620 105649 := from_sparse (skip_interval (n:=29) (w:=0x100e80806042c8092a08018080e04028081220248086a04018095208038080604) (by decide +kernel))
private theorem s105649x0_1 : Sum (candidate 105649) 1 126 (-365) := checked (by decide +kernel)
private theorem p105649x0_1 : Sum (page 105649) 0 32 8670 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105649x1_2 : Sum (page 105649) 32 32 (-7008) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105649x2_3 : Sum (page 105649) 64 9 4374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105649x1_3 : Sum (page 105649) 32 41 (-2634) := join (a:=32) (n:=32) (m:=9) (z:=(-7008)) (w:=4374) p105649x1_2 p105649x2_3
private theorem p105649x0_3 : Sum (page 105649) 0 73 6036 := join (a:=0) (n:=32) (m:=41) (z:=8670) (w:=(-2634)) p105649x0_1 p105649x1_3
private theorem r105649 : Mixed 105649 105650 := rect_one (certify (K:=126) (blocks:=73) (s:=(-365)) (t:=6036) (by decide +kernel) s105649x0_1 p105649x0_3 (by decide +kernel))
private theorem g105649 : Mixed 105650 105653 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s105653x0_1 : Sum (candidate 105653) 1 126 (-383) := checked (by decide +kernel)
private theorem p105653x0_1 : Sum (page 105653) 0 32 8665 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105653x1_2 : Sum (page 105653) 32 32 (-6983) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105653x2_3 : Sum (page 105653) 64 9 4372 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105653x1_3 : Sum (page 105653) 32 41 (-2611) := join (a:=32) (n:=32) (m:=9) (z:=(-6983)) (w:=4372) p105653x1_2 p105653x2_3
private theorem p105653x0_3 : Sum (page 105653) 0 73 6054 := join (a:=0) (n:=32) (m:=41) (z:=8665) (w:=(-2611)) p105653x0_1 p105653x1_3
private theorem r105653 : Mixed 105653 105654 := rect_one (certify (K:=126) (blocks:=73) (s:=(-383)) (t:=6054) (by decide +kernel) s105653x0_1 p105653x0_3 (by decide +kernel))
private theorem g105653 : Mixed 105654 105667 := from_sparse (skip_interval (n:=13) (w:=0x20290006024e8102602018200a02) (by decide +kernel))
private theorem s105667x0_1 : Sum (candidate 105667) 1 126 (-395) := checked (by decide +kernel)
private theorem p105667x0_1 : Sum (page 105667) 0 32 8682 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105667x1_2 : Sum (page 105667) 32 32 (-7004) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105667x2_3 : Sum (page 105667) 64 9 4388 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105667x1_3 : Sum (page 105667) 32 41 (-2616) := join (a:=32) (n:=32) (m:=9) (z:=(-7004)) (w:=4388) p105667x1_2 p105667x2_3
private theorem p105667x0_3 : Sum (page 105667) 0 73 6066 := join (a:=0) (n:=32) (m:=41) (z:=8682) (w:=(-2616)) p105667x0_1 p105667x1_3
private theorem r105667 : Mixed 105667 105668 := rect_one (certify (K:=126) (blocks:=73) (s:=(-395)) (t:=6066) (by decide +kernel) s105667x0_1 p105667x0_3 (by decide +kernel))
private theorem g105667 : Mixed 105668 105673 := from_sparse (skip_interval (n:=5) (w:=0x87d8081204) (by decide +kernel))
private theorem s105673x0_1 : Sum (candidate 105673) 1 126 (-403) := checked (by decide +kernel)
private theorem p105673x0_1 : Sum (page 105673) 0 32 8698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105673x1_2 : Sum (page 105673) 32 32 (-7014) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105673x2_3 : Sum (page 105673) 64 9 4390 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105673x1_3 : Sum (page 105673) 32 41 (-2624) := join (a:=32) (n:=32) (m:=9) (z:=(-7014)) (w:=4390) p105673x1_2 p105673x2_3
private theorem p105673x0_3 : Sum (page 105673) 0 73 6074 := join (a:=0) (n:=32) (m:=41) (z:=8698) (w:=(-2624)) p105673x0_1 p105673x1_3
private theorem r105673 : Mixed 105673 105674 := rect_one (certify (K:=126) (blocks:=73) (s:=(-403)) (t:=6074) (by decide +kernel) s105673x0_1 p105673x0_3 (by decide +kernel))
private theorem g105673 : Mixed 105674 105683 := from_sparse (skip_interval (n:=9) (w:=0x2018400e02058100602) (by decide +kernel))
private theorem s105683x0_1 : Sum (candidate 105683) 1 126 (-366) := checked (by decide +kernel)
private theorem p105683x0_1 : Sum (page 105683) 0 32 8671 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105683x1_2 : Sum (page 105683) 32 32 (-7017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105683x2_3 : Sum (page 105683) 64 9 4383 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105683x1_3 : Sum (page 105683) 32 41 (-2634) := join (a:=32) (n:=32) (m:=9) (z:=(-7017)) (w:=4383) p105683x1_2 p105683x2_3
private theorem p105683x0_3 : Sum (page 105683) 0 73 6037 := join (a:=0) (n:=32) (m:=41) (z:=8671) (w:=(-2634)) p105683x0_1 p105683x1_3
private theorem r105683 : Mixed 105683 105684 := rect_one (certify (K:=126) (blocks:=73) (s:=(-366)) (t:=6037) (by decide +kernel) s105683x0_1 p105683x0_3 (by decide +kernel))
private theorem g105683 : Mixed 105684 105691 := from_sparse (skip_interval (n:=7) (w:=0x82208048080a04) (by decide +kernel))
private theorem s105691x0_1 : Sum (candidate 105691) 1 126 (-346) := checked (by decide +kernel)
private theorem p105691x0_1 : Sum (page 105691) 0 32 8666 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105691x1_2 : Sum (page 105691) 32 32 (-7021) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105691x2_3 : Sum (page 105691) 64 9 4372 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105691x1_3 : Sum (page 105691) 32 41 (-2649) := join (a:=32) (n:=32) (m:=9) (z:=(-7021)) (w:=4372) p105691x1_2 p105691x2_3
private theorem p105691x0_3 : Sum (page 105691) 0 73 6017 := join (a:=0) (n:=32) (m:=41) (z:=8666) (w:=(-2649)) p105691x0_1 p105691x1_3
private theorem r105691 : Mixed 105691 105692 := rect_one (certify (K:=126) (blocks:=73) (s:=(-346)) (t:=6017) (by decide +kernel) s105691x0_1 p105691x0_3 (by decide +kernel))
private theorem g105691 : Mixed 105692 105701 := from_sparse (skip_interval (n:=9) (w:=0x4018082620028080604) (by decide +kernel))
private theorem s105701x0_1 : Sum (candidate 105701) 1 126 (-351) := checked (by decide +kernel)
private theorem p105701x0_1 : Sum (page 105701) 0 32 8678 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105701x1_2 : Sum (page 105701) 32 32 (-7029) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105701x2_3 : Sum (page 105701) 64 9 4373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105701x1_3 : Sum (page 105701) 32 41 (-2656) := join (a:=32) (n:=32) (m:=9) (z:=(-7029)) (w:=4373) p105701x1_2 p105701x2_3
private theorem p105701x0_3 : Sum (page 105701) 0 73 6022 := join (a:=0) (n:=32) (m:=41) (z:=8678) (w:=(-2656)) p105701x0_1 p105701x1_3
private theorem r105701 : Mixed 105701 105702 := rect_one (certify (K:=126) (blocks:=73) (s:=(-351)) (t:=6022) (by decide +kernel) s105701x0_1 p105701x0_3 (by decide +kernel))
private theorem g105701 : Mixed 105702 105727 := from_sparse (skip_interval (n:=25) (w:=0x20c8101202038208e02018100a021e8400602128100e02488201a02) (by decide +kernel))
private theorem s105727x0_1 : Sum (candidate 105727) 1 126 (-371) := checked (by decide +kernel)
private theorem p105727x0_1 : Sum (page 105727) 0 32 8691 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105727x1_2 : Sum (page 105727) 32 32 (-7023) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105727x2_3 : Sum (page 105727) 64 9 4374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105727x1_3 : Sum (page 105727) 32 41 (-2649) := join (a:=32) (n:=32) (m:=9) (z:=(-7023)) (w:=4374) p105727x1_2 p105727x2_3
private theorem p105727x0_3 : Sum (page 105727) 0 73 6042 := join (a:=0) (n:=32) (m:=41) (z:=8691) (w:=(-2649)) p105727x0_1 p105727x1_3
private theorem r105727 : Mixed 105727 105728 := rect_one (certify (K:=126) (blocks:=73) (s:=(-371)) (t:=6042) (by decide +kernel) s105727x0_1 p105727x0_3 (by decide +kernel))
private theorem g105727 : Mixed 105728 105733 := from_sparse (skip_interval (n:=5) (w:=0x40b8080700) (by decide +kernel))
private theorem s105733x0_1 : Sum (candidate 105733) 1 126 (-366) := checked (by decide +kernel)
private theorem p105733x0_1 : Sum (page 105733) 0 32 8692 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105733x1_2 : Sum (page 105733) 32 32 (-7030) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105733x2_3 : Sum (page 105733) 64 9 4375 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105733x1_3 : Sum (page 105733) 32 41 (-2655) := join (a:=32) (n:=32) (m:=9) (z:=(-7030)) (w:=4375) p105733x1_2 p105733x2_3
private theorem p105733x0_3 : Sum (page 105733) 0 73 6037 := join (a:=0) (n:=32) (m:=41) (z:=8692) (w:=(-2655)) p105733x0_1 p105733x1_3
private theorem r105733 : Mixed 105733 105734 := rect_one (certify (K:=126) (blocks:=73) (s:=(-366)) (t:=6037) (by decide +kernel) s105733x0_1 p105733x0_3 (by decide +kernel))
private theorem g105733 : Mixed 105734 105751 := from_sparse (skip_interval (n:=17) (w:=0x2038100602028401602048105202158200602) (by decide +kernel))
private theorem s105751x0_1 : Sum (candidate 105751) 1 126 (-357) := checked (by decide +kernel)
private theorem p105751x0_1 : Sum (page 105751) 0 32 8659 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105751x1_2 : Sum (page 105751) 32 32 (-6993) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105751x2_3 : Sum (page 105751) 64 9 4362 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105751x1_3 : Sum (page 105751) 32 41 (-2631) := join (a:=32) (n:=32) (m:=9) (z:=(-6993)) (w:=4362) p105751x1_2 p105751x2_3
private theorem p105751x0_3 : Sum (page 105751) 0 73 6028 := join (a:=0) (n:=32) (m:=41) (z:=8659) (w:=(-2631)) p105751x0_1 p105751x1_3
private theorem r105751 : Mixed 105751 105752 := rect_one (certify (K:=126) (blocks:=73) (s:=(-357)) (t:=6028) (by decide +kernel) s105751x0_1 p105751x0_3 (by decide +kernel))
private theorem g105751 : Mixed 105752 105761 := from_sparse (skip_interval (n:=9) (w:=0x200d8082204028080608) (by decide +kernel))
private theorem s105761x0_1 : Sum (candidate 105761) 1 126 (-365) := checked (by decide +kernel)
private theorem p105761x0_1 : Sum (page 105761) 0 32 8716 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105761x1_2 : Sum (page 105761) 32 32 (-7038) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105761x2_3 : Sum (page 105761) 64 9 4358 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105761x1_3 : Sum (page 105761) 32 41 (-2680) := join (a:=32) (n:=32) (m:=9) (z:=(-7038)) (w:=4358) p105761x1_2 p105761x2_3
private theorem p105761x0_3 : Sum (page 105761) 0 73 6036 := join (a:=0) (n:=32) (m:=41) (z:=8716) (w:=(-2680)) p105761x0_1 p105761x1_3
private theorem r105761 : Mixed 105761 105762 := rect_one (certify (K:=126) (blocks:=73) (s:=(-365)) (t:=6036) (by decide +kernel) s105761x0_1 p105761x0_3 (by decide +kernel))
private theorem g105761 : Mixed 105762 105767 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s105767x0_1 : Sum (candidate 105767) 1 126 (-378) := checked (by decide +kernel)
private theorem p105767x0_1 : Sum (page 105767) 0 32 8713 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105767x1_2 : Sum (page 105767) 32 32 (-7014) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105767x2_3 : Sum (page 105767) 64 9 4350 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105767x1_3 : Sum (page 105767) 32 41 (-2664) := join (a:=32) (n:=32) (m:=9) (z:=(-7014)) (w:=4350) p105767x1_2 p105767x2_3
private theorem p105767x0_3 : Sum (page 105767) 0 73 6049 := join (a:=0) (n:=32) (m:=41) (z:=8713) (w:=(-2664)) p105767x0_1 p105767x1_3
private theorem r105767 : Mixed 105767 105768 := rect_one (certify (K:=126) (blocks:=73) (s:=(-378)) (t:=6049) (by decide +kernel) s105767x0_1 p105767x0_3 (by decide +kernel))
private theorem g105767 : Mixed 105768 105769 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s105769x0_1 : Sum (candidate 105769) 1 126 (-365) := checked (by decide +kernel)
private theorem p105769x0_1 : Sum (page 105769) 0 32 8702 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105769x1_2 : Sum (page 105769) 32 32 (-7015) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105769x2_3 : Sum (page 105769) 64 9 4349 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105769x1_3 : Sum (page 105769) 32 41 (-2666) := join (a:=32) (n:=32) (m:=9) (z:=(-7015)) (w:=4349) p105769x1_2 p105769x2_3
private theorem p105769x0_3 : Sum (page 105769) 0 73 6036 := join (a:=0) (n:=32) (m:=41) (z:=8702) (w:=(-2666)) p105769x0_1 p105769x1_3
private theorem r105769 : Mixed 105769 105770 := rect_one (certify (K:=126) (blocks:=73) (s:=(-365)) (t:=6036) (by decide +kernel) s105769x0_1 p105769x0_3 (by decide +kernel))
private theorem g105769 : Mixed 105770 105817 := from_sparse (skip_interval (n:=47) (w:=0x200a020d8102602058400602028103e0201821e202178101202219006202018101602028200602068111602048403202928100602) (by decide +kernel))
private theorem s105817x0_1 : Sum (candidate 105817) 1 126 (-389) := checked (by decide +kernel)
private theorem p105817x0_1 : Sum (page 105817) 0 32 8724 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105817x1_2 : Sum (page 105817) 32 32 (-7001) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105817x2_3 : Sum (page 105817) 64 9 4337 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105817x1_3 : Sum (page 105817) 32 41 (-2664) := join (a:=32) (n:=32) (m:=9) (z:=(-7001)) (w:=4337) p105817x1_2 p105817x2_3
private theorem p105817x0_3 : Sum (page 105817) 0 73 6060 := join (a:=0) (n:=32) (m:=41) (z:=8724) (w:=(-2664)) p105817x0_1 p105817x1_3
private theorem r105817 : Mixed 105817 105818 := rect_one (certify (K:=126) (blocks:=73) (s:=(-389)) (t:=6060) (by decide +kernel) s105817x0_1 p105817x0_3 (by decide +kernel))
private theorem g105817 : Mixed 105818 105829 := from_sparse (skip_interval (n:=11) (w:=0x10c202018802e020e8100602) (by decide +kernel))
private theorem s105829x0_1 : Sum (candidate 105829) 1 126 (-366) := checked (by decide +kernel)
private theorem p105829x0_1 : Sum (page 105829) 0 32 8708 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105829x1_2 : Sum (page 105829) 32 32 (-6998) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105829x2_3 : Sum (page 105829) 64 9 4327 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105829x1_3 : Sum (page 105829) 32 41 (-2671) := join (a:=32) (n:=32) (m:=9) (z:=(-6998)) (w:=4327) p105829x1_2 p105829x2_3
private theorem p105829x0_3 : Sum (page 105829) 0 73 6037 := join (a:=0) (n:=32) (m:=41) (z:=8708) (w:=(-2671)) p105829x0_1 p105829x1_3
private theorem r105829 : Mixed 105829 105830 := rect_one (certify (K:=126) (blocks:=73) (s:=(-366)) (t:=6037) (by decide +kernel) s105829x0_1 p105829x0_3 (by decide +kernel))
private theorem g105829 : Mixed 105830 105863 := from_sparse (skip_interval (n:=33) (w:=0x2018101a0212a000602058112e02048200e020281006021a840da02018100a02038201202) (by decide +kernel))
private theorem s105863x0_1 : Sum (candidate 105863) 1 126 (-300) := checked (by decide +kernel)
private theorem p105863x0_1 : Sum (page 105863) 0 32 8698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105863x1_2 : Sum (page 105863) 32 32 (-7062) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105863x2_3 : Sum (page 105863) 64 9 4335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105863x1_3 : Sum (page 105863) 32 41 (-2727) := join (a:=32) (n:=32) (m:=9) (z:=(-7062)) (w:=4335) p105863x1_2 p105863x2_3
private theorem p105863x0_3 : Sum (page 105863) 0 73 5971 := join (a:=0) (n:=32) (m:=41) (z:=8698) (w:=(-2727)) p105863x0_1 p105863x1_3
private theorem r105863 : Mixed 105863 105864 := rect_one (certify (K:=126) (blocks:=73) (s:=(-300)) (t:=5971) (by decide +kernel) s105863x0_1 p105863x0_3 (by decide +kernel))
private theorem g105863 : Mixed 105864 105871 := from_sparse (skip_interval (n:=7) (w:=0x82e04288080a08) (by decide +kernel))
private theorem s105871x0_1 : Sum (candidate 105871) 1 126 (-328) := checked (by decide +kernel)
private theorem p105871x0_1 : Sum (page 105871) 0 32 8718 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105871x1_2 : Sum (page 105871) 32 32 (-7064) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105871x2_3 : Sum (page 105871) 64 9 4345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105871x1_3 : Sum (page 105871) 32 41 (-2719) := join (a:=32) (n:=32) (m:=9) (z:=(-7064)) (w:=4345) p105871x1_2 p105871x2_3
private theorem p105871x0_3 : Sum (page 105871) 0 73 5999 := join (a:=0) (n:=32) (m:=41) (z:=8718) (w:=(-2719)) p105871x0_1 p105871x1_3
private theorem r105871 : Mixed 105871 105872 := rect_one (certify (K:=126) (blocks:=73) (s:=(-328)) (t:=5999) (by decide +kernel) s105871x0_1 p105871x0_3 (by decide +kernel))
private theorem g105871 : Mixed 105872 105883 := from_sparse (skip_interval (n:=11) (w:=0x8e20801809de043e8080610) (by decide +kernel))
private theorem s105883x0_1 : Sum (candidate 105883) 1 126 (-316) := checked (by decide +kernel)
private theorem p105883x0_1 : Sum (page 105883) 0 32 8725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105883x1_2 : Sum (page 105883) 32 32 (-7079) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105883x2_3 : Sum (page 105883) 64 9 4341 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105883x1_3 : Sum (page 105883) 32 41 (-2738) := join (a:=32) (n:=32) (m:=9) (z:=(-7079)) (w:=4341) p105883x1_2 p105883x2_3
private theorem p105883x0_3 : Sum (page 105883) 0 73 5987 := join (a:=0) (n:=32) (m:=41) (z:=8725) (w:=(-2738)) p105883x0_1 p105883x1_3
private theorem r105883 : Mixed 105883 105884 := rect_one (certify (K:=126) (blocks:=73) (s:=(-316)) (t:=5987) (by decide +kernel) s105883x0_1 p105883x0_3 (by decide +kernel))
private theorem g105883 : Mixed 105884 105899 := from_sparse (skip_interval (n:=15) (w:=0x80608028082204018086220098081204) (by decide +kernel))
private theorem s105899x0_1 : Sum (candidate 105899) 1 128 (-234) := checked (by decide +kernel)
private theorem p105899x0_1 : Sum (page 105899) 0 32 8682 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105899x1_2 : Sum (page 105899) 32 32 (-7049) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105899x2_3 : Sum (page 105899) 64 8 3210 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105899x1_3 : Sum (page 105899) 32 40 (-3839) := join (a:=32) (n:=32) (m:=8) (z:=(-7049)) (w:=3210) p105899x1_2 p105899x2_3
private theorem p105899x0_3 : Sum (page 105899) 0 72 4843 := join (a:=0) (n:=32) (m:=40) (z:=8682) (w:=(-3839)) p105899x0_1 p105899x1_3
private theorem r105899 : Mixed 105899 105900 := rect_one (certify (K:=128) (blocks:=72) (s:=(-234)) (t:=4843) (by decide +kernel) s105899x0_1 p105899x0_3 (by decide +kernel))
private theorem g105899 : Mixed 105900 105907 := from_sparse (skip_interval (n:=7) (w:=0x80a10048091204) (by decide +kernel))
private theorem s105907x0_1 : Sum (candidate 105907) 1 128 (-224) := checked (by decide +kernel)
private theorem p105907x0_1 : Sum (page 105907) 0 32 8681 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105907x1_2 : Sum (page 105907) 32 32 (-7057) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105907x2_3 : Sum (page 105907) 64 8 3209 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105907x1_3 : Sum (page 105907) 32 40 (-3848) := join (a:=32) (n:=32) (m:=8) (z:=(-7057)) (w:=3209) p105907x1_2 p105907x2_3
private theorem p105907x0_3 : Sum (page 105907) 0 72 4833 := join (a:=0) (n:=32) (m:=40) (z:=8681) (w:=(-3848)) p105907x0_1 p105907x1_3
private theorem r105907 : Mixed 105907 105908 := rect_one (certify (K:=128) (blocks:=72) (s:=(-224)) (t:=4833) (by decide +kernel) s105907x0_1 p105907x0_3 (by decide +kernel))
private theorem g105907 : Mixed 105908 105913 := from_sparse (skip_interval (n:=5) (w:=0x8068080604) (by decide +kernel))
private theorem s105913x0_1 : Sum (candidate 105913) 1 128 (-207) := checked (by decide +kernel)
private theorem p105913x0_1 : Sum (page 105913) 0 32 8675 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105913x1_2 : Sum (page 105913) 32 32 (-7065) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105913x2_3 : Sum (page 105913) 64 8 3206 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105913x1_3 : Sum (page 105913) 32 40 (-3859) := join (a:=32) (n:=32) (m:=8) (z:=(-7065)) (w:=3206) p105913x1_2 p105913x2_3
private theorem p105913x0_3 : Sum (page 105913) 0 72 4816 := join (a:=0) (n:=32) (m:=40) (z:=8675) (w:=(-3859)) p105913x0_1 p105913x1_3
private theorem r105913 : Mixed 105913 105914 := rect_one (certify (K:=128) (blocks:=72) (s:=(-207)) (t:=4816) (by decide +kernel) s105913x0_1 p105913x0_3 (by decide +kernel))
private theorem g105913 : Mixed 105914 105929 := from_sparse (skip_interval (n:=15) (w:=0x2006020c81092020d9001602038100602) (by decide +kernel))
private theorem s105929x0_1 : Sum (candidate 105929) 1 128 (-219) := checked (by decide +kernel)
private theorem p105929x0_1 : Sum (page 105929) 0 32 8671 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105929x1_2 : Sum (page 105929) 32 32 (-7055) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105929x2_3 : Sum (page 105929) 64 8 3212 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105929x1_3 : Sum (page 105929) 32 40 (-3843) := join (a:=32) (n:=32) (m:=8) (z:=(-7055)) (w:=3212) p105929x1_2 p105929x2_3
private theorem p105929x0_3 : Sum (page 105929) 0 72 4828 := join (a:=0) (n:=32) (m:=40) (z:=8671) (w:=(-3843)) p105929x0_1 p105929x1_3
private theorem r105929 : Mixed 105929 105930 := rect_one (certify (K:=128) (blocks:=72) (s:=(-219)) (t:=4828) (by decide +kernel) s105929x0_1 p105929x0_3 (by decide +kernel))
private theorem g105929 : Mixed 105930 105943 := from_sparse (skip_interval (n:=13) (w:=0x2058101202068400a02018100e02) (by decide +kernel))
private theorem s105943x0_1 : Sum (candidate 105943) 1 128 (-217) := checked (by decide +kernel)
private theorem p105943x0_1 : Sum (page 105943) 0 32 8628 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105943x1_2 : Sum (page 105943) 32 32 (-7007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105943x2_3 : Sum (page 105943) 64 8 3205 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105943x1_3 : Sum (page 105943) 32 40 (-3802) := join (a:=32) (n:=32) (m:=8) (z:=(-7007)) (w:=3205) p105943x1_2 p105943x2_3
private theorem p105943x0_3 : Sum (page 105943) 0 72 4826 := join (a:=0) (n:=32) (m:=40) (z:=8628) (w:=(-3802)) p105943x0_1 p105943x1_3
private theorem r105943 : Mixed 105943 105944 := rect_one (certify (K:=128) (blocks:=72) (s:=(-217)) (t:=4826) (by decide +kernel) s105943x0_1 p105943x0_3 (by decide +kernel))
private theorem g105943 : Mixed 105944 105953 := from_sparse (skip_interval (n:=9) (w:=0x2001808ca041a8080608) (by decide +kernel))
private theorem s105953x0_1 : Sum (candidate 105953) 1 128 (-248) := checked (by decide +kernel)
private theorem p105953x0_1 : Sum (page 105953) 0 32 8653 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105953x1_2 : Sum (page 105953) 32 32 (-7007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105953x2_3 : Sum (page 105953) 64 8 3211 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105953x1_3 : Sum (page 105953) 32 40 (-3796) := join (a:=32) (n:=32) (m:=8) (z:=(-7007)) (w:=3211) p105953x1_2 p105953x2_3
private theorem p105953x0_3 : Sum (page 105953) 0 72 4857 := join (a:=0) (n:=32) (m:=40) (z:=8653) (w:=(-3796)) p105953x0_1 p105953x1_3
private theorem r105953 : Mixed 105953 105954 := rect_one (certify (K:=128) (blocks:=72) (s:=(-248)) (t:=4857) (by decide +kernel) s105953x0_1 p105953x0_3 (by decide +kernel))
private theorem g105953 : Mixed 105954 105967 := from_sparse (skip_interval (n:=13) (w:=0x2028100602088200e02048100a02) (by decide +kernel))
private theorem s105967x0_1 : Sum (candidate 105967) 1 127 (-301) := checked (by decide +kernel)
private theorem p105967x0_1 : Sum (page 105967) 0 32 8660 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105967x1_2 : Sum (page 105967) 32 32 (-7007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105967x2_3 : Sum (page 105967) 64 8 3221 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105967x1_3 : Sum (page 105967) 32 40 (-3786) := join (a:=32) (n:=32) (m:=8) (z:=(-7007)) (w:=3221) p105967x1_2 p105967x2_3
private theorem p105967x0_3 : Sum (page 105967) 0 72 4874 := join (a:=0) (n:=32) (m:=40) (z:=8660) (w:=(-3786)) p105967x0_1 p105967x1_3
private theorem r105967 : Mixed 105967 105968 := rect_one (certify (K:=127) (blocks:=72) (s:=(-301)) (t:=4874) (by decide +kernel) s105967x0_1 p105967x0_3 (by decide +kernel))
private theorem g105967 : Mixed 105968 105971 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s105971x0_1 : Sum (candidate 105971) 1 127 (-311) := checked (by decide +kernel)
private theorem p105971x0_1 : Sum (page 105971) 0 32 8676 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105971x1_2 : Sum (page 105971) 32 32 (-7020) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105971x2_3 : Sum (page 105971) 64 8 3228 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105971x1_3 : Sum (page 105971) 32 40 (-3792) := join (a:=32) (n:=32) (m:=8) (z:=(-7020)) (w:=3228) p105971x1_2 p105971x2_3
private theorem p105971x0_3 : Sum (page 105971) 0 72 4884 := join (a:=0) (n:=32) (m:=40) (z:=8676) (w:=(-3792)) p105971x0_1 p105971x1_3
private theorem r105971 : Mixed 105971 105972 := rect_one (certify (K:=127) (blocks:=72) (s:=(-311)) (t:=4884) (by decide +kernel) s105971x0_1 p105971x0_3 (by decide +kernel))
private theorem g105971 : Mixed 105972 105977 := from_sparse (skip_interval (n:=5) (w:=0x80d8080e04) (by decide +kernel))
private theorem s105977x0_1 : Sum (candidate 105977) 1 127 (-294) := checked (by decide +kernel)
private theorem p105977x0_1 : Sum (page 105977) 0 32 8625 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105977x1_2 : Sum (page 105977) 32 32 (-6994) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105977x2_3 : Sum (page 105977) 64 8 3236 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105977x1_3 : Sum (page 105977) 32 40 (-3758) := join (a:=32) (n:=32) (m:=8) (z:=(-6994)) (w:=3236) p105977x1_2 p105977x2_3
private theorem p105977x0_3 : Sum (page 105977) 0 72 4867 := join (a:=0) (n:=32) (m:=40) (z:=8625) (w:=(-3758)) p105977x0_1 p105977x1_3
private theorem r105977 : Mixed 105977 105978 := rect_one (certify (K:=127) (blocks:=72) (s:=(-294)) (t:=4867) (by decide +kernel) s105977x0_1 p105977x0_3 (by decide +kernel))
private theorem g105977 : Mixed 105978 105983 := from_sparse (skip_interval (n:=5) (w:=0x2018110602) (by decide +kernel))
private theorem s105983x0_1 : Sum (candidate 105983) 1 127 (-303) := checked (by decide +kernel)
private theorem p105983x0_1 : Sum (page 105983) 0 32 8640 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105983x1_2 : Sum (page 105983) 32 32 (-6996) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105983x2_3 : Sum (page 105983) 64 8 3232 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105983x1_3 : Sum (page 105983) 32 40 (-3764) := join (a:=32) (n:=32) (m:=8) (z:=(-6996)) (w:=3232) p105983x1_2 p105983x2_3
private theorem p105983x0_3 : Sum (page 105983) 0 72 4876 := join (a:=0) (n:=32) (m:=40) (z:=8640) (w:=(-3764)) p105983x0_1 p105983x1_3
private theorem r105983 : Mixed 105983 105984 := rect_one (certify (K:=127) (blocks:=72) (s:=(-303)) (t:=4876) (by decide +kernel) s105983x0_1 p105983x0_3 (by decide +kernel))
private theorem g105983 : Mixed 105984 105997 := from_sparse (skip_interval (n:=13) (w:=0x4028081208298081a04018080acf) (by decide +kernel))
private theorem s105997x0_1 : Sum (candidate 105997) 1 127 (-315) := checked (by decide +kernel)
private theorem p105997x0_1 : Sum (page 105997) 0 32 8663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105997x1_2 : Sum (page 105997) 32 32 (-6996) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105997x2_3 : Sum (page 105997) 64 8 3221 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p105997x1_3 : Sum (page 105997) 32 40 (-3775) := join (a:=32) (n:=32) (m:=8) (z:=(-6996)) (w:=3221) p105997x1_2 p105997x2_3
private theorem p105997x0_3 : Sum (page 105997) 0 72 4888 := join (a:=0) (n:=32) (m:=40) (z:=8663) (w:=(-3775)) p105997x0_1 p105997x1_3
private theorem r105997 : Mixed 105997 105998 := rect_one (certify (K:=127) (blocks:=72) (s:=(-315)) (t:=4888) (by decide +kernel) s105997x0_1 p105997x0_3 (by decide +kernel))
private theorem g105997 : Mixed 105998 106013 := from_sparse (skip_interval (n:=15) (w:=0x101202718201602018108e02038400602) (by decide +kernel))
private theorem s106013x0_1 : Sum (candidate 106013) 1 127 (-298) := checked (by decide +kernel)
private theorem p106013x0_1 : Sum (page 106013) 0 32 8687 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106013x1_2 : Sum (page 106013) 32 32 (-7014) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106013x2_3 : Sum (page 106013) 64 8 3198 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106013x1_3 : Sum (page 106013) 32 40 (-3816) := join (a:=32) (n:=32) (m:=8) (z:=(-7014)) (w:=3198) p106013x1_2 p106013x2_3
private theorem p106013x0_3 : Sum (page 106013) 0 72 4871 := join (a:=0) (n:=32) (m:=40) (z:=8687) (w:=(-3816)) p106013x0_1 p106013x1_3
private theorem r106013 : Mixed 106013 106014 := rect_one (certify (K:=127) (blocks:=72) (s:=(-298)) (t:=4871) (by decide +kernel) s106013x0_1 p106013x0_3 (by decide +kernel))
private theorem g106013 : Mixed 106014 106019 := from_sparse (skip_interval (n:=5) (w:=0x2018800a02) (by decide +kernel))
private theorem s106019x0_1 : Sum (candidate 106019) 1 127 (-292) := checked (by decide +kernel)
private theorem p106019x0_1 : Sum (page 106019) 0 32 8678 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106019x1_2 : Sum (page 106019) 32 32 (-7006) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106019x2_3 : Sum (page 106019) 64 8 3193 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106019x1_3 : Sum (page 106019) 32 40 (-3813) := join (a:=32) (n:=32) (m:=8) (z:=(-7006)) (w:=3193) p106019x1_2 p106019x2_3
private theorem p106019x0_3 : Sum (page 106019) 0 72 4865 := join (a:=0) (n:=32) (m:=40) (z:=8678) (w:=(-3813)) p106019x0_1 p106019x1_3
private theorem r106019 : Mixed 106019 106020 := rect_one (certify (K:=127) (blocks:=72) (s:=(-292)) (t:=4865) (by decide +kernel) s106019x0_1 p106019x0_3 (by decide +kernel))
private theorem g106019 : Mixed 106020 106031 := from_sparse (skip_interval (n:=11) (w:=0x8a20472808320801808c204) (by decide +kernel))
private theorem s106031x0_1 : Sum (candidate 106031) 1 127 (-278) := checked (by decide +kernel)
private theorem p106031x0_1 : Sum (page 106031) 0 32 8689 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106031x1_2 : Sum (page 106031) 32 32 (-7035) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106031x2_3 : Sum (page 106031) 64 8 3197 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106031x1_3 : Sum (page 106031) 32 40 (-3838) := join (a:=32) (n:=32) (m:=8) (z:=(-7035)) (w:=3197) p106031x1_2 p106031x2_3
private theorem p106031x0_3 : Sum (page 106031) 0 72 4851 := join (a:=0) (n:=32) (m:=40) (z:=8689) (w:=(-3838)) p106031x0_1 p106031x1_3
private theorem r106031 : Mixed 106031 106032 := rect_one (certify (K:=127) (blocks:=72) (s:=(-278)) (t:=4851) (by decide +kernel) s106031x0_1 p106031x0_3 (by decide +kernel))
private theorem g106031 : Mixed 106032 106033 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s106033x0_1 : Sum (candidate 106033) 1 127 (-289) := checked (by decide +kernel)
private theorem p106033x0_1 : Sum (page 106033) 0 32 8697 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106033x1_2 : Sum (page 106033) 32 32 (-7031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106033x2_3 : Sum (page 106033) 64 8 3196 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106033x1_3 : Sum (page 106033) 32 40 (-3835) := join (a:=32) (n:=32) (m:=8) (z:=(-7031)) (w:=3196) p106033x1_2 p106033x2_3
private theorem p106033x0_3 : Sum (page 106033) 0 72 4862 := join (a:=0) (n:=32) (m:=40) (z:=8697) (w:=(-3835)) p106033x0_1 p106033x1_3
private theorem r106033 : Mixed 106033 106034 := rect_one (certify (K:=127) (blocks:=72) (s:=(-289)) (t:=4862) (by decide +kernel) s106033x0_1 p106033x0_3 (by decide +kernel))
private theorem g106033 : Mixed 106034 106087 := from_sparse (skip_interval (n:=53) (w:=0x2028103602158804a02018103202058200602248101a02048424202218100602038200a02018101602569001202028100e02018202602358100602) (by decide +kernel))
private theorem s106087x0_1 : Sum (candidate 106087) 1 127 (-345) := checked (by decide +kernel)
private theorem p106087x0_1 : Sum (page 106087) 0 32 8676 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106087x1_2 : Sum (page 106087) 32 32 (-6939) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106087x2_3 : Sum (page 106087) 64 8 3181 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106087x1_3 : Sum (page 106087) 32 40 (-3758) := join (a:=32) (n:=32) (m:=8) (z:=(-6939)) (w:=3181) p106087x1_2 p106087x2_3
private theorem p106087x0_3 : Sum (page 106087) 0 72 4918 := join (a:=0) (n:=32) (m:=40) (z:=8676) (w:=(-3758)) p106087x0_1 p106087x1_3
private theorem r106087 : Mixed 106087 106088 := rect_one (certify (K:=127) (blocks:=72) (s:=(-345)) (t:=4918) (by decide +kernel) s106087x0_1 p106087x0_3 (by decide +kernel))
private theorem g106087 : Mixed 106088 106103 := from_sparse (skip_interval (n:=15) (w:=0x81204038082210018081a048a8080608) (by decide +kernel))
private theorem s106103x0_1 : Sum (candidate 106103) 1 127 (-354) := checked (by decide +kernel)
private theorem p106103x0_1 : Sum (page 106103) 0 32 8687 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106103x1_2 : Sum (page 106103) 32 32 (-6937) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106103x2_3 : Sum (page 106103) 64 8 3177 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106103x1_3 : Sum (page 106103) 32 40 (-3760) := join (a:=32) (n:=32) (m:=8) (z:=(-6937)) (w:=3177) p106103x1_2 p106103x2_3
private theorem p106103x0_3 : Sum (page 106103) 0 72 4927 := join (a:=0) (n:=32) (m:=40) (z:=8687) (w:=(-3760)) p106103x0_1 p106103x1_3
private theorem r106103 : Mixed 106103 106104 := rect_one (certify (K:=127) (blocks:=72) (s:=(-354)) (t:=4927) (by decide +kernel) s106103x0_1 p106103x0_3 (by decide +kernel))
private theorem g106103 : Mixed 106104 106109 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s106109x0_1 : Sum (candidate 106109) 1 127 (-370) := checked (by decide +kernel)
private theorem p106109x0_1 : Sum (page 106109) 0 32 8705 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106109x1_2 : Sum (page 106109) 32 32 (-6935) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106109x2_3 : Sum (page 106109) 64 8 3173 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106109x1_3 : Sum (page 106109) 32 40 (-3762) := join (a:=32) (n:=32) (m:=8) (z:=(-6935)) (w:=3173) p106109x1_2 p106109x2_3
private theorem p106109x0_3 : Sum (page 106109) 0 72 4943 := join (a:=0) (n:=32) (m:=40) (z:=8705) (w:=(-3762)) p106109x0_1 p106109x1_3
private theorem r106109 : Mixed 106109 106110 := rect_one (certify (K:=127) (blocks:=72) (s:=(-370)) (t:=4943) (by decide +kernel) s106109x0_1 p106109x0_3 (by decide +kernel))
private theorem g106109 : Mixed 106110 106121 := from_sparse (skip_interval (n:=11) (w:=0x2012023c8100a0201a003a02) (by decide +kernel))
private theorem s106121x0_1 : Sum (candidate 106121) 1 127 (-374) := checked (by decide +kernel)
private theorem p106121x0_1 : Sum (page 106121) 0 32 8684 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106121x1_2 : Sum (page 106121) 32 32 (-6915) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106121x2_3 : Sum (page 106121) 64 8 3178 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106121x1_3 : Sum (page 106121) 32 40 (-3737) := join (a:=32) (n:=32) (m:=8) (z:=(-6915)) (w:=3178) p106121x1_2 p106121x2_3
private theorem p106121x0_3 : Sum (page 106121) 0 72 4947 := join (a:=0) (n:=32) (m:=40) (z:=8684) (w:=(-3737)) p106121x0_1 p106121x1_3
private theorem r106121 : Mixed 106121 106122 := rect_one (certify (K:=127) (blocks:=72) (s:=(-374)) (t:=4947) (by decide +kernel) s106121x0_1 p106121x0_3 (by decide +kernel))
private theorem g106121 : Mixed 106122 106123 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem h0_1 : Mixed 105517 105518 := r105517
private theorem h1_2 : Mixed 105518 105527 := g105517
private theorem h2_3 : Mixed 105527 105528 := r105527
private theorem h1_3 : Mixed 105518 105528 := mixed_join (b:=105527) h1_2 h2_3
private theorem h0_3 : Mixed 105517 105528 := mixed_join (b:=105518) h0_1 h1_3
private theorem h3_4 : Mixed 105528 105529 := g105527
private theorem h4_5 : Mixed 105529 105530 := r105529
private theorem h5_6 : Mixed 105530 105533 := g105529
private theorem h4_6 : Mixed 105529 105533 := mixed_join (b:=105530) h4_5 h5_6
private theorem h3_6 : Mixed 105528 105533 := mixed_join (b:=105529) h3_4 h4_6
private theorem h0_6 : Mixed 105517 105533 := mixed_join (b:=105528) h0_3 h3_6
private theorem h6_7 : Mixed 105533 105534 := r105533
private theorem h7_8 : Mixed 105534 105541 := g105533
private theorem h8_9 : Mixed 105541 105542 := r105541
private theorem h7_9 : Mixed 105534 105542 := mixed_join (b:=105541) h7_8 h8_9
private theorem h6_9 : Mixed 105533 105542 := mixed_join (b:=105534) h6_7 h7_9
private theorem h9_10 : Mixed 105542 105557 := g105541
private theorem h10_11 : Mixed 105557 105558 := r105557
private theorem h11_12 : Mixed 105558 105563 := g105557
private theorem h10_12 : Mixed 105557 105563 := mixed_join (b:=105558) h10_11 h11_12
private theorem h9_12 : Mixed 105542 105563 := mixed_join (b:=105557) h9_10 h10_12
private theorem h6_12 : Mixed 105533 105563 := mixed_join (b:=105542) h6_9 h9_12
private theorem h0_12 : Mixed 105517 105563 := mixed_join (b:=105533) h0_6 h6_12
private theorem h12_13 : Mixed 105563 105564 := r105563
private theorem h13_14 : Mixed 105564 105601 := g105563
private theorem h14_15 : Mixed 105601 105602 := r105601
private theorem h13_15 : Mixed 105564 105602 := mixed_join (b:=105601) h13_14 h14_15
private theorem h12_15 : Mixed 105563 105602 := mixed_join (b:=105564) h12_13 h13_15
private theorem h15_16 : Mixed 105602 105607 := g105601
private theorem h16_17 : Mixed 105607 105608 := r105607
private theorem h17_18 : Mixed 105608 105613 := g105607
private theorem h16_18 : Mixed 105607 105613 := mixed_join (b:=105608) h16_17 h17_18
private theorem h15_18 : Mixed 105602 105613 := mixed_join (b:=105607) h15_16 h16_18
private theorem h12_18 : Mixed 105563 105613 := mixed_join (b:=105602) h12_15 h15_18
private theorem h18_19 : Mixed 105613 105614 := r105613
private theorem h19_20 : Mixed 105614 105619 := g105613
private theorem h20_21 : Mixed 105619 105620 := r105619
private theorem h19_21 : Mixed 105614 105620 := mixed_join (b:=105619) h19_20 h20_21
private theorem h18_21 : Mixed 105613 105620 := mixed_join (b:=105614) h18_19 h19_21
private theorem h21_22 : Mixed 105620 105649 := g105619
private theorem h22_23 : Mixed 105649 105650 := r105649
private theorem h23_24 : Mixed 105650 105653 := g105649
private theorem h22_24 : Mixed 105649 105653 := mixed_join (b:=105650) h22_23 h23_24
private theorem h21_24 : Mixed 105620 105653 := mixed_join (b:=105649) h21_22 h22_24
private theorem h18_24 : Mixed 105613 105653 := mixed_join (b:=105620) h18_21 h21_24
private theorem h12_24 : Mixed 105563 105653 := mixed_join (b:=105613) h12_18 h18_24
private theorem h0_24 : Mixed 105517 105653 := mixed_join (b:=105563) h0_12 h12_24
private theorem h24_25 : Mixed 105653 105654 := r105653
private theorem h25_26 : Mixed 105654 105667 := g105653
private theorem h26_27 : Mixed 105667 105668 := r105667
private theorem h25_27 : Mixed 105654 105668 := mixed_join (b:=105667) h25_26 h26_27
private theorem h24_27 : Mixed 105653 105668 := mixed_join (b:=105654) h24_25 h25_27
private theorem h27_28 : Mixed 105668 105673 := g105667
private theorem h28_29 : Mixed 105673 105674 := r105673
private theorem h29_30 : Mixed 105674 105683 := g105673
private theorem h28_30 : Mixed 105673 105683 := mixed_join (b:=105674) h28_29 h29_30
private theorem h27_30 : Mixed 105668 105683 := mixed_join (b:=105673) h27_28 h28_30
private theorem h24_30 : Mixed 105653 105683 := mixed_join (b:=105668) h24_27 h27_30
private theorem h30_31 : Mixed 105683 105684 := r105683
private theorem h31_32 : Mixed 105684 105691 := g105683
private theorem h32_33 : Mixed 105691 105692 := r105691
private theorem h31_33 : Mixed 105684 105692 := mixed_join (b:=105691) h31_32 h32_33
private theorem h30_33 : Mixed 105683 105692 := mixed_join (b:=105684) h30_31 h31_33
private theorem h33_34 : Mixed 105692 105701 := g105691
private theorem h34_35 : Mixed 105701 105702 := r105701
private theorem h35_36 : Mixed 105702 105727 := g105701
private theorem h34_36 : Mixed 105701 105727 := mixed_join (b:=105702) h34_35 h35_36
private theorem h33_36 : Mixed 105692 105727 := mixed_join (b:=105701) h33_34 h34_36
private theorem h30_36 : Mixed 105683 105727 := mixed_join (b:=105692) h30_33 h33_36
private theorem h24_36 : Mixed 105653 105727 := mixed_join (b:=105683) h24_30 h30_36
private theorem h36_37 : Mixed 105727 105728 := r105727
private theorem h37_38 : Mixed 105728 105733 := g105727
private theorem h38_39 : Mixed 105733 105734 := r105733
private theorem h37_39 : Mixed 105728 105734 := mixed_join (b:=105733) h37_38 h38_39
private theorem h36_39 : Mixed 105727 105734 := mixed_join (b:=105728) h36_37 h37_39
private theorem h39_40 : Mixed 105734 105751 := g105733
private theorem h40_41 : Mixed 105751 105752 := r105751
private theorem h41_42 : Mixed 105752 105761 := g105751
private theorem h40_42 : Mixed 105751 105761 := mixed_join (b:=105752) h40_41 h41_42
private theorem h39_42 : Mixed 105734 105761 := mixed_join (b:=105751) h39_40 h40_42
private theorem h36_42 : Mixed 105727 105761 := mixed_join (b:=105734) h36_39 h39_42
private theorem h42_43 : Mixed 105761 105762 := r105761
private theorem h43_44 : Mixed 105762 105767 := g105761
private theorem h44_45 : Mixed 105767 105768 := r105767
private theorem h43_45 : Mixed 105762 105768 := mixed_join (b:=105767) h43_44 h44_45
private theorem h42_45 : Mixed 105761 105768 := mixed_join (b:=105762) h42_43 h43_45
private theorem h45_46 : Mixed 105768 105769 := g105767
private theorem h46_47 : Mixed 105769 105770 := r105769
private theorem h47_48 : Mixed 105770 105817 := g105769
private theorem h46_48 : Mixed 105769 105817 := mixed_join (b:=105770) h46_47 h47_48
private theorem h45_48 : Mixed 105768 105817 := mixed_join (b:=105769) h45_46 h46_48
private theorem h42_48 : Mixed 105761 105817 := mixed_join (b:=105768) h42_45 h45_48
private theorem h36_48 : Mixed 105727 105817 := mixed_join (b:=105761) h36_42 h42_48
private theorem h24_48 : Mixed 105653 105817 := mixed_join (b:=105727) h24_36 h36_48
private theorem h0_48 : Mixed 105517 105817 := mixed_join (b:=105653) h0_24 h24_48
private theorem h48_49 : Mixed 105817 105818 := r105817
private theorem h49_50 : Mixed 105818 105829 := g105817
private theorem h50_51 : Mixed 105829 105830 := r105829
private theorem h49_51 : Mixed 105818 105830 := mixed_join (b:=105829) h49_50 h50_51
private theorem h48_51 : Mixed 105817 105830 := mixed_join (b:=105818) h48_49 h49_51
private theorem h51_52 : Mixed 105830 105863 := g105829
private theorem h52_53 : Mixed 105863 105864 := r105863
private theorem h53_54 : Mixed 105864 105871 := g105863
private theorem h52_54 : Mixed 105863 105871 := mixed_join (b:=105864) h52_53 h53_54
private theorem h51_54 : Mixed 105830 105871 := mixed_join (b:=105863) h51_52 h52_54
private theorem h48_54 : Mixed 105817 105871 := mixed_join (b:=105830) h48_51 h51_54
private theorem h54_55 : Mixed 105871 105872 := r105871
private theorem h55_56 : Mixed 105872 105883 := g105871
private theorem h56_57 : Mixed 105883 105884 := r105883
private theorem h55_57 : Mixed 105872 105884 := mixed_join (b:=105883) h55_56 h56_57
private theorem h54_57 : Mixed 105871 105884 := mixed_join (b:=105872) h54_55 h55_57
private theorem h57_58 : Mixed 105884 105899 := g105883
private theorem h58_59 : Mixed 105899 105900 := r105899
private theorem h59_60 : Mixed 105900 105907 := g105899
private theorem h58_60 : Mixed 105899 105907 := mixed_join (b:=105900) h58_59 h59_60
private theorem h57_60 : Mixed 105884 105907 := mixed_join (b:=105899) h57_58 h58_60
private theorem h54_60 : Mixed 105871 105907 := mixed_join (b:=105884) h54_57 h57_60
private theorem h48_60 : Mixed 105817 105907 := mixed_join (b:=105871) h48_54 h54_60
private theorem h60_61 : Mixed 105907 105908 := r105907
private theorem h61_62 : Mixed 105908 105913 := g105907
private theorem h62_63 : Mixed 105913 105914 := r105913
private theorem h61_63 : Mixed 105908 105914 := mixed_join (b:=105913) h61_62 h62_63
private theorem h60_63 : Mixed 105907 105914 := mixed_join (b:=105908) h60_61 h61_63
private theorem h63_64 : Mixed 105914 105929 := g105913
private theorem h64_65 : Mixed 105929 105930 := r105929
private theorem h65_66 : Mixed 105930 105943 := g105929
private theorem h64_66 : Mixed 105929 105943 := mixed_join (b:=105930) h64_65 h65_66
private theorem h63_66 : Mixed 105914 105943 := mixed_join (b:=105929) h63_64 h64_66
private theorem h60_66 : Mixed 105907 105943 := mixed_join (b:=105914) h60_63 h63_66
private theorem h66_67 : Mixed 105943 105944 := r105943
private theorem h67_68 : Mixed 105944 105953 := g105943
private theorem h68_69 : Mixed 105953 105954 := r105953
private theorem h67_69 : Mixed 105944 105954 := mixed_join (b:=105953) h67_68 h68_69
private theorem h66_69 : Mixed 105943 105954 := mixed_join (b:=105944) h66_67 h67_69
private theorem h69_70 : Mixed 105954 105967 := g105953
private theorem h70_71 : Mixed 105967 105968 := r105967
private theorem h71_72 : Mixed 105968 105971 := g105967
private theorem h70_72 : Mixed 105967 105971 := mixed_join (b:=105968) h70_71 h71_72
private theorem h69_72 : Mixed 105954 105971 := mixed_join (b:=105967) h69_70 h70_72
private theorem h66_72 : Mixed 105943 105971 := mixed_join (b:=105954) h66_69 h69_72
private theorem h60_72 : Mixed 105907 105971 := mixed_join (b:=105943) h60_66 h66_72
private theorem h48_72 : Mixed 105817 105971 := mixed_join (b:=105907) h48_60 h60_72
private theorem h72_73 : Mixed 105971 105972 := r105971
private theorem h73_74 : Mixed 105972 105977 := g105971
private theorem h74_75 : Mixed 105977 105978 := r105977
private theorem h73_75 : Mixed 105972 105978 := mixed_join (b:=105977) h73_74 h74_75
private theorem h72_75 : Mixed 105971 105978 := mixed_join (b:=105972) h72_73 h73_75
private theorem h75_76 : Mixed 105978 105983 := g105977
private theorem h76_77 : Mixed 105983 105984 := r105983
private theorem h77_78 : Mixed 105984 105997 := g105983
private theorem h76_78 : Mixed 105983 105997 := mixed_join (b:=105984) h76_77 h77_78
private theorem h75_78 : Mixed 105978 105997 := mixed_join (b:=105983) h75_76 h76_78
private theorem h72_78 : Mixed 105971 105997 := mixed_join (b:=105978) h72_75 h75_78
private theorem h78_79 : Mixed 105997 105998 := r105997
private theorem h79_80 : Mixed 105998 106013 := g105997
private theorem h80_81 : Mixed 106013 106014 := r106013
private theorem h79_81 : Mixed 105998 106014 := mixed_join (b:=106013) h79_80 h80_81
private theorem h78_81 : Mixed 105997 106014 := mixed_join (b:=105998) h78_79 h79_81
private theorem h81_82 : Mixed 106014 106019 := g106013
private theorem h82_83 : Mixed 106019 106020 := r106019
private theorem h83_84 : Mixed 106020 106031 := g106019
private theorem h82_84 : Mixed 106019 106031 := mixed_join (b:=106020) h82_83 h83_84
private theorem h81_84 : Mixed 106014 106031 := mixed_join (b:=106019) h81_82 h82_84
private theorem h78_84 : Mixed 105997 106031 := mixed_join (b:=106014) h78_81 h81_84
private theorem h72_84 : Mixed 105971 106031 := mixed_join (b:=105997) h72_78 h78_84
private theorem h84_85 : Mixed 106031 106032 := r106031
private theorem h85_86 : Mixed 106032 106033 := g106031
private theorem h86_87 : Mixed 106033 106034 := r106033
private theorem h85_87 : Mixed 106032 106034 := mixed_join (b:=106033) h85_86 h86_87
private theorem h84_87 : Mixed 106031 106034 := mixed_join (b:=106032) h84_85 h85_87
private theorem h87_88 : Mixed 106034 106087 := g106033
private theorem h88_89 : Mixed 106087 106088 := r106087
private theorem h89_90 : Mixed 106088 106103 := g106087
private theorem h88_90 : Mixed 106087 106103 := mixed_join (b:=106088) h88_89 h89_90
private theorem h87_90 : Mixed 106034 106103 := mixed_join (b:=106087) h87_88 h88_90
private theorem h84_90 : Mixed 106031 106103 := mixed_join (b:=106034) h84_87 h87_90
private theorem h90_91 : Mixed 106103 106104 := r106103
private theorem h91_92 : Mixed 106104 106109 := g106103
private theorem h92_93 : Mixed 106109 106110 := r106109
private theorem h91_93 : Mixed 106104 106110 := mixed_join (b:=106109) h91_92 h92_93
private theorem h90_93 : Mixed 106103 106110 := mixed_join (b:=106104) h90_91 h91_93
private theorem h93_94 : Mixed 106110 106121 := g106109
private theorem h94_95 : Mixed 106121 106122 := r106121
private theorem h95_96 : Mixed 106122 106123 := g106121
private theorem h94_96 : Mixed 106121 106123 := mixed_join (b:=106122) h94_95 h95_96
private theorem h93_96 : Mixed 106110 106123 := mixed_join (b:=106121) h93_94 h94_96
private theorem h90_96 : Mixed 106103 106123 := mixed_join (b:=106110) h90_93 h93_96
private theorem h84_96 : Mixed 106031 106123 := mixed_join (b:=106103) h84_90 h90_96
private theorem h72_96 : Mixed 105971 106123 := mixed_join (b:=106031) h72_84 h84_96
private theorem h48_96 : Mixed 105817 106123 := mixed_join (b:=105971) h48_72 h72_96
private theorem h0_96 : Mixed 105517 106123 := mixed_join (b:=105817) h0_48 h48_96
public theorem rows : Mixed 105517 106123 := h0_96
end ButheNumeric.Rect.RectGroup212
