module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup086
private theorem s38351x0_1 : Sum (candidate 38351) 1 192 (-1415) := checked (by decide +kernel)
private theorem s38351x1_2 : Sum (candidate 38351) 193 20 246 := checked (by decide +kernel)
private theorem s38351x0_2 : Sum (candidate 38351) 1 212 (-1169) := join (a:=1) (n:=192) (m:=20) (z:=(-1415)) (w:=246) s38351x0_1 s38351x1_2
private theorem p38351x0_1 : Sum (page 38351) 0 32 24028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38351x1_2 : Sum (page 38351) 32 32 (-19353) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38351x0_2 : Sum (page 38351) 0 64 4675 := join (a:=0) (n:=32) (m:=32) (z:=24028) (w:=(-19353)) p38351x0_1 p38351x1_2
private theorem p38351x2_3 : Sum (page 38351) 64 32 (-24654) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38351x3_4 : Sum (page 38351) 96 24 29417 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38351x2_4 : Sum (page 38351) 64 56 4763 := join (a:=64) (n:=32) (m:=24) (z:=(-24654)) (w:=29417) p38351x2_3 p38351x3_4
private theorem p38351x0_4 : Sum (page 38351) 0 120 9438 := join (a:=0) (n:=64) (m:=56) (z:=4675) (w:=4763) p38351x0_2 p38351x2_4
private theorem r38351 : Mixed 38351 38352 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1169)) (t:=9438) (by decide +kernel) s38351x0_2 p38351x0_4 (by decide +kernel))
private theorem g38351 : Mixed 38352 38371 := from_sparse (skip_interval (n:=19) (w:=0x822200d8080a045480806082c808f204018080e10) (by decide +kernel))
private theorem s38371x0_1 : Sum (candidate 38371) 1 192 (-1364) := checked (by decide +kernel)
private theorem s38371x1_2 : Sum (candidate 38371) 193 20 280 := checked (by decide +kernel)
private theorem s38371x0_2 : Sum (candidate 38371) 1 212 (-1084) := join (a:=1) (n:=192) (m:=20) (z:=(-1364)) (w:=280) s38371x0_1 s38371x1_2
private theorem p38371x0_1 : Sum (page 38371) 0 32 23952 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38371x1_2 : Sum (page 38371) 32 32 (-19307) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38371x0_2 : Sum (page 38371) 0 64 4645 := join (a:=0) (n:=32) (m:=32) (z:=23952) (w:=(-19307)) p38371x0_1 p38371x1_2
private theorem p38371x2_3 : Sum (page 38371) 64 32 (-24688) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38371x3_4 : Sum (page 38371) 96 24 29396 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38371x2_4 : Sum (page 38371) 64 56 4708 := join (a:=64) (n:=32) (m:=24) (z:=(-24688)) (w:=29396) p38371x2_3 p38371x3_4
private theorem p38371x0_4 : Sum (page 38371) 0 120 9353 := join (a:=0) (n:=64) (m:=56) (z:=4645) (w:=4708) p38371x0_2 p38371x2_4
private theorem r38371 : Mixed 38371 38372 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1084)) (t:=9353) (by decide +kernel) s38371x0_2 p38371x0_4 (by decide +kernel))
private theorem g38371 : Mixed 38372 38377 := from_sparse (skip_interval (n:=5) (w:=0x83e8080604) (by decide +kernel))
private theorem s38377x0_1 : Sum (candidate 38377) 1 192 (-1342) := checked (by decide +kernel)
private theorem s38377x1_2 : Sum (candidate 38377) 193 20 308 := checked (by decide +kernel)
private theorem s38377x0_2 : Sum (candidate 38377) 1 212 (-1034) := join (a:=1) (n:=192) (m:=20) (z:=(-1342)) (w:=308) s38377x0_1 s38377x1_2
private theorem p38377x0_1 : Sum (page 38377) 0 32 23987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38377x1_2 : Sum (page 38377) 32 32 (-19326) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38377x0_2 : Sum (page 38377) 0 64 4661 := join (a:=0) (n:=32) (m:=32) (z:=23987) (w:=(-19326)) p38377x0_1 p38377x1_2
private theorem p38377x2_3 : Sum (page 38377) 64 32 (-24725) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38377x3_4 : Sum (page 38377) 96 24 29367 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38377x2_4 : Sum (page 38377) 64 56 4642 := join (a:=64) (n:=32) (m:=24) (z:=(-24725)) (w:=29367) p38377x2_3 p38377x3_4
private theorem p38377x0_4 : Sum (page 38377) 0 120 9303 := join (a:=0) (n:=64) (m:=56) (z:=4661) (w:=4642) p38377x0_2 p38377x2_4
private theorem r38377 : Mixed 38377 38378 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1034)) (t:=9303) (by decide +kernel) s38377x0_2 p38377x0_4 (by decide +kernel))
private theorem g38377 : Mixed 38378 38393 := from_sparse (skip_interval (n:=15) (w:=0x200602068102e02048410602038100602) (by decide +kernel))
private theorem s38393x0_1 : Sum (candidate 38393) 1 192 (-1375) := checked (by decide +kernel)
private theorem s38393x1_2 : Sum (candidate 38393) 193 19 273 := checked (by decide +kernel)
private theorem s38393x0_2 : Sum (candidate 38393) 1 211 (-1102) := join (a:=1) (n:=192) (m:=19) (z:=(-1375)) (w:=273) s38393x0_1 s38393x1_2
private theorem p38393x0_1 : Sum (page 38393) 0 32 23993 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38393x1_2 : Sum (page 38393) 32 32 (-19338) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38393x0_2 : Sum (page 38393) 0 64 4655 := join (a:=0) (n:=32) (m:=32) (z:=23993) (w:=(-19338)) p38393x0_1 p38393x1_2
private theorem p38393x2_3 : Sum (page 38393) 64 32 (-24671) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38393x3_4 : Sum (page 38393) 96 24 29348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38393x2_4 : Sum (page 38393) 64 56 4677 := join (a:=64) (n:=32) (m:=24) (z:=(-24671)) (w:=29348) p38393x2_3 p38393x3_4
private theorem p38393x0_4 : Sum (page 38393) 0 120 9332 := join (a:=0) (n:=64) (m:=56) (z:=4655) (w:=4677) p38393x0_2 p38393x2_4
private theorem r38393 : Mixed 38393 38394 := rect_one (certify (K:=211) (blocks:=120) (s:=(-1102)) (t:=9332) (by decide +kernel) s38393x0_2 p38393x0_4 (by decide +kernel))
private theorem g38393 : Mixed 38394 38431 := from_sparse (skip_interval (n:=37) (w:=0x22981006020c8200e020d810ce02148400602358108e020182182020281012020592c2602018100a02) (by decide +kernel))
private theorem s38431x0_1 : Sum (candidate 38431) 1 192 (-1383) := checked (by decide +kernel)
private theorem s38431x1_2 : Sum (candidate 38431) 193 19 279 := checked (by decide +kernel)
private theorem s38431x0_2 : Sum (candidate 38431) 1 211 (-1104) := join (a:=1) (n:=192) (m:=19) (z:=(-1383)) (w:=279) s38431x0_1 s38431x1_2
private theorem p38431x0_1 : Sum (page 38431) 0 32 23946 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38431x1_2 : Sum (page 38431) 32 32 (-19291) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38431x0_2 : Sum (page 38431) 0 64 4655 := join (a:=0) (n:=32) (m:=32) (z:=23946) (w:=(-19291)) p38431x0_1 p38431x1_2
private theorem p38431x2_3 : Sum (page 38431) 64 32 (-24628) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38431x3_4 : Sum (page 38431) 96 24 29307 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38431x2_4 : Sum (page 38431) 64 56 4679 := join (a:=64) (n:=32) (m:=24) (z:=(-24628)) (w:=29307) p38431x2_3 p38431x3_4
private theorem p38431x0_4 : Sum (page 38431) 0 120 9334 := join (a:=0) (n:=64) (m:=56) (z:=4655) (w:=4679) p38431x0_2 p38431x2_4
private theorem r38431 : Mixed 38431 38432 := rect_one (certify (K:=211) (blocks:=120) (s:=(-1104)) (t:=9334) (by decide +kernel) s38431x0_2 p38431x0_4 (by decide +kernel))
private theorem g38431 : Mixed 38432 38447 := from_sparse (skip_interval (n:=15) (w:=0x80604128081a08048080e04028080620) (by decide +kernel))
private theorem s38447x0_1 : Sum (candidate 38447) 1 192 (-1374) := checked (by decide +kernel)
private theorem s38447x1_2 : Sum (candidate 38447) 193 19 253 := checked (by decide +kernel)
private theorem s38447x0_2 : Sum (candidate 38447) 1 211 (-1121) := join (a:=1) (n:=192) (m:=19) (z:=(-1374)) (w:=253) s38447x0_1 s38447x1_2
private theorem p38447x0_1 : Sum (page 38447) 0 32 23959 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38447x1_2 : Sum (page 38447) 32 32 (-19363) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38447x0_2 : Sum (page 38447) 0 64 4596 := join (a:=0) (n:=32) (m:=32) (z:=23959) (w:=(-19363)) p38447x0_1 p38447x1_2
private theorem p38447x2_3 : Sum (page 38447) 64 32 (-24554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38447x3_4 : Sum (page 38447) 96 24 29309 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38447x2_4 : Sum (page 38447) 64 56 4755 := join (a:=64) (n:=32) (m:=24) (z:=(-24554)) (w:=29309) p38447x2_3 p38447x3_4
private theorem p38447x0_4 : Sum (page 38447) 0 120 9351 := join (a:=0) (n:=64) (m:=56) (z:=4596) (w:=4755) p38447x0_2 p38447x2_4
private theorem r38447 : Mixed 38447 38448 := rect_one (certify (K:=211) (blocks:=120) (s:=(-1121)) (t:=9351) (by decide +kernel) s38447x0_2 p38447x0_4 (by decide +kernel))
private theorem g38447 : Mixed 38448 38449 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s38449x0_1 : Sum (candidate 38449) 1 192 (-1370) := checked (by decide +kernel)
private theorem s38449x1_2 : Sum (candidate 38449) 193 19 251 := checked (by decide +kernel)
private theorem s38449x0_2 : Sum (candidate 38449) 1 211 (-1119) := join (a:=1) (n:=192) (m:=19) (z:=(-1370)) (w:=251) s38449x0_1 s38449x1_2
private theorem p38449x0_1 : Sum (page 38449) 0 32 23984 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38449x1_2 : Sum (page 38449) 32 32 (-19370) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38449x0_2 : Sum (page 38449) 0 64 4614 := join (a:=0) (n:=32) (m:=32) (z:=23984) (w:=(-19370)) p38449x0_1 p38449x1_2
private theorem p38449x2_3 : Sum (page 38449) 64 32 (-24574) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38449x3_4 : Sum (page 38449) 96 24 29309 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38449x2_4 : Sum (page 38449) 64 56 4735 := join (a:=64) (n:=32) (m:=24) (z:=(-24574)) (w:=29309) p38449x2_3 p38449x3_4
private theorem p38449x0_4 : Sum (page 38449) 0 120 9349 := join (a:=0) (n:=64) (m:=56) (z:=4614) (w:=4735) p38449x0_2 p38449x2_4
private theorem r38449 : Mixed 38449 38450 := rect_one (certify (K:=211) (blocks:=120) (s:=(-1119)) (t:=9349) (by decide +kernel) s38449x0_2 p38449x0_4 (by decide +kernel))
private theorem g38449 : Mixed 38450 38453 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s38453x0_1 : Sum (candidate 38453) 1 192 (-1392) := checked (by decide +kernel)
private theorem s38453x1_2 : Sum (candidate 38453) 193 19 245 := checked (by decide +kernel)
private theorem s38453x0_2 : Sum (candidate 38453) 1 211 (-1147) := join (a:=1) (n:=192) (m:=19) (z:=(-1392)) (w:=245) s38453x0_1 s38453x1_2
private theorem p38453x0_1 : Sum (page 38453) 0 32 23969 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38453x1_2 : Sum (page 38453) 32 32 (-19325) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38453x0_2 : Sum (page 38453) 0 64 4644 := join (a:=0) (n:=32) (m:=32) (z:=23969) (w:=(-19325)) p38453x0_1 p38453x1_2
private theorem p38453x2_3 : Sum (page 38453) 64 32 (-24570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38453x3_4 : Sum (page 38453) 96 24 29303 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38453x2_4 : Sum (page 38453) 64 56 4733 := join (a:=64) (n:=32) (m:=24) (z:=(-24570)) (w:=29303) p38453x2_3 p38453x3_4
private theorem p38453x0_4 : Sum (page 38453) 0 120 9377 := join (a:=0) (n:=64) (m:=56) (z:=4644) (w:=4733) p38453x0_2 p38453x2_4
private theorem r38453 : Mixed 38453 38454 := rect_one (certify (K:=211) (blocks:=120) (s:=(-1147)) (t:=9377) (by decide +kernel) s38453x0_2 p38453x0_4 (by decide +kernel))
private theorem g38453 : Mixed 38454 38459 := from_sparse (skip_interval (n:=5) (w:=0x2048200a02) (by decide +kernel))
private theorem s38459x0_1 : Sum (candidate 38459) 1 192 (-1369) := checked (by decide +kernel)
private theorem s38459x1_2 : Sum (candidate 38459) 193 19 258 := checked (by decide +kernel)
private theorem s38459x0_2 : Sum (candidate 38459) 1 211 (-1111) := join (a:=1) (n:=192) (m:=19) (z:=(-1369)) (w:=258) s38459x0_1 s38459x1_2
private theorem p38459x0_1 : Sum (page 38459) 0 32 23926 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38459x1_2 : Sum (page 38459) 32 32 (-19305) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38459x0_2 : Sum (page 38459) 0 64 4621 := join (a:=0) (n:=32) (m:=32) (z:=23926) (w:=(-19305)) p38459x0_1 p38459x1_2
private theorem p38459x2_3 : Sum (page 38459) 64 32 (-24558) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38459x3_4 : Sum (page 38459) 96 24 29278 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38459x2_4 : Sum (page 38459) 64 56 4720 := join (a:=64) (n:=32) (m:=24) (z:=(-24558)) (w:=29278) p38459x2_3 p38459x3_4
private theorem p38459x0_4 : Sum (page 38459) 0 120 9341 := join (a:=0) (n:=64) (m:=56) (z:=4621) (w:=4720) p38459x0_2 p38459x2_4
private theorem r38459 : Mixed 38459 38460 := rect_one (certify (K:=211) (blocks:=120) (s:=(-1111)) (t:=9341) (by decide +kernel) s38459x0_2 p38459x0_4 (by decide +kernel))
private theorem g38459 : Mixed 38460 38461 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s38461x0_1 : Sum (candidate 38461) 1 192 (-1406) := checked (by decide +kernel)
private theorem s38461x1_2 : Sum (candidate 38461) 193 19 260 := checked (by decide +kernel)
private theorem s38461x0_2 : Sum (candidate 38461) 1 211 (-1146) := join (a:=1) (n:=192) (m:=19) (z:=(-1406)) (w:=260) s38461x0_1 s38461x1_2
private theorem p38461x0_1 : Sum (page 38461) 0 32 23901 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38461x1_2 : Sum (page 38461) 32 32 (-19290) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38461x0_2 : Sum (page 38461) 0 64 4611 := join (a:=0) (n:=32) (m:=32) (z:=23901) (w:=(-19290)) p38461x0_1 p38461x1_2
private theorem p38461x2_3 : Sum (page 38461) 64 32 (-24542) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38461x3_4 : Sum (page 38461) 96 24 29307 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38461x2_4 : Sum (page 38461) 64 56 4765 := join (a:=64) (n:=32) (m:=24) (z:=(-24542)) (w:=29307) p38461x2_3 p38461x3_4
private theorem p38461x0_4 : Sum (page 38461) 0 120 9376 := join (a:=0) (n:=64) (m:=56) (z:=4611) (w:=4765) p38461x0_2 p38461x2_4
private theorem r38461 : Mixed 38461 38462 := rect_one (certify (K:=211) (blocks:=120) (s:=(-1146)) (t:=9376) (by decide +kernel) s38461x0_2 p38461x0_4 (by decide +kernel))
private theorem g38461 : Mixed 38462 38501 := from_sparse (skip_interval (n:=39) (w:=0x100602448800a02048107a02058200602028103a02018400e0236810a202278202202018101602029000602) (by decide +kernel))
private theorem s38501x0_1 : Sum (candidate 38501) 1 192 (-1203) := checked (by decide +kernel)
private theorem s38501x1_2 : Sum (candidate 38501) 193 19 224 := checked (by decide +kernel)
private theorem s38501x0_2 : Sum (candidate 38501) 1 211 (-979) := join (a:=1) (n:=192) (m:=19) (z:=(-1203)) (w:=224) s38501x0_1 s38501x1_2
private theorem p38501x0_1 : Sum (page 38501) 0 32 23888 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38501x1_2 : Sum (page 38501) 32 32 (-19291) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38501x0_2 : Sum (page 38501) 0 64 4597 := join (a:=0) (n:=32) (m:=32) (z:=23888) (w:=(-19291)) p38501x0_1 p38501x1_2
private theorem p38501x2_3 : Sum (page 38501) 64 32 (-24690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38501x3_4 : Sum (page 38501) 96 24 29302 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38501x2_4 : Sum (page 38501) 64 56 4612 := join (a:=64) (n:=32) (m:=24) (z:=(-24690)) (w:=29302) p38501x2_3 p38501x3_4
private theorem p38501x0_4 : Sum (page 38501) 0 120 9209 := join (a:=0) (n:=64) (m:=56) (z:=4597) (w:=4612) p38501x0_2 p38501x2_4
private theorem r38501 : Mixed 38501 38502 := rect_one (certify (K:=211) (blocks:=120) (s:=(-979)) (t:=9209) (by decide +kernel) s38501x0_2 p38501x0_4 (by decide +kernel))
private theorem g38501 : Mixed 38502 38543 := from_sparse (skip_interval (n:=41) (w:=0x20181022022c8200602058106a020da0076020c8100602038201a02018100a02098401202308100e02018211602) (by decide +kernel))
private theorem s38543x0_1 : Sum (candidate 38543) 1 192 (-1406) := checked (by decide +kernel)
private theorem s38543x1_2 : Sum (candidate 38543) 193 19 249 := checked (by decide +kernel)
private theorem s38543x0_2 : Sum (candidate 38543) 1 211 (-1157) := join (a:=1) (n:=192) (m:=19) (z:=(-1406)) (w:=249) s38543x0_1 s38543x1_2
private theorem p38543x0_1 : Sum (page 38543) 0 32 23874 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38543x1_2 : Sum (page 38543) 32 32 (-19205) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38543x0_2 : Sum (page 38543) 0 64 4669 := join (a:=0) (n:=32) (m:=32) (z:=23874) (w:=(-19205)) p38543x0_1 p38543x1_2
private theorem p38543x2_3 : Sum (page 38543) 64 32 (-24528) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38543x3_4 : Sum (page 38543) 96 24 29246 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38543x2_4 : Sum (page 38543) 64 56 4718 := join (a:=64) (n:=32) (m:=24) (z:=(-24528)) (w:=29246) p38543x2_3 p38543x3_4
private theorem p38543x0_4 : Sum (page 38543) 0 120 9387 := join (a:=0) (n:=64) (m:=56) (z:=4669) (w:=4718) p38543x0_2 p38543x2_4
private theorem r38543 : Mixed 38543 38544 := rect_one (certify (K:=211) (blocks:=120) (s:=(-1157)) (t:=9387) (by decide +kernel) s38543x0_2 p38543x0_4 (by decide +kernel))
private theorem g38543 : Mixed 38544 38557 := from_sparse (skip_interval (n:=13) (w:=0x4028080608098080e04048080a10) (by decide +kernel))
private theorem s38557x0_1 : Sum (candidate 38557) 1 192 (-1408) := checked (by decide +kernel)
private theorem s38557x1_2 : Sum (candidate 38557) 193 19 251 := checked (by decide +kernel)
private theorem s38557x0_2 : Sum (candidate 38557) 1 211 (-1157) := join (a:=1) (n:=192) (m:=19) (z:=(-1408)) (w:=251) s38557x0_1 s38557x1_2
private theorem p38557x0_1 : Sum (page 38557) 0 32 23879 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38557x1_2 : Sum (page 38557) 32 32 (-19160) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38557x0_2 : Sum (page 38557) 0 64 4719 := join (a:=0) (n:=32) (m:=32) (z:=23879) (w:=(-19160)) p38557x0_1 p38557x1_2
private theorem p38557x2_3 : Sum (page 38557) 64 32 (-24542) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38557x3_4 : Sum (page 38557) 96 24 29210 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38557x2_4 : Sum (page 38557) 64 56 4668 := join (a:=64) (n:=32) (m:=24) (z:=(-24542)) (w:=29210) p38557x2_3 p38557x3_4
private theorem p38557x0_4 : Sum (page 38557) 0 120 9387 := join (a:=0) (n:=64) (m:=56) (z:=4719) (w:=4668) p38557x0_2 p38557x2_4
private theorem r38557 : Mixed 38557 38558 := rect_one (certify (K:=211) (blocks:=120) (s:=(-1157)) (t:=9387) (by decide +kernel) s38557x0_2 p38557x0_4 (by decide +kernel))
private theorem g38557 : Mixed 38558 38561 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s38561x0_1 : Sum (candidate 38561) 1 192 (-1423) := checked (by decide +kernel)
private theorem s38561x1_2 : Sum (candidate 38561) 193 19 270 := checked (by decide +kernel)
private theorem s38561x0_2 : Sum (candidate 38561) 1 211 (-1153) := join (a:=1) (n:=192) (m:=19) (z:=(-1423)) (w:=270) s38561x0_1 s38561x1_2
private theorem p38561x0_1 : Sum (page 38561) 0 32 23877 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38561x1_2 : Sum (page 38561) 32 32 (-19224) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38561x0_2 : Sum (page 38561) 0 64 4653 := join (a:=0) (n:=32) (m:=32) (z:=23877) (w:=(-19224)) p38561x0_1 p38561x1_2
private theorem p38561x2_3 : Sum (page 38561) 64 32 (-24514) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38561x3_4 : Sum (page 38561) 96 24 29244 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38561x2_4 : Sum (page 38561) 64 56 4730 := join (a:=64) (n:=32) (m:=24) (z:=(-24514)) (w:=29244) p38561x2_3 p38561x3_4
private theorem p38561x0_4 : Sum (page 38561) 0 120 9383 := join (a:=0) (n:=64) (m:=56) (z:=4653) (w:=4730) p38561x0_2 p38561x2_4
private theorem r38561 : Mixed 38561 38562 := rect_one (certify (K:=211) (blocks:=120) (s:=(-1153)) (t:=9383) (by decide +kernel) s38561x0_2 p38561x0_4 (by decide +kernel))
private theorem g38561 : Mixed 38562 38567 := from_sparse (skip_interval (n:=5) (w:=0x2048106202) (by decide +kernel))
private theorem s38567x0_1 : Sum (candidate 38567) 1 192 (-1428) := checked (by decide +kernel)
private theorem s38567x1_2 : Sum (candidate 38567) 193 19 293 := checked (by decide +kernel)
private theorem s38567x0_2 : Sum (candidate 38567) 1 211 (-1135) := join (a:=1) (n:=192) (m:=19) (z:=(-1428)) (w:=293) s38567x0_1 s38567x1_2
private theorem p38567x0_1 : Sum (page 38567) 0 32 23862 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38567x1_2 : Sum (page 38567) 32 32 (-19283) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38567x0_2 : Sum (page 38567) 0 64 4579 := join (a:=0) (n:=32) (m:=32) (z:=23862) (w:=(-19283)) p38567x0_1 p38567x1_2
private theorem p38567x2_3 : Sum (page 38567) 64 32 (-24487) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38567x3_4 : Sum (page 38567) 96 24 29273 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38567x2_4 : Sum (page 38567) 64 56 4786 := join (a:=64) (n:=32) (m:=24) (z:=(-24487)) (w:=29273) p38567x2_3 p38567x3_4
private theorem p38567x0_4 : Sum (page 38567) 0 120 9365 := join (a:=0) (n:=64) (m:=56) (z:=4579) (w:=4786) p38567x0_2 p38567x2_4
private theorem r38567 : Mixed 38567 38568 := rect_one (certify (K:=211) (blocks:=120) (s:=(-1135)) (t:=9365) (by decide +kernel) s38567x0_2 p38567x0_4 (by decide +kernel))
private theorem g38567 : Mixed 38568 38569 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s38569x0_1 : Sum (candidate 38569) 1 192 (-1471) := checked (by decide +kernel)
private theorem s38569x1_2 : Sum (candidate 38569) 193 18 268 := checked (by decide +kernel)
private theorem s38569x0_2 : Sum (candidate 38569) 1 210 (-1203) := join (a:=1) (n:=192) (m:=18) (z:=(-1471)) (w:=268) s38569x0_1 s38569x1_2
private theorem p38569x0_1 : Sum (page 38569) 0 32 23860 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38569x1_2 : Sum (page 38569) 32 32 (-19254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38569x0_2 : Sum (page 38569) 0 64 4606 := join (a:=0) (n:=32) (m:=32) (z:=23860) (w:=(-19254)) p38569x0_1 p38569x1_2
private theorem p38569x2_3 : Sum (page 38569) 64 32 (-24490) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38569x3_4 : Sum (page 38569) 96 24 29278 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38569x2_4 : Sum (page 38569) 64 56 4788 := join (a:=64) (n:=32) (m:=24) (z:=(-24490)) (w:=29278) p38569x2_3 p38569x3_4
private theorem p38569x0_4 : Sum (page 38569) 0 120 9394 := join (a:=0) (n:=64) (m:=56) (z:=4606) (w:=4788) p38569x0_2 p38569x2_4
private theorem r38569 : Mixed 38569 38570 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1203)) (t:=9394) (by decide +kernel) s38569x0_2 p38569x0_4 (by decide +kernel))
private theorem g38569 : Mixed 38570 38593 := from_sparse (skip_interval (n:=23) (w:=0x1000e02018105e02028203602148115a02018403202088100602) (by decide +kernel))
private theorem s38593x0_1 : Sum (candidate 38593) 1 192 (-1282) := checked (by decide +kernel)
private theorem s38593x1_2 : Sum (candidate 38593) 193 18 239 := checked (by decide +kernel)
private theorem s38593x0_2 : Sum (candidate 38593) 1 210 (-1043) := join (a:=1) (n:=192) (m:=18) (z:=(-1282)) (w:=239) s38593x0_1 s38593x1_2
private theorem p38593x0_1 : Sum (page 38593) 0 32 23824 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38593x1_2 : Sum (page 38593) 32 32 (-19274) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38593x0_2 : Sum (page 38593) 0 64 4550 := join (a:=0) (n:=32) (m:=32) (z:=23824) (w:=(-19274)) p38593x0_1 p38593x1_2
private theorem p38593x2_3 : Sum (page 38593) 64 32 (-24518) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38593x3_4 : Sum (page 38593) 96 24 29202 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38593x2_4 : Sum (page 38593) 64 56 4684 := join (a:=64) (n:=32) (m:=24) (z:=(-24518)) (w:=29202) p38593x2_3 p38593x3_4
private theorem p38593x0_4 : Sum (page 38593) 0 120 9234 := join (a:=0) (n:=64) (m:=56) (z:=4550) (w:=4684) p38593x0_2 p38593x2_4
private theorem r38593 : Mixed 38593 38594 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1043)) (t:=9234) (by decide +kernel) s38593x0_2 p38593x0_4 (by decide +kernel))
private theorem g38593 : Mixed 38594 38603 := from_sparse (skip_interval (n:=9) (w:=0x2048203a02068100602) (by decide +kernel))
private theorem s38603x0_1 : Sum (candidate 38603) 1 192 (-1304) := checked (by decide +kernel)
private theorem s38603x1_2 : Sum (candidate 38603) 193 18 241 := checked (by decide +kernel)
private theorem s38603x0_2 : Sum (candidate 38603) 1 210 (-1063) := join (a:=1) (n:=192) (m:=18) (z:=(-1304)) (w:=241) s38603x0_1 s38603x1_2
private theorem p38603x0_1 : Sum (page 38603) 0 32 23821 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38603x1_2 : Sum (page 38603) 32 32 (-19218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38603x0_2 : Sum (page 38603) 0 64 4603 := join (a:=0) (n:=32) (m:=32) (z:=23821) (w:=(-19218)) p38603x0_1 p38603x1_2
private theorem p38603x2_3 : Sum (page 38603) 64 32 (-24519) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38603x3_4 : Sum (page 38603) 96 24 29170 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38603x2_4 : Sum (page 38603) 64 56 4651 := join (a:=64) (n:=32) (m:=24) (z:=(-24519)) (w:=29170) p38603x2_3 p38603x3_4
private theorem p38603x0_4 : Sum (page 38603) 0 120 9254 := join (a:=0) (n:=64) (m:=56) (z:=4603) (w:=4651) p38603x0_2 p38603x2_4
private theorem r38603 : Mixed 38603 38604 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1063)) (t:=9254) (by decide +kernel) s38603x0_2 p38603x0_4 (by decide +kernel))
private theorem g38603 : Mixed 38604 38609 := from_sparse (skip_interval (n:=5) (w:=0x10018080a04) (by decide +kernel))
private theorem s38609x0_1 : Sum (candidate 38609) 1 192 (-1334) := checked (by decide +kernel)
private theorem s38609x1_2 : Sum (candidate 38609) 193 18 248 := checked (by decide +kernel)
private theorem s38609x0_2 : Sum (candidate 38609) 1 210 (-1086) := join (a:=1) (n:=192) (m:=18) (z:=(-1334)) (w:=248) s38609x0_1 s38609x1_2
private theorem p38609x0_1 : Sum (page 38609) 0 32 23867 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38609x1_2 : Sum (page 38609) 32 32 (-19196) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38609x0_2 : Sum (page 38609) 0 64 4671 := join (a:=0) (n:=32) (m:=32) (z:=23867) (w:=(-19196)) p38609x0_1 p38609x1_2
private theorem p38609x2_3 : Sum (page 38609) 64 32 (-24554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38609x3_4 : Sum (page 38609) 96 24 29160 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38609x2_4 : Sum (page 38609) 64 56 4606 := join (a:=64) (n:=32) (m:=24) (z:=(-24554)) (w:=29160) p38609x2_3 p38609x3_4
private theorem p38609x0_4 : Sum (page 38609) 0 120 9277 := join (a:=0) (n:=64) (m:=56) (z:=4671) (w:=4606) p38609x0_2 p38609x2_4
private theorem r38609 : Mixed 38609 38610 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1086)) (t:=9277) (by decide +kernel) s38609x0_2 p38609x0_4 (by decide +kernel))
private theorem g38609 : Mixed 38610 38611 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s38611x0_1 : Sum (candidate 38611) 1 192 (-1355) := checked (by decide +kernel)
private theorem s38611x1_2 : Sum (candidate 38611) 193 18 256 := checked (by decide +kernel)
private theorem s38611x0_2 : Sum (candidate 38611) 1 210 (-1099) := join (a:=1) (n:=192) (m:=18) (z:=(-1355)) (w:=256) s38611x0_1 s38611x1_2
private theorem p38611x0_1 : Sum (page 38611) 0 32 23867 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38611x1_2 : Sum (page 38611) 32 32 (-19170) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38611x0_2 : Sum (page 38611) 0 64 4697 := join (a:=0) (n:=32) (m:=32) (z:=23867) (w:=(-19170)) p38611x0_1 p38611x1_2
private theorem p38611x2_3 : Sum (page 38611) 64 32 (-24541) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38611x3_4 : Sum (page 38611) 96 24 29134 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38611x2_4 : Sum (page 38611) 64 56 4593 := join (a:=64) (n:=32) (m:=24) (z:=(-24541)) (w:=29134) p38611x2_3 p38611x3_4
private theorem p38611x0_4 : Sum (page 38611) 0 120 9290 := join (a:=0) (n:=64) (m:=56) (z:=4697) (w:=4593) p38611x0_2 p38611x2_4
private theorem r38611 : Mixed 38611 38612 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1099)) (t:=9290) (by decide +kernel) s38611x0_2 p38611x0_4 (by decide +kernel))
private theorem g38611 : Mixed 38612 38629 := from_sparse (skip_interval (n:=17) (w:=0x4358080620068081604048089208028080604) (by decide +kernel))
private theorem s38629x0_1 : Sum (candidate 38629) 1 192 (-1365) := checked (by decide +kernel)
private theorem s38629x1_2 : Sum (candidate 38629) 193 18 269 := checked (by decide +kernel)
private theorem s38629x0_2 : Sum (candidate 38629) 1 210 (-1096) := join (a:=1) (n:=192) (m:=18) (z:=(-1365)) (w:=269) s38629x0_1 s38629x1_2
private theorem p38629x0_1 : Sum (page 38629) 0 32 23865 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38629x1_2 : Sum (page 38629) 32 32 (-19180) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38629x0_2 : Sum (page 38629) 0 64 4685 := join (a:=0) (n:=32) (m:=32) (z:=23865) (w:=(-19180)) p38629x0_1 p38629x1_2
private theorem p38629x2_3 : Sum (page 38629) 64 32 (-24565) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38629x3_4 : Sum (page 38629) 96 24 29167 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38629x2_4 : Sum (page 38629) 64 56 4602 := join (a:=64) (n:=32) (m:=24) (z:=(-24565)) (w:=29167) p38629x2_3 p38629x3_4
private theorem p38629x0_4 : Sum (page 38629) 0 120 9287 := join (a:=0) (n:=64) (m:=56) (z:=4685) (w:=4602) p38629x0_2 p38629x2_4
private theorem r38629 : Mixed 38629 38630 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1096)) (t:=9287) (by decide +kernel) s38629x0_2 p38629x0_4 (by decide +kernel))
private theorem g38629 : Mixed 38630 38639 := from_sparse (skip_interval (n:=9) (w:=0x21a8100a02038200602) (by decide +kernel))
private theorem s38639x0_1 : Sum (candidate 38639) 1 192 (-1347) := checked (by decide +kernel)
private theorem s38639x1_2 : Sum (candidate 38639) 193 18 248 := checked (by decide +kernel)
private theorem s38639x0_2 : Sum (candidate 38639) 1 210 (-1099) := join (a:=1) (n:=192) (m:=18) (z:=(-1347)) (w:=248) s38639x0_1 s38639x1_2
private theorem p38639x0_1 : Sum (page 38639) 0 32 23800 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38639x1_2 : Sum (page 38639) 32 32 (-19156) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38639x0_2 : Sum (page 38639) 0 64 4644 := join (a:=0) (n:=32) (m:=32) (z:=23800) (w:=(-19156)) p38639x0_1 p38639x1_2
private theorem p38639x2_3 : Sum (page 38639) 64 32 (-24518) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38639x3_4 : Sum (page 38639) 96 24 29164 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38639x2_4 : Sum (page 38639) 64 56 4646 := join (a:=64) (n:=32) (m:=24) (z:=(-24518)) (w:=29164) p38639x2_3 p38639x3_4
private theorem p38639x0_4 : Sum (page 38639) 0 120 9290 := join (a:=0) (n:=64) (m:=56) (z:=4644) (w:=4646) p38639x0_2 p38639x2_4
private theorem r38639 : Mixed 38639 38640 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1099)) (t:=9290) (by decide +kernel) s38639x0_2 p38639x0_4 (by decide +kernel))
private theorem g38639 : Mixed 38640 38651 := from_sparse (skip_interval (n:=11) (w:=0x80608038080a04018082210) (by decide +kernel))
private theorem s38651x0_1 : Sum (candidate 38651) 1 192 (-1386) := checked (by decide +kernel)
private theorem s38651x1_2 : Sum (candidate 38651) 193 18 267 := checked (by decide +kernel)
private theorem s38651x0_2 : Sum (candidate 38651) 1 210 (-1119) := join (a:=1) (n:=192) (m:=18) (z:=(-1386)) (w:=267) s38651x0_1 s38651x1_2
private theorem p38651x0_1 : Sum (page 38651) 0 32 23861 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38651x1_2 : Sum (page 38651) 32 32 (-19252) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38651x0_2 : Sum (page 38651) 0 64 4609 := join (a:=0) (n:=32) (m:=32) (z:=23861) (w:=(-19252)) p38651x0_1 p38651x1_2
private theorem p38651x2_3 : Sum (page 38651) 64 32 (-24463) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38651x3_4 : Sum (page 38651) 96 24 29164 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38651x2_4 : Sum (page 38651) 64 56 4701 := join (a:=64) (n:=32) (m:=24) (z:=(-24463)) (w:=29164) p38651x2_3 p38651x3_4
private theorem p38651x0_4 : Sum (page 38651) 0 120 9310 := join (a:=0) (n:=64) (m:=56) (z:=4609) (w:=4701) p38651x0_2 p38651x2_4
private theorem r38651 : Mixed 38651 38652 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1119)) (t:=9310) (by decide +kernel) s38651x0_2 p38651x0_4 (by decide +kernel))
private theorem g38651 : Mixed 38652 38653 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s38653x0_1 : Sum (candidate 38653) 1 192 (-1377) := checked (by decide +kernel)
private theorem s38653x1_2 : Sum (candidate 38653) 193 18 269 := checked (by decide +kernel)
private theorem s38653x0_2 : Sum (candidate 38653) 1 210 (-1108) := join (a:=1) (n:=192) (m:=18) (z:=(-1377)) (w:=269) s38653x0_1 s38653x1_2
private theorem p38653x0_1 : Sum (page 38653) 0 32 23808 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38653x1_2 : Sum (page 38653) 32 32 (-19232) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38653x0_2 : Sum (page 38653) 0 64 4576 := join (a:=0) (n:=32) (m:=32) (z:=23808) (w:=(-19232)) p38653x0_1 p38653x1_2
private theorem p38653x2_3 : Sum (page 38653) 64 32 (-24445) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38653x3_4 : Sum (page 38653) 96 24 29168 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38653x2_4 : Sum (page 38653) 64 56 4723 := join (a:=64) (n:=32) (m:=24) (z:=(-24445)) (w:=29168) p38653x2_3 p38653x3_4
private theorem p38653x0_4 : Sum (page 38653) 0 120 9299 := join (a:=0) (n:=64) (m:=56) (z:=4576) (w:=4723) p38653x0_2 p38653x2_4
private theorem r38653 : Mixed 38653 38654 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1108)) (t:=9299) (by decide +kernel) s38653x0_2 p38653x0_4 (by decide +kernel))
private theorem g38653 : Mixed 38654 38669 := from_sparse (skip_interval (n:=15) (w:=0x100602028202e020181086020ea5c1202) (by decide +kernel))
private theorem s38669x0_1 : Sum (candidate 38669) 1 192 (-1317) := checked (by decide +kernel)
private theorem s38669x1_2 : Sum (candidate 38669) 193 18 224 := checked (by decide +kernel)
private theorem s38669x0_2 : Sum (candidate 38669) 1 210 (-1093) := join (a:=1) (n:=192) (m:=18) (z:=(-1317)) (w:=224) s38669x0_1 s38669x1_2
private theorem p38669x0_1 : Sum (page 38669) 0 32 23827 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38669x1_2 : Sum (page 38669) 32 32 (-19215) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38669x0_2 : Sum (page 38669) 0 64 4612 := join (a:=0) (n:=32) (m:=32) (z:=23827) (w:=(-19215)) p38669x0_1 p38669x1_2
private theorem p38669x2_3 : Sum (page 38669) 64 32 (-24482) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38669x3_4 : Sum (page 38669) 96 24 29154 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38669x2_4 : Sum (page 38669) 64 56 4672 := join (a:=64) (n:=32) (m:=24) (z:=(-24482)) (w:=29154) p38669x2_3 p38669x3_4
private theorem p38669x0_4 : Sum (page 38669) 0 120 9284 := join (a:=0) (n:=64) (m:=56) (z:=4612) (w:=4672) p38669x0_2 p38669x2_4
private theorem r38669 : Mixed 38669 38670 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1093)) (t:=9284) (by decide +kernel) s38669x0_2 p38669x0_4 (by decide +kernel))
private theorem g38669 : Mixed 38670 38671 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s38671x0_1 : Sum (candidate 38671) 1 192 (-1362) := checked (by decide +kernel)
private theorem s38671x1_2 : Sum (candidate 38671) 193 18 236 := checked (by decide +kernel)
private theorem s38671x0_2 : Sum (candidate 38671) 1 210 (-1126) := join (a:=1) (n:=192) (m:=18) (z:=(-1362)) (w:=236) s38671x0_1 s38671x1_2
private theorem p38671x0_1 : Sum (page 38671) 0 32 23820 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38671x1_2 : Sum (page 38671) 32 32 (-19172) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38671x0_2 : Sum (page 38671) 0 64 4648 := join (a:=0) (n:=32) (m:=32) (z:=23820) (w:=(-19172)) p38671x0_1 p38671x1_2
private theorem p38671x2_3 : Sum (page 38671) 64 32 (-24496) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38671x3_4 : Sum (page 38671) 96 24 29165 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38671x2_4 : Sum (page 38671) 64 56 4669 := join (a:=64) (n:=32) (m:=24) (z:=(-24496)) (w:=29165) p38671x2_3 p38671x3_4
private theorem p38671x0_4 : Sum (page 38671) 0 120 9317 := join (a:=0) (n:=64) (m:=56) (z:=4648) (w:=4669) p38671x0_2 p38671x2_4
private theorem r38671 : Mixed 38671 38672 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1126)) (t:=9317) (by decide +kernel) s38671x0_2 p38671x0_4 (by decide +kernel))
private theorem g38671 : Mixed 38672 38677 := from_sparse (skip_interval (n:=5) (w:=0x40c8081210) (by decide +kernel))
private theorem s38677x0_1 : Sum (candidate 38677) 1 192 (-1312) := checked (by decide +kernel)
private theorem s38677x1_2 : Sum (candidate 38677) 193 18 247 := checked (by decide +kernel)
private theorem s38677x0_2 : Sum (candidate 38677) 1 210 (-1065) := join (a:=1) (n:=192) (m:=18) (z:=(-1312)) (w:=247) s38677x0_1 s38677x1_2
private theorem p38677x0_1 : Sum (page 38677) 0 32 23810 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38677x1_2 : Sum (page 38677) 32 32 (-19186) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38677x0_2 : Sum (page 38677) 0 64 4624 := join (a:=0) (n:=32) (m:=32) (z:=23810) (w:=(-19186)) p38677x0_1 p38677x1_2
private theorem p38677x2_3 : Sum (page 38677) 64 32 (-24531) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38677x3_4 : Sum (page 38677) 96 24 29163 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38677x2_4 : Sum (page 38677) 64 56 4632 := join (a:=64) (n:=32) (m:=24) (z:=(-24531)) (w:=29163) p38677x2_3 p38677x3_4
private theorem p38677x0_4 : Sum (page 38677) 0 120 9256 := join (a:=0) (n:=64) (m:=56) (z:=4624) (w:=4632) p38677x0_2 p38677x2_4
private theorem r38677 : Mixed 38677 38678 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1065)) (t:=9256) (by decide +kernel) s38677x0_2 p38677x0_4 (by decide +kernel))
private theorem g38677 : Mixed 38678 38693 := from_sparse (skip_interval (n:=15) (w:=0x10360203880160201810ca02178200602) (by decide +kernel))
private theorem s38693x0_1 : Sum (candidate 38693) 1 192 (-1349) := checked (by decide +kernel)
private theorem s38693x1_2 : Sum (candidate 38693) 193 18 229 := checked (by decide +kernel)
private theorem s38693x0_2 : Sum (candidate 38693) 1 210 (-1120) := join (a:=1) (n:=192) (m:=18) (z:=(-1349)) (w:=229) s38693x0_1 s38693x1_2
private theorem p38693x0_1 : Sum (page 38693) 0 32 23808 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38693x1_2 : Sum (page 38693) 32 32 (-19223) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38693x0_2 : Sum (page 38693) 0 64 4585 := join (a:=0) (n:=32) (m:=32) (z:=23808) (w:=(-19223)) p38693x0_1 p38693x1_2
private theorem p38693x2_3 : Sum (page 38693) 64 32 (-24429) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38693x3_4 : Sum (page 38693) 96 24 29155 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38693x2_4 : Sum (page 38693) 64 56 4726 := join (a:=64) (n:=32) (m:=24) (z:=(-24429)) (w:=29155) p38693x2_3 p38693x3_4
private theorem p38693x0_4 : Sum (page 38693) 0 120 9311 := join (a:=0) (n:=64) (m:=56) (z:=4585) (w:=4726) p38693x0_2 p38693x2_4
private theorem r38693 : Mixed 38693 38694 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1120)) (t:=9311) (by decide +kernel) s38693x0_2 p38693x0_4 (by decide +kernel))
private theorem g38693 : Mixed 38694 38699 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s38699x0_1 : Sum (candidate 38699) 1 192 (-1333) := checked (by decide +kernel)
private theorem s38699x1_2 : Sum (candidate 38699) 193 18 203 := checked (by decide +kernel)
private theorem s38699x0_2 : Sum (candidate 38699) 1 210 (-1130) := join (a:=1) (n:=192) (m:=18) (z:=(-1333)) (w:=203) s38699x0_1 s38699x1_2
private theorem p38699x0_1 : Sum (page 38699) 0 32 23813 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38699x1_2 : Sum (page 38699) 32 32 (-19183) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38699x0_2 : Sum (page 38699) 0 64 4630 := join (a:=0) (n:=32) (m:=32) (z:=23813) (w:=(-19183)) p38699x0_1 p38699x1_2
private theorem p38699x2_3 : Sum (page 38699) 64 32 (-24452) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38699x3_4 : Sum (page 38699) 96 24 29143 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38699x2_4 : Sum (page 38699) 64 56 4691 := join (a:=64) (n:=32) (m:=24) (z:=(-24452)) (w:=29143) p38699x2_3 p38699x3_4
private theorem p38699x0_4 : Sum (page 38699) 0 120 9321 := join (a:=0) (n:=64) (m:=56) (z:=4630) (w:=4691) p38699x0_2 p38699x2_4
private theorem r38699 : Mixed 38699 38700 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1130)) (t:=9321) (by decide +kernel) s38699x0_2 p38699x0_4 (by decide +kernel))
private theorem g38699 : Mixed 38700 38707 := from_sparse (skip_interval (n:=7) (w:=0x80a10018095204) (by decide +kernel))
private theorem s38707x0_1 : Sum (candidate 38707) 1 192 (-1345) := checked (by decide +kernel)
private theorem s38707x1_2 : Sum (candidate 38707) 193 18 224 := checked (by decide +kernel)
private theorem s38707x0_2 : Sum (candidate 38707) 1 210 (-1121) := join (a:=1) (n:=192) (m:=18) (z:=(-1345)) (w:=224) s38707x0_1 s38707x1_2
private theorem p38707x0_1 : Sum (page 38707) 0 32 23790 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38707x1_2 : Sum (page 38707) 32 32 (-19134) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38707x0_2 : Sum (page 38707) 0 64 4656 := join (a:=0) (n:=32) (m:=32) (z:=23790) (w:=(-19134)) p38707x0_1 p38707x1_2
private theorem p38707x2_3 : Sum (page 38707) 64 32 (-24480) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38707x3_4 : Sum (page 38707) 96 24 29136 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38707x2_4 : Sum (page 38707) 64 56 4656 := join (a:=64) (n:=32) (m:=24) (z:=(-24480)) (w:=29136) p38707x2_3 p38707x3_4
private theorem p38707x0_4 : Sum (page 38707) 0 120 9312 := join (a:=0) (n:=64) (m:=56) (z:=4656) (w:=4656) p38707x0_2 p38707x2_4
private theorem r38707 : Mixed 38707 38708 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1121)) (t:=9312) (by decide +kernel) s38707x0_2 p38707x0_4 (by decide +kernel))
private theorem g38707 : Mixed 38708 38711 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s38711x0_1 : Sum (candidate 38711) 1 192 (-1354) := checked (by decide +kernel)
private theorem s38711x1_2 : Sum (candidate 38711) 193 18 219 := checked (by decide +kernel)
private theorem s38711x0_2 : Sum (candidate 38711) 1 210 (-1135) := join (a:=1) (n:=192) (m:=18) (z:=(-1354)) (w:=219) s38711x0_1 s38711x1_2
private theorem p38711x0_1 : Sum (page 38711) 0 32 23768 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38711x1_2 : Sum (page 38711) 32 32 (-19150) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38711x0_2 : Sum (page 38711) 0 64 4618 := join (a:=0) (n:=32) (m:=32) (z:=23768) (w:=(-19150)) p38711x0_1 p38711x1_2
private theorem p38711x2_3 : Sum (page 38711) 64 32 (-24424) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38711x3_4 : Sum (page 38711) 96 24 29132 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38711x2_4 : Sum (page 38711) 64 56 4708 := join (a:=64) (n:=32) (m:=24) (z:=(-24424)) (w:=29132) p38711x2_3 p38711x3_4
private theorem p38711x0_4 : Sum (page 38711) 0 120 9326 := join (a:=0) (n:=64) (m:=56) (z:=4618) (w:=4708) p38711x0_2 p38711x2_4
private theorem r38711 : Mixed 38711 38712 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1135)) (t:=9326) (by decide +kernel) s38711x0_2 p38711x0_4 (by decide +kernel))
private theorem g38711 : Mixed 38712 38713 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s38713x0_1 : Sum (candidate 38713) 1 192 (-1350) := checked (by decide +kernel)
private theorem s38713x1_2 : Sum (candidate 38713) 193 18 231 := checked (by decide +kernel)
private theorem s38713x0_2 : Sum (candidate 38713) 1 210 (-1119) := join (a:=1) (n:=192) (m:=18) (z:=(-1350)) (w:=231) s38713x0_1 s38713x1_2
private theorem p38713x0_1 : Sum (page 38713) 0 32 23787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38713x1_2 : Sum (page 38713) 32 32 (-19165) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38713x0_2 : Sum (page 38713) 0 64 4622 := join (a:=0) (n:=32) (m:=32) (z:=23787) (w:=(-19165)) p38713x0_1 p38713x1_2
private theorem p38713x2_3 : Sum (page 38713) 64 32 (-24440) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38713x3_4 : Sum (page 38713) 96 24 29128 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38713x2_4 : Sum (page 38713) 64 56 4688 := join (a:=64) (n:=32) (m:=24) (z:=(-24440)) (w:=29128) p38713x2_3 p38713x3_4
private theorem p38713x0_4 : Sum (page 38713) 0 120 9310 := join (a:=0) (n:=64) (m:=56) (z:=4622) (w:=4688) p38713x0_2 p38713x2_4
private theorem r38713 : Mixed 38713 38714 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1119)) (t:=9310) (by decide +kernel) s38713x0_2 p38713x0_4 (by decide +kernel))
private theorem g38713 : Mixed 38714 38723 := from_sparse (skip_interval (n:=9) (w:=0x2019003e02038100602) (by decide +kernel))
private theorem s38723x0_1 : Sum (candidate 38723) 1 192 (-1394) := checked (by decide +kernel)
private theorem s38723x1_2 : Sum (candidate 38723) 193 18 244 := checked (by decide +kernel)
private theorem s38723x0_2 : Sum (candidate 38723) 1 210 (-1150) := join (a:=1) (n:=192) (m:=18) (z:=(-1394)) (w:=244) s38723x0_1 s38723x1_2
private theorem p38723x0_1 : Sum (page 38723) 0 32 23754 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38723x1_2 : Sum (page 38723) 32 32 (-19139) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38723x0_2 : Sum (page 38723) 0 64 4615 := join (a:=0) (n:=32) (m:=32) (z:=23754) (w:=(-19139)) p38723x0_1 p38723x1_2
private theorem p38723x2_3 : Sum (page 38723) 64 32 (-24426) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38723x3_4 : Sum (page 38723) 96 24 29152 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38723x2_4 : Sum (page 38723) 64 56 4726 := join (a:=64) (n:=32) (m:=24) (z:=(-24426)) (w:=29152) p38723x2_3 p38723x3_4
private theorem p38723x0_4 : Sum (page 38723) 0 120 9341 := join (a:=0) (n:=64) (m:=56) (z:=4615) (w:=4726) p38723x0_2 p38723x2_4
private theorem r38723 : Mixed 38723 38724 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1150)) (t:=9341) (by decide +kernel) s38723x0_2 p38723x0_4 (by decide +kernel))
private theorem g38723 : Mixed 38724 38729 := from_sparse (skip_interval (n:=5) (w:=0x8048083204) (by decide +kernel))
private theorem s38729x0_1 : Sum (candidate 38729) 1 192 (-1429) := checked (by decide +kernel)
private theorem s38729x1_2 : Sum (candidate 38729) 193 18 246 := checked (by decide +kernel)
private theorem s38729x0_2 : Sum (candidate 38729) 1 210 (-1183) := join (a:=1) (n:=192) (m:=18) (z:=(-1429)) (w:=246) s38729x0_1 s38729x1_2
private theorem p38729x0_1 : Sum (page 38729) 0 32 23811 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38729x1_2 : Sum (page 38729) 32 32 (-19132) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38729x0_2 : Sum (page 38729) 0 64 4679 := join (a:=0) (n:=32) (m:=32) (z:=23811) (w:=(-19132)) p38729x0_1 p38729x1_2
private theorem p38729x2_3 : Sum (page 38729) 64 32 (-24435) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38729x3_4 : Sum (page 38729) 96 24 29130 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38729x2_4 : Sum (page 38729) 64 56 4695 := join (a:=64) (n:=32) (m:=24) (z:=(-24435)) (w:=29130) p38729x2_3 p38729x3_4
private theorem p38729x0_4 : Sum (page 38729) 0 120 9374 := join (a:=0) (n:=64) (m:=56) (z:=4679) (w:=4695) p38729x0_2 p38729x2_4
private theorem r38729 : Mixed 38729 38730 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1183)) (t:=9374) (by decide +kernel) s38729x0_2 p38729x0_4 (by decide +kernel))
private theorem g38729 : Mixed 38730 38737 := from_sparse (skip_interval (n:=7) (w:=0x400a02018100e02) (by decide +kernel))
private theorem s38737x0_1 : Sum (candidate 38737) 1 192 (-1411) := checked (by decide +kernel)
private theorem s38737x1_2 : Sum (candidate 38737) 193 18 275 := checked (by decide +kernel)
private theorem s38737x0_2 : Sum (candidate 38737) 1 210 (-1136) := join (a:=1) (n:=192) (m:=18) (z:=(-1411)) (w:=275) s38737x0_1 s38737x1_2
private theorem p38737x0_1 : Sum (page 38737) 0 32 23755 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38737x1_2 : Sum (page 38737) 32 32 (-19074) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38737x0_2 : Sum (page 38737) 0 64 4681 := join (a:=0) (n:=32) (m:=32) (z:=23755) (w:=(-19074)) p38737x0_1 p38737x1_2
private theorem p38737x2_3 : Sum (page 38737) 64 32 (-24452) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38737x3_4 : Sum (page 38737) 96 24 29098 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38737x2_4 : Sum (page 38737) 64 56 4646 := join (a:=64) (n:=32) (m:=24) (z:=(-24452)) (w:=29098) p38737x2_3 p38737x3_4
private theorem p38737x0_4 : Sum (page 38737) 0 120 9327 := join (a:=0) (n:=64) (m:=56) (z:=4681) (w:=4646) p38737x0_2 p38737x2_4
private theorem r38737 : Mixed 38737 38738 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1136)) (t:=9327) (by decide +kernel) s38737x0_2 p38737x0_4 (by decide +kernel))
private theorem g38737 : Mixed 38738 38747 := from_sparse (skip_interval (n:=9) (w:=0x20d8202202098100602) (by decide +kernel))
private theorem s38747x0_1 : Sum (candidate 38747) 1 192 (-1348) := checked (by decide +kernel)
private theorem s38747x1_2 : Sum (candidate 38747) 193 18 278 := checked (by decide +kernel)
private theorem s38747x0_2 : Sum (candidate 38747) 1 210 (-1070) := join (a:=1) (n:=192) (m:=18) (z:=(-1348)) (w:=278) s38747x0_1 s38747x1_2
private theorem p38747x0_1 : Sum (page 38747) 0 32 23787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38747x1_2 : Sum (page 38747) 32 32 (-19212) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38747x0_2 : Sum (page 38747) 0 64 4575 := join (a:=0) (n:=32) (m:=32) (z:=23787) (w:=(-19212)) p38747x0_1 p38747x1_2
private theorem p38747x2_3 : Sum (page 38747) 64 32 (-24446) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38747x3_4 : Sum (page 38747) 96 24 29132 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38747x2_4 : Sum (page 38747) 64 56 4686 := join (a:=64) (n:=32) (m:=24) (z:=(-24446)) (w:=29132) p38747x2_3 p38747x3_4
private theorem p38747x0_4 : Sum (page 38747) 0 120 9261 := join (a:=0) (n:=64) (m:=56) (z:=4575) (w:=4686) p38747x0_2 p38747x2_4
private theorem r38747 : Mixed 38747 38748 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1070)) (t:=9261) (by decide +kernel) s38747x0_2 p38747x0_4 (by decide +kernel))
private theorem g38747 : Mixed 38748 38749 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s38749x0_1 : Sum (candidate 38749) 1 192 (-1338) := checked (by decide +kernel)
private theorem s38749x1_2 : Sum (candidate 38749) 193 18 282 := checked (by decide +kernel)
private theorem s38749x0_2 : Sum (candidate 38749) 1 210 (-1056) := join (a:=1) (n:=192) (m:=18) (z:=(-1338)) (w:=282) s38749x0_1 s38749x1_2
private theorem p38749x0_1 : Sum (page 38749) 0 32 23771 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38749x1_2 : Sum (page 38749) 32 32 (-19237) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38749x0_2 : Sum (page 38749) 0 64 4534 := join (a:=0) (n:=32) (m:=32) (z:=23771) (w:=(-19237)) p38749x0_1 p38749x1_2
private theorem p38749x2_3 : Sum (page 38749) 64 32 (-24433) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38749x3_4 : Sum (page 38749) 96 24 29146 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38749x2_4 : Sum (page 38749) 64 56 4713 := join (a:=64) (n:=32) (m:=24) (z:=(-24433)) (w:=29146) p38749x2_3 p38749x3_4
private theorem p38749x0_4 : Sum (page 38749) 0 120 9247 := join (a:=0) (n:=64) (m:=56) (z:=4534) (w:=4713) p38749x0_2 p38749x2_4
private theorem r38749 : Mixed 38749 38750 := rect_one (certify (K:=210) (blocks:=120) (s:=(-1056)) (t:=9247) (by decide +kernel) s38749x0_2 p38749x0_4 (by decide +kernel))
private theorem g38749 : Mixed 38750 38767 := from_sparse (skip_interval (n:=17) (w:=0x202810120229820e202018100a02058800602) (by decide +kernel))
private theorem s38767x0_1 : Sum (candidate 38767) 1 192 (-1329) := checked (by decide +kernel)
private theorem s38767x1_2 : Sum (candidate 38767) 193 17 274 := checked (by decide +kernel)
private theorem s38767x0_2 : Sum (candidate 38767) 1 209 (-1055) := join (a:=1) (n:=192) (m:=17) (z:=(-1329)) (w:=274) s38767x0_1 s38767x1_2
private theorem p38767x0_1 : Sum (page 38767) 0 32 23794 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38767x1_2 : Sum (page 38767) 32 32 (-19208) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38767x0_2 : Sum (page 38767) 0 64 4586 := join (a:=0) (n:=32) (m:=32) (z:=23794) (w:=(-19208)) p38767x0_1 p38767x1_2
private theorem p38767x2_3 : Sum (page 38767) 64 32 (-24433) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38767x3_4 : Sum (page 38767) 96 24 29054 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38767x2_4 : Sum (page 38767) 64 56 4621 := join (a:=64) (n:=32) (m:=24) (z:=(-24433)) (w:=29054) p38767x2_3 p38767x3_4
private theorem p38767x0_4 : Sum (page 38767) 0 120 9207 := join (a:=0) (n:=64) (m:=56) (z:=4586) (w:=4621) p38767x0_2 p38767x2_4
private theorem r38767 : Mixed 38767 38768 := rect_one (certify (K:=209) (blocks:=120) (s:=(-1055)) (t:=9207) (by decide +kernel) s38767x0_2 p38767x0_4 (by decide +kernel))
private theorem g38767 : Mixed 38768 38783 := from_sparse (skip_interval (n:=15) (w:=0x81204068082208018080e04448080610) (by decide +kernel))
private theorem s38783x0_1 : Sum (candidate 38783) 1 192 (-1328) := checked (by decide +kernel)
private theorem s38783x1_2 : Sum (candidate 38783) 193 19 381 := checked (by decide +kernel)
private theorem s38783x0_2 : Sum (candidate 38783) 1 211 (-947) := join (a:=1) (n:=192) (m:=19) (z:=(-1328)) (w:=381) s38783x0_1 s38783x1_2
private theorem p38783x0_1 : Sum (page 38783) 0 32 23733 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38783x1_2 : Sum (page 38783) 32 32 (-19094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38783x0_2 : Sum (page 38783) 0 64 4639 := join (a:=0) (n:=32) (m:=32) (z:=23733) (w:=(-19094)) p38783x0_1 p38783x1_2
private theorem p38783x2_3 : Sum (page 38783) 64 32 (-24475) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38783x3_4 : Sum (page 38783) 96 23 34077 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38783x2_4 : Sum (page 38783) 64 55 9602 := join (a:=64) (n:=32) (m:=23) (z:=(-24475)) (w:=34077) p38783x2_3 p38783x3_4
private theorem p38783x0_4 : Sum (page 38783) 0 119 14241 := join (a:=0) (n:=64) (m:=55) (z:=4639) (w:=9602) p38783x0_2 p38783x2_4
private theorem r38783 : Mixed 38783 38784 := rect_one (certify (K:=211) (blocks:=119) (s:=(-947)) (t:=14241) (by decide +kernel) s38783x0_2 p38783x0_4 (by decide +kernel))
private theorem g38783 : Mixed 38784 38791 := from_sparse (skip_interval (n:=7) (w:=0x89e04018080a80) (by decide +kernel))
private theorem s38791x0_1 : Sum (candidate 38791) 1 192 (-1350) := checked (by decide +kernel)
private theorem s38791x1_2 : Sum (candidate 38791) 193 19 346 := checked (by decide +kernel)
private theorem s38791x0_2 : Sum (candidate 38791) 1 211 (-1004) := join (a:=1) (n:=192) (m:=19) (z:=(-1350)) (w:=346) s38791x0_1 s38791x1_2
private theorem p38791x0_1 : Sum (page 38791) 0 32 23749 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38791x1_2 : Sum (page 38791) 32 32 (-19101) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38791x0_2 : Sum (page 38791) 0 64 4648 := join (a:=0) (n:=32) (m:=32) (z:=23749) (w:=(-19101)) p38791x0_1 p38791x1_2
private theorem p38791x2_3 : Sum (page 38791) 64 32 (-24458) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38791x3_4 : Sum (page 38791) 96 23 34108 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38791x2_4 : Sum (page 38791) 64 55 9650 := join (a:=64) (n:=32) (m:=23) (z:=(-24458)) (w:=34108) p38791x2_3 p38791x3_4
private theorem p38791x0_4 : Sum (page 38791) 0 119 14298 := join (a:=0) (n:=64) (m:=55) (z:=4648) (w:=9650) p38791x0_2 p38791x2_4
private theorem r38791 : Mixed 38791 38792 := rect_one (certify (K:=211) (blocks:=119) (s:=(-1004)) (t:=14298) (by decide +kernel) s38791x0_2 p38791x0_4 (by decide +kernel))
private theorem g38791 : Mixed 38792 38803 := from_sparse (skip_interval (n:=11) (w:=0x80e10288081604028080608) (by decide +kernel))
private theorem s38803x0_1 : Sum (candidate 38803) 1 192 (-1409) := checked (by decide +kernel)
private theorem s38803x1_2 : Sum (candidate 38803) 193 19 377 := checked (by decide +kernel)
private theorem s38803x0_2 : Sum (candidate 38803) 1 211 (-1032) := join (a:=1) (n:=192) (m:=19) (z:=(-1409)) (w:=377) s38803x0_1 s38803x1_2
private theorem p38803x0_1 : Sum (page 38803) 0 32 23715 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38803x1_2 : Sum (page 38803) 32 32 (-19067) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38803x0_2 : Sum (page 38803) 0 64 4648 := join (a:=0) (n:=32) (m:=32) (z:=23715) (w:=(-19067)) p38803x0_1 p38803x1_2
private theorem p38803x2_3 : Sum (page 38803) 64 32 (-24422) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38803x3_4 : Sum (page 38803) 96 23 34100 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38803x2_4 : Sum (page 38803) 64 55 9678 := join (a:=64) (n:=32) (m:=23) (z:=(-24422)) (w:=34100) p38803x2_3 p38803x3_4
private theorem p38803x0_4 : Sum (page 38803) 0 119 14326 := join (a:=0) (n:=64) (m:=55) (z:=4648) (w:=9678) p38803x0_2 p38803x2_4
private theorem r38803 : Mixed 38803 38804 := rect_one (certify (K:=211) (blocks:=119) (s:=(-1032)) (t:=14326) (by decide +kernel) s38803x0_2 p38803x0_4 (by decide +kernel))
private theorem g38803 : Mixed 38804 38809 := from_sparse (skip_interval (n:=5) (w:=0x84b8080604) (by decide +kernel))
private theorem s38809x0_1 : Sum (candidate 38809) 1 192 (-1367) := checked (by decide +kernel)
private theorem s38809x1_2 : Sum (candidate 38809) 193 19 389 := checked (by decide +kernel)
private theorem s38809x0_2 : Sum (candidate 38809) 1 211 (-978) := join (a:=1) (n:=192) (m:=19) (z:=(-1367)) (w:=389) s38809x0_1 s38809x1_2
private theorem p38809x0_1 : Sum (page 38809) 0 32 23732 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38809x1_2 : Sum (page 38809) 32 32 (-19135) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38809x0_2 : Sum (page 38809) 0 64 4597 := join (a:=0) (n:=32) (m:=32) (z:=23732) (w:=(-19135)) p38809x0_1 p38809x1_2
private theorem p38809x2_3 : Sum (page 38809) 64 32 (-24425) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38809x3_4 : Sum (page 38809) 96 23 34100 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38809x2_4 : Sum (page 38809) 64 55 9675 := join (a:=64) (n:=32) (m:=23) (z:=(-24425)) (w:=34100) p38809x2_3 p38809x3_4
private theorem p38809x0_4 : Sum (page 38809) 0 119 14272 := join (a:=0) (n:=64) (m:=55) (z:=4597) (w:=9675) p38809x0_2 p38809x2_4
private theorem r38809 : Mixed 38809 38810 := rect_one (certify (K:=211) (blocks:=119) (s:=(-978)) (t:=14272) (by decide +kernel) s38809x0_2 p38809x0_4 (by decide +kernel))
private theorem g38809 : Mixed 38810 38821 := from_sparse (skip_interval (n:=11) (w:=0x101602048800a02128100602) (by decide +kernel))
private theorem s38821x0_1 : Sum (candidate 38821) 1 192 (-1432) := checked (by decide +kernel)
private theorem s38821x1_2 : Sum (candidate 38821) 193 19 371 := checked (by decide +kernel)
private theorem s38821x0_2 : Sum (candidate 38821) 1 211 (-1061) := join (a:=1) (n:=192) (m:=19) (z:=(-1432)) (w:=371) s38821x0_1 s38821x1_2
private theorem p38821x0_1 : Sum (page 38821) 0 32 23753 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38821x1_2 : Sum (page 38821) 32 32 (-19113) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38821x0_2 : Sum (page 38821) 0 64 4640 := join (a:=0) (n:=32) (m:=32) (z:=23753) (w:=(-19113)) p38821x0_1 p38821x1_2
private theorem p38821x2_3 : Sum (page 38821) 64 32 (-24344) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38821x3_4 : Sum (page 38821) 96 23 34059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38821x2_4 : Sum (page 38821) 64 55 9715 := join (a:=64) (n:=32) (m:=23) (z:=(-24344)) (w:=34059) p38821x2_3 p38821x3_4
private theorem p38821x0_4 : Sum (page 38821) 0 119 14355 := join (a:=0) (n:=64) (m:=55) (z:=4640) (w:=9715) p38821x0_2 p38821x2_4
private theorem r38821 : Mixed 38821 38822 := rect_one (certify (K:=211) (blocks:=119) (s:=(-1061)) (t:=14355) (by decide +kernel) s38821x0_2 p38821x0_4 (by decide +kernel))
private theorem g38821 : Mixed 38822 38833 := from_sparse (skip_interval (n:=11) (w:=0x401a020181052020c8200602) (by decide +kernel))
private theorem s38833x0_1 : Sum (candidate 38833) 1 192 (-1383) := checked (by decide +kernel)
private theorem s38833x1_2 : Sum (candidate 38833) 193 19 375 := checked (by decide +kernel)
private theorem s38833x0_2 : Sum (candidate 38833) 1 211 (-1008) := join (a:=1) (n:=192) (m:=19) (z:=(-1383)) (w:=375) s38833x0_1 s38833x1_2
private theorem p38833x0_1 : Sum (page 38833) 0 32 23728 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38833x1_2 : Sum (page 38833) 32 32 (-19153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38833x0_2 : Sum (page 38833) 0 64 4575 := join (a:=0) (n:=32) (m:=32) (z:=23728) (w:=(-19153)) p38833x0_1 p38833x1_2
private theorem p38833x2_3 : Sum (page 38833) 64 32 (-24344) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38833x3_4 : Sum (page 38833) 96 23 34071 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38833x2_4 : Sum (page 38833) 64 55 9727 := join (a:=64) (n:=32) (m:=23) (z:=(-24344)) (w:=34071) p38833x2_3 p38833x3_4
private theorem p38833x0_4 : Sum (page 38833) 0 119 14302 := join (a:=0) (n:=64) (m:=55) (z:=4575) (w:=9727) p38833x0_2 p38833x2_4
private theorem r38833 : Mixed 38833 38834 := rect_one (certify (K:=211) (blocks:=119) (s:=(-1008)) (t:=14302) (by decide +kernel) s38833x0_2 p38833x0_4 (by decide +kernel))
private theorem g38833 : Mixed 38834 38839 := from_sparse (skip_interval (n:=5) (w:=0x2238101202) (by decide +kernel))
private theorem s38839x0_1 : Sum (candidate 38839) 1 192 (-1435) := checked (by decide +kernel)
private theorem s38839x1_2 : Sum (candidate 38839) 193 19 382 := checked (by decide +kernel)
private theorem s38839x0_2 : Sum (candidate 38839) 1 211 (-1053) := join (a:=1) (n:=192) (m:=19) (z:=(-1435)) (w:=382) s38839x0_1 s38839x1_2
private theorem p38839x0_1 : Sum (page 38839) 0 32 23666 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38839x1_2 : Sum (page 38839) 32 32 (-19083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38839x0_2 : Sum (page 38839) 0 64 4583 := join (a:=0) (n:=32) (m:=32) (z:=23666) (w:=(-19083)) p38839x0_1 p38839x1_2
private theorem p38839x2_3 : Sum (page 38839) 64 32 (-24316) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38839x3_4 : Sum (page 38839) 96 23 34080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38839x2_4 : Sum (page 38839) 64 55 9764 := join (a:=64) (n:=32) (m:=23) (z:=(-24316)) (w:=34080) p38839x2_3 p38839x3_4
private theorem p38839x0_4 : Sum (page 38839) 0 119 14347 := join (a:=0) (n:=64) (m:=55) (z:=4583) (w:=9764) p38839x0_2 p38839x2_4
private theorem r38839 : Mixed 38839 38840 := rect_one (certify (K:=211) (blocks:=119) (s:=(-1053)) (t:=14347) (by decide +kernel) s38839x0_2 p38839x0_4 (by decide +kernel))
private theorem g38839 : Mixed 38840 38851 := from_sparse (skip_interval (n:=11) (w:=0x86a40018080a04038080608) (by decide +kernel))
private theorem s38851x0_1 : Sum (candidate 38851) 1 192 (-1357) := checked (by decide +kernel)
private theorem s38851x1_2 : Sum (candidate 38851) 193 19 364 := checked (by decide +kernel)
private theorem s38851x0_2 : Sum (candidate 38851) 1 211 (-993) := join (a:=1) (n:=192) (m:=19) (z:=(-1357)) (w:=364) s38851x0_1 s38851x1_2
private theorem p38851x0_1 : Sum (page 38851) 0 32 23722 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38851x1_2 : Sum (page 38851) 32 32 (-19160) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38851x0_2 : Sum (page 38851) 0 64 4562 := join (a:=0) (n:=32) (m:=32) (z:=23722) (w:=(-19160)) p38851x0_1 p38851x1_2
private theorem p38851x2_3 : Sum (page 38851) 64 32 (-24360) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38851x3_4 : Sum (page 38851) 96 23 34085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38851x2_4 : Sum (page 38851) 64 55 9725 := join (a:=64) (n:=32) (m:=23) (z:=(-24360)) (w:=34085) p38851x2_3 p38851x3_4
private theorem p38851x0_4 : Sum (page 38851) 0 119 14287 := join (a:=0) (n:=64) (m:=55) (z:=4562) (w:=9725) p38851x0_2 p38851x2_4
private theorem r38851 : Mixed 38851 38852 := rect_one (certify (K:=211) (blocks:=119) (s:=(-993)) (t:=14287) (by decide +kernel) s38851x0_2 p38851x0_4 (by decide +kernel))
private theorem g38851 : Mixed 38852 38861 := from_sparse (skip_interval (n:=9) (w:=0x4018086208028083604) (by decide +kernel))
private theorem s38861x0_1 : Sum (candidate 38861) 1 192 (-1341) := checked (by decide +kernel)
private theorem s38861x1_2 : Sum (candidate 38861) 193 19 358 := checked (by decide +kernel)
private theorem s38861x0_2 : Sum (candidate 38861) 1 211 (-983) := join (a:=1) (n:=192) (m:=19) (z:=(-1341)) (w:=358) s38861x0_1 s38861x1_2
private theorem p38861x0_1 : Sum (page 38861) 0 32 23714 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38861x1_2 : Sum (page 38861) 32 32 (-19186) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38861x0_2 : Sum (page 38861) 0 64 4528 := join (a:=0) (n:=32) (m:=32) (z:=23714) (w:=(-19186)) p38861x0_1 p38861x1_2
private theorem p38861x2_3 : Sum (page 38861) 64 32 (-24315) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38861x3_4 : Sum (page 38861) 96 23 34064 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38861x2_4 : Sum (page 38861) 64 55 9749 := join (a:=64) (n:=32) (m:=23) (z:=(-24315)) (w:=34064) p38861x2_3 p38861x3_4
private theorem p38861x0_4 : Sum (page 38861) 0 119 14277 := join (a:=0) (n:=64) (m:=55) (z:=4528) (w:=9749) p38861x0_2 p38861x2_4
private theorem r38861 : Mixed 38861 38862 := rect_one (certify (K:=211) (blocks:=119) (s:=(-983)) (t:=14277) (by decide +kernel) s38861x0_2 p38861x0_4 (by decide +kernel))
private theorem g38861 : Mixed 38862 38867 := from_sparse (skip_interval (n:=5) (w:=0x2018401602) (by decide +kernel))
private theorem s38867x0_1 : Sum (candidate 38867) 1 192 (-1343) := checked (by decide +kernel)
private theorem s38867x1_2 : Sum (candidate 38867) 193 19 376 := checked (by decide +kernel)
private theorem s38867x0_2 : Sum (candidate 38867) 1 211 (-967) := join (a:=1) (n:=192) (m:=19) (z:=(-1343)) (w:=376) s38867x0_1 s38867x1_2
private theorem p38867x0_1 : Sum (page 38867) 0 32 23677 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38867x1_2 : Sum (page 38867) 32 32 (-19108) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38867x0_2 : Sum (page 38867) 0 64 4569 := join (a:=0) (n:=32) (m:=32) (z:=23677) (w:=(-19108)) p38867x0_1 p38867x1_2
private theorem p38867x2_3 : Sum (page 38867) 64 32 (-24349) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38867x3_4 : Sum (page 38867) 96 23 34041 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38867x2_4 : Sum (page 38867) 64 55 9692 := join (a:=64) (n:=32) (m:=23) (z:=(-24349)) (w:=34041) p38867x2_3 p38867x3_4
private theorem p38867x0_4 : Sum (page 38867) 0 119 14261 := join (a:=0) (n:=64) (m:=55) (z:=4569) (w:=9692) p38867x0_2 p38867x2_4
private theorem r38867 : Mixed 38867 38868 := rect_one (certify (K:=211) (blocks:=119) (s:=(-967)) (t:=14261) (by decide +kernel) s38867x0_2 p38867x0_4 (by decide +kernel))
private theorem g38867 : Mixed 38868 38873 := from_sparse (skip_interval (n:=5) (w:=0x8048085e04) (by decide +kernel))
private theorem h0_1 : Mixed 38351 38352 := r38351
private theorem h1_2 : Mixed 38352 38371 := g38351
private theorem h2_3 : Mixed 38371 38372 := r38371
private theorem h1_3 : Mixed 38352 38372 := mixed_join (b:=38371) h1_2 h2_3
private theorem h0_3 : Mixed 38351 38372 := mixed_join (b:=38352) h0_1 h1_3
private theorem h3_4 : Mixed 38372 38377 := g38371
private theorem h4_5 : Mixed 38377 38378 := r38377
private theorem h5_6 : Mixed 38378 38393 := g38377
private theorem h4_6 : Mixed 38377 38393 := mixed_join (b:=38378) h4_5 h5_6
private theorem h3_6 : Mixed 38372 38393 := mixed_join (b:=38377) h3_4 h4_6
private theorem h0_6 : Mixed 38351 38393 := mixed_join (b:=38372) h0_3 h3_6
private theorem h6_7 : Mixed 38393 38394 := r38393
private theorem h7_8 : Mixed 38394 38431 := g38393
private theorem h8_9 : Mixed 38431 38432 := r38431
private theorem h7_9 : Mixed 38394 38432 := mixed_join (b:=38431) h7_8 h8_9
private theorem h6_9 : Mixed 38393 38432 := mixed_join (b:=38394) h6_7 h7_9
private theorem h9_10 : Mixed 38432 38447 := g38431
private theorem h10_11 : Mixed 38447 38448 := r38447
private theorem h11_12 : Mixed 38448 38449 := g38447
private theorem h10_12 : Mixed 38447 38449 := mixed_join (b:=38448) h10_11 h11_12
private theorem h9_12 : Mixed 38432 38449 := mixed_join (b:=38447) h9_10 h10_12
private theorem h6_12 : Mixed 38393 38449 := mixed_join (b:=38432) h6_9 h9_12
private theorem h0_12 : Mixed 38351 38449 := mixed_join (b:=38393) h0_6 h6_12
private theorem h12_13 : Mixed 38449 38450 := r38449
private theorem h13_14 : Mixed 38450 38453 := g38449
private theorem h14_15 : Mixed 38453 38454 := r38453
private theorem h13_15 : Mixed 38450 38454 := mixed_join (b:=38453) h13_14 h14_15
private theorem h12_15 : Mixed 38449 38454 := mixed_join (b:=38450) h12_13 h13_15
private theorem h15_16 : Mixed 38454 38459 := g38453
private theorem h16_17 : Mixed 38459 38460 := r38459
private theorem h17_18 : Mixed 38460 38461 := g38459
private theorem h16_18 : Mixed 38459 38461 := mixed_join (b:=38460) h16_17 h17_18
private theorem h15_18 : Mixed 38454 38461 := mixed_join (b:=38459) h15_16 h16_18
private theorem h12_18 : Mixed 38449 38461 := mixed_join (b:=38454) h12_15 h15_18
private theorem h18_19 : Mixed 38461 38462 := r38461
private theorem h19_20 : Mixed 38462 38501 := g38461
private theorem h20_21 : Mixed 38501 38502 := r38501
private theorem h19_21 : Mixed 38462 38502 := mixed_join (b:=38501) h19_20 h20_21
private theorem h18_21 : Mixed 38461 38502 := mixed_join (b:=38462) h18_19 h19_21
private theorem h21_22 : Mixed 38502 38543 := g38501
private theorem h22_23 : Mixed 38543 38544 := r38543
private theorem h23_24 : Mixed 38544 38557 := g38543
private theorem h22_24 : Mixed 38543 38557 := mixed_join (b:=38544) h22_23 h23_24
private theorem h21_24 : Mixed 38502 38557 := mixed_join (b:=38543) h21_22 h22_24
private theorem h18_24 : Mixed 38461 38557 := mixed_join (b:=38502) h18_21 h21_24
private theorem h12_24 : Mixed 38449 38557 := mixed_join (b:=38461) h12_18 h18_24
private theorem h0_24 : Mixed 38351 38557 := mixed_join (b:=38449) h0_12 h12_24
private theorem h24_25 : Mixed 38557 38558 := r38557
private theorem h25_26 : Mixed 38558 38561 := g38557
private theorem h26_27 : Mixed 38561 38562 := r38561
private theorem h25_27 : Mixed 38558 38562 := mixed_join (b:=38561) h25_26 h26_27
private theorem h24_27 : Mixed 38557 38562 := mixed_join (b:=38558) h24_25 h25_27
private theorem h27_28 : Mixed 38562 38567 := g38561
private theorem h28_29 : Mixed 38567 38568 := r38567
private theorem h29_30 : Mixed 38568 38569 := g38567
private theorem h28_30 : Mixed 38567 38569 := mixed_join (b:=38568) h28_29 h29_30
private theorem h27_30 : Mixed 38562 38569 := mixed_join (b:=38567) h27_28 h28_30
private theorem h24_30 : Mixed 38557 38569 := mixed_join (b:=38562) h24_27 h27_30
private theorem h30_31 : Mixed 38569 38570 := r38569
private theorem h31_32 : Mixed 38570 38593 := g38569
private theorem h32_33 : Mixed 38593 38594 := r38593
private theorem h31_33 : Mixed 38570 38594 := mixed_join (b:=38593) h31_32 h32_33
private theorem h30_33 : Mixed 38569 38594 := mixed_join (b:=38570) h30_31 h31_33
private theorem h33_34 : Mixed 38594 38603 := g38593
private theorem h34_35 : Mixed 38603 38604 := r38603
private theorem h35_36 : Mixed 38604 38609 := g38603
private theorem h34_36 : Mixed 38603 38609 := mixed_join (b:=38604) h34_35 h35_36
private theorem h33_36 : Mixed 38594 38609 := mixed_join (b:=38603) h33_34 h34_36
private theorem h30_36 : Mixed 38569 38609 := mixed_join (b:=38594) h30_33 h33_36
private theorem h24_36 : Mixed 38557 38609 := mixed_join (b:=38569) h24_30 h30_36
private theorem h36_37 : Mixed 38609 38610 := r38609
private theorem h37_38 : Mixed 38610 38611 := g38609
private theorem h38_39 : Mixed 38611 38612 := r38611
private theorem h37_39 : Mixed 38610 38612 := mixed_join (b:=38611) h37_38 h38_39
private theorem h36_39 : Mixed 38609 38612 := mixed_join (b:=38610) h36_37 h37_39
private theorem h39_40 : Mixed 38612 38629 := g38611
private theorem h40_41 : Mixed 38629 38630 := r38629
private theorem h41_42 : Mixed 38630 38639 := g38629
private theorem h40_42 : Mixed 38629 38639 := mixed_join (b:=38630) h40_41 h41_42
private theorem h39_42 : Mixed 38612 38639 := mixed_join (b:=38629) h39_40 h40_42
private theorem h36_42 : Mixed 38609 38639 := mixed_join (b:=38612) h36_39 h39_42
private theorem h42_43 : Mixed 38639 38640 := r38639
private theorem h43_44 : Mixed 38640 38651 := g38639
private theorem h44_45 : Mixed 38651 38652 := r38651
private theorem h43_45 : Mixed 38640 38652 := mixed_join (b:=38651) h43_44 h44_45
private theorem h42_45 : Mixed 38639 38652 := mixed_join (b:=38640) h42_43 h43_45
private theorem h45_46 : Mixed 38652 38653 := g38651
private theorem h46_47 : Mixed 38653 38654 := r38653
private theorem h47_48 : Mixed 38654 38669 := g38653
private theorem h46_48 : Mixed 38653 38669 := mixed_join (b:=38654) h46_47 h47_48
private theorem h45_48 : Mixed 38652 38669 := mixed_join (b:=38653) h45_46 h46_48
private theorem h42_48 : Mixed 38639 38669 := mixed_join (b:=38652) h42_45 h45_48
private theorem h36_48 : Mixed 38609 38669 := mixed_join (b:=38639) h36_42 h42_48
private theorem h24_48 : Mixed 38557 38669 := mixed_join (b:=38609) h24_36 h36_48
private theorem h0_48 : Mixed 38351 38669 := mixed_join (b:=38557) h0_24 h24_48
private theorem h48_49 : Mixed 38669 38670 := r38669
private theorem h49_50 : Mixed 38670 38671 := g38669
private theorem h50_51 : Mixed 38671 38672 := r38671
private theorem h49_51 : Mixed 38670 38672 := mixed_join (b:=38671) h49_50 h50_51
private theorem h48_51 : Mixed 38669 38672 := mixed_join (b:=38670) h48_49 h49_51
private theorem h51_52 : Mixed 38672 38677 := g38671
private theorem h52_53 : Mixed 38677 38678 := r38677
private theorem h53_54 : Mixed 38678 38693 := g38677
private theorem h52_54 : Mixed 38677 38693 := mixed_join (b:=38678) h52_53 h53_54
private theorem h51_54 : Mixed 38672 38693 := mixed_join (b:=38677) h51_52 h52_54
private theorem h48_54 : Mixed 38669 38693 := mixed_join (b:=38672) h48_51 h51_54
private theorem h54_55 : Mixed 38693 38694 := r38693
private theorem h55_56 : Mixed 38694 38699 := g38693
private theorem h56_57 : Mixed 38699 38700 := r38699
private theorem h55_57 : Mixed 38694 38700 := mixed_join (b:=38699) h55_56 h56_57
private theorem h54_57 : Mixed 38693 38700 := mixed_join (b:=38694) h54_55 h55_57
private theorem h57_58 : Mixed 38700 38707 := g38699
private theorem h58_59 : Mixed 38707 38708 := r38707
private theorem h59_60 : Mixed 38708 38711 := g38707
private theorem h58_60 : Mixed 38707 38711 := mixed_join (b:=38708) h58_59 h59_60
private theorem h57_60 : Mixed 38700 38711 := mixed_join (b:=38707) h57_58 h58_60
private theorem h54_60 : Mixed 38693 38711 := mixed_join (b:=38700) h54_57 h57_60
private theorem h48_60 : Mixed 38669 38711 := mixed_join (b:=38693) h48_54 h54_60
private theorem h60_61 : Mixed 38711 38712 := r38711
private theorem h61_62 : Mixed 38712 38713 := g38711
private theorem h62_63 : Mixed 38713 38714 := r38713
private theorem h61_63 : Mixed 38712 38714 := mixed_join (b:=38713) h61_62 h62_63
private theorem h60_63 : Mixed 38711 38714 := mixed_join (b:=38712) h60_61 h61_63
private theorem h63_64 : Mixed 38714 38723 := g38713
private theorem h64_65 : Mixed 38723 38724 := r38723
private theorem h65_66 : Mixed 38724 38729 := g38723
private theorem h64_66 : Mixed 38723 38729 := mixed_join (b:=38724) h64_65 h65_66
private theorem h63_66 : Mixed 38714 38729 := mixed_join (b:=38723) h63_64 h64_66
private theorem h60_66 : Mixed 38711 38729 := mixed_join (b:=38714) h60_63 h63_66
private theorem h66_67 : Mixed 38729 38730 := r38729
private theorem h67_68 : Mixed 38730 38737 := g38729
private theorem h68_69 : Mixed 38737 38738 := r38737
private theorem h67_69 : Mixed 38730 38738 := mixed_join (b:=38737) h67_68 h68_69
private theorem h66_69 : Mixed 38729 38738 := mixed_join (b:=38730) h66_67 h67_69
private theorem h69_70 : Mixed 38738 38747 := g38737
private theorem h70_71 : Mixed 38747 38748 := r38747
private theorem h71_72 : Mixed 38748 38749 := g38747
private theorem h70_72 : Mixed 38747 38749 := mixed_join (b:=38748) h70_71 h71_72
private theorem h69_72 : Mixed 38738 38749 := mixed_join (b:=38747) h69_70 h70_72
private theorem h66_72 : Mixed 38729 38749 := mixed_join (b:=38738) h66_69 h69_72
private theorem h60_72 : Mixed 38711 38749 := mixed_join (b:=38729) h60_66 h66_72
private theorem h48_72 : Mixed 38669 38749 := mixed_join (b:=38711) h48_60 h60_72
private theorem h72_73 : Mixed 38749 38750 := r38749
private theorem h73_74 : Mixed 38750 38767 := g38749
private theorem h74_75 : Mixed 38767 38768 := r38767
private theorem h73_75 : Mixed 38750 38768 := mixed_join (b:=38767) h73_74 h74_75
private theorem h72_75 : Mixed 38749 38768 := mixed_join (b:=38750) h72_73 h73_75
private theorem h75_76 : Mixed 38768 38783 := g38767
private theorem h76_77 : Mixed 38783 38784 := r38783
private theorem h77_78 : Mixed 38784 38791 := g38783
private theorem h76_78 : Mixed 38783 38791 := mixed_join (b:=38784) h76_77 h77_78
private theorem h75_78 : Mixed 38768 38791 := mixed_join (b:=38783) h75_76 h76_78
private theorem h72_78 : Mixed 38749 38791 := mixed_join (b:=38768) h72_75 h75_78
private theorem h78_79 : Mixed 38791 38792 := r38791
private theorem h79_80 : Mixed 38792 38803 := g38791
private theorem h80_81 : Mixed 38803 38804 := r38803
private theorem h79_81 : Mixed 38792 38804 := mixed_join (b:=38803) h79_80 h80_81
private theorem h78_81 : Mixed 38791 38804 := mixed_join (b:=38792) h78_79 h79_81
private theorem h81_82 : Mixed 38804 38809 := g38803
private theorem h82_83 : Mixed 38809 38810 := r38809
private theorem h83_84 : Mixed 38810 38821 := g38809
private theorem h82_84 : Mixed 38809 38821 := mixed_join (b:=38810) h82_83 h83_84
private theorem h81_84 : Mixed 38804 38821 := mixed_join (b:=38809) h81_82 h82_84
private theorem h78_84 : Mixed 38791 38821 := mixed_join (b:=38804) h78_81 h81_84
private theorem h72_84 : Mixed 38749 38821 := mixed_join (b:=38791) h72_78 h78_84
private theorem h84_85 : Mixed 38821 38822 := r38821
private theorem h85_86 : Mixed 38822 38833 := g38821
private theorem h86_87 : Mixed 38833 38834 := r38833
private theorem h85_87 : Mixed 38822 38834 := mixed_join (b:=38833) h85_86 h86_87
private theorem h84_87 : Mixed 38821 38834 := mixed_join (b:=38822) h84_85 h85_87
private theorem h87_88 : Mixed 38834 38839 := g38833
private theorem h88_89 : Mixed 38839 38840 := r38839
private theorem h89_90 : Mixed 38840 38851 := g38839
private theorem h88_90 : Mixed 38839 38851 := mixed_join (b:=38840) h88_89 h89_90
private theorem h87_90 : Mixed 38834 38851 := mixed_join (b:=38839) h87_88 h88_90
private theorem h84_90 : Mixed 38821 38851 := mixed_join (b:=38834) h84_87 h87_90
private theorem h90_91 : Mixed 38851 38852 := r38851
private theorem h91_92 : Mixed 38852 38861 := g38851
private theorem h92_93 : Mixed 38861 38862 := r38861
private theorem h91_93 : Mixed 38852 38862 := mixed_join (b:=38861) h91_92 h92_93
private theorem h90_93 : Mixed 38851 38862 := mixed_join (b:=38852) h90_91 h91_93
private theorem h93_94 : Mixed 38862 38867 := g38861
private theorem h94_95 : Mixed 38867 38868 := r38867
private theorem h95_96 : Mixed 38868 38873 := g38867
private theorem h94_96 : Mixed 38867 38873 := mixed_join (b:=38868) h94_95 h95_96
private theorem h93_96 : Mixed 38862 38873 := mixed_join (b:=38867) h93_94 h94_96
private theorem h90_96 : Mixed 38851 38873 := mixed_join (b:=38862) h90_93 h93_96
private theorem h84_96 : Mixed 38821 38873 := mixed_join (b:=38851) h84_90 h90_96
private theorem h72_96 : Mixed 38749 38873 := mixed_join (b:=38821) h72_84 h84_96
private theorem h48_96 : Mixed 38669 38873 := mixed_join (b:=38749) h48_72 h72_96
private theorem h0_96 : Mixed 38351 38873 := mixed_join (b:=38669) h0_48 h48_96
public theorem rows : Mixed 38351 38873 := h0_96
end ButheNumeric.Rect.RectGroup086
