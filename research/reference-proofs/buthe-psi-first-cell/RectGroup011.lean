module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup011
private theorem s3517x0_1 : Sum (candidate 3517) 1 192 545 := checked (by decide +kernel)
private theorem s3517x1_2 : Sum (candidate 3517) 193 192 (-4408) := checked (by decide +kernel)
private theorem s3517x0_2 : Sum (candidate 3517) 1 384 (-3863) := join (a:=1) (n:=192) (m:=192) (z:=545) (w:=(-4408)) s3517x0_1 s3517x1_2
private theorem s3517x2_3 : Sum (candidate 3517) 385 192 (-1794) := checked (by decide +kernel)
private theorem s3517x3_4 : Sum (candidate 3517) 577 125 9343 := checked (by decide +kernel)
private theorem s3517x2_4 : Sum (candidate 3517) 385 317 7549 := join (a:=385) (n:=192) (m:=125) (z:=(-1794)) (w:=9343) s3517x2_3 s3517x3_4
private theorem s3517x0_4 : Sum (candidate 3517) 1 701 3686 := join (a:=1) (n:=384) (m:=317) (z:=(-3863)) (w:=7549) s3517x0_2 s3517x2_4
private theorem p3517x0_1 : Sum (page 3517) 0 32 261869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3517x1_2 : Sum (page 3517) 32 32 (-211024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3517x2_3 : Sum (page 3517) 64 32 (-269589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3517x1_3 : Sum (page 3517) 32 64 (-480613) := join (a:=32) (n:=32) (m:=32) (z:=(-211024)) (w:=(-269589)) p3517x1_2 p3517x2_3
private theorem p3517x0_3 : Sum (page 3517) 0 96 (-218744) := join (a:=0) (n:=32) (m:=64) (z:=261869) (w:=(-480613)) p3517x0_1 p3517x1_3
private theorem p3517x3_4 : Sum (page 3517) 96 32 191320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3517x4_5 : Sum (page 3517) 128 32 28370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3517x5_6 : Sum (page 3517) 160 32 9158 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3517x4_6 : Sum (page 3517) 128 64 37528 := join (a:=128) (n:=32) (m:=32) (z:=28370) (w:=9158) p3517x4_5 p3517x5_6
private theorem p3517x3_6 : Sum (page 3517) 96 96 228848 := join (a:=96) (n:=32) (m:=64) (z:=191320) (w:=37528) p3517x3_4 p3517x4_6
private theorem p3517x0_6 : Sum (page 3517) 0 192 10104 := join (a:=0) (n:=96) (m:=96) (z:=(-218744)) (w:=228848) p3517x0_3 p3517x3_6
private theorem p3517x6_7 : Sum (page 3517) 192 32 (-124625) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3517x7_8 : Sum (page 3517) 224 32 137482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3517x8_9 : Sum (page 3517) 256 32 111623 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3517x7_9 : Sum (page 3517) 224 64 249105 := join (a:=224) (n:=32) (m:=32) (z:=137482) (w:=111623) p3517x7_8 p3517x8_9
private theorem p3517x6_9 : Sum (page 3517) 192 96 124480 := join (a:=192) (n:=32) (m:=64) (z:=(-124625)) (w:=249105) p3517x6_7 p3517x7_9
private theorem p3517x9_10 : Sum (page 3517) 288 32 (-198032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3517x10_11 : Sum (page 3517) 320 32 (-63881) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3517x9_11 : Sum (page 3517) 288 64 (-261913) := join (a:=288) (n:=32) (m:=32) (z:=(-198032)) (w:=(-63881)) p3517x9_10 p3517x10_11
private theorem p3517x11_12 : Sum (page 3517) 352 32 119094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3517x12_13 : Sum (page 3517) 384 12 47311 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3517x11_13 : Sum (page 3517) 352 44 166405 := join (a:=352) (n:=32) (m:=12) (z:=119094) (w:=47311) p3517x11_12 p3517x12_13
private theorem p3517x9_13 : Sum (page 3517) 288 108 (-95508) := join (a:=288) (n:=64) (m:=44) (z:=(-261913)) (w:=166405) p3517x9_11 p3517x11_13
private theorem p3517x6_13 : Sum (page 3517) 192 204 28972 := join (a:=192) (n:=96) (m:=108) (z:=124480) (w:=(-95508)) p3517x6_9 p3517x9_13
private theorem p3517x0_13 : Sum (page 3517) 0 396 39076 := join (a:=0) (n:=192) (m:=204) (z:=10104) (w:=28972) p3517x0_6 p3517x6_13
private theorem r3517 : Mixed 3517 3518 := rect_one (certify (K:=701) (blocks:=396) (s:=3686) (t:=39076) (by decide +kernel) s3517x0_4 p3517x0_13 (by decide +kernel))
private theorem g3517 : Mixed 3518 3527 := from_sparse (skip_interval (n:=9) (w:=0x2018101a02038dc1202) (by decide +kernel))
private theorem s3527x0_1 : Sum (candidate 3527) 1 192 475 := checked (by decide +kernel)
private theorem s3527x1_2 : Sum (candidate 3527) 193 192 (-4064) := checked (by decide +kernel)
private theorem s3527x0_2 : Sum (candidate 3527) 1 384 (-3589) := join (a:=1) (n:=192) (m:=192) (z:=475) (w:=(-4064)) s3527x0_1 s3527x1_2
private theorem s3527x2_3 : Sum (candidate 3527) 385 192 (-1995) := checked (by decide +kernel)
private theorem s3527x3_4 : Sum (candidate 3527) 577 124 9549 := checked (by decide +kernel)
private theorem s3527x2_4 : Sum (candidate 3527) 385 316 7554 := join (a:=385) (n:=192) (m:=124) (z:=(-1995)) (w:=9549) s3527x2_3 s3527x3_4
private theorem s3527x0_4 : Sum (candidate 3527) 1 700 3965 := join (a:=1) (n:=384) (m:=316) (z:=(-3589)) (w:=7554) s3527x0_2 s3527x2_4
private theorem p3527x0_1 : Sum (page 3527) 0 32 261212 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3527x1_2 : Sum (page 3527) 32 32 (-210423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3527x2_3 : Sum (page 3527) 64 32 (-268964) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3527x1_3 : Sum (page 3527) 32 64 (-479387) := join (a:=32) (n:=32) (m:=32) (z:=(-210423)) (w:=(-268964)) p3527x1_2 p3527x2_3
private theorem p3527x0_3 : Sum (page 3527) 0 96 (-218175) := join (a:=0) (n:=32) (m:=64) (z:=261212) (w:=(-479387)) p3527x0_1 p3527x1_3
private theorem p3527x3_4 : Sum (page 3527) 96 32 190690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3527x4_5 : Sum (page 3527) 128 32 28394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3527x5_6 : Sum (page 3527) 160 32 9120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3527x4_6 : Sum (page 3527) 128 64 37514 := join (a:=128) (n:=32) (m:=32) (z:=28394) (w:=9120) p3527x4_5 p3527x5_6
private theorem p3527x3_6 : Sum (page 3527) 96 96 228204 := join (a:=96) (n:=32) (m:=64) (z:=190690) (w:=37514) p3527x3_4 p3527x4_6
private theorem p3527x0_6 : Sum (page 3527) 0 192 10029 := join (a:=0) (n:=96) (m:=96) (z:=(-218175)) (w:=228204) p3527x0_3 p3527x3_6
private theorem p3527x6_7 : Sum (page 3527) 192 32 (-124270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3527x7_8 : Sum (page 3527) 224 32 137129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3527x8_9 : Sum (page 3527) 256 32 111188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3527x7_9 : Sum (page 3527) 224 64 248317 := join (a:=224) (n:=32) (m:=32) (z:=137129) (w:=111188) p3527x7_8 p3527x8_9
private theorem p3527x6_9 : Sum (page 3527) 192 96 124047 := join (a:=192) (n:=32) (m:=64) (z:=(-124270)) (w:=248317) p3527x6_7 p3527x7_9
private theorem p3527x9_10 : Sum (page 3527) 288 32 (-197507) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3527x10_11 : Sum (page 3527) 320 32 (-63736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3527x9_11 : Sum (page 3527) 288 64 (-261243) := join (a:=288) (n:=32) (m:=32) (z:=(-197507)) (w:=(-63736)) p3527x9_10 p3527x10_11
private theorem p3527x11_12 : Sum (page 3527) 352 32 118758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3527x12_13 : Sum (page 3527) 384 11 29645 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3527x11_13 : Sum (page 3527) 352 43 148403 := join (a:=352) (n:=32) (m:=11) (z:=118758) (w:=29645) p3527x11_12 p3527x12_13
private theorem p3527x9_13 : Sum (page 3527) 288 107 (-112840) := join (a:=288) (n:=64) (m:=43) (z:=(-261243)) (w:=148403) p3527x9_11 p3527x11_13
private theorem p3527x6_13 : Sum (page 3527) 192 203 11207 := join (a:=192) (n:=96) (m:=107) (z:=124047) (w:=(-112840)) p3527x6_9 p3527x9_13
private theorem p3527x0_13 : Sum (page 3527) 0 395 21236 := join (a:=0) (n:=192) (m:=203) (z:=10029) (w:=11207) p3527x0_6 p3527x6_13
private theorem r3527 : Mixed 3527 3528 := rect_one (certify (K:=700) (blocks:=395) (s:=3965) (t:=21236) (by decide +kernel) s3527x0_4 p3527x0_13 (by decide +kernel))
private theorem g3527 : Mixed 3528 3529 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s3529x0_1 : Sum (candidate 3529) 1 192 413 := checked (by decide +kernel)
private theorem s3529x1_2 : Sum (candidate 3529) 193 192 (-3836) := checked (by decide +kernel)
private theorem s3529x0_2 : Sum (candidate 3529) 1 384 (-3423) := join (a:=1) (n:=192) (m:=192) (z:=413) (w:=(-3836)) s3529x0_1 s3529x1_2
private theorem s3529x2_3 : Sum (candidate 3529) 385 192 (-2113) := checked (by decide +kernel)
private theorem s3529x3_4 : Sum (candidate 3529) 577 124 9270 := checked (by decide +kernel)
private theorem s3529x2_4 : Sum (candidate 3529) 385 316 7157 := join (a:=385) (n:=192) (m:=124) (z:=(-2113)) (w:=9270) s3529x2_3 s3529x3_4
private theorem s3529x0_4 : Sum (candidate 3529) 1 700 3734 := join (a:=1) (n:=384) (m:=316) (z:=(-3423)) (w:=7157) s3529x0_2 s3529x2_4
private theorem p3529x0_1 : Sum (page 3529) 0 32 261035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3529x1_2 : Sum (page 3529) 32 32 (-210339) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3529x2_3 : Sum (page 3529) 64 32 (-268713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3529x1_3 : Sum (page 3529) 32 64 (-479052) := join (a:=32) (n:=32) (m:=32) (z:=(-210339)) (w:=(-268713)) p3529x1_2 p3529x2_3
private theorem p3529x0_3 : Sum (page 3529) 0 96 (-218017) := join (a:=0) (n:=32) (m:=64) (z:=261035) (w:=(-479052)) p3529x0_1 p3529x1_3
private theorem p3529x3_4 : Sum (page 3529) 96 32 190654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3529x4_5 : Sum (page 3529) 128 32 28328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3529x5_6 : Sum (page 3529) 160 32 9191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3529x4_6 : Sum (page 3529) 128 64 37519 := join (a:=128) (n:=32) (m:=32) (z:=28328) (w:=9191) p3529x4_5 p3529x5_6
private theorem p3529x3_6 : Sum (page 3529) 96 96 228173 := join (a:=96) (n:=32) (m:=64) (z:=190654) (w:=37519) p3529x3_4 p3529x4_6
private theorem p3529x0_6 : Sum (page 3529) 0 192 10156 := join (a:=0) (n:=96) (m:=96) (z:=(-218017)) (w:=228173) p3529x0_3 p3529x3_6
private theorem p3529x6_7 : Sum (page 3529) 192 32 (-124101) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3529x7_8 : Sum (page 3529) 224 32 137057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3529x8_9 : Sum (page 3529) 256 32 111232 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3529x7_9 : Sum (page 3529) 224 64 248289 := join (a:=224) (n:=32) (m:=32) (z:=137057) (w:=111232) p3529x7_8 p3529x8_9
private theorem p3529x6_9 : Sum (page 3529) 192 96 124188 := join (a:=192) (n:=32) (m:=64) (z:=(-124101)) (w:=248289) p3529x6_7 p3529x7_9
private theorem p3529x9_10 : Sum (page 3529) 288 32 (-197383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3529x10_11 : Sum (page 3529) 320 32 (-63679) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3529x9_11 : Sum (page 3529) 288 64 (-261062) := join (a:=288) (n:=32) (m:=32) (z:=(-197383)) (w:=(-63679)) p3529x9_10 p3529x10_11
private theorem p3529x11_12 : Sum (page 3529) 352 32 118524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3529x12_13 : Sum (page 3529) 384 11 29661 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3529x11_13 : Sum (page 3529) 352 43 148185 := join (a:=352) (n:=32) (m:=11) (z:=118524) (w:=29661) p3529x11_12 p3529x12_13
private theorem p3529x9_13 : Sum (page 3529) 288 107 (-112877) := join (a:=288) (n:=64) (m:=43) (z:=(-261062)) (w:=148185) p3529x9_11 p3529x11_13
private theorem p3529x6_13 : Sum (page 3529) 192 203 11311 := join (a:=192) (n:=96) (m:=107) (z:=124188) (w:=(-112877)) p3529x6_9 p3529x9_13
private theorem p3529x0_13 : Sum (page 3529) 0 395 21467 := join (a:=0) (n:=192) (m:=203) (z:=10156) (w:=11311) p3529x0_6 p3529x6_13
private theorem r3529 : Mixed 3529 3530 := rect_one (certify (K:=700) (blocks:=395) (s:=3734) (t:=21467) (by decide +kernel) s3529x0_4 p3529x0_13 (by decide +kernel))
private theorem g3529 : Mixed 3530 3533 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s3533x0_1 : Sum (candidate 3533) 1 192 570 := checked (by decide +kernel)
private theorem s3533x1_2 : Sum (candidate 3533) 193 192 (-4155) := checked (by decide +kernel)
private theorem s3533x0_2 : Sum (candidate 3533) 1 384 (-3585) := join (a:=1) (n:=192) (m:=192) (z:=570) (w:=(-4155)) s3533x0_1 s3533x1_2
private theorem s3533x2_3 : Sum (candidate 3533) 385 192 (-1951) := checked (by decide +kernel)
private theorem s3533x3_4 : Sum (candidate 3533) 577 123 9393 := checked (by decide +kernel)
private theorem s3533x2_4 : Sum (candidate 3533) 385 315 7442 := join (a:=385) (n:=192) (m:=123) (z:=(-1951)) (w:=9393) s3533x2_3 s3533x3_4
private theorem s3533x0_4 : Sum (candidate 3533) 1 699 3857 := join (a:=1) (n:=384) (m:=315) (z:=(-3585)) (w:=7442) s3533x0_2 s3533x2_4
private theorem p3533x0_1 : Sum (page 3533) 0 32 260740 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3533x1_2 : Sum (page 3533) 32 32 (-210145) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3533x2_3 : Sum (page 3533) 64 32 (-268451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3533x1_3 : Sum (page 3533) 32 64 (-478596) := join (a:=32) (n:=32) (m:=32) (z:=(-210145)) (w:=(-268451)) p3533x1_2 p3533x2_3
private theorem p3533x0_3 : Sum (page 3533) 0 96 (-217856) := join (a:=0) (n:=32) (m:=64) (z:=260740) (w:=(-478596)) p3533x0_1 p3533x1_3
private theorem p3533x3_4 : Sum (page 3533) 96 32 190373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3533x4_5 : Sum (page 3533) 128 32 28287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3533x5_6 : Sum (page 3533) 160 32 9172 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3533x4_6 : Sum (page 3533) 128 64 37459 := join (a:=128) (n:=32) (m:=32) (z:=28287) (w:=9172) p3533x4_5 p3533x5_6
private theorem p3533x3_6 : Sum (page 3533) 96 96 227832 := join (a:=96) (n:=32) (m:=64) (z:=190373) (w:=37459) p3533x3_4 p3533x4_6
private theorem p3533x0_6 : Sum (page 3533) 0 192 9976 := join (a:=0) (n:=96) (m:=96) (z:=(-217856)) (w:=227832) p3533x0_3 p3533x3_6
private theorem p3533x6_7 : Sum (page 3533) 192 32 (-124010) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3533x7_8 : Sum (page 3533) 224 32 136889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3533x8_9 : Sum (page 3533) 256 32 111099 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3533x7_9 : Sum (page 3533) 224 64 247988 := join (a:=224) (n:=32) (m:=32) (z:=136889) (w:=111099) p3533x7_8 p3533x8_9
private theorem p3533x6_9 : Sum (page 3533) 192 96 123978 := join (a:=192) (n:=32) (m:=64) (z:=(-124010)) (w:=247988) p3533x6_7 p3533x7_9
private theorem p3533x9_10 : Sum (page 3533) 288 32 (-197192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3533x10_11 : Sum (page 3533) 320 32 (-63610) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3533x9_11 : Sum (page 3533) 288 64 (-260802) := join (a:=288) (n:=32) (m:=32) (z:=(-197192)) (w:=(-63610)) p3533x9_10 p3533x10_11
private theorem p3533x11_12 : Sum (page 3533) 352 32 118524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3533x12_13 : Sum (page 3533) 384 11 29632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3533x11_13 : Sum (page 3533) 352 43 148156 := join (a:=352) (n:=32) (m:=11) (z:=118524) (w:=29632) p3533x11_12 p3533x12_13
private theorem p3533x9_13 : Sum (page 3533) 288 107 (-112646) := join (a:=288) (n:=64) (m:=43) (z:=(-260802)) (w:=148156) p3533x9_11 p3533x11_13
private theorem p3533x6_13 : Sum (page 3533) 192 203 11332 := join (a:=192) (n:=96) (m:=107) (z:=123978) (w:=(-112646)) p3533x6_9 p3533x9_13
private theorem p3533x0_13 : Sum (page 3533) 0 395 21308 := join (a:=0) (n:=192) (m:=203) (z:=9976) (w:=11332) p3533x0_6 p3533x6_13
private theorem r3533 : Mixed 3533 3534 := rect_one (certify (K:=699) (blocks:=395) (s:=3857) (t:=21308) (by decide +kernel) s3533x0_4 p3533x0_13 (by decide +kernel))
private theorem g3533 : Mixed 3534 3539 := from_sparse (skip_interval (n:=5) (w:=0x20d8400a02) (by decide +kernel))
private theorem s3539x0_1 : Sum (candidate 3539) 1 192 299 := checked (by decide +kernel)
private theorem s3539x1_2 : Sum (candidate 3539) 193 192 (-3710) := checked (by decide +kernel)
private theorem s3539x0_2 : Sum (candidate 3539) 1 384 (-3411) := join (a:=1) (n:=192) (m:=192) (z:=299) (w:=(-3710)) s3539x0_1 s3539x1_2
private theorem s3539x2_3 : Sum (candidate 3539) 385 192 (-2181) := checked (by decide +kernel)
private theorem s3539x3_4 : Sum (candidate 3539) 577 124 9478 := checked (by decide +kernel)
private theorem s3539x2_4 : Sum (candidate 3539) 385 316 7297 := join (a:=385) (n:=192) (m:=124) (z:=(-2181)) (w:=9478) s3539x2_3 s3539x3_4
private theorem s3539x0_4 : Sum (candidate 3539) 1 700 3886 := join (a:=1) (n:=384) (m:=316) (z:=(-3411)) (w:=7297) s3539x0_2 s3539x2_4
private theorem p3539x0_1 : Sum (page 3539) 0 32 260290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3539x1_2 : Sum (page 3539) 32 32 (-209776) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3539x2_3 : Sum (page 3539) 64 32 (-268017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3539x1_3 : Sum (page 3539) 32 64 (-477793) := join (a:=32) (n:=32) (m:=32) (z:=(-209776)) (w:=(-268017)) p3539x1_2 p3539x2_3
private theorem p3539x0_3 : Sum (page 3539) 0 96 (-217503) := join (a:=0) (n:=32) (m:=64) (z:=260290) (w:=(-477793)) p3539x0_1 p3539x1_3
private theorem p3539x3_4 : Sum (page 3539) 96 32 190054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3539x4_5 : Sum (page 3539) 128 32 28278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3539x5_6 : Sum (page 3539) 160 32 9157 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3539x4_6 : Sum (page 3539) 128 64 37435 := join (a:=128) (n:=32) (m:=32) (z:=28278) (w:=9157) p3539x4_5 p3539x5_6
private theorem p3539x3_6 : Sum (page 3539) 96 96 227489 := join (a:=96) (n:=32) (m:=64) (z:=190054) (w:=37435) p3539x3_4 p3539x4_6
private theorem p3539x0_6 : Sum (page 3539) 0 192 9986 := join (a:=0) (n:=96) (m:=96) (z:=(-217503)) (w:=227489) p3539x0_3 p3539x3_6
private theorem p3539x6_7 : Sum (page 3539) 192 32 (-123828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3539x7_8 : Sum (page 3539) 224 32 136664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3539x8_9 : Sum (page 3539) 256 32 110932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3539x7_9 : Sum (page 3539) 224 64 247596 := join (a:=224) (n:=32) (m:=32) (z:=136664) (w:=110932) p3539x7_8 p3539x8_9
private theorem p3539x6_9 : Sum (page 3539) 192 96 123768 := join (a:=192) (n:=32) (m:=64) (z:=(-123828)) (w:=247596) p3539x6_7 p3539x7_9
private theorem p3539x9_10 : Sum (page 3539) 288 32 (-196769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3539x10_11 : Sum (page 3539) 320 32 (-63481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3539x9_11 : Sum (page 3539) 288 64 (-260250) := join (a:=288) (n:=32) (m:=32) (z:=(-196769)) (w:=(-63481)) p3539x9_10 p3539x10_11
private theorem p3539x11_12 : Sum (page 3539) 352 32 118239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3539x12_13 : Sum (page 3539) 384 10 24672 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3539x11_13 : Sum (page 3539) 352 42 142911 := join (a:=352) (n:=32) (m:=10) (z:=118239) (w:=24672) p3539x11_12 p3539x12_13
private theorem p3539x9_13 : Sum (page 3539) 288 106 (-117339) := join (a:=288) (n:=64) (m:=42) (z:=(-260250)) (w:=142911) p3539x9_11 p3539x11_13
private theorem p3539x6_13 : Sum (page 3539) 192 202 6429 := join (a:=192) (n:=96) (m:=106) (z:=123768) (w:=(-117339)) p3539x6_9 p3539x9_13
private theorem p3539x0_13 : Sum (page 3539) 0 394 16415 := join (a:=0) (n:=192) (m:=202) (z:=9986) (w:=6429) p3539x0_6 p3539x6_13
private theorem r3539 : Mixed 3539 3540 := rect_one (certify (K:=700) (blocks:=394) (s:=3886) (t:=16415) (by decide +kernel) s3539x0_4 p3539x0_13 (by decide +kernel))
private theorem g3539 : Mixed 3540 3541 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s3541x0_1 : Sum (candidate 3541) 1 192 423 := checked (by decide +kernel)
private theorem s3541x1_2 : Sum (candidate 3541) 193 192 (-3825) := checked (by decide +kernel)
private theorem s3541x0_2 : Sum (candidate 3541) 1 384 (-3402) := join (a:=1) (n:=192) (m:=192) (z:=423) (w:=(-3825)) s3541x0_1 s3541x1_2
private theorem s3541x2_3 : Sum (candidate 3541) 385 192 (-2013) := checked (by decide +kernel)
private theorem s3541x3_4 : Sum (candidate 3541) 577 123 9411 := checked (by decide +kernel)
private theorem s3541x2_4 : Sum (candidate 3541) 385 315 7398 := join (a:=385) (n:=192) (m:=123) (z:=(-2013)) (w:=9411) s3541x2_3 s3541x3_4
private theorem s3541x0_4 : Sum (candidate 3541) 1 699 3996 := join (a:=1) (n:=384) (m:=315) (z:=(-3402)) (w:=7398) s3541x0_2 s3541x2_4
private theorem p3541x0_1 : Sum (page 3541) 0 32 260152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3541x1_2 : Sum (page 3541) 32 32 (-209649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3541x2_3 : Sum (page 3541) 64 32 (-267872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3541x1_3 : Sum (page 3541) 32 64 (-477521) := join (a:=32) (n:=32) (m:=32) (z:=(-209649)) (w:=(-267872)) p3541x1_2 p3541x2_3
private theorem p3541x0_3 : Sum (page 3541) 0 96 (-217369) := join (a:=0) (n:=32) (m:=64) (z:=260152) (w:=(-477521)) p3541x0_1 p3541x1_3
private theorem p3541x3_4 : Sum (page 3541) 96 32 189965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3541x4_5 : Sum (page 3541) 128 32 28174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3541x5_6 : Sum (page 3541) 160 32 9140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3541x4_6 : Sum (page 3541) 128 64 37314 := join (a:=128) (n:=32) (m:=32) (z:=28174) (w:=9140) p3541x4_5 p3541x5_6
private theorem p3541x3_6 : Sum (page 3541) 96 96 227279 := join (a:=96) (n:=32) (m:=64) (z:=189965) (w:=37314) p3541x3_4 p3541x4_6
private theorem p3541x0_6 : Sum (page 3541) 0 192 9910 := join (a:=0) (n:=96) (m:=96) (z:=(-217369)) (w:=227279) p3541x0_3 p3541x3_6
private theorem p3541x6_7 : Sum (page 3541) 192 32 (-123685) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3541x7_8 : Sum (page 3541) 224 32 136574 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3541x8_9 : Sum (page 3541) 256 32 110749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3541x7_9 : Sum (page 3541) 224 64 247323 := join (a:=224) (n:=32) (m:=32) (z:=136574) (w:=110749) p3541x7_8 p3541x8_9
private theorem p3541x6_9 : Sum (page 3541) 192 96 123638 := join (a:=192) (n:=32) (m:=64) (z:=(-123685)) (w:=247323) p3541x6_7 p3541x7_9
private theorem p3541x9_10 : Sum (page 3541) 288 32 (-196782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3541x10_11 : Sum (page 3541) 320 32 (-63429) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3541x9_11 : Sum (page 3541) 288 64 (-260211) := join (a:=288) (n:=32) (m:=32) (z:=(-196782)) (w:=(-63429)) p3541x9_10 p3541x10_11
private theorem p3541x11_12 : Sum (page 3541) 352 32 118299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3541x12_13 : Sum (page 3541) 384 10 24640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3541x11_13 : Sum (page 3541) 352 42 142939 := join (a:=352) (n:=32) (m:=10) (z:=118299) (w:=24640) p3541x11_12 p3541x12_13
private theorem p3541x9_13 : Sum (page 3541) 288 106 (-117272) := join (a:=288) (n:=64) (m:=42) (z:=(-260211)) (w:=142939) p3541x9_11 p3541x11_13
private theorem p3541x6_13 : Sum (page 3541) 192 202 6366 := join (a:=192) (n:=96) (m:=106) (z:=123638) (w:=(-117272)) p3541x6_9 p3541x9_13
private theorem p3541x0_13 : Sum (page 3541) 0 394 16276 := join (a:=0) (n:=192) (m:=202) (z:=9910) (w:=6366) p3541x0_6 p3541x6_13
private theorem r3541 : Mixed 3541 3542 := rect_one (certify (K:=699) (blocks:=394) (s:=3996) (t:=16276) (by decide +kernel) s3541x0_4 p3541x0_13 (by decide +kernel))
private theorem g3541 : Mixed 3542 3547 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s3547x0_1 : Sum (candidate 3547) 1 192 393 := checked (by decide +kernel)
private theorem s3547x1_2 : Sum (candidate 3547) 193 192 (-3883) := checked (by decide +kernel)
private theorem s3547x0_2 : Sum (candidate 3547) 1 384 (-3490) := join (a:=1) (n:=192) (m:=192) (z:=393) (w:=(-3883)) s3547x0_1 s3547x1_2
private theorem s3547x2_3 : Sum (candidate 3547) 385 192 (-2074) := checked (by decide +kernel)
private theorem s3547x3_4 : Sum (candidate 3547) 577 122 9436 := checked (by decide +kernel)
private theorem s3547x2_4 : Sum (candidate 3547) 385 314 7362 := join (a:=385) (n:=192) (m:=122) (z:=(-2074)) (w:=9436) s3547x2_3 s3547x3_4
private theorem s3547x0_4 : Sum (candidate 3547) 1 698 3872 := join (a:=1) (n:=384) (m:=314) (z:=(-3490)) (w:=7362) s3547x0_2 s3547x2_4
private theorem p3547x0_1 : Sum (page 3547) 0 32 259637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3547x1_2 : Sum (page 3547) 32 32 (-209210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3547x2_3 : Sum (page 3547) 64 32 (-267373) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3547x1_3 : Sum (page 3547) 32 64 (-476583) := join (a:=32) (n:=32) (m:=32) (z:=(-209210)) (w:=(-267373)) p3547x1_2 p3547x2_3
private theorem p3547x0_3 : Sum (page 3547) 0 96 (-216946) := join (a:=0) (n:=32) (m:=64) (z:=259637) (w:=(-476583)) p3547x0_1 p3547x1_3
private theorem p3547x3_4 : Sum (page 3547) 96 32 189697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3547x4_5 : Sum (page 3547) 128 32 28154 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3547x5_6 : Sum (page 3547) 160 32 9202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3547x4_6 : Sum (page 3547) 128 64 37356 := join (a:=128) (n:=32) (m:=32) (z:=28154) (w:=9202) p3547x4_5 p3547x5_6
private theorem p3547x3_6 : Sum (page 3547) 96 96 227053 := join (a:=96) (n:=32) (m:=64) (z:=189697) (w:=37356) p3547x3_4 p3547x4_6
private theorem p3547x0_6 : Sum (page 3547) 0 192 10107 := join (a:=0) (n:=96) (m:=96) (z:=(-216946)) (w:=227053) p3547x0_3 p3547x3_6
private theorem p3547x6_7 : Sum (page 3547) 192 32 (-123536) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3547x7_8 : Sum (page 3547) 224 32 136336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3547x8_9 : Sum (page 3547) 256 32 110622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3547x7_9 : Sum (page 3547) 224 64 246958 := join (a:=224) (n:=32) (m:=32) (z:=136336) (w:=110622) p3547x7_8 p3547x8_9
private theorem p3547x6_9 : Sum (page 3547) 192 96 123422 := join (a:=192) (n:=32) (m:=64) (z:=(-123536)) (w:=246958) p3547x6_7 p3547x7_9
private theorem p3547x9_10 : Sum (page 3547) 288 32 (-196318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3547x10_11 : Sum (page 3547) 320 32 (-63427) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3547x9_11 : Sum (page 3547) 288 64 (-259745) := join (a:=288) (n:=32) (m:=32) (z:=(-196318)) (w:=(-63427)) p3547x9_10 p3547x10_11
private theorem p3547x11_12 : Sum (page 3547) 352 32 118000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3547x12_13 : Sum (page 3547) 384 10 24587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3547x11_13 : Sum (page 3547) 352 42 142587 := join (a:=352) (n:=32) (m:=10) (z:=118000) (w:=24587) p3547x11_12 p3547x12_13
private theorem p3547x9_13 : Sum (page 3547) 288 106 (-117158) := join (a:=288) (n:=64) (m:=42) (z:=(-259745)) (w:=142587) p3547x9_11 p3547x11_13
private theorem p3547x6_13 : Sum (page 3547) 192 202 6264 := join (a:=192) (n:=96) (m:=106) (z:=123422) (w:=(-117158)) p3547x6_9 p3547x9_13
private theorem p3547x0_13 : Sum (page 3547) 0 394 16371 := join (a:=0) (n:=192) (m:=202) (z:=10107) (w:=6264) p3547x0_6 p3547x6_13
private theorem r3547 : Mixed 3547 3548 := rect_one (certify (K:=698) (blocks:=394) (s:=3872) (t:=16371) (by decide +kernel) s3547x0_4 p3547x0_13 (by decide +kernel))
private theorem g3547 : Mixed 3548 3557 := from_sparse (skip_interval (n:=9) (w:=0x40480816201a8080604) (by decide +kernel))
private theorem s3557x0_1 : Sum (candidate 3557) 1 192 716 := checked (by decide +kernel)
private theorem s3557x1_2 : Sum (candidate 3557) 193 192 (-3835) := checked (by decide +kernel)
private theorem s3557x0_2 : Sum (candidate 3557) 1 384 (-3119) := join (a:=1) (n:=192) (m:=192) (z:=716) (w:=(-3835)) s3557x0_1 s3557x1_2
private theorem s3557x2_3 : Sum (candidate 3557) 385 192 (-2350) := checked (by decide +kernel)
private theorem s3557x3_4 : Sum (candidate 3557) 577 122 9422 := checked (by decide +kernel)
private theorem s3557x2_4 : Sum (candidate 3557) 385 314 7072 := join (a:=385) (n:=192) (m:=122) (z:=(-2350)) (w:=9422) s3557x2_3 s3557x3_4
private theorem s3557x0_4 : Sum (candidate 3557) 1 698 3953 := join (a:=1) (n:=384) (m:=314) (z:=(-3119)) (w:=7072) s3557x0_2 s3557x2_4
private theorem p3557x0_1 : Sum (page 3557) 0 32 258959 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3557x1_2 : Sum (page 3557) 32 32 (-208719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3557x2_3 : Sum (page 3557) 64 32 (-266702) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3557x1_3 : Sum (page 3557) 32 64 (-475421) := join (a:=32) (n:=32) (m:=32) (z:=(-208719)) (w:=(-266702)) p3557x1_2 p3557x2_3
private theorem p3557x0_3 : Sum (page 3557) 0 96 (-216462) := join (a:=0) (n:=32) (m:=64) (z:=258959) (w:=(-475421)) p3557x0_1 p3557x1_3
private theorem p3557x3_4 : Sum (page 3557) 96 32 189103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3557x4_5 : Sum (page 3557) 128 32 28075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3557x5_6 : Sum (page 3557) 160 32 9121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3557x4_6 : Sum (page 3557) 128 64 37196 := join (a:=128) (n:=32) (m:=32) (z:=28075) (w:=9121) p3557x4_5 p3557x5_6
private theorem p3557x3_6 : Sum (page 3557) 96 96 226299 := join (a:=96) (n:=32) (m:=64) (z:=189103) (w:=37196) p3557x3_4 p3557x4_6
private theorem p3557x0_6 : Sum (page 3557) 0 192 9837 := join (a:=0) (n:=96) (m:=96) (z:=(-216462)) (w:=226299) p3557x0_3 p3557x3_6
private theorem p3557x6_7 : Sum (page 3557) 192 32 (-123086) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3557x7_8 : Sum (page 3557) 224 32 135951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3557x8_9 : Sum (page 3557) 256 32 110451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3557x7_9 : Sum (page 3557) 224 64 246402 := join (a:=224) (n:=32) (m:=32) (z:=135951) (w:=110451) p3557x7_8 p3557x8_9
private theorem p3557x6_9 : Sum (page 3557) 192 96 123316 := join (a:=192) (n:=32) (m:=64) (z:=(-123086)) (w:=246402) p3557x6_7 p3557x7_9
private theorem p3557x9_10 : Sum (page 3557) 288 32 (-195911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3557x10_11 : Sum (page 3557) 320 32 (-63136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3557x9_11 : Sum (page 3557) 288 64 (-259047) := join (a:=288) (n:=32) (m:=32) (z:=(-195911)) (w:=(-63136)) p3557x9_10 p3557x10_11
private theorem p3557x11_12 : Sum (page 3557) 352 32 117663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3557x12_13 : Sum (page 3557) 384 9 16145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3557x11_13 : Sum (page 3557) 352 41 133808 := join (a:=352) (n:=32) (m:=9) (z:=117663) (w:=16145) p3557x11_12 p3557x12_13
private theorem p3557x9_13 : Sum (page 3557) 288 105 (-125239) := join (a:=288) (n:=64) (m:=41) (z:=(-259047)) (w:=133808) p3557x9_11 p3557x11_13
private theorem p3557x6_13 : Sum (page 3557) 192 201 (-1923) := join (a:=192) (n:=96) (m:=105) (z:=123316) (w:=(-125239)) p3557x6_9 p3557x9_13
private theorem p3557x0_13 : Sum (page 3557) 0 393 7914 := join (a:=0) (n:=192) (m:=201) (z:=9837) (w:=(-1923)) p3557x0_6 p3557x6_13
private theorem r3557 : Mixed 3557 3558 := rect_one (certify (K:=698) (blocks:=393) (s:=3953) (t:=7914) (by decide +kernel) s3557x0_4 p3557x0_13 (by decide +kernel))
private theorem g3557 : Mixed 3558 3559 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s3559x0_1 : Sum (candidate 3559) 1 192 752 := checked (by decide +kernel)
private theorem s3559x1_2 : Sum (candidate 3559) 193 192 (-3973) := checked (by decide +kernel)
private theorem s3559x0_2 : Sum (candidate 3559) 1 384 (-3221) := join (a:=1) (n:=192) (m:=192) (z:=752) (w:=(-3973)) s3559x0_1 s3559x1_2
private theorem s3559x2_3 : Sum (candidate 3559) 385 192 (-2216) := checked (by decide +kernel)
private theorem s3559x3_4 : Sum (candidate 3559) 577 122 9496 := checked (by decide +kernel)
private theorem s3559x2_4 : Sum (candidate 3559) 385 314 7280 := join (a:=385) (n:=192) (m:=122) (z:=(-2216)) (w:=9496) s3559x2_3 s3559x3_4
private theorem s3559x0_4 : Sum (candidate 3559) 1 698 4059 := join (a:=1) (n:=384) (m:=314) (z:=(-3221)) (w:=7280) s3559x0_2 s3559x2_4
private theorem p3559x0_1 : Sum (page 3559) 0 32 258776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3559x1_2 : Sum (page 3559) 32 32 (-208504) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3559x2_3 : Sum (page 3559) 64 32 (-266565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3559x1_3 : Sum (page 3559) 32 64 (-475069) := join (a:=32) (n:=32) (m:=32) (z:=(-208504)) (w:=(-266565)) p3559x1_2 p3559x2_3
private theorem p3559x0_3 : Sum (page 3559) 0 96 (-216293) := join (a:=0) (n:=32) (m:=64) (z:=258776) (w:=(-475069)) p3559x0_1 p3559x1_3
private theorem p3559x3_4 : Sum (page 3559) 96 32 188987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3559x4_5 : Sum (page 3559) 128 32 28007 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3559x5_6 : Sum (page 3559) 160 32 9159 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3559x4_6 : Sum (page 3559) 128 64 37166 := join (a:=128) (n:=32) (m:=32) (z:=28007) (w:=9159) p3559x4_5 p3559x5_6
private theorem p3559x3_6 : Sum (page 3559) 96 96 226153 := join (a:=96) (n:=32) (m:=64) (z:=188987) (w:=37166) p3559x3_4 p3559x4_6
private theorem p3559x0_6 : Sum (page 3559) 0 192 9860 := join (a:=0) (n:=96) (m:=96) (z:=(-216293)) (w:=226153) p3559x0_3 p3559x3_6
private theorem p3559x6_7 : Sum (page 3559) 192 32 (-123130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3559x7_8 : Sum (page 3559) 224 32 135868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3559x8_9 : Sum (page 3559) 256 32 110253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3559x7_9 : Sum (page 3559) 224 64 246121 := join (a:=224) (n:=32) (m:=32) (z:=135868) (w:=110253) p3559x7_8 p3559x8_9
private theorem p3559x6_9 : Sum (page 3559) 192 96 122991 := join (a:=192) (n:=32) (m:=64) (z:=(-123130)) (w:=246121) p3559x6_7 p3559x7_9
private theorem p3559x9_10 : Sum (page 3559) 288 32 (-195695) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3559x10_11 : Sum (page 3559) 320 32 (-63118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3559x9_11 : Sum (page 3559) 288 64 (-258813) := join (a:=288) (n:=32) (m:=32) (z:=(-195695)) (w:=(-63118)) p3559x9_10 p3559x10_11
private theorem p3559x11_12 : Sum (page 3559) 352 32 117606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3559x12_13 : Sum (page 3559) 384 9 16164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3559x11_13 : Sum (page 3559) 352 41 133770 := join (a:=352) (n:=32) (m:=9) (z:=117606) (w:=16164) p3559x11_12 p3559x12_13
private theorem p3559x9_13 : Sum (page 3559) 288 105 (-125043) := join (a:=288) (n:=64) (m:=41) (z:=(-258813)) (w:=133770) p3559x9_11 p3559x11_13
private theorem p3559x6_13 : Sum (page 3559) 192 201 (-2052) := join (a:=192) (n:=96) (m:=105) (z:=122991) (w:=(-125043)) p3559x6_9 p3559x9_13
private theorem p3559x0_13 : Sum (page 3559) 0 393 7808 := join (a:=0) (n:=192) (m:=201) (z:=9860) (w:=(-2052)) p3559x0_6 p3559x6_13
private theorem r3559 : Mixed 3559 3560 := rect_one (certify (K:=698) (blocks:=393) (s:=4059) (t:=7808) (by decide +kernel) s3559x0_4 p3559x0_13 (by decide +kernel))
private theorem g3559 : Mixed 3560 3571 := from_sparse (skip_interval (n:=11) (w:=0x85610018080a04038080608) (by decide +kernel))
private theorem s3571x0_1 : Sum (candidate 3571) 1 192 306 := checked (by decide +kernel)
private theorem s3571x1_2 : Sum (candidate 3571) 193 192 (-3396) := checked (by decide +kernel)
private theorem s3571x0_2 : Sum (candidate 3571) 1 384 (-3090) := join (a:=1) (n:=192) (m:=192) (z:=306) (w:=(-3396)) s3571x0_1 s3571x1_2
private theorem s3571x2_3 : Sum (candidate 3571) 385 192 (-2266) := checked (by decide +kernel)
private theorem s3571x3_4 : Sum (candidate 3571) 577 119 9149 := checked (by decide +kernel)
private theorem s3571x2_4 : Sum (candidate 3571) 385 311 6883 := join (a:=385) (n:=192) (m:=119) (z:=(-2266)) (w:=9149) s3571x2_3 s3571x3_4
private theorem s3571x0_4 : Sum (candidate 3571) 1 695 3793 := join (a:=1) (n:=384) (m:=311) (z:=(-3090)) (w:=6883) s3571x0_2 s3571x2_4
private theorem p3571x0_1 : Sum (page 3571) 0 32 257950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3571x1_2 : Sum (page 3571) 32 32 (-207821) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3571x2_3 : Sum (page 3571) 64 32 (-265626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3571x1_3 : Sum (page 3571) 32 64 (-473447) := join (a:=32) (n:=32) (m:=32) (z:=(-207821)) (w:=(-265626)) p3571x1_2 p3571x2_3
private theorem p3571x0_3 : Sum (page 3571) 0 96 (-215497) := join (a:=0) (n:=32) (m:=64) (z:=257950) (w:=(-473447)) p3571x0_1 p3571x1_3
private theorem p3571x3_4 : Sum (page 3571) 96 32 188349 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3571x4_5 : Sum (page 3571) 128 32 28038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3571x5_6 : Sum (page 3571) 160 32 9069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3571x4_6 : Sum (page 3571) 128 64 37107 := join (a:=128) (n:=32) (m:=32) (z:=28038) (w:=9069) p3571x4_5 p3571x5_6
private theorem p3571x3_6 : Sum (page 3571) 96 96 225456 := join (a:=96) (n:=32) (m:=64) (z:=188349) (w:=37107) p3571x3_4 p3571x4_6
private theorem p3571x0_6 : Sum (page 3571) 0 192 9959 := join (a:=0) (n:=96) (m:=96) (z:=(-215497)) (w:=225456) p3571x0_3 p3571x3_6
private theorem p3571x6_7 : Sum (page 3571) 192 32 (-122656) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3571x7_8 : Sum (page 3571) 224 32 135404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3571x8_9 : Sum (page 3571) 256 32 109929 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3571x7_9 : Sum (page 3571) 224 64 245333 := join (a:=224) (n:=32) (m:=32) (z:=135404) (w:=109929) p3571x7_8 p3571x8_9
private theorem p3571x6_9 : Sum (page 3571) 192 96 122677 := join (a:=192) (n:=32) (m:=64) (z:=(-122656)) (w:=245333) p3571x6_7 p3571x7_9
private theorem p3571x9_10 : Sum (page 3571) 288 32 (-195067) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3571x10_11 : Sum (page 3571) 320 32 (-62887) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3571x9_11 : Sum (page 3571) 288 64 (-257954) := join (a:=288) (n:=32) (m:=32) (z:=(-195067)) (w:=(-62887)) p3571x9_10 p3571x10_11
private theorem p3571x11_12 : Sum (page 3571) 352 32 117238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3571x12_13 : Sum (page 3571) 384 9 16103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3571x11_13 : Sum (page 3571) 352 41 133341 := join (a:=352) (n:=32) (m:=9) (z:=117238) (w:=16103) p3571x11_12 p3571x12_13
private theorem p3571x9_13 : Sum (page 3571) 288 105 (-124613) := join (a:=288) (n:=64) (m:=41) (z:=(-257954)) (w:=133341) p3571x9_11 p3571x11_13
private theorem p3571x6_13 : Sum (page 3571) 192 201 (-1936) := join (a:=192) (n:=96) (m:=105) (z:=122677) (w:=(-124613)) p3571x6_9 p3571x9_13
private theorem p3571x0_13 : Sum (page 3571) 0 393 8023 := join (a:=0) (n:=192) (m:=201) (z:=9959) (w:=(-1936)) p3571x0_6 p3571x6_13
private theorem r3571 : Mixed 3571 3572 := rect_one (certify (K:=695) (blocks:=393) (s:=3793) (t:=8023) (by decide +kernel) s3571x0_4 p3571x0_13 (by decide +kernel))
private theorem g3571 : Mixed 3572 3581 := from_sparse (skip_interval (n:=9) (w:=0x40180862080c8081204) (by decide +kernel))
private theorem s3581x0_1 : Sum (candidate 3581) 1 192 515 := checked (by decide +kernel)
private theorem s3581x1_2 : Sum (candidate 3581) 193 192 (-3595) := checked (by decide +kernel)
private theorem s3581x0_2 : Sum (candidate 3581) 1 384 (-3080) := join (a:=1) (n:=192) (m:=192) (z:=515) (w:=(-3595)) s3581x0_1 s3581x1_2
private theorem s3581x2_3 : Sum (candidate 3581) 385 192 (-2163) := checked (by decide +kernel)
private theorem s3581x3_4 : Sum (candidate 3581) 577 119 9234 := checked (by decide +kernel)
private theorem s3581x2_4 : Sum (candidate 3581) 385 311 7071 := join (a:=385) (n:=192) (m:=119) (z:=(-2163)) (w:=9234) s3581x2_3 s3581x3_4
private theorem s3581x0_4 : Sum (candidate 3581) 1 695 3991 := join (a:=1) (n:=384) (m:=311) (z:=(-3080)) (w:=7071) s3581x0_2 s3581x2_4
private theorem p3581x0_1 : Sum (page 3581) 0 32 257191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3581x1_2 : Sum (page 3581) 32 32 (-207270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3581x2_3 : Sum (page 3581) 64 32 (-264806) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3581x1_3 : Sum (page 3581) 32 64 (-472076) := join (a:=32) (n:=32) (m:=32) (z:=(-207270)) (w:=(-264806)) p3581x1_2 p3581x2_3
private theorem p3581x0_3 : Sum (page 3581) 0 96 (-214885) := join (a:=0) (n:=32) (m:=64) (z:=257191) (w:=(-472076)) p3581x0_1 p3581x1_3
private theorem p3581x3_4 : Sum (page 3581) 96 32 187888 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3581x4_5 : Sum (page 3581) 128 32 27940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3581x5_6 : Sum (page 3581) 160 32 9107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3581x4_6 : Sum (page 3581) 128 64 37047 := join (a:=128) (n:=32) (m:=32) (z:=27940) (w:=9107) p3581x4_5 p3581x5_6
private theorem p3581x3_6 : Sum (page 3581) 96 96 224935 := join (a:=96) (n:=32) (m:=64) (z:=187888) (w:=37047) p3581x3_4 p3581x4_6
private theorem p3581x0_6 : Sum (page 3581) 0 192 10050 := join (a:=0) (n:=96) (m:=96) (z:=(-214885)) (w:=224935) p3581x0_3 p3581x3_6
private theorem p3581x6_7 : Sum (page 3581) 192 32 (-122357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3581x7_8 : Sum (page 3581) 224 32 134996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3581x8_9 : Sum (page 3581) 256 32 109519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3581x7_9 : Sum (page 3581) 224 64 244515 := join (a:=224) (n:=32) (m:=32) (z:=134996) (w:=109519) p3581x7_8 p3581x8_9
private theorem p3581x6_9 : Sum (page 3581) 192 96 122158 := join (a:=192) (n:=32) (m:=64) (z:=(-122357)) (w:=244515) p3581x6_7 p3581x7_9
private theorem p3581x9_10 : Sum (page 3581) 288 32 (-194522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3581x10_11 : Sum (page 3581) 320 32 (-62858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3581x9_11 : Sum (page 3581) 288 64 (-257380) := join (a:=288) (n:=32) (m:=32) (z:=(-194522)) (w:=(-62858)) p3581x9_10 p3581x10_11
private theorem p3581x11_12 : Sum (page 3581) 352 32 116940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3581x12_13 : Sum (page 3581) 384 8 22312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3581x11_13 : Sum (page 3581) 352 40 139252 := join (a:=352) (n:=32) (m:=8) (z:=116940) (w:=22312) p3581x11_12 p3581x12_13
private theorem p3581x9_13 : Sum (page 3581) 288 104 (-118128) := join (a:=288) (n:=64) (m:=40) (z:=(-257380)) (w:=139252) p3581x9_11 p3581x11_13
private theorem p3581x6_13 : Sum (page 3581) 192 200 4030 := join (a:=192) (n:=96) (m:=104) (z:=122158) (w:=(-118128)) p3581x6_9 p3581x9_13
private theorem p3581x0_13 : Sum (page 3581) 0 392 14080 := join (a:=0) (n:=192) (m:=200) (z:=10050) (w:=4030) p3581x0_6 p3581x6_13
private theorem r3581 : Mixed 3581 3582 := rect_one (certify (K:=695) (blocks:=392) (s:=3991) (t:=14080) (by decide +kernel) s3581x0_4 p3581x0_13 (by decide +kernel))
private theorem g3581 : Mixed 3582 3583 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s3583x0_1 : Sum (candidate 3583) 1 192 449 := checked (by decide +kernel)
private theorem s3583x1_2 : Sum (candidate 3583) 193 192 (-3643) := checked (by decide +kernel)
private theorem s3583x0_2 : Sum (candidate 3583) 1 384 (-3194) := join (a:=1) (n:=192) (m:=192) (z:=449) (w:=(-3643)) s3583x0_1 s3583x1_2
private theorem s3583x2_3 : Sum (candidate 3583) 385 192 (-2119) := checked (by decide +kernel)
private theorem s3583x3_4 : Sum (candidate 3583) 577 119 9106 := checked (by decide +kernel)
private theorem s3583x2_4 : Sum (candidate 3583) 385 311 6987 := join (a:=385) (n:=192) (m:=119) (z:=(-2119)) (w:=9106) s3583x2_3 s3583x3_4
private theorem s3583x0_4 : Sum (candidate 3583) 1 695 3793 := join (a:=1) (n:=384) (m:=311) (z:=(-3194)) (w:=6987) s3583x0_2 s3583x2_4
private theorem p3583x0_1 : Sum (page 3583) 0 32 257065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3583x1_2 : Sum (page 3583) 32 32 (-207149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3583x2_3 : Sum (page 3583) 64 32 (-264708) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3583x1_3 : Sum (page 3583) 32 64 (-471857) := join (a:=32) (n:=32) (m:=32) (z:=(-207149)) (w:=(-264708)) p3583x1_2 p3583x2_3
private theorem p3583x0_3 : Sum (page 3583) 0 96 (-214792) := join (a:=0) (n:=32) (m:=64) (z:=257065) (w:=(-471857)) p3583x0_1 p3583x1_3
private theorem p3583x3_4 : Sum (page 3583) 96 32 187728 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3583x4_5 : Sum (page 3583) 128 32 27947 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3583x5_6 : Sum (page 3583) 160 32 9068 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3583x4_6 : Sum (page 3583) 128 64 37015 := join (a:=128) (n:=32) (m:=32) (z:=27947) (w:=9068) p3583x4_5 p3583x5_6
private theorem p3583x3_6 : Sum (page 3583) 96 96 224743 := join (a:=96) (n:=32) (m:=64) (z:=187728) (w:=37015) p3583x3_4 p3583x4_6
private theorem p3583x0_6 : Sum (page 3583) 0 192 9951 := join (a:=0) (n:=96) (m:=96) (z:=(-214792)) (w:=224743) p3583x0_3 p3583x3_6
private theorem p3583x6_7 : Sum (page 3583) 192 32 (-122306) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3583x7_8 : Sum (page 3583) 224 32 135010 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3583x8_9 : Sum (page 3583) 256 32 109587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3583x7_9 : Sum (page 3583) 224 64 244597 := join (a:=224) (n:=32) (m:=32) (z:=135010) (w:=109587) p3583x7_8 p3583x8_9
private theorem p3583x6_9 : Sum (page 3583) 192 96 122291 := join (a:=192) (n:=32) (m:=64) (z:=(-122306)) (w:=244597) p3583x6_7 p3583x7_9
private theorem p3583x9_10 : Sum (page 3583) 288 32 (-194405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3583x10_11 : Sum (page 3583) 320 32 (-62692) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3583x9_11 : Sum (page 3583) 288 64 (-257097) := join (a:=288) (n:=32) (m:=32) (z:=(-194405)) (w:=(-62692)) p3583x9_10 p3583x10_11
private theorem p3583x11_12 : Sum (page 3583) 352 32 116843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3583x12_13 : Sum (page 3583) 384 8 22290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3583x11_13 : Sum (page 3583) 352 40 139133 := join (a:=352) (n:=32) (m:=8) (z:=116843) (w:=22290) p3583x11_12 p3583x12_13
private theorem p3583x9_13 : Sum (page 3583) 288 104 (-117964) := join (a:=288) (n:=64) (m:=40) (z:=(-257097)) (w:=139133) p3583x9_11 p3583x11_13
private theorem p3583x6_13 : Sum (page 3583) 192 200 4327 := join (a:=192) (n:=96) (m:=104) (z:=122291) (w:=(-117964)) p3583x6_9 p3583x9_13
private theorem p3583x0_13 : Sum (page 3583) 0 392 14278 := join (a:=0) (n:=192) (m:=200) (z:=9951) (w:=4327) p3583x0_6 p3583x6_13
private theorem r3583 : Mixed 3583 3584 := rect_one (certify (K:=695) (blocks:=392) (s:=3793) (t:=14278) (by decide +kernel) s3583x0_4 p3583x0_13 (by decide +kernel))
private theorem g3583 : Mixed 3584 3593 := from_sparse (skip_interval (n:=9) (w:=0x80d8084a04088080607) (by decide +kernel))
private theorem s3593x0_1 : Sum (candidate 3593) 1 192 362 := checked (by decide +kernel)
private theorem s3593x1_2 : Sum (candidate 3593) 193 192 (-3444) := checked (by decide +kernel)
private theorem s3593x0_2 : Sum (candidate 3593) 1 384 (-3082) := join (a:=1) (n:=192) (m:=192) (z:=362) (w:=(-3444)) s3593x0_1 s3593x1_2
private theorem s3593x2_3 : Sum (candidate 3593) 385 192 (-2182) := checked (by decide +kernel)
private theorem s3593x3_4 : Sum (candidate 3593) 577 119 9117 := checked (by decide +kernel)
private theorem s3593x2_4 : Sum (candidate 3593) 385 311 6935 := join (a:=385) (n:=192) (m:=119) (z:=(-2182)) (w:=9117) s3593x2_3 s3593x3_4
private theorem s3593x0_4 : Sum (candidate 3593) 1 695 3853 := join (a:=1) (n:=384) (m:=311) (z:=(-3082)) (w:=6935) s3593x0_2 s3593x2_4
private theorem p3593x0_1 : Sum (page 3593) 0 32 256418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3593x1_2 : Sum (page 3593) 32 32 (-206559) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3593x2_3 : Sum (page 3593) 64 32 (-264000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3593x1_3 : Sum (page 3593) 32 64 (-470559) := join (a:=32) (n:=32) (m:=32) (z:=(-206559)) (w:=(-264000)) p3593x1_2 p3593x2_3
private theorem p3593x0_3 : Sum (page 3593) 0 96 (-214141) := join (a:=0) (n:=32) (m:=64) (z:=256418) (w:=(-470559)) p3593x0_1 p3593x1_3
private theorem p3593x3_4 : Sum (page 3593) 96 32 187247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3593x4_5 : Sum (page 3593) 128 32 27744 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3593x5_6 : Sum (page 3593) 160 32 9028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3593x4_6 : Sum (page 3593) 128 64 36772 := join (a:=128) (n:=32) (m:=32) (z:=27744) (w:=9028) p3593x4_5 p3593x5_6
private theorem p3593x3_6 : Sum (page 3593) 96 96 224019 := join (a:=96) (n:=32) (m:=64) (z:=187247) (w:=36772) p3593x3_4 p3593x4_6
private theorem p3593x0_6 : Sum (page 3593) 0 192 9878 := join (a:=0) (n:=96) (m:=96) (z:=(-214141)) (w:=224019) p3593x0_3 p3593x3_6
private theorem p3593x6_7 : Sum (page 3593) 192 32 (-121924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3593x7_8 : Sum (page 3593) 224 32 134628 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3593x8_9 : Sum (page 3593) 256 32 109273 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3593x7_9 : Sum (page 3593) 224 64 243901 := join (a:=224) (n:=32) (m:=32) (z:=134628) (w:=109273) p3593x7_8 p3593x8_9
private theorem p3593x6_9 : Sum (page 3593) 192 96 121977 := join (a:=192) (n:=32) (m:=64) (z:=(-121924)) (w:=243901) p3593x6_7 p3593x7_9
private theorem p3593x9_10 : Sum (page 3593) 288 32 (-193870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3593x10_11 : Sum (page 3593) 320 32 (-62506) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3593x9_11 : Sum (page 3593) 288 64 (-256376) := join (a:=288) (n:=32) (m:=32) (z:=(-193870)) (w:=(-62506)) p3593x9_10 p3593x10_11
private theorem p3593x11_12 : Sum (page 3593) 352 32 116525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3593x12_13 : Sum (page 3593) 384 7 14569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3593x11_13 : Sum (page 3593) 352 39 131094 := join (a:=352) (n:=32) (m:=7) (z:=116525) (w:=14569) p3593x11_12 p3593x12_13
private theorem p3593x9_13 : Sum (page 3593) 288 103 (-125282) := join (a:=288) (n:=64) (m:=39) (z:=(-256376)) (w:=131094) p3593x9_11 p3593x11_13
private theorem p3593x6_13 : Sum (page 3593) 192 199 (-3305) := join (a:=192) (n:=96) (m:=103) (z:=121977) (w:=(-125282)) p3593x6_9 p3593x9_13
private theorem p3593x0_13 : Sum (page 3593) 0 391 6573 := join (a:=0) (n:=192) (m:=199) (z:=9878) (w:=(-3305)) p3593x0_6 p3593x6_13
private theorem r3593 : Mixed 3593 3594 := rect_one (certify (K:=695) (blocks:=391) (s:=3853) (t:=6573) (by decide +kernel) s3593x0_4 p3593x0_13 (by decide +kernel))
private theorem g3593 : Mixed 3594 3607 := from_sparse (skip_interval (n:=13) (w:=0x2028100602068407602018100a02) (by decide +kernel))
private theorem s3607x0_1 : Sum (candidate 3607) 1 192 411 := checked (by decide +kernel)
private theorem s3607x1_2 : Sum (candidate 3607) 193 192 (-3409) := checked (by decide +kernel)
private theorem s3607x0_2 : Sum (candidate 3607) 1 384 (-2998) := join (a:=1) (n:=192) (m:=192) (z:=411) (w:=(-3409)) s3607x0_1 s3607x1_2
private theorem s3607x2_3 : Sum (candidate 3607) 385 192 (-2350) := checked (by decide +kernel)
private theorem s3607x3_4 : Sum (candidate 3607) 577 116 9347 := checked (by decide +kernel)
private theorem s3607x2_4 : Sum (candidate 3607) 385 308 6997 := join (a:=385) (n:=192) (m:=116) (z:=(-2350)) (w:=9347) s3607x2_3 s3607x3_4
private theorem s3607x0_4 : Sum (candidate 3607) 1 692 3999 := join (a:=1) (n:=384) (m:=308) (z:=(-2998)) (w:=6997) s3607x0_2 s3607x2_4
private theorem p3607x0_1 : Sum (page 3607) 0 32 255328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3607x1_2 : Sum (page 3607) 32 32 (-205811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3607x2_3 : Sum (page 3607) 64 32 (-262969) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3607x1_3 : Sum (page 3607) 32 64 (-468780) := join (a:=32) (n:=32) (m:=32) (z:=(-205811)) (w:=(-262969)) p3607x1_2 p3607x2_3
private theorem p3607x0_3 : Sum (page 3607) 0 96 (-213452) := join (a:=0) (n:=32) (m:=64) (z:=255328) (w:=(-468780)) p3607x0_1 p3607x1_3
private theorem p3607x3_4 : Sum (page 3607) 96 32 186469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3607x4_5 : Sum (page 3607) 128 32 27678 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3607x5_6 : Sum (page 3607) 160 32 8917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3607x4_6 : Sum (page 3607) 128 64 36595 := join (a:=128) (n:=32) (m:=32) (z:=27678) (w:=8917) p3607x4_5 p3607x5_6
private theorem p3607x3_6 : Sum (page 3607) 96 96 223064 := join (a:=96) (n:=32) (m:=64) (z:=186469) (w:=36595) p3607x3_4 p3607x4_6
private theorem p3607x0_6 : Sum (page 3607) 0 192 9612 := join (a:=0) (n:=96) (m:=96) (z:=(-213452)) (w:=223064) p3607x0_3 p3607x3_6
private theorem p3607x6_7 : Sum (page 3607) 192 32 (-121439) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3607x7_8 : Sum (page 3607) 224 32 134029 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3607x8_9 : Sum (page 3607) 256 32 108864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3607x7_9 : Sum (page 3607) 224 64 242893 := join (a:=224) (n:=32) (m:=32) (z:=134029) (w:=108864) p3607x7_8 p3607x8_9
private theorem p3607x6_9 : Sum (page 3607) 192 96 121454 := join (a:=192) (n:=32) (m:=64) (z:=(-121439)) (w:=242893) p3607x6_7 p3607x7_9
private theorem p3607x9_10 : Sum (page 3607) 288 32 (-193098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3607x10_11 : Sum (page 3607) 320 32 (-62249) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3607x9_11 : Sum (page 3607) 288 64 (-255347) := join (a:=288) (n:=32) (m:=32) (z:=(-193098)) (w:=(-62249)) p3607x9_10 p3607x10_11
private theorem p3607x11_12 : Sum (page 3607) 352 32 116113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3607x12_13 : Sum (page 3607) 384 7 14550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3607x11_13 : Sum (page 3607) 352 39 130663 := join (a:=352) (n:=32) (m:=7) (z:=116113) (w:=14550) p3607x11_12 p3607x12_13
private theorem p3607x9_13 : Sum (page 3607) 288 103 (-124684) := join (a:=288) (n:=64) (m:=39) (z:=(-255347)) (w:=130663) p3607x9_11 p3607x11_13
private theorem p3607x6_13 : Sum (page 3607) 192 199 (-3230) := join (a:=192) (n:=96) (m:=103) (z:=121454) (w:=(-124684)) p3607x6_9 p3607x9_13
private theorem p3607x0_13 : Sum (page 3607) 0 391 6382 := join (a:=0) (n:=192) (m:=199) (z:=9612) (w:=(-3230)) p3607x0_6 p3607x6_13
private theorem r3607 : Mixed 3607 3608 := rect_one (certify (K:=692) (blocks:=391) (s:=3999) (t:=6382) (by decide +kernel) s3607x0_4 p3607x0_13 (by decide +kernel))
private theorem g3607 : Mixed 3608 3613 := from_sparse (skip_interval (n:=5) (w:=0x40b8081208) (by decide +kernel))
private theorem s3613x0_1 : Sum (candidate 3613) 1 192 261 := checked (by decide +kernel)
private theorem s3613x1_2 : Sum (candidate 3613) 193 192 (-3194) := checked (by decide +kernel)
private theorem s3613x0_2 : Sum (candidate 3613) 1 384 (-2933) := join (a:=1) (n:=192) (m:=192) (z:=261) (w:=(-3194)) s3613x0_1 s3613x1_2
private theorem s3613x2_3 : Sum (candidate 3613) 385 192 (-2408) := checked (by decide +kernel)
private theorem s3613x3_4 : Sum (candidate 3613) 577 117 9325 := checked (by decide +kernel)
private theorem s3613x2_4 : Sum (candidate 3613) 385 309 6917 := join (a:=385) (n:=192) (m:=117) (z:=(-2408)) (w:=9325) s3613x2_3 s3613x3_4
private theorem s3613x0_4 : Sum (candidate 3613) 1 693 3984 := join (a:=1) (n:=384) (m:=309) (z:=(-2933)) (w:=6917) s3613x0_2 s3613x2_4
private theorem p3613x0_1 : Sum (page 3613) 0 32 254948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3613x1_2 : Sum (page 3613) 32 32 (-205489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3613x2_3 : Sum (page 3613) 64 32 (-262533) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3613x1_3 : Sum (page 3613) 32 64 (-468022) := join (a:=32) (n:=32) (m:=32) (z:=(-205489)) (w:=(-262533)) p3613x1_2 p3613x2_3
private theorem p3613x0_3 : Sum (page 3613) 0 96 (-213074) := join (a:=0) (n:=32) (m:=64) (z:=254948) (w:=(-468022)) p3613x0_1 p3613x1_3
private theorem p3613x3_4 : Sum (page 3613) 96 32 186243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3613x4_5 : Sum (page 3613) 128 32 27611 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3613x5_6 : Sum (page 3613) 160 32 9046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3613x4_6 : Sum (page 3613) 128 64 36657 := join (a:=128) (n:=32) (m:=32) (z:=27611) (w:=9046) p3613x4_5 p3613x5_6
private theorem p3613x3_6 : Sum (page 3613) 96 96 222900 := join (a:=96) (n:=32) (m:=64) (z:=186243) (w:=36657) p3613x3_4 p3613x4_6
private theorem p3613x0_6 : Sum (page 3613) 0 192 9826 := join (a:=0) (n:=96) (m:=96) (z:=(-213074)) (w:=222900) p3613x0_3 p3613x3_6
private theorem p3613x6_7 : Sum (page 3613) 192 32 (-121255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3613x7_8 : Sum (page 3613) 224 32 133935 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3613x8_9 : Sum (page 3613) 256 32 108594 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3613x7_9 : Sum (page 3613) 224 64 242529 := join (a:=224) (n:=32) (m:=32) (z:=133935) (w:=108594) p3613x7_8 p3613x8_9
private theorem p3613x6_9 : Sum (page 3613) 192 96 121274 := join (a:=192) (n:=32) (m:=64) (z:=(-121255)) (w:=242529) p3613x6_7 p3613x7_9
private theorem p3613x9_10 : Sum (page 3613) 288 32 (-192801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3613x10_11 : Sum (page 3613) 320 32 (-62228) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3613x9_11 : Sum (page 3613) 288 64 (-255029) := join (a:=288) (n:=32) (m:=32) (z:=(-192801)) (w:=(-62228)) p3613x9_10 p3613x10_11
private theorem p3613x11_12 : Sum (page 3613) 352 32 115866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3613x12_13 : Sum (page 3613) 384 6 20019 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3613x11_13 : Sum (page 3613) 352 38 135885 := join (a:=352) (n:=32) (m:=6) (z:=115866) (w:=20019) p3613x11_12 p3613x12_13
private theorem p3613x9_13 : Sum (page 3613) 288 102 (-119144) := join (a:=288) (n:=64) (m:=38) (z:=(-255029)) (w:=135885) p3613x9_11 p3613x11_13
private theorem p3613x6_13 : Sum (page 3613) 192 198 2130 := join (a:=192) (n:=96) (m:=102) (z:=121274) (w:=(-119144)) p3613x6_9 p3613x9_13
private theorem p3613x0_13 : Sum (page 3613) 0 390 11956 := join (a:=0) (n:=192) (m:=198) (z:=9826) (w:=2130) p3613x0_6 p3613x6_13
private theorem r3613 : Mixed 3613 3614 := rect_one (certify (K:=693) (blocks:=390) (s:=3984) (t:=11956) (by decide +kernel) s3613x0_4 p3613x0_13 (by decide +kernel))
private theorem g3613 : Mixed 3614 3617 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s3617x0_1 : Sum (candidate 3617) 1 192 470 := checked (by decide +kernel)
private theorem s3617x1_2 : Sum (candidate 3617) 193 192 (-3314) := checked (by decide +kernel)
private theorem s3617x0_2 : Sum (candidate 3617) 1 384 (-2844) := join (a:=1) (n:=192) (m:=192) (z:=470) (w:=(-3314)) s3617x0_1 s3617x1_2
private theorem s3617x2_3 : Sum (candidate 3617) 385 192 (-2083) := checked (by decide +kernel)
private theorem s3617x3_4 : Sum (candidate 3617) 577 116 9089 := checked (by decide +kernel)
private theorem s3617x2_4 : Sum (candidate 3617) 385 308 7006 := join (a:=385) (n:=192) (m:=116) (z:=(-2083)) (w:=9089) s3617x2_3 s3617x3_4
private theorem s3617x0_4 : Sum (candidate 3617) 1 692 4162 := join (a:=1) (n:=384) (m:=308) (z:=(-2844)) (w:=7006) s3617x0_2 s3617x2_4
private theorem p3617x0_1 : Sum (page 3617) 0 32 254713 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3617x1_2 : Sum (page 3617) 32 32 (-205193) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3617x2_3 : Sum (page 3617) 64 32 (-262294) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3617x1_3 : Sum (page 3617) 32 64 (-467487) := join (a:=32) (n:=32) (m:=32) (z:=(-205193)) (w:=(-262294)) p3617x1_2 p3617x2_3
private theorem p3617x0_3 : Sum (page 3617) 0 96 (-212774) := join (a:=0) (n:=32) (m:=64) (z:=254713) (w:=(-467487)) p3617x0_1 p3617x1_3
private theorem p3617x3_4 : Sum (page 3617) 96 32 185927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3617x4_5 : Sum (page 3617) 128 32 27659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3617x5_6 : Sum (page 3617) 160 32 8923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3617x4_6 : Sum (page 3617) 128 64 36582 := join (a:=128) (n:=32) (m:=32) (z:=27659) (w:=8923) p3617x4_5 p3617x5_6
private theorem p3617x3_6 : Sum (page 3617) 96 96 222509 := join (a:=96) (n:=32) (m:=64) (z:=185927) (w:=36582) p3617x3_4 p3617x4_6
private theorem p3617x0_6 : Sum (page 3617) 0 192 9735 := join (a:=0) (n:=96) (m:=96) (z:=(-212774)) (w:=222509) p3617x0_3 p3617x3_6
private theorem p3617x6_7 : Sum (page 3617) 192 32 (-121108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3617x7_8 : Sum (page 3617) 224 32 133621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3617x8_9 : Sum (page 3617) 256 32 108468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3617x7_9 : Sum (page 3617) 224 64 242089 := join (a:=224) (n:=32) (m:=32) (z:=133621) (w:=108468) p3617x7_8 p3617x8_9
private theorem p3617x6_9 : Sum (page 3617) 192 96 120981 := join (a:=192) (n:=32) (m:=64) (z:=(-121108)) (w:=242089) p3617x6_7 p3617x7_9
private theorem p3617x9_10 : Sum (page 3617) 288 32 (-192597) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3617x10_11 : Sum (page 3617) 320 32 (-62154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3617x9_11 : Sum (page 3617) 288 64 (-254751) := join (a:=288) (n:=32) (m:=32) (z:=(-192597)) (w:=(-62154)) p3617x9_10 p3617x10_11
private theorem p3617x11_12 : Sum (page 3617) 352 32 115774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3617x12_13 : Sum (page 3617) 384 6 20016 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3617x11_13 : Sum (page 3617) 352 38 135790 := join (a:=352) (n:=32) (m:=6) (z:=115774) (w:=20016) p3617x11_12 p3617x12_13
private theorem p3617x9_13 : Sum (page 3617) 288 102 (-118961) := join (a:=288) (n:=64) (m:=38) (z:=(-254751)) (w:=135790) p3617x9_11 p3617x11_13
private theorem p3617x6_13 : Sum (page 3617) 192 198 2020 := join (a:=192) (n:=96) (m:=102) (z:=120981) (w:=(-118961)) p3617x6_9 p3617x9_13
private theorem p3617x0_13 : Sum (page 3617) 0 390 11755 := join (a:=0) (n:=192) (m:=198) (z:=9735) (w:=2020) p3617x0_6 p3617x6_13
private theorem r3617 : Mixed 3617 3618 := rect_one (certify (K:=692) (blocks:=390) (s:=4162) (t:=11755) (by decide +kernel) s3617x0_4 p3617x0_13 (by decide +kernel))
private theorem g3617 : Mixed 3618 3623 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s3623x0_1 : Sum (candidate 3623) 1 192 125 := checked (by decide +kernel)
private theorem s3623x1_2 : Sum (candidate 3623) 193 192 (-2779) := checked (by decide +kernel)
private theorem s3623x0_2 : Sum (candidate 3623) 1 384 (-2654) := join (a:=1) (n:=192) (m:=192) (z:=125) (w:=(-2779)) s3623x0_1 s3623x1_2
private theorem s3623x2_3 : Sum (candidate 3623) 385 192 (-2500) := checked (by decide +kernel)
private theorem s3623x3_4 : Sum (candidate 3623) 577 115 9126 := checked (by decide +kernel)
private theorem s3623x2_4 : Sum (candidate 3623) 385 307 6626 := join (a:=385) (n:=192) (m:=115) (z:=(-2500)) (w:=9126) s3623x2_3 s3623x3_4
private theorem s3623x0_4 : Sum (candidate 3623) 1 691 3972 := join (a:=1) (n:=384) (m:=307) (z:=(-2654)) (w:=6626) s3623x0_2 s3623x2_4
private theorem p3623x0_1 : Sum (page 3623) 0 32 254253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3623x1_2 : Sum (page 3623) 32 32 (-204851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3623x2_3 : Sum (page 3623) 64 32 (-261789) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3623x1_3 : Sum (page 3623) 32 64 (-466640) := join (a:=32) (n:=32) (m:=32) (z:=(-204851)) (w:=(-261789)) p3623x1_2 p3623x2_3
private theorem p3623x0_3 : Sum (page 3623) 0 96 (-212387) := join (a:=0) (n:=32) (m:=64) (z:=254253) (w:=(-466640)) p3623x0_1 p3623x1_3
private theorem p3623x3_4 : Sum (page 3623) 96 32 185677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3623x4_5 : Sum (page 3623) 128 32 27595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3623x5_6 : Sum (page 3623) 160 32 8885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3623x4_6 : Sum (page 3623) 128 64 36480 := join (a:=128) (n:=32) (m:=32) (z:=27595) (w:=8885) p3623x4_5 p3623x5_6
private theorem p3623x3_6 : Sum (page 3623) 96 96 222157 := join (a:=96) (n:=32) (m:=64) (z:=185677) (w:=36480) p3623x3_4 p3623x4_6
private theorem p3623x0_6 : Sum (page 3623) 0 192 9770 := join (a:=0) (n:=96) (m:=96) (z:=(-212387)) (w:=222157) p3623x0_3 p3623x3_6
private theorem p3623x6_7 : Sum (page 3623) 192 32 (-120914) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3623x7_8 : Sum (page 3623) 224 32 133490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3623x8_9 : Sum (page 3623) 256 32 108238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3623x7_9 : Sum (page 3623) 224 64 241728 := join (a:=224) (n:=32) (m:=32) (z:=133490) (w:=108238) p3623x7_8 p3623x8_9
private theorem p3623x6_9 : Sum (page 3623) 192 96 120814 := join (a:=192) (n:=32) (m:=64) (z:=(-120914)) (w:=241728) p3623x6_7 p3623x7_9
private theorem p3623x9_10 : Sum (page 3623) 288 32 (-192260) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3623x10_11 : Sum (page 3623) 320 32 (-61980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3623x9_11 : Sum (page 3623) 288 64 (-254240) := join (a:=288) (n:=32) (m:=32) (z:=(-192260)) (w:=(-61980)) p3623x9_10 p3623x10_11
private theorem p3623x11_12 : Sum (page 3623) 352 32 115602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3623x12_13 : Sum (page 3623) 384 6 19976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3623x11_13 : Sum (page 3623) 352 38 135578 := join (a:=352) (n:=32) (m:=6) (z:=115602) (w:=19976) p3623x11_12 p3623x12_13
private theorem p3623x9_13 : Sum (page 3623) 288 102 (-118662) := join (a:=288) (n:=64) (m:=38) (z:=(-254240)) (w:=135578) p3623x9_11 p3623x11_13
private theorem p3623x6_13 : Sum (page 3623) 192 198 2152 := join (a:=192) (n:=96) (m:=102) (z:=120814) (w:=(-118662)) p3623x6_9 p3623x9_13
private theorem p3623x0_13 : Sum (page 3623) 0 390 11922 := join (a:=0) (n:=192) (m:=198) (z:=9770) (w:=2152) p3623x0_6 p3623x6_13
private theorem r3623 : Mixed 3623 3624 := rect_one (certify (K:=691) (blocks:=390) (s:=3972) (t:=11922) (by decide +kernel) s3623x0_4 p3623x0_13 (by decide +kernel))
private theorem g3623 : Mixed 3624 3631 := from_sparse (skip_interval (n:=7) (w:=0x82604048083a08) (by decide +kernel))
private theorem s3631x0_1 : Sum (candidate 3631) 1 192 473 := checked (by decide +kernel)
private theorem s3631x1_2 : Sum (candidate 3631) 193 192 (-2976) := checked (by decide +kernel)
private theorem s3631x0_2 : Sum (candidate 3631) 1 384 (-2503) := join (a:=1) (n:=192) (m:=192) (z:=473) (w:=(-2976)) s3631x0_1 s3631x1_2
private theorem s3631x2_3 : Sum (candidate 3631) 385 192 (-2667) := checked (by decide +kernel)
private theorem s3631x3_4 : Sum (candidate 3631) 577 115 9136 := checked (by decide +kernel)
private theorem s3631x2_4 : Sum (candidate 3631) 385 307 6469 := join (a:=385) (n:=192) (m:=115) (z:=(-2667)) (w:=9136) s3631x2_3 s3631x3_4
private theorem s3631x0_4 : Sum (candidate 3631) 1 691 3966 := join (a:=1) (n:=384) (m:=307) (z:=(-2503)) (w:=6469) s3631x0_2 s3631x2_4
private theorem p3631x0_1 : Sum (page 3631) 0 32 253737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3631x1_2 : Sum (page 3631) 32 32 (-204357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3631x2_3 : Sum (page 3631) 64 32 (-261179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3631x1_3 : Sum (page 3631) 32 64 (-465536) := join (a:=32) (n:=32) (m:=32) (z:=(-204357)) (w:=(-261179)) p3631x1_2 p3631x2_3
private theorem p3631x0_3 : Sum (page 3631) 0 96 (-211799) := join (a:=0) (n:=32) (m:=64) (z:=253737) (w:=(-465536)) p3631x0_1 p3631x1_3
private theorem p3631x3_4 : Sum (page 3631) 96 32 185224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3631x4_5 : Sum (page 3631) 128 32 27450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3631x5_6 : Sum (page 3631) 160 32 8847 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3631x4_6 : Sum (page 3631) 128 64 36297 := join (a:=128) (n:=32) (m:=32) (z:=27450) (w:=8847) p3631x4_5 p3631x5_6
private theorem p3631x3_6 : Sum (page 3631) 96 96 221521 := join (a:=96) (n:=32) (m:=64) (z:=185224) (w:=36297) p3631x3_4 p3631x4_6
private theorem p3631x0_6 : Sum (page 3631) 0 192 9722 := join (a:=0) (n:=96) (m:=96) (z:=(-211799)) (w:=221521) p3631x0_3 p3631x3_6
private theorem p3631x6_7 : Sum (page 3631) 192 32 (-120589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3631x7_8 : Sum (page 3631) 224 32 133131 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3631x8_9 : Sum (page 3631) 256 32 108085 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3631x7_9 : Sum (page 3631) 224 64 241216 := join (a:=224) (n:=32) (m:=32) (z:=133131) (w:=108085) p3631x7_8 p3631x8_9
private theorem p3631x6_9 : Sum (page 3631) 192 96 120627 := join (a:=192) (n:=32) (m:=64) (z:=(-120589)) (w:=241216) p3631x6_7 p3631x7_9
private theorem p3631x9_10 : Sum (page 3631) 288 32 (-191835) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3631x10_11 : Sum (page 3631) 320 32 (-61825) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3631x9_11 : Sum (page 3631) 288 64 (-253660) := join (a:=288) (n:=32) (m:=32) (z:=(-191835)) (w:=(-61825)) p3631x9_10 p3631x10_11
private theorem p3631x11_12 : Sum (page 3631) 352 32 115272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3631x12_13 : Sum (page 3631) 384 5 19967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3631x11_13 : Sum (page 3631) 352 37 135239 := join (a:=352) (n:=32) (m:=5) (z:=115272) (w:=19967) p3631x11_12 p3631x12_13
private theorem p3631x9_13 : Sum (page 3631) 288 101 (-118421) := join (a:=288) (n:=64) (m:=37) (z:=(-253660)) (w:=135239) p3631x9_11 p3631x11_13
private theorem p3631x6_13 : Sum (page 3631) 192 197 2206 := join (a:=192) (n:=96) (m:=101) (z:=120627) (w:=(-118421)) p3631x6_9 p3631x9_13
private theorem p3631x0_13 : Sum (page 3631) 0 389 11928 := join (a:=0) (n:=192) (m:=197) (z:=9722) (w:=2206) p3631x0_6 p3631x6_13
private theorem r3631 : Mixed 3631 3632 := rect_one (certify (K:=691) (blocks:=389) (s:=3966) (t:=11928) (by decide +kernel) s3631x0_4 p3631x0_13 (by decide +kernel))
private theorem g3631 : Mixed 3632 3637 := from_sparse (skip_interval (n:=5) (w:=0x4028080610) (by decide +kernel))
private theorem s3637x0_1 : Sum (candidate 3637) 1 192 344 := checked (by decide +kernel)
private theorem s3637x1_2 : Sum (candidate 3637) 193 192 (-2707) := checked (by decide +kernel)
private theorem s3637x0_2 : Sum (candidate 3637) 1 384 (-2363) := join (a:=1) (n:=192) (m:=192) (z:=344) (w:=(-2707)) s3637x0_1 s3637x1_2
private theorem s3637x2_3 : Sum (candidate 3637) 385 192 (-2688) := checked (by decide +kernel)
private theorem s3637x3_4 : Sum (candidate 3637) 577 114 9029 := checked (by decide +kernel)
private theorem s3637x2_4 : Sum (candidate 3637) 385 306 6341 := join (a:=385) (n:=192) (m:=114) (z:=(-2688)) (w:=9029) s3637x2_3 s3637x3_4
private theorem s3637x0_4 : Sum (candidate 3637) 1 690 3978 := join (a:=1) (n:=384) (m:=306) (z:=(-2363)) (w:=6341) s3637x0_2 s3637x2_4
private theorem p3637x0_1 : Sum (page 3637) 0 32 253325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3637x1_2 : Sum (page 3637) 32 32 (-204122) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3637x2_3 : Sum (page 3637) 64 32 (-260786) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3637x1_3 : Sum (page 3637) 32 64 (-464908) := join (a:=32) (n:=32) (m:=32) (z:=(-204122)) (w:=(-260786)) p3637x1_2 p3637x2_3
private theorem p3637x0_3 : Sum (page 3637) 0 96 (-211583) := join (a:=0) (n:=32) (m:=64) (z:=253325) (w:=(-464908)) p3637x0_1 p3637x1_3
private theorem p3637x3_4 : Sum (page 3637) 96 32 184966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3637x4_5 : Sum (page 3637) 128 32 27444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3637x5_6 : Sum (page 3637) 160 32 8949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3637x4_6 : Sum (page 3637) 128 64 36393 := join (a:=128) (n:=32) (m:=32) (z:=27444) (w:=8949) p3637x4_5 p3637x5_6
private theorem p3637x3_6 : Sum (page 3637) 96 96 221359 := join (a:=96) (n:=32) (m:=64) (z:=184966) (w:=36393) p3637x3_4 p3637x4_6
private theorem p3637x0_6 : Sum (page 3637) 0 192 9776 := join (a:=0) (n:=96) (m:=96) (z:=(-211583)) (w:=221359) p3637x0_3 p3637x3_6
private theorem p3637x6_7 : Sum (page 3637) 192 32 (-120383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3637x7_8 : Sum (page 3637) 224 32 132926 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3637x8_9 : Sum (page 3637) 256 32 107903 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3637x7_9 : Sum (page 3637) 224 64 240829 := join (a:=224) (n:=32) (m:=32) (z:=132926) (w:=107903) p3637x7_8 p3637x8_9
private theorem p3637x6_9 : Sum (page 3637) 192 96 120446 := join (a:=192) (n:=32) (m:=64) (z:=(-120383)) (w:=240829) p3637x6_7 p3637x7_9
private theorem p3637x9_10 : Sum (page 3637) 288 32 (-191535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3637x10_11 : Sum (page 3637) 320 32 (-61802) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3637x9_11 : Sum (page 3637) 288 64 (-253337) := join (a:=288) (n:=32) (m:=32) (z:=(-191535)) (w:=(-61802)) p3637x9_10 p3637x10_11
private theorem p3637x11_12 : Sum (page 3637) 352 32 115085 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3637x12_13 : Sum (page 3637) 384 5 19923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3637x11_13 : Sum (page 3637) 352 37 135008 := join (a:=352) (n:=32) (m:=5) (z:=115085) (w:=19923) p3637x11_12 p3637x12_13
private theorem p3637x9_13 : Sum (page 3637) 288 101 (-118329) := join (a:=288) (n:=64) (m:=37) (z:=(-253337)) (w:=135008) p3637x9_11 p3637x11_13
private theorem p3637x6_13 : Sum (page 3637) 192 197 2117 := join (a:=192) (n:=96) (m:=101) (z:=120446) (w:=(-118329)) p3637x6_9 p3637x9_13
private theorem p3637x0_13 : Sum (page 3637) 0 389 11893 := join (a:=0) (n:=192) (m:=197) (z:=9776) (w:=2117) p3637x0_6 p3637x6_13
private theorem r3637 : Mixed 3637 3638 := rect_one (certify (K:=690) (blocks:=389) (s:=3978) (t:=11893) (by decide +kernel) s3637x0_4 p3637x0_13 (by decide +kernel))
private theorem g3637 : Mixed 3638 3643 := from_sparse (skip_interval (n:=5) (w:=0x2058200602) (by decide +kernel))
private theorem s3643x0_1 : Sum (candidate 3643) 1 192 243 := checked (by decide +kernel)
private theorem s3643x1_2 : Sum (candidate 3643) 193 192 (-2883) := checked (by decide +kernel)
private theorem s3643x0_2 : Sum (candidate 3643) 1 384 (-2640) := join (a:=1) (n:=192) (m:=192) (z:=243) (w:=(-2883)) s3643x0_1 s3643x1_2
private theorem s3643x2_3 : Sum (candidate 3643) 385 192 (-2445) := checked (by decide +kernel)
private theorem s3643x3_4 : Sum (candidate 3643) 577 113 8992 := checked (by decide +kernel)
private theorem s3643x2_4 : Sum (candidate 3643) 385 305 6547 := join (a:=385) (n:=192) (m:=113) (z:=(-2445)) (w:=8992) s3643x2_3 s3643x3_4
private theorem s3643x0_4 : Sum (candidate 3643) 1 689 3907 := join (a:=1) (n:=384) (m:=305) (z:=(-2640)) (w:=6547) s3643x0_2 s3643x2_4
private theorem p3643x0_1 : Sum (page 3643) 0 32 252869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3643x1_2 : Sum (page 3643) 32 32 (-203803) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3643x2_3 : Sum (page 3643) 64 32 (-260318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3643x1_3 : Sum (page 3643) 32 64 (-464121) := join (a:=32) (n:=32) (m:=32) (z:=(-203803)) (w:=(-260318)) p3643x1_2 p3643x2_3
private theorem p3643x0_3 : Sum (page 3643) 0 96 (-211252) := join (a:=0) (n:=32) (m:=64) (z:=252869) (w:=(-464121)) p3643x0_1 p3643x1_3
private theorem p3643x3_4 : Sum (page 3643) 96 32 184659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3643x4_5 : Sum (page 3643) 128 32 27450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3643x5_6 : Sum (page 3643) 160 32 8880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3643x4_6 : Sum (page 3643) 128 64 36330 := join (a:=128) (n:=32) (m:=32) (z:=27450) (w:=8880) p3643x4_5 p3643x5_6
private theorem p3643x3_6 : Sum (page 3643) 96 96 220989 := join (a:=96) (n:=32) (m:=64) (z:=184659) (w:=36330) p3643x3_4 p3643x4_6
private theorem p3643x0_6 : Sum (page 3643) 0 192 9737 := join (a:=0) (n:=96) (m:=96) (z:=(-211252)) (w:=220989) p3643x0_3 p3643x3_6
private theorem p3643x6_7 : Sum (page 3643) 192 32 (-120206) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3643x7_8 : Sum (page 3643) 224 32 132782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3643x8_9 : Sum (page 3643) 256 32 107641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3643x7_9 : Sum (page 3643) 224 64 240423 := join (a:=224) (n:=32) (m:=32) (z:=132782) (w:=107641) p3643x7_8 p3643x8_9
private theorem p3643x6_9 : Sum (page 3643) 192 96 120217 := join (a:=192) (n:=32) (m:=64) (z:=(-120206)) (w:=240423) p3643x6_7 p3643x7_9
private theorem p3643x9_10 : Sum (page 3643) 288 32 (-191196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3643x10_11 : Sum (page 3643) 320 32 (-61685) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3643x9_11 : Sum (page 3643) 288 64 (-252881) := join (a:=288) (n:=32) (m:=32) (z:=(-191196)) (w:=(-61685)) p3643x9_10 p3643x10_11
private theorem p3643x11_12 : Sum (page 3643) 352 32 114987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3643x12_13 : Sum (page 3643) 384 5 19881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3643x11_13 : Sum (page 3643) 352 37 134868 := join (a:=352) (n:=32) (m:=5) (z:=114987) (w:=19881) p3643x11_12 p3643x12_13
private theorem p3643x9_13 : Sum (page 3643) 288 101 (-118013) := join (a:=288) (n:=64) (m:=37) (z:=(-252881)) (w:=134868) p3643x9_11 p3643x11_13
private theorem p3643x6_13 : Sum (page 3643) 192 197 2204 := join (a:=192) (n:=96) (m:=101) (z:=120217) (w:=(-118013)) p3643x6_9 p3643x9_13
private theorem p3643x0_13 : Sum (page 3643) 0 389 11941 := join (a:=0) (n:=192) (m:=197) (z:=9737) (w:=2204) p3643x0_6 p3643x6_13
private theorem r3643 : Mixed 3643 3644 := rect_one (certify (K:=689) (blocks:=389) (s:=3907) (t:=11941) (by decide +kernel) s3643x0_4 p3643x0_13 (by decide +kernel))
private theorem g3643 : Mixed 3644 3659 := from_sparse (skip_interval (n:=15) (w:=0x80608028081a04018085239038080a04) (by decide +kernel))
private theorem s3659x0_1 : Sum (candidate 3659) 1 192 55 := checked (by decide +kernel)
private theorem s3659x1_2 : Sum (candidate 3659) 193 192 (-2161) := checked (by decide +kernel)
private theorem s3659x0_2 : Sum (candidate 3659) 1 384 (-2106) := join (a:=1) (n:=192) (m:=192) (z:=55) (w:=(-2161)) s3659x0_1 s3659x1_2
private theorem s3659x2_3 : Sum (candidate 3659) 385 192 (-2546) := checked (by decide +kernel)
private theorem s3659x3_4 : Sum (candidate 3659) 577 111 8748 := checked (by decide +kernel)
private theorem s3659x2_4 : Sum (candidate 3659) 385 303 6202 := join (a:=385) (n:=192) (m:=111) (z:=(-2546)) (w:=8748) s3659x2_3 s3659x3_4
private theorem s3659x0_4 : Sum (candidate 3659) 1 687 4096 := join (a:=1) (n:=384) (m:=303) (z:=(-2106)) (w:=6202) s3659x0_2 s3659x2_4
private theorem p3659x0_1 : Sum (page 3659) 0 32 251804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3659x1_2 : Sum (page 3659) 32 32 (-202862) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3659x2_3 : Sum (page 3659) 64 32 (-259235) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3659x1_3 : Sum (page 3659) 32 64 (-462097) := join (a:=32) (n:=32) (m:=32) (z:=(-202862)) (w:=(-259235)) p3659x1_2 p3659x2_3
private theorem p3659x0_3 : Sum (page 3659) 0 96 (-210293) := join (a:=0) (n:=32) (m:=64) (z:=251804) (w:=(-462097)) p3659x0_1 p3659x1_3
private theorem p3659x3_4 : Sum (page 3659) 96 32 183857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3659x4_5 : Sum (page 3659) 128 32 27315 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3659x5_6 : Sum (page 3659) 160 32 8895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3659x4_6 : Sum (page 3659) 128 64 36210 := join (a:=128) (n:=32) (m:=32) (z:=27315) (w:=8895) p3659x4_5 p3659x5_6
private theorem p3659x3_6 : Sum (page 3659) 96 96 220067 := join (a:=96) (n:=32) (m:=64) (z:=183857) (w:=36210) p3659x3_4 p3659x4_6
private theorem p3659x0_6 : Sum (page 3659) 0 192 9774 := join (a:=0) (n:=96) (m:=96) (z:=(-210293)) (w:=220067) p3659x0_3 p3659x3_6
private theorem p3659x6_7 : Sum (page 3659) 192 32 (-119799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3659x7_8 : Sum (page 3659) 224 32 132109 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3659x8_9 : Sum (page 3659) 256 32 107204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3659x7_9 : Sum (page 3659) 224 64 239313 := join (a:=224) (n:=32) (m:=32) (z:=132109) (w:=107204) p3659x7_8 p3659x8_9
private theorem p3659x6_9 : Sum (page 3659) 192 96 119514 := join (a:=192) (n:=32) (m:=64) (z:=(-119799)) (w:=239313) p3659x6_7 p3659x7_9
private theorem p3659x9_10 : Sum (page 3659) 288 32 (-190391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3659x10_11 : Sum (page 3659) 320 32 (-61396) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3659x9_11 : Sum (page 3659) 288 64 (-251787) := join (a:=288) (n:=32) (m:=32) (z:=(-190391)) (w:=(-61396)) p3659x9_10 p3659x10_11
private theorem p3659x11_12 : Sum (page 3659) 352 32 114394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3659x12_13 : Sum (page 3659) 384 4 12254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3659x11_13 : Sum (page 3659) 352 36 126648 := join (a:=352) (n:=32) (m:=4) (z:=114394) (w:=12254) p3659x11_12 p3659x12_13
private theorem p3659x9_13 : Sum (page 3659) 288 100 (-125139) := join (a:=288) (n:=64) (m:=36) (z:=(-251787)) (w:=126648) p3659x9_11 p3659x11_13
private theorem p3659x6_13 : Sum (page 3659) 192 196 (-5625) := join (a:=192) (n:=96) (m:=100) (z:=119514) (w:=(-125139)) p3659x6_9 p3659x9_13
private theorem p3659x0_13 : Sum (page 3659) 0 388 4149 := join (a:=0) (n:=192) (m:=196) (z:=9774) (w:=(-5625)) p3659x0_6 p3659x6_13
private theorem r3659 : Mixed 3659 3660 := rect_one (certify (K:=687) (blocks:=388) (s:=4096) (t:=4149) (by decide +kernel) s3659x0_4 p3659x0_13 (by decide +kernel))
private theorem g3659 : Mixed 3660 3671 := from_sparse (skip_interval (n:=11) (w:=0x80604098080a10048080e04) (by decide +kernel))
private theorem s3671x0_1 : Sum (candidate 3671) 1 192 511 := checked (by decide +kernel)
private theorem s3671x1_2 : Sum (candidate 3671) 193 192 (-2493) := checked (by decide +kernel)
private theorem s3671x0_2 : Sum (candidate 3671) 1 384 (-1982) := join (a:=1) (n:=192) (m:=192) (z:=511) (w:=(-2493)) s3671x0_1 s3671x1_2
private theorem s3671x2_3 : Sum (candidate 3671) 385 192 (-2442) := checked (by decide +kernel)
private theorem s3671x3_4 : Sum (candidate 3671) 577 111 8499 := checked (by decide +kernel)
private theorem s3671x2_4 : Sum (candidate 3671) 385 303 6057 := join (a:=385) (n:=192) (m:=111) (z:=(-2442)) (w:=8499) s3671x2_3 s3671x3_4
private theorem s3671x0_4 : Sum (candidate 3671) 1 687 4075 := join (a:=1) (n:=384) (m:=303) (z:=(-1982)) (w:=6057) s3671x0_2 s3671x2_4
private theorem p3671x0_1 : Sum (page 3671) 0 32 250929 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3671x1_2 : Sum (page 3671) 32 32 (-202251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3671x2_3 : Sum (page 3671) 64 32 (-258346) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3671x1_3 : Sum (page 3671) 32 64 (-460597) := join (a:=32) (n:=32) (m:=32) (z:=(-202251)) (w:=(-258346)) p3671x1_2 p3671x2_3
private theorem p3671x0_3 : Sum (page 3671) 0 96 (-209668) := join (a:=0) (n:=32) (m:=64) (z:=250929) (w:=(-460597)) p3671x0_1 p3671x1_3
private theorem p3671x3_4 : Sum (page 3671) 96 32 183272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3671x4_5 : Sum (page 3671) 128 32 27145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3671x5_6 : Sum (page 3671) 160 32 8857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3671x4_6 : Sum (page 3671) 128 64 36002 := join (a:=128) (n:=32) (m:=32) (z:=27145) (w:=8857) p3671x4_5 p3671x5_6
private theorem p3671x3_6 : Sum (page 3671) 96 96 219274 := join (a:=96) (n:=32) (m:=64) (z:=183272) (w:=36002) p3671x3_4 p3671x4_6
private theorem p3671x0_6 : Sum (page 3671) 0 192 9606 := join (a:=0) (n:=96) (m:=96) (z:=(-209668)) (w:=219274) p3671x0_3 p3671x3_6
private theorem p3671x6_7 : Sum (page 3671) 192 32 (-119381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3671x7_8 : Sum (page 3671) 224 32 131747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3671x8_9 : Sum (page 3671) 256 32 106907 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3671x7_9 : Sum (page 3671) 224 64 238654 := join (a:=224) (n:=32) (m:=32) (z:=131747) (w:=106907) p3671x7_8 p3671x8_9
private theorem p3671x6_9 : Sum (page 3671) 192 96 119273 := join (a:=192) (n:=32) (m:=64) (z:=(-119381)) (w:=238654) p3671x6_7 p3671x7_9
private theorem p3671x9_10 : Sum (page 3671) 288 32 (-189731) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3671x10_11 : Sum (page 3671) 320 32 (-61221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3671x9_11 : Sum (page 3671) 288 64 (-250952) := join (a:=288) (n:=32) (m:=32) (z:=(-189731)) (w:=(-61221)) p3671x9_10 p3671x10_11
private theorem p3671x11_12 : Sum (page 3671) 352 32 113998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3671x12_13 : Sum (page 3671) 384 3 (-8365) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3671x11_13 : Sum (page 3671) 352 35 105633 := join (a:=352) (n:=32) (m:=3) (z:=113998) (w:=(-8365)) p3671x11_12 p3671x12_13
private theorem p3671x9_13 : Sum (page 3671) 288 99 (-145319) := join (a:=288) (n:=64) (m:=35) (z:=(-250952)) (w:=105633) p3671x9_11 p3671x11_13
private theorem p3671x6_13 : Sum (page 3671) 192 195 (-26046) := join (a:=192) (n:=96) (m:=99) (z:=119273) (w:=(-145319)) p3671x6_9 p3671x9_13
private theorem p3671x0_13 : Sum (page 3671) 0 387 (-16440) := join (a:=0) (n:=192) (m:=195) (z:=9606) (w:=(-26046)) p3671x0_6 p3671x6_13
private theorem r3671 : Mixed 3671 3672 := rect_one (certify (K:=687) (blocks:=387) (s:=4075) (t:=(-16440)) (by decide +kernel) s3671x0_4 p3671x0_13 (by decide +kernel))
private theorem g3671 : Mixed 3672 3673 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s3673x0_1 : Sum (candidate 3673) 1 192 416 := checked (by decide +kernel)
private theorem s3673x1_2 : Sum (candidate 3673) 193 192 (-2457) := checked (by decide +kernel)
private theorem s3673x0_2 : Sum (candidate 3673) 1 384 (-2041) := join (a:=1) (n:=192) (m:=192) (z:=416) (w:=(-2457)) s3673x0_1 s3673x1_2
private theorem s3673x2_3 : Sum (candidate 3673) 385 192 (-2619) := checked (by decide +kernel)
private theorem s3673x3_4 : Sum (candidate 3673) 577 111 8588 := checked (by decide +kernel)
private theorem s3673x2_4 : Sum (candidate 3673) 385 303 5969 := join (a:=385) (n:=192) (m:=111) (z:=(-2619)) (w:=8588) s3673x2_3 s3673x3_4
private theorem s3673x0_4 : Sum (candidate 3673) 1 687 3928 := join (a:=1) (n:=384) (m:=303) (z:=(-2041)) (w:=5969) s3673x0_2 s3673x2_4
private theorem p3673x0_1 : Sum (page 3673) 0 32 250791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3673x1_2 : Sum (page 3673) 32 32 (-202011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3673x2_3 : Sum (page 3673) 64 32 (-258298) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3673x1_3 : Sum (page 3673) 32 64 (-460309) := join (a:=32) (n:=32) (m:=32) (z:=(-202011)) (w:=(-258298)) p3673x1_2 p3673x2_3
private theorem p3673x0_3 : Sum (page 3673) 0 96 (-209518) := join (a:=0) (n:=32) (m:=64) (z:=250791) (w:=(-460309)) p3673x0_1 p3673x1_3
private theorem p3673x3_4 : Sum (page 3673) 96 32 183176 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3673x4_5 : Sum (page 3673) 128 32 27134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3673x5_6 : Sum (page 3673) 160 32 8801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3673x4_6 : Sum (page 3673) 128 64 35935 := join (a:=128) (n:=32) (m:=32) (z:=27134) (w:=8801) p3673x4_5 p3673x5_6
private theorem p3673x3_6 : Sum (page 3673) 96 96 219111 := join (a:=96) (n:=32) (m:=64) (z:=183176) (w:=35935) p3673x3_4 p3673x4_6
private theorem p3673x0_6 : Sum (page 3673) 0 192 9593 := join (a:=0) (n:=96) (m:=96) (z:=(-209518)) (w:=219111) p3673x0_3 p3673x3_6
private theorem p3673x6_7 : Sum (page 3673) 192 32 (-119246) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3673x7_8 : Sum (page 3673) 224 32 131679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3673x8_9 : Sum (page 3673) 256 32 106917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3673x7_9 : Sum (page 3673) 224 64 238596 := join (a:=224) (n:=32) (m:=32) (z:=131679) (w:=106917) p3673x7_8 p3673x8_9
private theorem p3673x6_9 : Sum (page 3673) 192 96 119350 := join (a:=192) (n:=32) (m:=64) (z:=(-119246)) (w:=238596) p3673x6_7 p3673x7_9
private theorem p3673x9_10 : Sum (page 3673) 288 32 (-189590) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3673x10_11 : Sum (page 3673) 320 32 (-61189) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3673x9_11 : Sum (page 3673) 288 64 (-250779) := join (a:=288) (n:=32) (m:=32) (z:=(-189590)) (w:=(-61189)) p3673x9_10 p3673x10_11
private theorem p3673x11_12 : Sum (page 3673) 352 32 113921 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3673x12_13 : Sum (page 3673) 384 3 (-8378) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3673x11_13 : Sum (page 3673) 352 35 105543 := join (a:=352) (n:=32) (m:=3) (z:=113921) (w:=(-8378)) p3673x11_12 p3673x12_13
private theorem p3673x9_13 : Sum (page 3673) 288 99 (-145236) := join (a:=288) (n:=64) (m:=35) (z:=(-250779)) (w:=105543) p3673x9_11 p3673x11_13
private theorem p3673x6_13 : Sum (page 3673) 192 195 (-25886) := join (a:=192) (n:=96) (m:=99) (z:=119350) (w:=(-145236)) p3673x6_9 p3673x9_13
private theorem p3673x0_13 : Sum (page 3673) 0 387 (-16293) := join (a:=0) (n:=192) (m:=195) (z:=9593) (w:=(-25886)) p3673x0_6 p3673x6_13
private theorem r3673 : Mixed 3673 3674 := rect_one (certify (K:=687) (blocks:=387) (s:=3928) (t:=(-16293)) (by decide +kernel) s3673x0_4 p3673x0_13 (by decide +kernel))
private theorem g3673 : Mixed 3674 3677 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s3677x0_1 : Sum (candidate 3677) 1 192 (-153) := checked (by decide +kernel)
private theorem s3677x1_2 : Sum (candidate 3677) 193 192 (-1687) := checked (by decide +kernel)
private theorem s3677x0_2 : Sum (candidate 3677) 1 384 (-1840) := join (a:=1) (n:=192) (m:=192) (z:=(-153)) (w:=(-1687)) s3677x0_1 s3677x1_2
private theorem s3677x2_3 : Sum (candidate 3677) 385 192 (-2457) := checked (by decide +kernel)
private theorem s3677x3_4 : Sum (candidate 3677) 577 110 8333 := checked (by decide +kernel)
private theorem s3677x2_4 : Sum (candidate 3677) 385 302 5876 := join (a:=385) (n:=192) (m:=110) (z:=(-2457)) (w:=8333) s3677x2_3 s3677x3_4
private theorem s3677x0_4 : Sum (candidate 3677) 1 686 4036 := join (a:=1) (n:=384) (m:=302) (z:=(-1840)) (w:=5876) s3677x0_2 s3677x2_4
private theorem p3677x0_1 : Sum (page 3677) 0 32 250539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3677x1_2 : Sum (page 3677) 32 32 (-201916) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3677x2_3 : Sum (page 3677) 64 32 (-258032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3677x1_3 : Sum (page 3677) 32 64 (-459948) := join (a:=32) (n:=32) (m:=32) (z:=(-201916)) (w:=(-258032)) p3677x1_2 p3677x2_3
private theorem p3677x0_3 : Sum (page 3677) 0 96 (-209409) := join (a:=0) (n:=32) (m:=64) (z:=250539) (w:=(-459948)) p3677x0_1 p3677x1_3
private theorem p3677x3_4 : Sum (page 3677) 96 32 182905 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3677x4_5 : Sum (page 3677) 128 32 27180 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3677x5_6 : Sum (page 3677) 160 32 8854 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3677x4_6 : Sum (page 3677) 128 64 36034 := join (a:=128) (n:=32) (m:=32) (z:=27180) (w:=8854) p3677x4_5 p3677x5_6
private theorem p3677x3_6 : Sum (page 3677) 96 96 218939 := join (a:=96) (n:=32) (m:=64) (z:=182905) (w:=36034) p3677x3_4 p3677x4_6
private theorem p3677x0_6 : Sum (page 3677) 0 192 9530 := join (a:=0) (n:=96) (m:=96) (z:=(-209409)) (w:=218939) p3677x0_3 p3677x3_6
private theorem p3677x6_7 : Sum (page 3677) 192 32 (-119176) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3677x7_8 : Sum (page 3677) 224 32 131542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3677x8_9 : Sum (page 3677) 256 32 106753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3677x7_9 : Sum (page 3677) 224 64 238295 := join (a:=224) (n:=32) (m:=32) (z:=131542) (w:=106753) p3677x7_8 p3677x8_9
private theorem p3677x6_9 : Sum (page 3677) 192 96 119119 := join (a:=192) (n:=32) (m:=64) (z:=(-119176)) (w:=238295) p3677x6_7 p3677x7_9
private theorem p3677x9_10 : Sum (page 3677) 288 32 (-189421) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3677x10_11 : Sum (page 3677) 320 32 (-61088) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3677x9_11 : Sum (page 3677) 288 64 (-250509) := join (a:=288) (n:=32) (m:=32) (z:=(-189421)) (w:=(-61088)) p3677x9_10 p3677x10_11
private theorem p3677x11_12 : Sum (page 3677) 352 32 113833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3677x12_13 : Sum (page 3677) 384 3 (-8356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3677x11_13 : Sum (page 3677) 352 35 105477 := join (a:=352) (n:=32) (m:=3) (z:=113833) (w:=(-8356)) p3677x11_12 p3677x12_13
private theorem p3677x9_13 : Sum (page 3677) 288 99 (-145032) := join (a:=288) (n:=64) (m:=35) (z:=(-250509)) (w:=105477) p3677x9_11 p3677x11_13
private theorem p3677x6_13 : Sum (page 3677) 192 195 (-25913) := join (a:=192) (n:=96) (m:=99) (z:=119119) (w:=(-145032)) p3677x6_9 p3677x9_13
private theorem p3677x0_13 : Sum (page 3677) 0 387 (-16383) := join (a:=0) (n:=192) (m:=195) (z:=9530) (w:=(-25913)) p3677x0_6 p3677x6_13
private theorem r3677 : Mixed 3677 3678 := rect_one (certify (K:=686) (blocks:=387) (s:=4036) (t:=(-16383)) (by decide +kernel) s3677x0_4 p3677x0_13 (by decide +kernel))
private theorem g3677 : Mixed 3678 3691 := from_sparse (skip_interval (n:=13) (w:=0x2038200602028103a02048801a02) (by decide +kernel))
private theorem s3691x0_1 : Sum (candidate 3691) 1 192 (-272) := checked (by decide +kernel)
private theorem s3691x1_2 : Sum (candidate 3691) 193 192 (-1594) := checked (by decide +kernel)
private theorem s3691x0_2 : Sum (candidate 3691) 1 384 (-1866) := join (a:=1) (n:=192) (m:=192) (z:=(-272)) (w:=(-1594)) s3691x0_1 s3691x1_2
private theorem s3691x2_3 : Sum (candidate 3691) 385 192 (-2558) := checked (by decide +kernel)
private theorem s3691x3_4 : Sum (candidate 3691) 577 109 8291 := checked (by decide +kernel)
private theorem s3691x2_4 : Sum (candidate 3691) 385 301 5733 := join (a:=385) (n:=192) (m:=109) (z:=(-2558)) (w:=8291) s3691x2_3 s3691x3_4
private theorem s3691x0_4 : Sum (candidate 3691) 1 685 3867 := join (a:=1) (n:=384) (m:=301) (z:=(-1866)) (w:=5733) s3691x0_2 s3691x2_4
private theorem p3691x0_1 : Sum (page 3691) 0 32 249628 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3691x1_2 : Sum (page 3691) 32 32 (-201161) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3691x2_3 : Sum (page 3691) 64 32 (-256965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3691x1_3 : Sum (page 3691) 32 64 (-458126) := join (a:=32) (n:=32) (m:=32) (z:=(-201161)) (w:=(-256965)) p3691x1_2 p3691x2_3
private theorem p3691x0_3 : Sum (page 3691) 0 96 (-208498) := join (a:=0) (n:=32) (m:=64) (z:=249628) (w:=(-458126)) p3691x0_1 p3691x1_3
private theorem p3691x3_4 : Sum (page 3691) 96 32 182248 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3691x4_5 : Sum (page 3691) 128 32 27024 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3691x5_6 : Sum (page 3691) 160 32 8743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3691x4_6 : Sum (page 3691) 128 64 35767 := join (a:=128) (n:=32) (m:=32) (z:=27024) (w:=8743) p3691x4_5 p3691x5_6
private theorem p3691x3_6 : Sum (page 3691) 96 96 218015 := join (a:=96) (n:=32) (m:=64) (z:=182248) (w:=35767) p3691x3_4 p3691x4_6
private theorem p3691x0_6 : Sum (page 3691) 0 192 9517 := join (a:=0) (n:=96) (m:=96) (z:=(-208498)) (w:=218015) p3691x0_3 p3691x3_6
private theorem p3691x6_7 : Sum (page 3691) 192 32 (-118681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3691x7_8 : Sum (page 3691) 224 32 131043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3691x8_9 : Sum (page 3691) 256 32 106340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3691x7_9 : Sum (page 3691) 224 64 237383 := join (a:=224) (n:=32) (m:=32) (z:=131043) (w:=106340) p3691x7_8 p3691x8_9
private theorem p3691x6_9 : Sum (page 3691) 192 96 118702 := join (a:=192) (n:=32) (m:=64) (z:=(-118681)) (w:=237383) p3691x6_7 p3691x7_9
private theorem p3691x9_10 : Sum (page 3691) 288 32 (-188710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3691x10_11 : Sum (page 3691) 320 32 (-60842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3691x9_11 : Sum (page 3691) 288 64 (-249552) := join (a:=288) (n:=32) (m:=32) (z:=(-188710)) (w:=(-60842)) p3691x9_10 p3691x10_11
private theorem p3691x11_12 : Sum (page 3691) 352 32 113426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3691x12_13 : Sum (page 3691) 384 2 (-28154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3691x11_13 : Sum (page 3691) 352 34 85272 := join (a:=352) (n:=32) (m:=2) (z:=113426) (w:=(-28154)) p3691x11_12 p3691x12_13
private theorem p3691x9_13 : Sum (page 3691) 288 98 (-164280) := join (a:=288) (n:=64) (m:=34) (z:=(-249552)) (w:=85272) p3691x9_11 p3691x11_13
private theorem p3691x6_13 : Sum (page 3691) 192 194 (-45578) := join (a:=192) (n:=96) (m:=98) (z:=118702) (w:=(-164280)) p3691x6_9 p3691x9_13
private theorem p3691x0_13 : Sum (page 3691) 0 386 (-36061) := join (a:=0) (n:=192) (m:=194) (z:=9517) (w:=(-45578)) p3691x0_6 p3691x6_13
private theorem r3691 : Mixed 3691 3692 := rect_one (certify (K:=685) (blocks:=386) (s:=3867) (t:=(-36061)) (by decide +kernel) s3691x0_4 p3691x0_13 (by decide +kernel))
private theorem g3691 : Mixed 3692 3697 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s3697x0_1 : Sum (candidate 3697) 1 192 100 := checked (by decide +kernel)
private theorem s3697x1_2 : Sum (candidate 3697) 193 192 (-1590) := checked (by decide +kernel)
private theorem s3697x0_2 : Sum (candidate 3697) 1 384 (-1490) := join (a:=1) (n:=192) (m:=192) (z:=100) (w:=(-1590)) s3697x0_1 s3697x1_2
private theorem s3697x2_3 : Sum (candidate 3697) 385 192 (-2649) := checked (by decide +kernel)
private theorem s3697x3_4 : Sum (candidate 3697) 577 108 8151 := checked (by decide +kernel)
private theorem s3697x2_4 : Sum (candidate 3697) 385 300 5502 := join (a:=385) (n:=192) (m:=108) (z:=(-2649)) (w:=8151) s3697x2_3 s3697x3_4
private theorem s3697x0_4 : Sum (candidate 3697) 1 684 4012 := join (a:=1) (n:=384) (m:=300) (z:=(-1490)) (w:=5502) s3697x0_2 s3697x2_4
private theorem p3697x0_1 : Sum (page 3697) 0 32 249150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3697x1_2 : Sum (page 3697) 32 32 (-200788) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3697x2_3 : Sum (page 3697) 64 32 (-256533) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3697x1_3 : Sum (page 3697) 32 64 (-457321) := join (a:=32) (n:=32) (m:=32) (z:=(-200788)) (w:=(-256533)) p3697x1_2 p3697x2_3
private theorem p3697x0_3 : Sum (page 3697) 0 96 (-208171) := join (a:=0) (n:=32) (m:=64) (z:=249150) (w:=(-457321)) p3697x0_1 p3697x1_3
private theorem p3697x3_4 : Sum (page 3697) 96 32 181897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3697x4_5 : Sum (page 3697) 128 32 27048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3697x5_6 : Sum (page 3697) 160 32 8741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3697x4_6 : Sum (page 3697) 128 64 35789 := join (a:=128) (n:=32) (m:=32) (z:=27048) (w:=8741) p3697x4_5 p3697x5_6
private theorem p3697x3_6 : Sum (page 3697) 96 96 217686 := join (a:=96) (n:=32) (m:=64) (z:=181897) (w:=35789) p3697x3_4 p3697x4_6
private theorem p3697x0_6 : Sum (page 3697) 0 192 9515 := join (a:=0) (n:=96) (m:=96) (z:=(-208171)) (w:=217686) p3697x0_3 p3697x3_6
private theorem p3697x6_7 : Sum (page 3697) 192 32 (-118462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3697x7_8 : Sum (page 3697) 224 32 130837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3697x8_9 : Sum (page 3697) 256 32 106079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3697x7_9 : Sum (page 3697) 224 64 236916 := join (a:=224) (n:=32) (m:=32) (z:=130837) (w:=106079) p3697x7_8 p3697x8_9
private theorem p3697x6_9 : Sum (page 3697) 192 96 118454 := join (a:=192) (n:=32) (m:=64) (z:=(-118462)) (w:=236916) p3697x6_7 p3697x7_9
private theorem p3697x9_10 : Sum (page 3697) 288 32 (-188370) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3697x10_11 : Sum (page 3697) 320 32 (-60811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3697x9_11 : Sum (page 3697) 288 64 (-249181) := join (a:=288) (n:=32) (m:=32) (z:=(-188370)) (w:=(-60811)) p3697x9_10 p3697x10_11
private theorem p3697x11_12 : Sum (page 3697) 352 32 113192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3697x12_13 : Sum (page 3697) 384 2 (-28139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3697x11_13 : Sum (page 3697) 352 34 85053 := join (a:=352) (n:=32) (m:=2) (z:=113192) (w:=(-28139)) p3697x11_12 p3697x12_13
private theorem p3697x9_13 : Sum (page 3697) 288 98 (-164128) := join (a:=288) (n:=64) (m:=34) (z:=(-249181)) (w:=85053) p3697x9_11 p3697x11_13
private theorem p3697x6_13 : Sum (page 3697) 192 194 (-45674) := join (a:=192) (n:=96) (m:=98) (z:=118454) (w:=(-164128)) p3697x6_9 p3697x9_13
private theorem p3697x0_13 : Sum (page 3697) 0 386 (-36159) := join (a:=0) (n:=192) (m:=194) (z:=9515) (w:=(-45674)) p3697x0_6 p3697x6_13
private theorem r3697 : Mixed 3697 3698 := rect_one (certify (K:=684) (blocks:=386) (s:=4012) (t:=(-36159)) (by decide +kernel) s3697x0_4 p3697x0_13 (by decide +kernel))
private theorem g3697 : Mixed 3698 3701 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s3701x0_1 : Sum (candidate 3701) 1 192 (-61) := checked (by decide +kernel)
private theorem s3701x1_2 : Sum (candidate 3701) 193 192 (-1450) := checked (by decide +kernel)
private theorem s3701x0_2 : Sum (candidate 3701) 1 384 (-1511) := join (a:=1) (n:=192) (m:=192) (z:=(-61)) (w:=(-1450)) s3701x0_1 s3701x1_2
private theorem s3701x2_3 : Sum (candidate 3701) 385 192 (-2597) := checked (by decide +kernel)
private theorem s3701x3_4 : Sum (candidate 3701) 577 107 7846 := checked (by decide +kernel)
private theorem s3701x2_4 : Sum (candidate 3701) 385 299 5249 := join (a:=385) (n:=192) (m:=107) (z:=(-2597)) (w:=7846) s3701x2_3 s3701x3_4
private theorem s3701x0_4 : Sum (candidate 3701) 1 683 3738 := join (a:=1) (n:=384) (m:=299) (z:=(-1511)) (w:=5249) s3701x0_2 s3701x2_4
private theorem p3701x0_1 : Sum (page 3701) 0 32 248936 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3701x1_2 : Sum (page 3701) 32 32 (-200655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3701x2_3 : Sum (page 3701) 64 32 (-256237) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3701x1_3 : Sum (page 3701) 32 64 (-456892) := join (a:=32) (n:=32) (m:=32) (z:=(-200655)) (w:=(-256237)) p3701x1_2 p3701x2_3
private theorem p3701x0_3 : Sum (page 3701) 0 96 (-207956) := join (a:=0) (n:=32) (m:=64) (z:=248936) (w:=(-456892)) p3701x0_1 p3701x1_3
private theorem p3701x3_4 : Sum (page 3701) 96 32 181708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3701x4_5 : Sum (page 3701) 128 32 27078 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3701x5_6 : Sum (page 3701) 160 32 8735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3701x4_6 : Sum (page 3701) 128 64 35813 := join (a:=128) (n:=32) (m:=32) (z:=27078) (w:=8735) p3701x4_5 p3701x5_6
private theorem p3701x3_6 : Sum (page 3701) 96 96 217521 := join (a:=96) (n:=32) (m:=64) (z:=181708) (w:=35813) p3701x3_4 p3701x4_6
private theorem p3701x0_6 : Sum (page 3701) 0 192 9565 := join (a:=0) (n:=96) (m:=96) (z:=(-207956)) (w:=217521) p3701x0_3 p3701x3_6
private theorem p3701x6_7 : Sum (page 3701) 192 32 (-118323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3701x7_8 : Sum (page 3701) 224 32 130732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3701x8_9 : Sum (page 3701) 256 32 105978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3701x7_9 : Sum (page 3701) 224 64 236710 := join (a:=224) (n:=32) (m:=32) (z:=130732) (w:=105978) p3701x7_8 p3701x8_9
private theorem p3701x6_9 : Sum (page 3701) 192 96 118387 := join (a:=192) (n:=32) (m:=64) (z:=(-118323)) (w:=236710) p3701x6_7 p3701x7_9
private theorem p3701x9_10 : Sum (page 3701) 288 32 (-188111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3701x10_11 : Sum (page 3701) 320 32 (-60758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3701x9_11 : Sum (page 3701) 288 64 (-248869) := join (a:=288) (n:=32) (m:=32) (z:=(-188111)) (w:=(-60758)) p3701x9_10 p3701x10_11
private theorem p3701x11_12 : Sum (page 3701) 352 32 113152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3701x12_13 : Sum (page 3701) 384 2 (-28073) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3701x11_13 : Sum (page 3701) 352 34 85079 := join (a:=352) (n:=32) (m:=2) (z:=113152) (w:=(-28073)) p3701x11_12 p3701x12_13
private theorem p3701x9_13 : Sum (page 3701) 288 98 (-163790) := join (a:=288) (n:=64) (m:=34) (z:=(-248869)) (w:=85079) p3701x9_11 p3701x11_13
private theorem p3701x6_13 : Sum (page 3701) 192 194 (-45403) := join (a:=192) (n:=96) (m:=98) (z:=118387) (w:=(-163790)) p3701x6_9 p3701x9_13
private theorem p3701x0_13 : Sum (page 3701) 0 386 (-35838) := join (a:=0) (n:=192) (m:=194) (z:=9565) (w:=(-45403)) p3701x0_6 p3701x6_13
private theorem r3701 : Mixed 3701 3702 := rect_one (certify (K:=683) (blocks:=386) (s:=3738) (t:=(-35838)) (by decide +kernel) s3701x0_4 p3701x0_13 (by decide +kernel))
private theorem g3701 : Mixed 3702 3709 := from_sparse (skip_interval (n:=7) (w:=0x101602018200e02) (by decide +kernel))
private theorem s3709x0_1 : Sum (candidate 3709) 1 192 (-236) := checked (by decide +kernel)
private theorem s3709x1_2 : Sum (candidate 3709) 193 192 (-1183) := checked (by decide +kernel)
private theorem s3709x0_2 : Sum (candidate 3709) 1 384 (-1419) := join (a:=1) (n:=192) (m:=192) (z:=(-236)) (w:=(-1183)) s3709x0_1 s3709x1_2
private theorem s3709x2_3 : Sum (candidate 3709) 385 192 (-2555) := checked (by decide +kernel)
private theorem s3709x3_4 : Sum (candidate 3709) 577 107 7735 := checked (by decide +kernel)
private theorem s3709x2_4 : Sum (candidate 3709) 385 299 5180 := join (a:=385) (n:=192) (m:=107) (z:=(-2555)) (w:=7735) s3709x2_3 s3709x3_4
private theorem s3709x0_4 : Sum (candidate 3709) 1 683 3761 := join (a:=1) (n:=384) (m:=299) (z:=(-1419)) (w:=5180) s3709x0_2 s3709x2_4
private theorem p3709x0_1 : Sum (page 3709) 0 32 248407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3709x1_2 : Sum (page 3709) 32 32 (-200139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3709x2_3 : Sum (page 3709) 64 32 (-255711) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3709x1_3 : Sum (page 3709) 32 64 (-455850) := join (a:=32) (n:=32) (m:=32) (z:=(-200139)) (w:=(-255711)) p3709x1_2 p3709x2_3
private theorem p3709x0_3 : Sum (page 3709) 0 96 (-207443) := join (a:=0) (n:=32) (m:=64) (z:=248407) (w:=(-455850)) p3709x0_1 p3709x1_3
private theorem p3709x3_4 : Sum (page 3709) 96 32 181368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3709x4_5 : Sum (page 3709) 128 32 26944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3709x5_6 : Sum (page 3709) 160 32 8778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3709x4_6 : Sum (page 3709) 128 64 35722 := join (a:=128) (n:=32) (m:=32) (z:=26944) (w:=8778) p3709x4_5 p3709x5_6
private theorem p3709x3_6 : Sum (page 3709) 96 96 217090 := join (a:=96) (n:=32) (m:=64) (z:=181368) (w:=35722) p3709x3_4 p3709x4_6
private theorem p3709x0_6 : Sum (page 3709) 0 192 9647 := join (a:=0) (n:=96) (m:=96) (z:=(-207443)) (w:=217090) p3709x0_3 p3709x3_6
private theorem p3709x6_7 : Sum (page 3709) 192 32 (-118112) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3709x7_8 : Sum (page 3709) 224 32 130279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3709x8_9 : Sum (page 3709) 256 32 105778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3709x7_9 : Sum (page 3709) 224 64 236057 := join (a:=224) (n:=32) (m:=32) (z:=130279) (w:=105778) p3709x7_8 p3709x8_9
private theorem p3709x6_9 : Sum (page 3709) 192 96 117945 := join (a:=192) (n:=32) (m:=64) (z:=(-118112)) (w:=236057) p3709x6_7 p3709x7_9
private theorem p3709x9_10 : Sum (page 3709) 288 32 (-187791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3709x10_11 : Sum (page 3709) 320 32 (-60492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3709x9_11 : Sum (page 3709) 288 64 (-248283) := join (a:=288) (n:=32) (m:=32) (z:=(-187791)) (w:=(-60492)) p3709x9_10 p3709x10_11
private theorem p3709x11_12 : Sum (page 3709) 352 32 112889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3709x12_13 : Sum (page 3709) 384 1 (-21229) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3709x11_13 : Sum (page 3709) 352 33 91660 := join (a:=352) (n:=32) (m:=1) (z:=112889) (w:=(-21229)) p3709x11_12 p3709x12_13
private theorem p3709x9_13 : Sum (page 3709) 288 97 (-156623) := join (a:=288) (n:=64) (m:=33) (z:=(-248283)) (w:=91660) p3709x9_11 p3709x11_13
private theorem p3709x6_13 : Sum (page 3709) 192 193 (-38678) := join (a:=192) (n:=96) (m:=97) (z:=117945) (w:=(-156623)) p3709x6_9 p3709x9_13
private theorem p3709x0_13 : Sum (page 3709) 0 385 (-29031) := join (a:=0) (n:=192) (m:=193) (z:=9647) (w:=(-38678)) p3709x0_6 p3709x6_13
private theorem r3709 : Mixed 3709 3710 := rect_one (certify (K:=683) (blocks:=385) (s:=3761) (t:=(-29031)) (by decide +kernel) s3709x0_4 p3709x0_13 (by decide +kernel))
private theorem g3709 : Mixed 3710 3719 := from_sparse (skip_interval (n:=9) (w:=0x2048100a02178740602) (by decide +kernel))
private theorem s3719x0_1 : Sum (candidate 3719) 1 192 (-116) := checked (by decide +kernel)
private theorem s3719x1_2 : Sum (candidate 3719) 193 192 (-824) := checked (by decide +kernel)
private theorem s3719x0_2 : Sum (candidate 3719) 1 384 (-940) := join (a:=1) (n:=192) (m:=192) (z:=(-116)) (w:=(-824)) s3719x0_1 s3719x1_2
private theorem s3719x2_3 : Sum (candidate 3719) 385 192 (-2497) := checked (by decide +kernel)
private theorem s3719x3_4 : Sum (candidate 3719) 577 106 7348 := checked (by decide +kernel)
private theorem s3719x2_4 : Sum (candidate 3719) 385 298 4851 := join (a:=385) (n:=192) (m:=106) (z:=(-2497)) (w:=7348) s3719x2_3 s3719x3_4
private theorem s3719x0_4 : Sum (candidate 3719) 1 682 3911 := join (a:=1) (n:=384) (m:=298) (z:=(-940)) (w:=4851) s3719x0_2 s3719x2_4
private theorem p3719x0_1 : Sum (page 3719) 0 32 247679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3719x1_2 : Sum (page 3719) 32 32 (-199654) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3719x2_3 : Sum (page 3719) 64 32 (-254988) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3719x1_3 : Sum (page 3719) 32 64 (-454642) := join (a:=32) (n:=32) (m:=32) (z:=(-199654)) (w:=(-254988)) p3719x1_2 p3719x2_3
private theorem p3719x0_3 : Sum (page 3719) 0 96 (-206963) := join (a:=0) (n:=32) (m:=64) (z:=247679) (w:=(-454642)) p3719x0_1 p3719x1_3
private theorem p3719x3_4 : Sum (page 3719) 96 32 180881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3719x4_5 : Sum (page 3719) 128 32 26882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3719x5_6 : Sum (page 3719) 160 32 8735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3719x4_6 : Sum (page 3719) 128 64 35617 := join (a:=128) (n:=32) (m:=32) (z:=26882) (w:=8735) p3719x4_5 p3719x5_6
private theorem p3719x3_6 : Sum (page 3719) 96 96 216498 := join (a:=96) (n:=32) (m:=64) (z:=180881) (w:=35617) p3719x3_4 p3719x4_6
private theorem p3719x0_6 : Sum (page 3719) 0 192 9535 := join (a:=0) (n:=96) (m:=96) (z:=(-206963)) (w:=216498) p3719x0_3 p3719x3_6
private theorem p3719x6_7 : Sum (page 3719) 192 32 (-117823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3719x7_8 : Sum (page 3719) 224 32 129991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3719x8_9 : Sum (page 3719) 256 32 105440 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3719x7_9 : Sum (page 3719) 224 64 235431 := join (a:=224) (n:=32) (m:=32) (z:=129991) (w:=105440) p3719x7_8 p3719x8_9
private theorem p3719x6_9 : Sum (page 3719) 192 96 117608 := join (a:=192) (n:=32) (m:=64) (z:=(-117823)) (w:=235431) p3719x6_7 p3719x7_9
private theorem p3719x9_10 : Sum (page 3719) 288 32 (-187325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3719x10_11 : Sum (page 3719) 320 32 (-60361) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3719x9_11 : Sum (page 3719) 288 64 (-247686) := join (a:=288) (n:=32) (m:=32) (z:=(-187325)) (w:=(-60361)) p3719x9_10 p3719x10_11
private theorem p3719x11_12 : Sum (page 3719) 352 32 112562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3719x12_13 : Sum (page 3719) 384 1 (-21163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3719x11_13 : Sum (page 3719) 352 33 91399 := join (a:=352) (n:=32) (m:=1) (z:=112562) (w:=(-21163)) p3719x11_12 p3719x12_13
private theorem p3719x9_13 : Sum (page 3719) 288 97 (-156287) := join (a:=288) (n:=64) (m:=33) (z:=(-247686)) (w:=91399) p3719x9_11 p3719x11_13
private theorem p3719x6_13 : Sum (page 3719) 192 193 (-38679) := join (a:=192) (n:=96) (m:=97) (z:=117608) (w:=(-156287)) p3719x6_9 p3719x9_13
private theorem p3719x0_13 : Sum (page 3719) 0 385 (-29144) := join (a:=0) (n:=192) (m:=193) (z:=9535) (w:=(-38679)) p3719x0_6 p3719x6_13
private theorem r3719 : Mixed 3719 3720 := rect_one (certify (K:=682) (blocks:=385) (s:=3911) (t:=(-29144)) (by decide +kernel) s3719x0_4 p3719x0_13 (by decide +kernel))
private theorem g3719 : Mixed 3720 3721 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s3721x0_1 : Sum (candidate 3721) 1 192 36 := checked (by decide +kernel)
private theorem s3721x1_2 : Sum (candidate 3721) 193 192 (-1197) := checked (by decide +kernel)
private theorem s3721x0_2 : Sum (candidate 3721) 1 384 (-1161) := join (a:=1) (n:=192) (m:=192) (z:=36) (w:=(-1197)) s3721x0_1 s3721x1_2
private theorem s3721x2_3 : Sum (candidate 3721) 385 192 (-2395) := checked (by decide +kernel)
private theorem s3721x3_4 : Sum (candidate 3721) 577 105 7348 := checked (by decide +kernel)
private theorem s3721x2_4 : Sum (candidate 3721) 385 297 4953 := join (a:=385) (n:=192) (m:=105) (z:=(-2395)) (w:=7348) s3721x2_3 s3721x3_4
private theorem s3721x0_4 : Sum (candidate 3721) 1 681 3792 := join (a:=1) (n:=384) (m:=297) (z:=(-1161)) (w:=4953) s3721x0_2 s3721x2_4
private theorem p3721x0_1 : Sum (page 3721) 0 32 247569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3721x1_2 : Sum (page 3721) 32 32 (-199525) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3721x2_3 : Sum (page 3721) 64 32 (-254956) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3721x1_3 : Sum (page 3721) 32 64 (-454481) := join (a:=32) (n:=32) (m:=32) (z:=(-199525)) (w:=(-254956)) p3721x1_2 p3721x2_3
private theorem p3721x0_3 : Sum (page 3721) 0 96 (-206912) := join (a:=0) (n:=32) (m:=64) (z:=247569) (w:=(-454481)) p3721x0_1 p3721x1_3
private theorem p3721x3_4 : Sum (page 3721) 96 32 180872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3721x4_5 : Sum (page 3721) 128 32 26911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3721x5_6 : Sum (page 3721) 160 32 8705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3721x4_6 : Sum (page 3721) 128 64 35616 := join (a:=128) (n:=32) (m:=32) (z:=26911) (w:=8705) p3721x4_5 p3721x5_6
private theorem p3721x3_6 : Sum (page 3721) 96 96 216488 := join (a:=96) (n:=32) (m:=64) (z:=180872) (w:=35616) p3721x3_4 p3721x4_6
private theorem p3721x0_6 : Sum (page 3721) 0 192 9576 := join (a:=0) (n:=96) (m:=96) (z:=(-206912)) (w:=216488) p3721x0_3 p3721x3_6
private theorem p3721x6_7 : Sum (page 3721) 192 32 (-117670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3721x7_8 : Sum (page 3721) 224 32 130002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3721x8_9 : Sum (page 3721) 256 32 105473 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3721x7_9 : Sum (page 3721) 224 64 235475 := join (a:=224) (n:=32) (m:=32) (z:=130002) (w:=105473) p3721x7_8 p3721x8_9
private theorem p3721x6_9 : Sum (page 3721) 192 96 117805 := join (a:=192) (n:=32) (m:=64) (z:=(-117670)) (w:=235475) p3721x6_7 p3721x7_9
private theorem p3721x9_10 : Sum (page 3721) 288 32 (-187273) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3721x10_11 : Sum (page 3721) 320 32 (-60486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3721x9_11 : Sum (page 3721) 288 64 (-247759) := join (a:=288) (n:=32) (m:=32) (z:=(-187273)) (w:=(-60486)) p3721x9_10 p3721x10_11
private theorem p3721x11_12 : Sum (page 3721) 352 32 112532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3721x12_13 : Sum (page 3721) 384 1 (-21142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3721x11_13 : Sum (page 3721) 352 33 91390 := join (a:=352) (n:=32) (m:=1) (z:=112532) (w:=(-21142)) p3721x11_12 p3721x12_13
private theorem p3721x9_13 : Sum (page 3721) 288 97 (-156369) := join (a:=288) (n:=64) (m:=33) (z:=(-247759)) (w:=91390) p3721x9_11 p3721x11_13
private theorem p3721x6_13 : Sum (page 3721) 192 193 (-38564) := join (a:=192) (n:=96) (m:=97) (z:=117805) (w:=(-156369)) p3721x6_9 p3721x9_13
private theorem p3721x0_13 : Sum (page 3721) 0 385 (-28988) := join (a:=0) (n:=192) (m:=193) (z:=9576) (w:=(-38564)) p3721x0_6 p3721x6_13
private theorem r3721 : Mixed 3721 3722 := rect_one (certify (K:=681) (blocks:=385) (s:=3792) (t:=(-28988)) (by decide +kernel) s3721x0_4 p3721x0_13 (by decide +kernel))
private theorem g3721 : Mixed 3722 3727 := from_sparse (skip_interval (n:=5) (w:=0x20c8100602) (by decide +kernel))
private theorem s3727x0_1 : Sum (candidate 3727) 1 192 (-268) := checked (by decide +kernel)
private theorem s3727x1_2 : Sum (candidate 3727) 193 192 (-687) := checked (by decide +kernel)
private theorem s3727x0_2 : Sum (candidate 3727) 1 384 (-955) := join (a:=1) (n:=192) (m:=192) (z:=(-268)) (w:=(-687)) s3727x0_1 s3727x1_2
private theorem s3727x2_3 : Sum (candidate 3727) 385 192 (-2554) := checked (by decide +kernel)
private theorem s3727x3_4 : Sum (candidate 3727) 577 106 7131 := checked (by decide +kernel)
private theorem s3727x2_4 : Sum (candidate 3727) 385 298 4577 := join (a:=385) (n:=192) (m:=106) (z:=(-2554)) (w:=7131) s3727x2_3 s3727x3_4
private theorem s3727x0_4 : Sum (candidate 3727) 1 682 3622 := join (a:=1) (n:=384) (m:=298) (z:=(-955)) (w:=4577) s3727x0_2 s3727x2_4
private theorem p3727x0_1 : Sum (page 3727) 0 32 247189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3727x1_2 : Sum (page 3727) 32 32 (-199204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3727x2_3 : Sum (page 3727) 64 32 (-254404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3727x1_3 : Sum (page 3727) 32 64 (-453608) := join (a:=32) (n:=32) (m:=32) (z:=(-199204)) (w:=(-254404)) p3727x1_2 p3727x2_3
private theorem p3727x0_3 : Sum (page 3727) 0 96 (-206419) := join (a:=0) (n:=32) (m:=64) (z:=247189) (w:=(-453608)) p3727x0_1 p3727x1_3
private theorem p3727x3_4 : Sum (page 3727) 96 32 180482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3727x4_5 : Sum (page 3727) 128 32 26823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3727x5_6 : Sum (page 3727) 160 32 8645 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3727x4_6 : Sum (page 3727) 128 64 35468 := join (a:=128) (n:=32) (m:=32) (z:=26823) (w:=8645) p3727x4_5 p3727x5_6
private theorem p3727x3_6 : Sum (page 3727) 96 96 215950 := join (a:=96) (n:=32) (m:=64) (z:=180482) (w:=35468) p3727x3_4 p3727x4_6
private theorem p3727x0_6 : Sum (page 3727) 0 192 9531 := join (a:=0) (n:=96) (m:=96) (z:=(-206419)) (w:=215950) p3727x0_3 p3727x3_6
private theorem p3727x6_7 : Sum (page 3727) 192 32 (-117474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3727x7_8 : Sum (page 3727) 224 32 129746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3727x8_9 : Sum (page 3727) 256 32 105234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3727x7_9 : Sum (page 3727) 224 64 234980 := join (a:=224) (n:=32) (m:=32) (z:=129746) (w:=105234) p3727x7_8 p3727x8_9
private theorem p3727x6_9 : Sum (page 3727) 192 96 117506 := join (a:=192) (n:=32) (m:=64) (z:=(-117474)) (w:=234980) p3727x6_7 p3727x7_9
private theorem p3727x9_10 : Sum (page 3727) 288 32 (-186791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3727x10_11 : Sum (page 3727) 320 32 (-60239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3727x11_12 : Sum (page 3727) 352 32 112280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3727x10_12 : Sum (page 3727) 320 64 52041 := join (a:=320) (n:=32) (m:=32) (z:=(-60239)) (w:=112280) p3727x10_11 p3727x11_12
private theorem p3727x9_12 : Sum (page 3727) 288 96 (-134750) := join (a:=288) (n:=32) (m:=64) (z:=(-186791)) (w:=52041) p3727x9_10 p3727x10_12
private theorem p3727x6_12 : Sum (page 3727) 192 192 (-17244) := join (a:=192) (n:=96) (m:=96) (z:=117506) (w:=(-134750)) p3727x6_9 p3727x9_12
private theorem p3727x0_12 : Sum (page 3727) 0 384 (-7713) := join (a:=0) (n:=192) (m:=192) (z:=9531) (w:=(-17244)) p3727x0_6 p3727x6_12
private theorem r3727 : Mixed 3727 3728 := rect_one (certify (K:=682) (blocks:=384) (s:=3622) (t:=(-7713)) (by decide +kernel) s3727x0_4 p3727x0_12 (by decide +kernel))
private theorem g3727 : Mixed 3728 3733 := from_sparse (skip_interval (n:=5) (w:=0x4038080610) (by decide +kernel))
private theorem s3733x0_1 : Sum (candidate 3733) 1 192 (-420) := checked (by decide +kernel)
private theorem s3733x1_2 : Sum (candidate 3733) 193 192 (-475) := checked (by decide +kernel)
private theorem s3733x0_2 : Sum (candidate 3733) 1 384 (-895) := join (a:=1) (n:=192) (m:=192) (z:=(-420)) (w:=(-475)) s3733x0_1 s3733x1_2
private theorem s3733x2_3 : Sum (candidate 3733) 385 192 (-2437) := checked (by decide +kernel)
private theorem s3733x3_4 : Sum (candidate 3733) 577 105 6911 := checked (by decide +kernel)
private theorem s3733x2_4 : Sum (candidate 3733) 385 297 4474 := join (a:=385) (n:=192) (m:=105) (z:=(-2437)) (w:=6911) s3733x2_3 s3733x3_4
private theorem s3733x0_4 : Sum (candidate 3733) 1 681 3579 := join (a:=1) (n:=384) (m:=297) (z:=(-895)) (w:=4474) s3733x0_2 s3733x2_4
private theorem p3733x0_1 : Sum (page 3733) 0 32 246820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3733x1_2 : Sum (page 3733) 32 32 (-198880) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3733x2_3 : Sum (page 3733) 64 32 (-254042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3733x1_3 : Sum (page 3733) 32 64 (-452922) := join (a:=32) (n:=32) (m:=32) (z:=(-198880)) (w:=(-254042)) p3733x1_2 p3733x2_3
private theorem p3733x0_3 : Sum (page 3733) 0 96 (-206102) := join (a:=0) (n:=32) (m:=64) (z:=246820) (w:=(-452922)) p3733x0_1 p3733x1_3
private theorem p3733x3_4 : Sum (page 3733) 96 32 180257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3733x4_5 : Sum (page 3733) 128 32 26767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3733x5_6 : Sum (page 3733) 160 32 8736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3733x4_6 : Sum (page 3733) 128 64 35503 := join (a:=128) (n:=32) (m:=32) (z:=26767) (w:=8736) p3733x4_5 p3733x5_6
private theorem p3733x3_6 : Sum (page 3733) 96 96 215760 := join (a:=96) (n:=32) (m:=64) (z:=180257) (w:=35503) p3733x3_4 p3733x4_6
private theorem p3733x0_6 : Sum (page 3733) 0 192 9658 := join (a:=0) (n:=96) (m:=96) (z:=(-206102)) (w:=215760) p3733x0_3 p3733x3_6
private theorem p3733x6_7 : Sum (page 3733) 192 32 (-117308) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3733x7_8 : Sum (page 3733) 224 32 129477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3733x8_9 : Sum (page 3733) 256 32 105149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3733x7_9 : Sum (page 3733) 224 64 234626 := join (a:=224) (n:=32) (m:=32) (z:=129477) (w:=105149) p3733x7_8 p3733x8_9
private theorem p3733x6_9 : Sum (page 3733) 192 96 117318 := join (a:=192) (n:=32) (m:=64) (z:=(-117308)) (w:=234626) p3733x6_7 p3733x7_9
private theorem p3733x9_10 : Sum (page 3733) 288 32 (-186646) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3733x10_11 : Sum (page 3733) 320 32 (-60063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3733x11_12 : Sum (page 3733) 352 32 112069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3733x10_12 : Sum (page 3733) 320 64 52006 := join (a:=320) (n:=32) (m:=32) (z:=(-60063)) (w:=112069) p3733x10_11 p3733x11_12
private theorem p3733x9_12 : Sum (page 3733) 288 96 (-134640) := join (a:=288) (n:=32) (m:=64) (z:=(-186646)) (w:=52006) p3733x9_10 p3733x10_12
private theorem p3733x6_12 : Sum (page 3733) 192 192 (-17322) := join (a:=192) (n:=96) (m:=96) (z:=117318) (w:=(-134640)) p3733x6_9 p3733x9_12
private theorem p3733x0_12 : Sum (page 3733) 0 384 (-7664) := join (a:=0) (n:=192) (m:=192) (z:=9658) (w:=(-17322)) p3733x0_6 p3733x6_12
private theorem r3733 : Mixed 3733 3734 := rect_one (certify (K:=681) (blocks:=384) (s:=3579) (t:=(-7664)) (by decide +kernel) s3733x0_4 p3733x0_12 (by decide +kernel))
private theorem g3733 : Mixed 3734 3739 := from_sparse (skip_interval (n:=5) (w:=0x2128201202) (by decide +kernel))
private theorem s3739x0_1 : Sum (candidate 3739) 1 192 88 := checked (by decide +kernel)
private theorem s3739x1_2 : Sum (candidate 3739) 193 192 (-748) := checked (by decide +kernel)
private theorem s3739x0_2 : Sum (candidate 3739) 1 384 (-660) := join (a:=1) (n:=192) (m:=192) (z:=88) (w:=(-748)) s3739x0_1 s3739x1_2
private theorem s3739x2_3 : Sum (candidate 3739) 385 192 (-2166) := checked (by decide +kernel)
private theorem s3739x3_4 : Sum (candidate 3739) 577 104 6707 := checked (by decide +kernel)
private theorem s3739x2_4 : Sum (candidate 3739) 385 296 4541 := join (a:=385) (n:=192) (m:=104) (z:=(-2166)) (w:=6707) s3739x2_3 s3739x3_4
private theorem s3739x0_4 : Sum (candidate 3739) 1 680 3881 := join (a:=1) (n:=384) (m:=296) (z:=(-660)) (w:=4541) s3739x0_2 s3739x2_4
private theorem p3739x0_1 : Sum (page 3739) 0 32 246316 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3739x1_2 : Sum (page 3739) 32 32 (-198550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3739x2_3 : Sum (page 3739) 64 32 (-253687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3739x1_3 : Sum (page 3739) 32 64 (-452237) := join (a:=32) (n:=32) (m:=32) (z:=(-198550)) (w:=(-253687)) p3739x1_2 p3739x2_3
private theorem p3739x0_3 : Sum (page 3739) 0 96 (-205921) := join (a:=0) (n:=32) (m:=64) (z:=246316) (w:=(-452237)) p3739x0_1 p3739x1_3
private theorem p3739x3_4 : Sum (page 3739) 96 32 179923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3739x4_5 : Sum (page 3739) 128 32 26714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3739x5_6 : Sum (page 3739) 160 32 8661 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3739x4_6 : Sum (page 3739) 128 64 35375 := join (a:=128) (n:=32) (m:=32) (z:=26714) (w:=8661) p3739x4_5 p3739x5_6
private theorem p3739x3_6 : Sum (page 3739) 96 96 215298 := join (a:=96) (n:=32) (m:=64) (z:=179923) (w:=35375) p3739x3_4 p3739x4_6
private theorem p3739x0_6 : Sum (page 3739) 0 192 9377 := join (a:=0) (n:=96) (m:=96) (z:=(-205921)) (w:=215298) p3739x0_3 p3739x3_6
private theorem p3739x6_7 : Sum (page 3739) 192 32 (-117118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3739x7_8 : Sum (page 3739) 224 32 129329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3739x8_9 : Sum (page 3739) 256 32 104946 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3739x7_9 : Sum (page 3739) 224 64 234275 := join (a:=224) (n:=32) (m:=32) (z:=129329) (w:=104946) p3739x7_8 p3739x8_9
private theorem p3739x6_9 : Sum (page 3739) 192 96 117157 := join (a:=192) (n:=32) (m:=64) (z:=(-117118)) (w:=234275) p3739x6_7 p3739x7_9
private theorem p3739x9_10 : Sum (page 3739) 288 32 (-186303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3739x10_11 : Sum (page 3739) 320 32 (-60147) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3739x11_12 : Sum (page 3739) 352 32 111956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3739x10_12 : Sum (page 3739) 320 64 51809 := join (a:=320) (n:=32) (m:=32) (z:=(-60147)) (w:=111956) p3739x10_11 p3739x11_12
private theorem p3739x9_12 : Sum (page 3739) 288 96 (-134494) := join (a:=288) (n:=32) (m:=64) (z:=(-186303)) (w:=51809) p3739x9_10 p3739x10_12
private theorem p3739x6_12 : Sum (page 3739) 192 192 (-17337) := join (a:=192) (n:=96) (m:=96) (z:=117157) (w:=(-134494)) p3739x6_9 p3739x9_12
private theorem p3739x0_12 : Sum (page 3739) 0 384 (-7960) := join (a:=0) (n:=192) (m:=192) (z:=9377) (w:=(-17337)) p3739x0_6 p3739x6_12
private theorem r3739 : Mixed 3739 3740 := rect_one (certify (K:=680) (blocks:=384) (s:=3881) (t:=(-7960)) (by decide +kernel) s3739x0_4 p3739x0_12 (by decide +kernel))
private theorem g3739 : Mixed 3740 3761 := from_sparse (skip_interval (n:=21) (w:=0x10018081a040280836080f8082e04018080a20098080604) (by decide +kernel))
private theorem s3761x0_1 : Sum (candidate 3761) 1 192 (-565) := checked (by decide +kernel)
private theorem s3761x1_2 : Sum (candidate 3761) 193 192 536 := checked (by decide +kernel)
private theorem s3761x0_2 : Sum (candidate 3761) 1 384 (-29) := join (a:=1) (n:=192) (m:=192) (z:=(-565)) (w:=536) s3761x0_1 s3761x1_2
private theorem s3761x2_3 : Sum (candidate 3761) 385 192 (-2204) := checked (by decide +kernel)
private theorem s3761x3_4 : Sum (candidate 3761) 577 101 5986 := checked (by decide +kernel)
private theorem s3761x2_4 : Sum (candidate 3761) 385 293 3782 := join (a:=385) (n:=192) (m:=101) (z:=(-2204)) (w:=5986) s3761x2_3 s3761x3_4
private theorem s3761x0_4 : Sum (candidate 3761) 1 677 3753 := join (a:=1) (n:=384) (m:=293) (z:=(-29)) (w:=3782) s3761x0_2 s3761x2_4
private theorem p3761x0_1 : Sum (page 3761) 0 32 244978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3761x1_2 : Sum (page 3761) 32 32 (-197366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3761x2_3 : Sum (page 3761) 64 32 (-252193) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3761x1_3 : Sum (page 3761) 32 64 (-449559) := join (a:=32) (n:=32) (m:=32) (z:=(-197366)) (w:=(-252193)) p3761x1_2 p3761x2_3
private theorem p3761x0_3 : Sum (page 3761) 0 96 (-204581) := join (a:=0) (n:=32) (m:=64) (z:=244978) (w:=(-449559)) p3761x0_1 p3761x1_3
private theorem p3761x3_4 : Sum (page 3761) 96 32 178881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3761x4_5 : Sum (page 3761) 128 32 26594 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3761x5_6 : Sum (page 3761) 160 32 8586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3761x4_6 : Sum (page 3761) 128 64 35180 := join (a:=128) (n:=32) (m:=32) (z:=26594) (w:=8586) p3761x4_5 p3761x5_6
private theorem p3761x3_6 : Sum (page 3761) 96 96 214061 := join (a:=96) (n:=32) (m:=64) (z:=178881) (w:=35180) p3761x3_4 p3761x4_6
private theorem p3761x0_6 : Sum (page 3761) 0 192 9480 := join (a:=0) (n:=96) (m:=96) (z:=(-204581)) (w:=214061) p3761x0_3 p3761x3_6
private theorem p3761x6_7 : Sum (page 3761) 192 32 (-116508) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3761x7_8 : Sum (page 3761) 224 32 128597 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3761x8_9 : Sum (page 3761) 256 32 104275 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3761x7_9 : Sum (page 3761) 224 64 232872 := join (a:=224) (n:=32) (m:=32) (z:=128597) (w:=104275) p3761x7_8 p3761x8_9
private theorem p3761x6_9 : Sum (page 3761) 192 96 116364 := join (a:=192) (n:=32) (m:=64) (z:=(-116508)) (w:=232872) p3761x6_7 p3761x7_9
private theorem p3761x9_10 : Sum (page 3761) 288 32 (-185266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3761x10_11 : Sum (page 3761) 320 32 (-59731) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3761x11_12 : Sum (page 3761) 352 31 149251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3761x10_12 : Sum (page 3761) 320 63 89520 := join (a:=320) (n:=32) (m:=31) (z:=(-59731)) (w:=149251) p3761x10_11 p3761x11_12
private theorem p3761x9_12 : Sum (page 3761) 288 95 (-95746) := join (a:=288) (n:=32) (m:=63) (z:=(-185266)) (w:=89520) p3761x9_10 p3761x10_12
private theorem p3761x6_12 : Sum (page 3761) 192 191 20618 := join (a:=192) (n:=96) (m:=95) (z:=116364) (w:=(-95746)) p3761x6_9 p3761x9_12
private theorem p3761x0_12 : Sum (page 3761) 0 383 30098 := join (a:=0) (n:=192) (m:=191) (z:=9480) (w:=20618) p3761x0_6 p3761x6_12
private theorem r3761 : Mixed 3761 3762 := rect_one (certify (K:=677) (blocks:=383) (s:=3753) (t:=30098) (by decide +kernel) s3761x0_4 p3761x0_12 (by decide +kernel))
private theorem g3761 : Mixed 3762 3767 := from_sparse (skip_interval (n:=5) (w:=0x2018106a02) (by decide +kernel))
private theorem s3767x0_1 : Sum (candidate 3767) 1 192 (-860) := checked (by decide +kernel)
private theorem s3767x1_2 : Sum (candidate 3767) 193 192 543 := checked (by decide +kernel)
private theorem s3767x0_2 : Sum (candidate 3767) 1 384 (-317) := join (a:=1) (n:=192) (m:=192) (z:=(-860)) (w:=543) s3767x0_1 s3767x1_2
private theorem s3767x2_3 : Sum (candidate 3767) 385 192 (-1738) := checked (by decide +kernel)
private theorem s3767x3_4 : Sum (candidate 3767) 577 102 5925 := checked (by decide +kernel)
private theorem s3767x2_4 : Sum (candidate 3767) 385 294 4187 := join (a:=385) (n:=192) (m:=102) (z:=(-1738)) (w:=5925) s3767x2_3 s3767x3_4
private theorem s3767x0_4 : Sum (candidate 3767) 1 678 3870 := join (a:=1) (n:=384) (m:=294) (z:=(-317)) (w:=4187) s3767x0_2 s3767x2_4
private theorem p3767x0_1 : Sum (page 3767) 0 32 244544 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3767x1_2 : Sum (page 3767) 32 32 (-197056) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3767x2_3 : Sum (page 3767) 64 32 (-251750) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3767x1_3 : Sum (page 3767) 32 64 (-448806) := join (a:=32) (n:=32) (m:=32) (z:=(-197056)) (w:=(-251750)) p3767x1_2 p3767x2_3
private theorem p3767x0_3 : Sum (page 3767) 0 96 (-204262) := join (a:=0) (n:=32) (m:=64) (z:=244544) (w:=(-448806)) p3767x0_1 p3767x1_3
private theorem p3767x3_4 : Sum (page 3767) 96 32 178618 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3767x4_5 : Sum (page 3767) 128 32 26505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3767x5_6 : Sum (page 3767) 160 32 8578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3767x4_6 : Sum (page 3767) 128 64 35083 := join (a:=128) (n:=32) (m:=32) (z:=26505) (w:=8578) p3767x4_5 p3767x5_6
private theorem p3767x3_6 : Sum (page 3767) 96 96 213701 := join (a:=96) (n:=32) (m:=64) (z:=178618) (w:=35083) p3767x3_4 p3767x4_6
private theorem p3767x0_6 : Sum (page 3767) 0 192 9439 := join (a:=0) (n:=96) (m:=96) (z:=(-204262)) (w:=213701) p3767x0_3 p3767x3_6
private theorem p3767x6_7 : Sum (page 3767) 192 32 (-116328) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3767x7_8 : Sum (page 3767) 224 32 128357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3767x8_9 : Sum (page 3767) 256 32 104116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3767x7_9 : Sum (page 3767) 224 64 232473 := join (a:=224) (n:=32) (m:=32) (z:=128357) (w:=104116) p3767x7_8 p3767x8_9
private theorem p3767x6_9 : Sum (page 3767) 192 96 116145 := join (a:=192) (n:=32) (m:=64) (z:=(-116328)) (w:=232473) p3767x6_7 p3767x7_9
private theorem p3767x9_10 : Sum (page 3767) 288 32 (-184951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3767x10_11 : Sum (page 3767) 320 32 (-59634) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3767x11_12 : Sum (page 3767) 352 30 134794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3767x10_12 : Sum (page 3767) 320 62 75160 := join (a:=320) (n:=32) (m:=30) (z:=(-59634)) (w:=134794) p3767x10_11 p3767x11_12
private theorem p3767x9_12 : Sum (page 3767) 288 94 (-109791) := join (a:=288) (n:=32) (m:=62) (z:=(-184951)) (w:=75160) p3767x9_10 p3767x10_12
private theorem p3767x6_12 : Sum (page 3767) 192 190 6354 := join (a:=192) (n:=96) (m:=94) (z:=116145) (w:=(-109791)) p3767x6_9 p3767x9_12
private theorem p3767x0_12 : Sum (page 3767) 0 382 15793 := join (a:=0) (n:=192) (m:=190) (z:=9439) (w:=6354) p3767x0_6 p3767x6_12
private theorem r3767 : Mixed 3767 3768 := rect_one (certify (K:=678) (blocks:=382) (s:=3870) (t:=15793) (by decide +kernel) s3767x0_4 p3767x0_12 (by decide +kernel))
private theorem g3767 : Mixed 3768 3769 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s3769x0_1 : Sum (candidate 3769) 1 192 (-402) := checked (by decide +kernel)
private theorem s3769x1_2 : Sum (candidate 3769) 193 192 506 := checked (by decide +kernel)
private theorem s3769x0_2 : Sum (candidate 3769) 1 384 104 := join (a:=1) (n:=192) (m:=192) (z:=(-402)) (w:=506) s3769x0_1 s3769x1_2
private theorem s3769x2_3 : Sum (candidate 3769) 385 192 (-2074) := checked (by decide +kernel)
private theorem s3769x3_4 : Sum (candidate 3769) 577 102 5786 := checked (by decide +kernel)
private theorem s3769x2_4 : Sum (candidate 3769) 385 294 3712 := join (a:=385) (n:=192) (m:=102) (z:=(-2074)) (w:=5786) s3769x2_3 s3769x3_4
private theorem s3769x0_4 : Sum (candidate 3769) 1 678 3816 := join (a:=1) (n:=384) (m:=294) (z:=104) (w:=3712) s3769x0_2 s3769x2_4
private theorem p3769x0_1 : Sum (page 3769) 0 32 244437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3769x1_2 : Sum (page 3769) 32 32 (-197049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3769x2_3 : Sum (page 3769) 64 32 (-251612) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3769x1_3 : Sum (page 3769) 32 64 (-448661) := join (a:=32) (n:=32) (m:=32) (z:=(-197049)) (w:=(-251612)) p3769x1_2 p3769x2_3
private theorem p3769x0_3 : Sum (page 3769) 0 96 (-204224) := join (a:=0) (n:=32) (m:=64) (z:=244437) (w:=(-448661)) p3769x0_1 p3769x1_3
private theorem p3769x3_4 : Sum (page 3769) 96 32 178505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3769x4_5 : Sum (page 3769) 128 32 26467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3769x5_6 : Sum (page 3769) 160 32 8638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3769x4_6 : Sum (page 3769) 128 64 35105 := join (a:=128) (n:=32) (m:=32) (z:=26467) (w:=8638) p3769x4_5 p3769x5_6
private theorem p3769x3_6 : Sum (page 3769) 96 96 213610 := join (a:=96) (n:=32) (m:=64) (z:=178505) (w:=35105) p3769x3_4 p3769x4_6
private theorem p3769x0_6 : Sum (page 3769) 0 192 9386 := join (a:=0) (n:=96) (m:=96) (z:=(-204224)) (w:=213610) p3769x0_3 p3769x3_6
private theorem p3769x6_7 : Sum (page 3769) 192 32 (-116199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3769x7_8 : Sum (page 3769) 224 32 128270 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3769x8_9 : Sum (page 3769) 256 32 104152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3769x7_9 : Sum (page 3769) 224 64 232422 := join (a:=224) (n:=32) (m:=32) (z:=128270) (w:=104152) p3769x7_8 p3769x8_9
private theorem p3769x6_9 : Sum (page 3769) 192 96 116223 := join (a:=192) (n:=32) (m:=64) (z:=(-116199)) (w:=232422) p3769x6_7 p3769x7_9
private theorem p3769x9_10 : Sum (page 3769) 288 32 (-184782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3769x10_11 : Sum (page 3769) 320 32 (-59636) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3769x11_12 : Sum (page 3769) 352 30 134656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3769x10_12 : Sum (page 3769) 320 62 75020 := join (a:=320) (n:=32) (m:=30) (z:=(-59636)) (w:=134656) p3769x10_11 p3769x11_12
private theorem p3769x9_12 : Sum (page 3769) 288 94 (-109762) := join (a:=288) (n:=32) (m:=62) (z:=(-184782)) (w:=75020) p3769x9_10 p3769x10_12
private theorem p3769x6_12 : Sum (page 3769) 192 190 6461 := join (a:=192) (n:=96) (m:=94) (z:=116223) (w:=(-109762)) p3769x6_9 p3769x9_12
private theorem p3769x0_12 : Sum (page 3769) 0 382 15847 := join (a:=0) (n:=192) (m:=190) (z:=9386) (w:=6461) p3769x0_6 p3769x6_12
private theorem r3769 : Mixed 3769 3770 := rect_one (certify (K:=678) (blocks:=382) (s:=3816) (t:=15847) (by decide +kernel) s3769x0_4 p3769x0_12 (by decide +kernel))
private theorem g3769 : Mixed 3770 3779 := from_sparse (skip_interval (n:=9) (w:=0x2018ec3202058101202) (by decide +kernel))
private theorem s3779x0_1 : Sum (candidate 3779) 1 192 (-515) := checked (by decide +kernel)
private theorem s3779x1_2 : Sum (candidate 3779) 193 192 932 := checked (by decide +kernel)
private theorem s3779x0_2 : Sum (candidate 3779) 1 384 417 := join (a:=1) (n:=192) (m:=192) (z:=(-515)) (w:=932) s3779x0_1 s3779x1_2
private theorem s3779x2_3 : Sum (candidate 3779) 385 192 (-1981) := checked (by decide +kernel)
private theorem s3779x3_4 : Sum (candidate 3779) 577 100 5552 := checked (by decide +kernel)
private theorem s3779x2_4 : Sum (candidate 3779) 385 292 3571 := join (a:=385) (n:=192) (m:=100) (z:=(-1981)) (w:=5552) s3779x2_3 s3779x3_4
private theorem s3779x0_4 : Sum (candidate 3779) 1 676 3988 := join (a:=1) (n:=384) (m:=292) (z:=417) (w:=3571) s3779x0_2 s3779x2_4
private theorem p3779x0_1 : Sum (page 3779) 0 32 243772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3779x1_2 : Sum (page 3779) 32 32 (-196456) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3779x2_3 : Sum (page 3779) 64 32 (-251000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3779x1_3 : Sum (page 3779) 32 64 (-447456) := join (a:=32) (n:=32) (m:=32) (z:=(-196456)) (w:=(-251000)) p3779x1_2 p3779x2_3
private theorem p3779x0_3 : Sum (page 3779) 0 96 (-203684) := join (a:=0) (n:=32) (m:=64) (z:=243772) (w:=(-447456)) p3779x0_1 p3779x1_3
private theorem p3779x3_4 : Sum (page 3779) 96 32 177985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3779x4_5 : Sum (page 3779) 128 32 26402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3779x5_6 : Sum (page 3779) 160 32 8614 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3779x4_6 : Sum (page 3779) 128 64 35016 := join (a:=128) (n:=32) (m:=32) (z:=26402) (w:=8614) p3779x4_5 p3779x5_6
private theorem p3779x3_6 : Sum (page 3779) 96 96 213001 := join (a:=96) (n:=32) (m:=64) (z:=177985) (w:=35016) p3779x3_4 p3779x4_6
private theorem p3779x0_6 : Sum (page 3779) 0 192 9317 := join (a:=0) (n:=96) (m:=96) (z:=(-203684)) (w:=213001) p3779x0_3 p3779x3_6
private theorem p3779x6_7 : Sum (page 3779) 192 32 (-115910) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3779x7_8 : Sum (page 3779) 224 32 127949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3779x8_9 : Sum (page 3779) 256 32 103811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3779x7_9 : Sum (page 3779) 224 64 231760 := join (a:=224) (n:=32) (m:=32) (z:=127949) (w:=103811) p3779x7_8 p3779x8_9
private theorem p3779x6_9 : Sum (page 3779) 192 96 115850 := join (a:=192) (n:=32) (m:=64) (z:=(-115910)) (w:=231760) p3779x6_7 p3779x7_9
private theorem p3779x9_10 : Sum (page 3779) 288 32 (-184403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3779x10_11 : Sum (page 3779) 320 32 (-59437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3779x11_12 : Sum (page 3779) 352 30 134290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3779x10_12 : Sum (page 3779) 320 62 74853 := join (a:=320) (n:=32) (m:=30) (z:=(-59437)) (w:=134290) p3779x10_11 p3779x11_12
private theorem p3779x9_12 : Sum (page 3779) 288 94 (-109550) := join (a:=288) (n:=32) (m:=62) (z:=(-184403)) (w:=74853) p3779x9_10 p3779x10_12
private theorem p3779x6_12 : Sum (page 3779) 192 190 6300 := join (a:=192) (n:=96) (m:=94) (z:=115850) (w:=(-109550)) p3779x6_9 p3779x9_12
private theorem p3779x0_12 : Sum (page 3779) 0 382 15617 := join (a:=0) (n:=192) (m:=190) (z:=9317) (w:=6300) p3779x0_6 p3779x6_12
private theorem r3779 : Mixed 3779 3780 := rect_one (certify (K:=676) (blocks:=382) (s:=3988) (t:=15617) (by decide +kernel) s3779x0_4 p3779x0_12 (by decide +kernel))
private theorem g3779 : Mixed 3780 3793 := from_sparse (skip_interval (n:=13) (w:=0x10088081204038080a08018082604) (by decide +kernel))
private theorem s3793x0_1 : Sum (candidate 3793) 1 192 142 := checked (by decide +kernel)
private theorem s3793x1_2 : Sum (candidate 3793) 193 192 653 := checked (by decide +kernel)
private theorem s3793x0_2 : Sum (candidate 3793) 1 384 795 := join (a:=1) (n:=192) (m:=192) (z:=142) (w:=653) s3793x0_1 s3793x1_2
private theorem s3793x2_3 : Sum (candidate 3793) 385 192 (-2035) := checked (by decide +kernel)
private theorem s3793x3_4 : Sum (candidate 3793) 577 99 5317 := checked (by decide +kernel)
private theorem s3793x2_4 : Sum (candidate 3793) 385 291 3282 := join (a:=385) (n:=192) (m:=99) (z:=(-2035)) (w:=5317) s3793x2_3 s3793x3_4
private theorem s3793x0_4 : Sum (candidate 3793) 1 675 4077 := join (a:=1) (n:=384) (m:=291) (z:=795) (w:=3282) s3793x0_2 s3793x2_4
private theorem p3793x0_1 : Sum (page 3793) 0 32 242842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3793x1_2 : Sum (page 3793) 32 32 (-195716) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3793x2_3 : Sum (page 3793) 64 32 (-250069) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3793x1_3 : Sum (page 3793) 32 64 (-445785) := join (a:=32) (n:=32) (m:=32) (z:=(-195716)) (w:=(-250069)) p3793x1_2 p3793x2_3
private theorem p3793x0_3 : Sum (page 3793) 0 96 (-202943) := join (a:=0) (n:=32) (m:=64) (z:=242842) (w:=(-445785)) p3793x0_1 p3793x1_3
private theorem p3793x3_4 : Sum (page 3793) 96 32 177353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3793x4_5 : Sum (page 3793) 128 32 26304 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3793x5_6 : Sum (page 3793) 160 32 8529 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3793x4_6 : Sum (page 3793) 128 64 34833 := join (a:=128) (n:=32) (m:=32) (z:=26304) (w:=8529) p3793x4_5 p3793x5_6
private theorem p3793x3_6 : Sum (page 3793) 96 96 212186 := join (a:=96) (n:=32) (m:=64) (z:=177353) (w:=34833) p3793x3_4 p3793x4_6
private theorem p3793x0_6 : Sum (page 3793) 0 192 9243 := join (a:=0) (n:=96) (m:=96) (z:=(-202943)) (w:=212186) p3793x0_3 p3793x3_6
private theorem p3793x6_7 : Sum (page 3793) 192 32 (-115498) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3793x7_8 : Sum (page 3793) 224 32 127453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3793x8_9 : Sum (page 3793) 256 32 103470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3793x7_9 : Sum (page 3793) 224 64 230923 := join (a:=224) (n:=32) (m:=32) (z:=127453) (w:=103470) p3793x7_8 p3793x8_9
private theorem p3793x6_9 : Sum (page 3793) 192 96 115425 := join (a:=192) (n:=32) (m:=64) (z:=(-115498)) (w:=230923) p3793x6_7 p3793x7_9
private theorem p3793x9_10 : Sum (page 3793) 288 32 (-183724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3793x10_11 : Sum (page 3793) 320 32 (-59213) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3793x11_12 : Sum (page 3793) 352 29 156718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3793x10_12 : Sum (page 3793) 320 61 97505 := join (a:=320) (n:=32) (m:=29) (z:=(-59213)) (w:=156718) p3793x10_11 p3793x11_12
private theorem p3793x9_12 : Sum (page 3793) 288 93 (-86219) := join (a:=288) (n:=32) (m:=61) (z:=(-183724)) (w:=97505) p3793x9_10 p3793x10_12
private theorem p3793x6_12 : Sum (page 3793) 192 189 29206 := join (a:=192) (n:=96) (m:=93) (z:=115425) (w:=(-86219)) p3793x6_9 p3793x9_12
private theorem p3793x0_12 : Sum (page 3793) 0 381 38449 := join (a:=0) (n:=192) (m:=189) (z:=9243) (w:=29206) p3793x0_6 p3793x6_12
private theorem r3793 : Mixed 3793 3794 := rect_one (certify (K:=675) (blocks:=381) (s:=4077) (t:=38449) (by decide +kernel) s3793x0_4 p3793x0_12 (by decide +kernel))
private theorem g3793 : Mixed 3794 3797 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s3797x0_1 : Sum (candidate 3797) 1 192 (-375) := checked (by decide +kernel)
private theorem s3797x1_2 : Sum (candidate 3797) 193 192 1172 := checked (by decide +kernel)
private theorem s3797x0_2 : Sum (candidate 3797) 1 384 797 := join (a:=1) (n:=192) (m:=192) (z:=(-375)) (w:=1172) s3797x0_1 s3797x1_2
private theorem s3797x2_3 : Sum (candidate 3797) 385 192 (-2014) := checked (by decide +kernel)
private theorem s3797x3_4 : Sum (candidate 3797) 577 99 5262 := checked (by decide +kernel)
private theorem s3797x2_4 : Sum (candidate 3797) 385 291 3248 := join (a:=385) (n:=192) (m:=99) (z:=(-2014)) (w:=5262) s3797x2_3 s3797x3_4
private theorem s3797x0_4 : Sum (candidate 3797) 1 675 4045 := join (a:=1) (n:=384) (m:=291) (z:=797) (w:=3248) s3797x0_2 s3797x2_4
private theorem p3797x0_1 : Sum (page 3797) 0 32 242581 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3797x1_2 : Sum (page 3797) 32 32 (-195548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3797x2_3 : Sum (page 3797) 64 32 (-249803) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3797x1_3 : Sum (page 3797) 32 64 (-445351) := join (a:=32) (n:=32) (m:=32) (z:=(-195548)) (w:=(-249803)) p3797x1_2 p3797x2_3
private theorem p3797x0_3 : Sum (page 3797) 0 96 (-202770) := join (a:=0) (n:=32) (m:=64) (z:=242581) (w:=(-445351)) p3797x0_1 p3797x1_3
private theorem p3797x3_4 : Sum (page 3797) 96 32 177180 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3797x4_5 : Sum (page 3797) 128 32 26288 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3797x5_6 : Sum (page 3797) 160 32 8581 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3797x4_6 : Sum (page 3797) 128 64 34869 := join (a:=128) (n:=32) (m:=32) (z:=26288) (w:=8581) p3797x4_5 p3797x5_6
private theorem p3797x3_6 : Sum (page 3797) 96 96 212049 := join (a:=96) (n:=32) (m:=64) (z:=177180) (w:=34869) p3797x3_4 p3797x4_6
private theorem p3797x0_6 : Sum (page 3797) 0 192 9279 := join (a:=0) (n:=96) (m:=96) (z:=(-202770)) (w:=212049) p3797x0_3 p3797x3_6
private theorem p3797x6_7 : Sum (page 3797) 192 32 (-115329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3797x7_8 : Sum (page 3797) 224 32 127311 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3797x8_9 : Sum (page 3797) 256 32 103357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3797x7_9 : Sum (page 3797) 224 64 230668 := join (a:=224) (n:=32) (m:=32) (z:=127311) (w:=103357) p3797x7_8 p3797x8_9
private theorem p3797x6_9 : Sum (page 3797) 192 96 115339 := join (a:=192) (n:=32) (m:=64) (z:=(-115329)) (w:=230668) p3797x6_7 p3797x7_9
private theorem p3797x9_10 : Sum (page 3797) 288 32 (-183512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3797x10_11 : Sum (page 3797) 320 32 (-59189) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3797x11_12 : Sum (page 3797) 352 29 156564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3797x10_12 : Sum (page 3797) 320 61 97375 := join (a:=320) (n:=32) (m:=29) (z:=(-59189)) (w:=156564) p3797x10_11 p3797x11_12
private theorem p3797x9_12 : Sum (page 3797) 288 93 (-86137) := join (a:=288) (n:=32) (m:=61) (z:=(-183512)) (w:=97375) p3797x9_10 p3797x10_12
private theorem p3797x6_12 : Sum (page 3797) 192 189 29202 := join (a:=192) (n:=96) (m:=93) (z:=115339) (w:=(-86137)) p3797x6_9 p3797x9_12
private theorem p3797x0_12 : Sum (page 3797) 0 381 38481 := join (a:=0) (n:=192) (m:=189) (z:=9279) (w:=29202) p3797x0_6 p3797x6_12
private theorem r3797 : Mixed 3797 3798 := rect_one (certify (K:=675) (blocks:=381) (s:=4045) (t:=38481) (by decide +kernel) s3797x0_4 p3797x0_12 (by decide +kernel))
private theorem g3797 : Mixed 3798 3803 := from_sparse (skip_interval (n:=5) (w:=0x2018203a02) (by decide +kernel))
private theorem s3803x0_1 : Sum (candidate 3803) 1 192 (-608) := checked (by decide +kernel)
private theorem s3803x1_2 : Sum (candidate 3803) 193 192 1462 := checked (by decide +kernel)
private theorem s3803x0_2 : Sum (candidate 3803) 1 384 854 := join (a:=1) (n:=192) (m:=192) (z:=(-608)) (w:=1462) s3803x0_1 s3803x1_2
private theorem s3803x2_3 : Sum (candidate 3803) 385 192 (-2033) := checked (by decide +kernel)
private theorem s3803x3_4 : Sum (candidate 3803) 577 97 5088 := checked (by decide +kernel)
private theorem s3803x2_4 : Sum (candidate 3803) 385 289 3055 := join (a:=385) (n:=192) (m:=97) (z:=(-2033)) (w:=5088) s3803x2_3 s3803x3_4
private theorem s3803x0_4 : Sum (candidate 3803) 1 673 3909 := join (a:=1) (n:=384) (m:=289) (z:=854) (w:=3055) s3803x0_2 s3803x2_4
private theorem p3803x0_1 : Sum (page 3803) 0 32 242173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3803x1_2 : Sum (page 3803) 32 32 (-195114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3803x2_3 : Sum (page 3803) 64 32 (-249383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3803x1_3 : Sum (page 3803) 32 64 (-444497) := join (a:=32) (n:=32) (m:=32) (z:=(-195114)) (w:=(-249383)) p3803x1_2 p3803x2_3
private theorem p3803x0_3 : Sum (page 3803) 0 96 (-202324) := join (a:=0) (n:=32) (m:=64) (z:=242173) (w:=(-444497)) p3803x0_1 p3803x1_3
private theorem p3803x3_4 : Sum (page 3803) 96 32 176849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3803x4_5 : Sum (page 3803) 128 32 26283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3803x5_6 : Sum (page 3803) 160 32 8473 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3803x4_6 : Sum (page 3803) 128 64 34756 := join (a:=128) (n:=32) (m:=32) (z:=26283) (w:=8473) p3803x4_5 p3803x5_6
private theorem p3803x3_6 : Sum (page 3803) 96 96 211605 := join (a:=96) (n:=32) (m:=64) (z:=176849) (w:=34756) p3803x3_4 p3803x4_6
private theorem p3803x0_6 : Sum (page 3803) 0 192 9281 := join (a:=0) (n:=96) (m:=96) (z:=(-202324)) (w:=211605) p3803x0_3 p3803x3_6
private theorem p3803x6_7 : Sum (page 3803) 192 32 (-115153) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3803x7_8 : Sum (page 3803) 224 32 127170 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3803x8_9 : Sum (page 3803) 256 32 103164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3803x7_9 : Sum (page 3803) 224 64 230334 := join (a:=224) (n:=32) (m:=32) (z:=127170) (w:=103164) p3803x7_8 p3803x8_9
private theorem p3803x6_9 : Sum (page 3803) 192 96 115181 := join (a:=192) (n:=32) (m:=64) (z:=(-115153)) (w:=230334) p3803x6_7 p3803x7_9
private theorem p3803x9_10 : Sum (page 3803) 288 32 (-183195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3803x10_11 : Sum (page 3803) 320 32 (-59068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3803x11_12 : Sum (page 3803) 352 29 156292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3803x10_12 : Sum (page 3803) 320 61 97224 := join (a:=320) (n:=32) (m:=29) (z:=(-59068)) (w:=156292) p3803x10_11 p3803x11_12
private theorem p3803x9_12 : Sum (page 3803) 288 93 (-85971) := join (a:=288) (n:=32) (m:=61) (z:=(-183195)) (w:=97224) p3803x9_10 p3803x10_12
private theorem p3803x6_12 : Sum (page 3803) 192 189 29210 := join (a:=192) (n:=96) (m:=93) (z:=115181) (w:=(-85971)) p3803x6_9 p3803x9_12
private theorem p3803x0_12 : Sum (page 3803) 0 381 38491 := join (a:=0) (n:=192) (m:=189) (z:=9281) (w:=29210) p3803x0_6 p3803x6_12
private theorem r3803 : Mixed 3803 3804 := rect_one (certify (K:=673) (blocks:=381) (s:=3909) (t:=38491) (by decide +kernel) s3803x0_4 p3803x0_12 (by decide +kernel))
private theorem g3803 : Mixed 3804 3821 := from_sparse (skip_interval (n:=17) (w:=0x4018081608028080604128081a20178080a04) (by decide +kernel))
private theorem s3821x0_1 : Sum (candidate 3821) 1 192 (-366) := checked (by decide +kernel)
private theorem s3821x1_2 : Sum (candidate 3821) 193 192 1500 := checked (by decide +kernel)
private theorem s3821x0_2 : Sum (candidate 3821) 1 384 1134 := join (a:=1) (n:=192) (m:=192) (z:=(-366)) (w:=1500) s3821x0_1 s3821x1_2
private theorem s3821x2_3 : Sum (candidate 3821) 385 192 (-2349) := checked (by decide +kernel)
private theorem s3821x3_4 : Sum (candidate 3821) 577 96 5186 := checked (by decide +kernel)
private theorem s3821x2_4 : Sum (candidate 3821) 385 288 2837 := join (a:=385) (n:=192) (m:=96) (z:=(-2349)) (w:=5186) s3821x2_3 s3821x3_4
private theorem s3821x0_4 : Sum (candidate 3821) 1 672 3971 := join (a:=1) (n:=384) (m:=288) (z:=1134) (w:=2837) s3821x0_2 s3821x2_4
private theorem p3821x0_1 : Sum (page 3821) 0 32 241098 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3821x1_2 : Sum (page 3821) 32 32 (-194278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3821x2_3 : Sum (page 3821) 64 32 (-248203) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3821x1_3 : Sum (page 3821) 32 64 (-442481) := join (a:=32) (n:=32) (m:=32) (z:=(-194278)) (w:=(-248203)) p3821x1_2 p3821x2_3
private theorem p3821x0_3 : Sum (page 3821) 0 96 (-201383) := join (a:=0) (n:=32) (m:=64) (z:=241098) (w:=(-442481)) p3821x0_1 p3821x1_3
private theorem p3821x3_4 : Sum (page 3821) 96 32 176023 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3821x4_5 : Sum (page 3821) 128 32 26201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3821x5_6 : Sum (page 3821) 160 32 8538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3821x4_6 : Sum (page 3821) 128 64 34739 := join (a:=128) (n:=32) (m:=32) (z:=26201) (w:=8538) p3821x4_5 p3821x5_6
private theorem p3821x3_6 : Sum (page 3821) 96 96 210762 := join (a:=96) (n:=32) (m:=64) (z:=176023) (w:=34739) p3821x3_4 p3821x4_6
private theorem p3821x0_6 : Sum (page 3821) 0 192 9379 := join (a:=0) (n:=96) (m:=96) (z:=(-201383)) (w:=210762) p3821x0_3 p3821x3_6
private theorem p3821x6_7 : Sum (page 3821) 192 32 (-114661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3821x7_8 : Sum (page 3821) 224 32 126677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3821x8_9 : Sum (page 3821) 256 32 102642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3821x7_9 : Sum (page 3821) 224 64 229319 := join (a:=224) (n:=32) (m:=32) (z:=126677) (w:=102642) p3821x7_8 p3821x8_9
private theorem p3821x6_9 : Sum (page 3821) 192 96 114658 := join (a:=192) (n:=32) (m:=64) (z:=(-114661)) (w:=229319) p3821x6_7 p3821x7_9
private theorem p3821x9_10 : Sum (page 3821) 288 32 (-182357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3821x10_11 : Sum (page 3821) 320 32 (-58850) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3821x11_12 : Sum (page 3821) 352 28 151504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3821x10_12 : Sum (page 3821) 320 60 92654 := join (a:=320) (n:=32) (m:=28) (z:=(-58850)) (w:=151504) p3821x10_11 p3821x11_12
private theorem p3821x9_12 : Sum (page 3821) 288 92 (-89703) := join (a:=288) (n:=32) (m:=60) (z:=(-182357)) (w:=92654) p3821x9_10 p3821x10_12
private theorem p3821x6_12 : Sum (page 3821) 192 188 24955 := join (a:=192) (n:=96) (m:=92) (z:=114658) (w:=(-89703)) p3821x6_9 p3821x9_12
private theorem p3821x0_12 : Sum (page 3821) 0 380 34334 := join (a:=0) (n:=192) (m:=188) (z:=9379) (w:=24955) p3821x0_6 p3821x6_12
private theorem r3821 : Mixed 3821 3822 := rect_one (certify (K:=672) (blocks:=380) (s:=3971) (t:=34334) (by decide +kernel) s3821x0_4 p3821x0_12 (by decide +kernel))
private theorem g3821 : Mixed 3822 3823 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s3823x0_1 : Sum (candidate 3823) 1 192 (-662) := checked (by decide +kernel)
private theorem s3823x1_2 : Sum (candidate 3823) 193 192 1482 := checked (by decide +kernel)
private theorem s3823x0_2 : Sum (candidate 3823) 1 384 820 := join (a:=1) (n:=192) (m:=192) (z:=(-662)) (w:=1482) s3823x0_1 s3823x1_2
private theorem s3823x2_3 : Sum (candidate 3823) 385 192 (-2145) := checked (by decide +kernel)
private theorem s3823x3_4 : Sum (candidate 3823) 577 96 5194 := checked (by decide +kernel)
private theorem s3823x2_4 : Sum (candidate 3823) 385 288 3049 := join (a:=385) (n:=192) (m:=96) (z:=(-2145)) (w:=5194) s3823x2_3 s3823x3_4
private theorem s3823x0_4 : Sum (candidate 3823) 1 672 3869 := join (a:=1) (n:=384) (m:=288) (z:=820) (w:=3049) s3823x0_2 s3823x2_4
private theorem p3823x0_1 : Sum (page 3823) 0 32 240927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3823x1_2 : Sum (page 3823) 32 32 (-194095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3823x2_3 : Sum (page 3823) 64 32 (-248113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3823x1_3 : Sum (page 3823) 32 64 (-442208) := join (a:=32) (n:=32) (m:=32) (z:=(-194095)) (w:=(-248113)) p3823x1_2 p3823x2_3
private theorem p3823x0_3 : Sum (page 3823) 0 96 (-201281) := join (a:=0) (n:=32) (m:=64) (z:=240927) (w:=(-442208)) p3823x0_1 p3823x1_3
private theorem p3823x3_4 : Sum (page 3823) 96 32 175917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3823x4_5 : Sum (page 3823) 128 32 26174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3823x5_6 : Sum (page 3823) 160 32 8453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3823x4_6 : Sum (page 3823) 128 64 34627 := join (a:=128) (n:=32) (m:=32) (z:=26174) (w:=8453) p3823x4_5 p3823x5_6
private theorem p3823x3_6 : Sum (page 3823) 96 96 210544 := join (a:=96) (n:=32) (m:=64) (z:=175917) (w:=34627) p3823x3_4 p3823x4_6
private theorem p3823x0_6 : Sum (page 3823) 0 192 9263 := join (a:=0) (n:=96) (m:=96) (z:=(-201281)) (w:=210544) p3823x0_3 p3823x3_6
private theorem p3823x6_7 : Sum (page 3823) 192 32 (-114635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3823x7_8 : Sum (page 3823) 224 32 126453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3823x8_9 : Sum (page 3823) 256 32 102662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3823x7_9 : Sum (page 3823) 224 64 229115 := join (a:=224) (n:=32) (m:=32) (z:=126453) (w:=102662) p3823x7_8 p3823x8_9
private theorem p3823x6_9 : Sum (page 3823) 192 96 114480 := join (a:=192) (n:=32) (m:=64) (z:=(-114635)) (w:=229115) p3823x6_7 p3823x7_9
private theorem p3823x9_10 : Sum (page 3823) 288 32 (-182141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3823x10_11 : Sum (page 3823) 320 32 (-58758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3823x11_12 : Sum (page 3823) 352 28 151592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3823x10_12 : Sum (page 3823) 320 60 92834 := join (a:=320) (n:=32) (m:=28) (z:=(-58758)) (w:=151592) p3823x10_11 p3823x11_12
private theorem p3823x9_12 : Sum (page 3823) 288 92 (-89307) := join (a:=288) (n:=32) (m:=60) (z:=(-182141)) (w:=92834) p3823x9_10 p3823x10_12
private theorem p3823x6_12 : Sum (page 3823) 192 188 25173 := join (a:=192) (n:=96) (m:=92) (z:=114480) (w:=(-89307)) p3823x6_9 p3823x9_12
private theorem p3823x0_12 : Sum (page 3823) 0 380 34436 := join (a:=0) (n:=192) (m:=188) (z:=9263) (w:=25173) p3823x0_6 p3823x6_12
private theorem r3823 : Mixed 3823 3824 := rect_one (certify (K:=672) (blocks:=380) (s:=3869) (t:=34436) (by decide +kernel) s3823x0_4 p3823x0_12 (by decide +kernel))
private theorem g3823 : Mixed 3824 3833 := from_sparse (skip_interval (n:=9) (w:=0x8018080e04158081210) (by decide +kernel))
private theorem s3833x0_1 : Sum (candidate 3833) 1 192 (-706) := checked (by decide +kernel)
private theorem s3833x1_2 : Sum (candidate 3833) 193 192 1917 := checked (by decide +kernel)
private theorem s3833x0_2 : Sum (candidate 3833) 1 384 1211 := join (a:=1) (n:=192) (m:=192) (z:=(-706)) (w:=1917) s3833x0_1 s3833x1_2
private theorem s3833x2_3 : Sum (candidate 3833) 385 192 (-2418) := checked (by decide +kernel)
private theorem s3833x3_4 : Sum (candidate 3833) 577 96 5216 := checked (by decide +kernel)
private theorem s3833x2_4 : Sum (candidate 3833) 385 288 2798 := join (a:=385) (n:=192) (m:=96) (z:=(-2418)) (w:=5216) s3833x2_3 s3833x3_4
private theorem s3833x0_4 : Sum (candidate 3833) 1 672 4009 := join (a:=1) (n:=384) (m:=288) (z:=1211) (w:=2798) s3833x0_2 s3833x2_4
private theorem p3833x0_1 : Sum (page 3833) 0 32 240312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3833x1_2 : Sum (page 3833) 32 32 (-193645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3833x2_3 : Sum (page 3833) 64 32 (-247476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3833x1_3 : Sum (page 3833) 32 64 (-441121) := join (a:=32) (n:=32) (m:=32) (z:=(-193645)) (w:=(-247476)) p3833x1_2 p3833x2_3
private theorem p3833x0_3 : Sum (page 3833) 0 96 (-200809) := join (a:=0) (n:=32) (m:=64) (z:=240312) (w:=(-441121)) p3833x0_1 p3833x1_3
private theorem p3833x3_4 : Sum (page 3833) 96 32 175459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3833x4_5 : Sum (page 3833) 128 32 26107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3833x5_6 : Sum (page 3833) 160 32 8436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3833x4_6 : Sum (page 3833) 128 64 34543 := join (a:=128) (n:=32) (m:=32) (z:=26107) (w:=8436) p3833x4_5 p3833x5_6
private theorem p3833x3_6 : Sum (page 3833) 96 96 210002 := join (a:=96) (n:=32) (m:=64) (z:=175459) (w:=34543) p3833x3_4 p3833x4_6
private theorem p3833x0_6 : Sum (page 3833) 0 192 9193 := join (a:=0) (n:=96) (m:=96) (z:=(-200809)) (w:=210002) p3833x0_3 p3833x3_6
private theorem p3833x6_7 : Sum (page 3833) 192 32 (-114320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3833x7_8 : Sum (page 3833) 224 32 126213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3833x8_9 : Sum (page 3833) 256 32 102354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3833x7_9 : Sum (page 3833) 224 64 228567 := join (a:=224) (n:=32) (m:=32) (z:=126213) (w:=102354) p3833x7_8 p3833x8_9
private theorem p3833x6_9 : Sum (page 3833) 192 96 114247 := join (a:=192) (n:=32) (m:=64) (z:=(-114320)) (w:=228567) p3833x6_7 p3833x7_9
private theorem p3833x9_10 : Sum (page 3833) 288 32 (-181686) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3833x10_11 : Sum (page 3833) 320 32 (-58589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3833x11_12 : Sum (page 3833) 352 27 153147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3833x10_12 : Sum (page 3833) 320 59 94558 := join (a:=320) (n:=32) (m:=27) (z:=(-58589)) (w:=153147) p3833x10_11 p3833x11_12
private theorem p3833x9_12 : Sum (page 3833) 288 91 (-87128) := join (a:=288) (n:=32) (m:=59) (z:=(-181686)) (w:=94558) p3833x9_10 p3833x10_12
private theorem p3833x6_12 : Sum (page 3833) 192 187 27119 := join (a:=192) (n:=96) (m:=91) (z:=114247) (w:=(-87128)) p3833x6_9 p3833x9_12
private theorem p3833x0_12 : Sum (page 3833) 0 379 36312 := join (a:=0) (n:=192) (m:=187) (z:=9193) (w:=27119) p3833x0_6 p3833x6_12
private theorem r3833 : Mixed 3833 3834 := rect_one (certify (K:=672) (blocks:=379) (s:=4009) (t:=36312) (by decide +kernel) s3833x0_4 p3833x0_12 (by decide +kernel))
private theorem g3833 : Mixed 3834 3847 := from_sparse (skip_interval (n:=13) (w:=0x20281012020b83c1602018100a02) (by decide +kernel))
private theorem s3847x0_1 : Sum (candidate 3847) 1 192 (-390) := checked (by decide +kernel)
private theorem s3847x1_2 : Sum (candidate 3847) 193 192 2008 := checked (by decide +kernel)
private theorem s3847x0_2 : Sum (candidate 3847) 1 384 1618 := join (a:=1) (n:=192) (m:=192) (z:=(-390)) (w:=2008) s3847x0_1 s3847x1_2
private theorem s3847x2_3 : Sum (candidate 3847) 385 192 (-2641) := checked (by decide +kernel)
private theorem s3847x3_4 : Sum (candidate 3847) 577 95 5319 := checked (by decide +kernel)
private theorem s3847x2_4 : Sum (candidate 3847) 385 287 2678 := join (a:=385) (n:=192) (m:=95) (z:=(-2641)) (w:=5319) s3847x2_3 s3847x3_4
private theorem s3847x0_4 : Sum (candidate 3847) 1 671 4296 := join (a:=1) (n:=384) (m:=287) (z:=1618) (w:=2678) s3847x0_2 s3847x2_4
private theorem p3847x0_1 : Sum (page 3847) 0 32 239436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3847x1_2 : Sum (page 3847) 32 32 (-192961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3847x2_3 : Sum (page 3847) 64 32 (-246576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3847x1_3 : Sum (page 3847) 32 64 (-439537) := join (a:=32) (n:=32) (m:=32) (z:=(-192961)) (w:=(-246576)) p3847x1_2 p3847x2_3
private theorem p3847x0_3 : Sum (page 3847) 0 96 (-200101) := join (a:=0) (n:=32) (m:=64) (z:=239436) (w:=(-439537)) p3847x0_1 p3847x1_3
private theorem p3847x3_4 : Sum (page 3847) 96 32 174884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3847x4_5 : Sum (page 3847) 128 32 25974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3847x5_6 : Sum (page 3847) 160 32 8386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3847x4_6 : Sum (page 3847) 128 64 34360 := join (a:=128) (n:=32) (m:=32) (z:=25974) (w:=8386) p3847x4_5 p3847x5_6
private theorem p3847x3_6 : Sum (page 3847) 96 96 209244 := join (a:=96) (n:=32) (m:=64) (z:=174884) (w:=34360) p3847x3_4 p3847x4_6
private theorem p3847x0_6 : Sum (page 3847) 0 192 9143 := join (a:=0) (n:=96) (m:=96) (z:=(-200101)) (w:=209244) p3847x0_3 p3847x3_6
private theorem p3847x6_7 : Sum (page 3847) 192 32 (-113955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3847x7_8 : Sum (page 3847) 224 32 125680 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3847x8_9 : Sum (page 3847) 256 32 102027 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3847x7_9 : Sum (page 3847) 224 64 227707 := join (a:=224) (n:=32) (m:=32) (z:=125680) (w:=102027) p3847x7_8 p3847x8_9
private theorem p3847x6_9 : Sum (page 3847) 192 96 113752 := join (a:=192) (n:=32) (m:=64) (z:=(-113955)) (w:=227707) p3847x6_7 p3847x7_9
private theorem p3847x9_10 : Sum (page 3847) 288 32 (-181089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3847x10_11 : Sum (page 3847) 320 32 (-58394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3847x11_12 : Sum (page 3847) 352 26 133094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3847x10_12 : Sum (page 3847) 320 58 74700 := join (a:=320) (n:=32) (m:=26) (z:=(-58394)) (w:=133094) p3847x10_11 p3847x11_12
private theorem p3847x9_12 : Sum (page 3847) 288 90 (-106389) := join (a:=288) (n:=32) (m:=58) (z:=(-181089)) (w:=74700) p3847x9_10 p3847x10_12
private theorem p3847x6_12 : Sum (page 3847) 192 186 7363 := join (a:=192) (n:=96) (m:=90) (z:=113752) (w:=(-106389)) p3847x6_9 p3847x9_12
private theorem p3847x0_12 : Sum (page 3847) 0 378 16506 := join (a:=0) (n:=192) (m:=186) (z:=9143) (w:=7363) p3847x0_6 p3847x6_12
private theorem r3847 : Mixed 3847 3848 := rect_one (certify (K:=671) (blocks:=378) (s:=4296) (t:=16506) (by decide +kernel) s3847x0_4 p3847x0_12 (by decide +kernel))
private theorem g3847 : Mixed 3848 3851 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s3851x0_1 : Sum (candidate 3851) 1 192 (-469) := checked (by decide +kernel)
private theorem s3851x1_2 : Sum (candidate 3851) 193 192 1970 := checked (by decide +kernel)
private theorem s3851x0_2 : Sum (candidate 3851) 1 384 1501 := join (a:=1) (n:=192) (m:=192) (z:=(-469)) (w:=1970) s3851x0_1 s3851x1_2
private theorem s3851x2_3 : Sum (candidate 3851) 385 192 (-2608) := checked (by decide +kernel)
private theorem s3851x3_4 : Sum (candidate 3851) 577 94 5263 := checked (by decide +kernel)
private theorem s3851x2_4 : Sum (candidate 3851) 385 286 2655 := join (a:=385) (n:=192) (m:=94) (z:=(-2608)) (w:=5263) s3851x2_3 s3851x3_4
private theorem s3851x0_4 : Sum (candidate 3851) 1 670 4156 := join (a:=1) (n:=384) (m:=286) (z:=1501) (w:=2655) s3851x0_2 s3851x2_4
private theorem p3851x0_1 : Sum (page 3851) 0 32 239202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3851x1_2 : Sum (page 3851) 32 32 (-192744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3851x2_3 : Sum (page 3851) 64 32 (-246297) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3851x1_3 : Sum (page 3851) 32 64 (-439041) := join (a:=32) (n:=32) (m:=32) (z:=(-192744)) (w:=(-246297)) p3851x1_2 p3851x2_3
private theorem p3851x0_3 : Sum (page 3851) 0 96 (-199839) := join (a:=0) (n:=32) (m:=64) (z:=239202) (w:=(-439041)) p3851x0_1 p3851x1_3
private theorem p3851x3_4 : Sum (page 3851) 96 32 174647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3851x4_5 : Sum (page 3851) 128 32 25901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3851x5_6 : Sum (page 3851) 160 32 8506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3851x4_6 : Sum (page 3851) 128 64 34407 := join (a:=128) (n:=32) (m:=32) (z:=25901) (w:=8506) p3851x4_5 p3851x5_6
private theorem p3851x3_6 : Sum (page 3851) 96 96 209054 := join (a:=96) (n:=32) (m:=64) (z:=174647) (w:=34407) p3851x3_4 p3851x4_6
private theorem p3851x0_6 : Sum (page 3851) 0 192 9215 := join (a:=0) (n:=96) (m:=96) (z:=(-199839)) (w:=209054) p3851x0_3 p3851x3_6
private theorem p3851x6_7 : Sum (page 3851) 192 32 (-113767) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3851x7_8 : Sum (page 3851) 224 32 125567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3851x8_9 : Sum (page 3851) 256 32 101877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3851x7_9 : Sum (page 3851) 224 64 227444 := join (a:=224) (n:=32) (m:=32) (z:=125567) (w:=101877) p3851x7_8 p3851x8_9
private theorem p3851x6_9 : Sum (page 3851) 192 96 113677 := join (a:=192) (n:=32) (m:=64) (z:=(-113767)) (w:=227444) p3851x6_7 p3851x7_9
private theorem p3851x9_10 : Sum (page 3851) 288 32 (-180914) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3851x10_11 : Sum (page 3851) 320 32 (-58368) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3851x11_12 : Sum (page 3851) 352 26 133005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3851x10_12 : Sum (page 3851) 320 58 74637 := join (a:=320) (n:=32) (m:=26) (z:=(-58368)) (w:=133005) p3851x10_11 p3851x11_12
private theorem p3851x9_12 : Sum (page 3851) 288 90 (-106277) := join (a:=288) (n:=32) (m:=58) (z:=(-180914)) (w:=74637) p3851x9_10 p3851x10_12
private theorem p3851x6_12 : Sum (page 3851) 192 186 7400 := join (a:=192) (n:=96) (m:=90) (z:=113677) (w:=(-106277)) p3851x6_9 p3851x9_12
private theorem p3851x0_12 : Sum (page 3851) 0 378 16615 := join (a:=0) (n:=192) (m:=186) (z:=9215) (w:=7400) p3851x0_6 p3851x6_12
private theorem r3851 : Mixed 3851 3852 := rect_one (certify (K:=670) (blocks:=378) (s:=4156) (t:=16615) (by decide +kernel) s3851x0_4 p3851x0_12 (by decide +kernel))
private theorem g3851 : Mixed 3852 3853 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s3853x0_1 : Sum (candidate 3853) 1 192 (-433) := checked (by decide +kernel)
private theorem s3853x1_2 : Sum (candidate 3853) 193 192 2014 := checked (by decide +kernel)
private theorem s3853x0_2 : Sum (candidate 3853) 1 384 1581 := join (a:=1) (n:=192) (m:=192) (z:=(-433)) (w:=2014) s3853x0_1 s3853x1_2
private theorem s3853x2_3 : Sum (candidate 3853) 385 192 (-2733) := checked (by decide +kernel)
private theorem s3853x3_4 : Sum (candidate 3853) 577 94 5276 := checked (by decide +kernel)
private theorem s3853x2_4 : Sum (candidate 3853) 385 286 2543 := join (a:=385) (n:=192) (m:=94) (z:=(-2733)) (w:=5276) s3853x2_3 s3853x3_4
private theorem s3853x0_4 : Sum (candidate 3853) 1 670 4124 := join (a:=1) (n:=384) (m:=286) (z:=1581) (w:=2543) s3853x0_2 s3853x2_4
private theorem p3853x0_1 : Sum (page 3853) 0 32 239082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3853x1_2 : Sum (page 3853) 32 32 (-192625) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3853x2_3 : Sum (page 3853) 64 32 (-246172) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3853x1_3 : Sum (page 3853) 32 64 (-438797) := join (a:=32) (n:=32) (m:=32) (z:=(-192625)) (w:=(-246172)) p3853x1_2 p3853x2_3
private theorem p3853x0_3 : Sum (page 3853) 0 96 (-199715) := join (a:=0) (n:=32) (m:=64) (z:=239082) (w:=(-438797)) p3853x0_1 p3853x1_3
private theorem p3853x3_4 : Sum (page 3853) 96 32 174557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3853x4_5 : Sum (page 3853) 128 32 25931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3853x5_6 : Sum (page 3853) 160 32 8381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3853x4_6 : Sum (page 3853) 128 64 34312 := join (a:=128) (n:=32) (m:=32) (z:=25931) (w:=8381) p3853x4_5 p3853x5_6
private theorem p3853x3_6 : Sum (page 3853) 96 96 208869 := join (a:=96) (n:=32) (m:=64) (z:=174557) (w:=34312) p3853x3_4 p3853x4_6
private theorem p3853x0_6 : Sum (page 3853) 0 192 9154 := join (a:=0) (n:=96) (m:=96) (z:=(-199715)) (w:=208869) p3853x0_3 p3853x3_6
private theorem p3853x6_7 : Sum (page 3853) 192 32 (-113732) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3853x7_8 : Sum (page 3853) 224 32 125480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3853x8_9 : Sum (page 3853) 256 32 101833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3853x7_9 : Sum (page 3853) 224 64 227313 := join (a:=224) (n:=32) (m:=32) (z:=125480) (w:=101833) p3853x7_8 p3853x8_9
private theorem p3853x6_9 : Sum (page 3853) 192 96 113581 := join (a:=192) (n:=32) (m:=64) (z:=(-113732)) (w:=227313) p3853x6_7 p3853x7_9
private theorem p3853x9_10 : Sum (page 3853) 288 32 (-180664) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3853x10_11 : Sum (page 3853) 320 32 (-58289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3853x11_12 : Sum (page 3853) 352 26 132865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3853x10_12 : Sum (page 3853) 320 58 74576 := join (a:=320) (n:=32) (m:=26) (z:=(-58289)) (w:=132865) p3853x10_11 p3853x11_12
private theorem p3853x9_12 : Sum (page 3853) 288 90 (-106088) := join (a:=288) (n:=32) (m:=58) (z:=(-180664)) (w:=74576) p3853x9_10 p3853x10_12
private theorem p3853x6_12 : Sum (page 3853) 192 186 7493 := join (a:=192) (n:=96) (m:=90) (z:=113581) (w:=(-106088)) p3853x6_9 p3853x9_12
private theorem p3853x0_12 : Sum (page 3853) 0 378 16647 := join (a:=0) (n:=192) (m:=186) (z:=9154) (w:=7493) p3853x0_6 p3853x6_12
private theorem r3853 : Mixed 3853 3854 := rect_one (certify (K:=670) (blocks:=378) (s:=4124) (t:=16647) (by decide +kernel) s3853x0_4 p3853x0_12 (by decide +kernel))
private theorem g3853 : Mixed 3854 3863 := from_sparse (skip_interval (n:=9) (w:=0x20d8102202038400602) (by decide +kernel))
private theorem s3863x0_1 : Sum (candidate 3863) 1 192 (-648) := checked (by decide +kernel)
private theorem s3863x1_2 : Sum (candidate 3863) 193 192 2431 := checked (by decide +kernel)
private theorem s3863x0_2 : Sum (candidate 3863) 1 384 1783 := join (a:=1) (n:=192) (m:=192) (z:=(-648)) (w:=2431) s3863x0_1 s3863x1_2
private theorem s3863x2_3 : Sum (candidate 3863) 385 192 (-2982) := checked (by decide +kernel)
private theorem s3863x3_4 : Sum (candidate 3863) 577 92 5152 := checked (by decide +kernel)
private theorem s3863x2_4 : Sum (candidate 3863) 385 284 2170 := join (a:=385) (n:=192) (m:=92) (z:=(-2982)) (w:=5152) s3863x2_3 s3863x3_4
private theorem s3863x0_4 : Sum (candidate 3863) 1 668 3953 := join (a:=1) (n:=384) (m:=284) (z:=1783) (w:=2170) s3863x0_2 s3863x2_4
private theorem p3863x0_1 : Sum (page 3863) 0 32 238463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3863x1_2 : Sum (page 3863) 32 32 (-192093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3863x2_3 : Sum (page 3863) 64 32 (-245531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3863x1_3 : Sum (page 3863) 32 64 (-437624) := join (a:=32) (n:=32) (m:=32) (z:=(-192093)) (w:=(-245531)) p3863x1_2 p3863x2_3
private theorem p3863x0_3 : Sum (page 3863) 0 96 (-199161) := join (a:=0) (n:=32) (m:=64) (z:=238463) (w:=(-437624)) p3863x0_1 p3863x1_3
private theorem p3863x3_4 : Sum (page 3863) 96 32 174156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3863x4_5 : Sum (page 3863) 128 32 25841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3863x5_6 : Sum (page 3863) 160 32 8365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3863x4_6 : Sum (page 3863) 128 64 34206 := join (a:=128) (n:=32) (m:=32) (z:=25841) (w:=8365) p3863x4_5 p3863x5_6
private theorem p3863x3_6 : Sum (page 3863) 96 96 208362 := join (a:=96) (n:=32) (m:=64) (z:=174156) (w:=34206) p3863x3_4 p3863x4_6
private theorem p3863x0_6 : Sum (page 3863) 0 192 9201 := join (a:=0) (n:=96) (m:=96) (z:=(-199161)) (w:=208362) p3863x0_3 p3863x3_6
private theorem p3863x6_7 : Sum (page 3863) 192 32 (-113444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3863x7_8 : Sum (page 3863) 224 32 125251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3863x8_9 : Sum (page 3863) 256 32 101529 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3863x7_9 : Sum (page 3863) 224 64 226780 := join (a:=224) (n:=32) (m:=32) (z:=125251) (w:=101529) p3863x7_8 p3863x8_9
private theorem p3863x6_9 : Sum (page 3863) 192 96 113336 := join (a:=192) (n:=32) (m:=64) (z:=(-113444)) (w:=226780) p3863x6_7 p3863x7_9
private theorem p3863x9_10 : Sum (page 3863) 288 32 (-180212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3863x10_11 : Sum (page 3863) 320 32 (-58139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3863x11_12 : Sum (page 3863) 352 26 132570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3863x10_12 : Sum (page 3863) 320 58 74431 := join (a:=320) (n:=32) (m:=26) (z:=(-58139)) (w:=132570) p3863x10_11 p3863x11_12
private theorem p3863x9_12 : Sum (page 3863) 288 90 (-105781) := join (a:=288) (n:=32) (m:=58) (z:=(-180212)) (w:=74431) p3863x9_10 p3863x10_12
private theorem p3863x6_12 : Sum (page 3863) 192 186 7555 := join (a:=192) (n:=96) (m:=90) (z:=113336) (w:=(-105781)) p3863x6_9 p3863x9_12
private theorem p3863x0_12 : Sum (page 3863) 0 378 16756 := join (a:=0) (n:=192) (m:=186) (z:=9201) (w:=7555) p3863x0_6 p3863x6_12
private theorem r3863 : Mixed 3863 3864 := rect_one (certify (K:=668) (blocks:=378) (s:=3953) (t:=16756) (by decide +kernel) s3863x0_4 p3863x0_12 (by decide +kernel))
private theorem g3863 : Mixed 3864 3877 := from_sparse (skip_interval (n:=13) (w:=0x40f8080620188086a04018080a08) (by decide +kernel))
private theorem s3877x0_1 : Sum (candidate 3877) 1 192 (-938) := checked (by decide +kernel)
private theorem s3877x1_2 : Sum (candidate 3877) 193 192 3163 := checked (by decide +kernel)
private theorem s3877x0_2 : Sum (candidate 3877) 1 384 2225 := join (a:=1) (n:=192) (m:=192) (z:=(-938)) (w:=3163) s3877x0_1 s3877x1_2
private theorem s3877x2_3 : Sum (candidate 3877) 385 192 (-3163) := checked (by decide +kernel)
private theorem s3877x3_4 : Sum (candidate 3877) 577 92 5065 := checked (by decide +kernel)
private theorem s3877x2_4 : Sum (candidate 3877) 385 284 1902 := join (a:=385) (n:=192) (m:=92) (z:=(-3163)) (w:=5065) s3877x2_3 s3877x3_4
private theorem s3877x0_4 : Sum (candidate 3877) 1 668 4127 := join (a:=1) (n:=384) (m:=284) (z:=2225) (w:=1902) s3877x0_2 s3877x2_4
private theorem p3877x0_1 : Sum (page 3877) 0 32 237626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3877x1_2 : Sum (page 3877) 32 32 (-191518) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3877x2_3 : Sum (page 3877) 64 32 (-244692) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3877x1_3 : Sum (page 3877) 32 64 (-436210) := join (a:=32) (n:=32) (m:=32) (z:=(-191518)) (w:=(-244692)) p3877x1_2 p3877x2_3
private theorem p3877x0_3 : Sum (page 3877) 0 96 (-198584) := join (a:=0) (n:=32) (m:=64) (z:=237626) (w:=(-436210)) p3877x0_1 p3877x1_3
private theorem p3877x3_4 : Sum (page 3877) 96 32 173473 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3877x4_5 : Sum (page 3877) 128 32 25819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3877x5_6 : Sum (page 3877) 160 32 8349 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3877x4_6 : Sum (page 3877) 128 64 34168 := join (a:=128) (n:=32) (m:=32) (z:=25819) (w:=8349) p3877x4_5 p3877x5_6
private theorem p3877x3_6 : Sum (page 3877) 96 96 207641 := join (a:=96) (n:=32) (m:=64) (z:=173473) (w:=34168) p3877x3_4 p3877x4_6
private theorem p3877x0_6 : Sum (page 3877) 0 192 9057 := join (a:=0) (n:=96) (m:=96) (z:=(-198584)) (w:=207641) p3877x0_3 p3877x3_6
private theorem p3877x6_7 : Sum (page 3877) 192 32 (-112982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3877x7_8 : Sum (page 3877) 224 32 124717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3877x8_9 : Sum (page 3877) 256 32 101199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3877x7_9 : Sum (page 3877) 224 64 225916 := join (a:=224) (n:=32) (m:=32) (z:=124717) (w:=101199) p3877x7_8 p3877x8_9
private theorem p3877x6_9 : Sum (page 3877) 192 96 112934 := join (a:=192) (n:=32) (m:=64) (z:=(-112982)) (w:=225916) p3877x6_7 p3877x7_9
private theorem p3877x9_10 : Sum (page 3877) 288 32 (-179560) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3877x10_11 : Sum (page 3877) 320 32 (-57919) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3877x11_12 : Sum (page 3877) 352 25 119378 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3877x10_12 : Sum (page 3877) 320 57 61459 := join (a:=320) (n:=32) (m:=25) (z:=(-57919)) (w:=119378) p3877x10_11 p3877x11_12
private theorem p3877x9_12 : Sum (page 3877) 288 89 (-118101) := join (a:=288) (n:=32) (m:=57) (z:=(-179560)) (w:=61459) p3877x9_10 p3877x10_12
private theorem p3877x6_12 : Sum (page 3877) 192 185 (-5167) := join (a:=192) (n:=96) (m:=89) (z:=112934) (w:=(-118101)) p3877x6_9 p3877x9_12
private theorem p3877x0_12 : Sum (page 3877) 0 377 3890 := join (a:=0) (n:=192) (m:=185) (z:=9057) (w:=(-5167)) p3877x0_6 p3877x6_12
private theorem r3877 : Mixed 3877 3878 := rect_one (certify (K:=668) (blocks:=377) (s:=4127) (t:=3890) (by decide +kernel) s3877x0_4 p3877x0_12 (by decide +kernel))
private theorem g3877 : Mixed 3878 3881 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem h0_1 : Mixed 3517 3518 := r3517
private theorem h1_2 : Mixed 3518 3527 := g3517
private theorem h2_3 : Mixed 3527 3528 := r3527
private theorem h1_3 : Mixed 3518 3528 := mixed_join (b:=3527) h1_2 h2_3
private theorem h0_3 : Mixed 3517 3528 := mixed_join (b:=3518) h0_1 h1_3
private theorem h3_4 : Mixed 3528 3529 := g3527
private theorem h4_5 : Mixed 3529 3530 := r3529
private theorem h5_6 : Mixed 3530 3533 := g3529
private theorem h4_6 : Mixed 3529 3533 := mixed_join (b:=3530) h4_5 h5_6
private theorem h3_6 : Mixed 3528 3533 := mixed_join (b:=3529) h3_4 h4_6
private theorem h0_6 : Mixed 3517 3533 := mixed_join (b:=3528) h0_3 h3_6
private theorem h6_7 : Mixed 3533 3534 := r3533
private theorem h7_8 : Mixed 3534 3539 := g3533
private theorem h8_9 : Mixed 3539 3540 := r3539
private theorem h7_9 : Mixed 3534 3540 := mixed_join (b:=3539) h7_8 h8_9
private theorem h6_9 : Mixed 3533 3540 := mixed_join (b:=3534) h6_7 h7_9
private theorem h9_10 : Mixed 3540 3541 := g3539
private theorem h10_11 : Mixed 3541 3542 := r3541
private theorem h11_12 : Mixed 3542 3547 := g3541
private theorem h10_12 : Mixed 3541 3547 := mixed_join (b:=3542) h10_11 h11_12
private theorem h9_12 : Mixed 3540 3547 := mixed_join (b:=3541) h9_10 h10_12
private theorem h6_12 : Mixed 3533 3547 := mixed_join (b:=3540) h6_9 h9_12
private theorem h0_12 : Mixed 3517 3547 := mixed_join (b:=3533) h0_6 h6_12
private theorem h12_13 : Mixed 3547 3548 := r3547
private theorem h13_14 : Mixed 3548 3557 := g3547
private theorem h14_15 : Mixed 3557 3558 := r3557
private theorem h13_15 : Mixed 3548 3558 := mixed_join (b:=3557) h13_14 h14_15
private theorem h12_15 : Mixed 3547 3558 := mixed_join (b:=3548) h12_13 h13_15
private theorem h15_16 : Mixed 3558 3559 := g3557
private theorem h16_17 : Mixed 3559 3560 := r3559
private theorem h17_18 : Mixed 3560 3571 := g3559
private theorem h16_18 : Mixed 3559 3571 := mixed_join (b:=3560) h16_17 h17_18
private theorem h15_18 : Mixed 3558 3571 := mixed_join (b:=3559) h15_16 h16_18
private theorem h12_18 : Mixed 3547 3571 := mixed_join (b:=3558) h12_15 h15_18
private theorem h18_19 : Mixed 3571 3572 := r3571
private theorem h19_20 : Mixed 3572 3581 := g3571
private theorem h20_21 : Mixed 3581 3582 := r3581
private theorem h19_21 : Mixed 3572 3582 := mixed_join (b:=3581) h19_20 h20_21
private theorem h18_21 : Mixed 3571 3582 := mixed_join (b:=3572) h18_19 h19_21
private theorem h21_22 : Mixed 3582 3583 := g3581
private theorem h22_23 : Mixed 3583 3584 := r3583
private theorem h23_24 : Mixed 3584 3593 := g3583
private theorem h22_24 : Mixed 3583 3593 := mixed_join (b:=3584) h22_23 h23_24
private theorem h21_24 : Mixed 3582 3593 := mixed_join (b:=3583) h21_22 h22_24
private theorem h18_24 : Mixed 3571 3593 := mixed_join (b:=3582) h18_21 h21_24
private theorem h12_24 : Mixed 3547 3593 := mixed_join (b:=3571) h12_18 h18_24
private theorem h0_24 : Mixed 3517 3593 := mixed_join (b:=3547) h0_12 h12_24
private theorem h24_25 : Mixed 3593 3594 := r3593
private theorem h25_26 : Mixed 3594 3607 := g3593
private theorem h26_27 : Mixed 3607 3608 := r3607
private theorem h25_27 : Mixed 3594 3608 := mixed_join (b:=3607) h25_26 h26_27
private theorem h24_27 : Mixed 3593 3608 := mixed_join (b:=3594) h24_25 h25_27
private theorem h27_28 : Mixed 3608 3613 := g3607
private theorem h28_29 : Mixed 3613 3614 := r3613
private theorem h29_30 : Mixed 3614 3617 := g3613
private theorem h28_30 : Mixed 3613 3617 := mixed_join (b:=3614) h28_29 h29_30
private theorem h27_30 : Mixed 3608 3617 := mixed_join (b:=3613) h27_28 h28_30
private theorem h24_30 : Mixed 3593 3617 := mixed_join (b:=3608) h24_27 h27_30
private theorem h30_31 : Mixed 3617 3618 := r3617
private theorem h31_32 : Mixed 3618 3623 := g3617
private theorem h32_33 : Mixed 3623 3624 := r3623
private theorem h31_33 : Mixed 3618 3624 := mixed_join (b:=3623) h31_32 h32_33
private theorem h30_33 : Mixed 3617 3624 := mixed_join (b:=3618) h30_31 h31_33
private theorem h33_34 : Mixed 3624 3631 := g3623
private theorem h34_35 : Mixed 3631 3632 := r3631
private theorem h35_36 : Mixed 3632 3637 := g3631
private theorem h34_36 : Mixed 3631 3637 := mixed_join (b:=3632) h34_35 h35_36
private theorem h33_36 : Mixed 3624 3637 := mixed_join (b:=3631) h33_34 h34_36
private theorem h30_36 : Mixed 3617 3637 := mixed_join (b:=3624) h30_33 h33_36
private theorem h24_36 : Mixed 3593 3637 := mixed_join (b:=3617) h24_30 h30_36
private theorem h36_37 : Mixed 3637 3638 := r3637
private theorem h37_38 : Mixed 3638 3643 := g3637
private theorem h38_39 : Mixed 3643 3644 := r3643
private theorem h37_39 : Mixed 3638 3644 := mixed_join (b:=3643) h37_38 h38_39
private theorem h36_39 : Mixed 3637 3644 := mixed_join (b:=3638) h36_37 h37_39
private theorem h39_40 : Mixed 3644 3659 := g3643
private theorem h40_41 : Mixed 3659 3660 := r3659
private theorem h41_42 : Mixed 3660 3671 := g3659
private theorem h40_42 : Mixed 3659 3671 := mixed_join (b:=3660) h40_41 h41_42
private theorem h39_42 : Mixed 3644 3671 := mixed_join (b:=3659) h39_40 h40_42
private theorem h36_42 : Mixed 3637 3671 := mixed_join (b:=3644) h36_39 h39_42
private theorem h42_43 : Mixed 3671 3672 := r3671
private theorem h43_44 : Mixed 3672 3673 := g3671
private theorem h44_45 : Mixed 3673 3674 := r3673
private theorem h43_45 : Mixed 3672 3674 := mixed_join (b:=3673) h43_44 h44_45
private theorem h42_45 : Mixed 3671 3674 := mixed_join (b:=3672) h42_43 h43_45
private theorem h45_46 : Mixed 3674 3677 := g3673
private theorem h46_47 : Mixed 3677 3678 := r3677
private theorem h47_48 : Mixed 3678 3691 := g3677
private theorem h46_48 : Mixed 3677 3691 := mixed_join (b:=3678) h46_47 h47_48
private theorem h45_48 : Mixed 3674 3691 := mixed_join (b:=3677) h45_46 h46_48
private theorem h42_48 : Mixed 3671 3691 := mixed_join (b:=3674) h42_45 h45_48
private theorem h36_48 : Mixed 3637 3691 := mixed_join (b:=3671) h36_42 h42_48
private theorem h24_48 : Mixed 3593 3691 := mixed_join (b:=3637) h24_36 h36_48
private theorem h0_48 : Mixed 3517 3691 := mixed_join (b:=3593) h0_24 h24_48
private theorem h48_49 : Mixed 3691 3692 := r3691
private theorem h49_50 : Mixed 3692 3697 := g3691
private theorem h50_51 : Mixed 3697 3698 := r3697
private theorem h49_51 : Mixed 3692 3698 := mixed_join (b:=3697) h49_50 h50_51
private theorem h48_51 : Mixed 3691 3698 := mixed_join (b:=3692) h48_49 h49_51
private theorem h51_52 : Mixed 3698 3701 := g3697
private theorem h52_53 : Mixed 3701 3702 := r3701
private theorem h53_54 : Mixed 3702 3709 := g3701
private theorem h52_54 : Mixed 3701 3709 := mixed_join (b:=3702) h52_53 h53_54
private theorem h51_54 : Mixed 3698 3709 := mixed_join (b:=3701) h51_52 h52_54
private theorem h48_54 : Mixed 3691 3709 := mixed_join (b:=3698) h48_51 h51_54
private theorem h54_55 : Mixed 3709 3710 := r3709
private theorem h55_56 : Mixed 3710 3719 := g3709
private theorem h56_57 : Mixed 3719 3720 := r3719
private theorem h55_57 : Mixed 3710 3720 := mixed_join (b:=3719) h55_56 h56_57
private theorem h54_57 : Mixed 3709 3720 := mixed_join (b:=3710) h54_55 h55_57
private theorem h57_58 : Mixed 3720 3721 := g3719
private theorem h58_59 : Mixed 3721 3722 := r3721
private theorem h59_60 : Mixed 3722 3727 := g3721
private theorem h58_60 : Mixed 3721 3727 := mixed_join (b:=3722) h58_59 h59_60
private theorem h57_60 : Mixed 3720 3727 := mixed_join (b:=3721) h57_58 h58_60
private theorem h54_60 : Mixed 3709 3727 := mixed_join (b:=3720) h54_57 h57_60
private theorem h48_60 : Mixed 3691 3727 := mixed_join (b:=3709) h48_54 h54_60
private theorem h60_61 : Mixed 3727 3728 := r3727
private theorem h61_62 : Mixed 3728 3733 := g3727
private theorem h62_63 : Mixed 3733 3734 := r3733
private theorem h61_63 : Mixed 3728 3734 := mixed_join (b:=3733) h61_62 h62_63
private theorem h60_63 : Mixed 3727 3734 := mixed_join (b:=3728) h60_61 h61_63
private theorem h63_64 : Mixed 3734 3739 := g3733
private theorem h64_65 : Mixed 3739 3740 := r3739
private theorem h65_66 : Mixed 3740 3761 := g3739
private theorem h64_66 : Mixed 3739 3761 := mixed_join (b:=3740) h64_65 h65_66
private theorem h63_66 : Mixed 3734 3761 := mixed_join (b:=3739) h63_64 h64_66
private theorem h60_66 : Mixed 3727 3761 := mixed_join (b:=3734) h60_63 h63_66
private theorem h66_67 : Mixed 3761 3762 := r3761
private theorem h67_68 : Mixed 3762 3767 := g3761
private theorem h68_69 : Mixed 3767 3768 := r3767
private theorem h67_69 : Mixed 3762 3768 := mixed_join (b:=3767) h67_68 h68_69
private theorem h66_69 : Mixed 3761 3768 := mixed_join (b:=3762) h66_67 h67_69
private theorem h69_70 : Mixed 3768 3769 := g3767
private theorem h70_71 : Mixed 3769 3770 := r3769
private theorem h71_72 : Mixed 3770 3779 := g3769
private theorem h70_72 : Mixed 3769 3779 := mixed_join (b:=3770) h70_71 h71_72
private theorem h69_72 : Mixed 3768 3779 := mixed_join (b:=3769) h69_70 h70_72
private theorem h66_72 : Mixed 3761 3779 := mixed_join (b:=3768) h66_69 h69_72
private theorem h60_72 : Mixed 3727 3779 := mixed_join (b:=3761) h60_66 h66_72
private theorem h48_72 : Mixed 3691 3779 := mixed_join (b:=3727) h48_60 h60_72
private theorem h72_73 : Mixed 3779 3780 := r3779
private theorem h73_74 : Mixed 3780 3793 := g3779
private theorem h74_75 : Mixed 3793 3794 := r3793
private theorem h73_75 : Mixed 3780 3794 := mixed_join (b:=3793) h73_74 h74_75
private theorem h72_75 : Mixed 3779 3794 := mixed_join (b:=3780) h72_73 h73_75
private theorem h75_76 : Mixed 3794 3797 := g3793
private theorem h76_77 : Mixed 3797 3798 := r3797
private theorem h77_78 : Mixed 3798 3803 := g3797
private theorem h76_78 : Mixed 3797 3803 := mixed_join (b:=3798) h76_77 h77_78
private theorem h75_78 : Mixed 3794 3803 := mixed_join (b:=3797) h75_76 h76_78
private theorem h72_78 : Mixed 3779 3803 := mixed_join (b:=3794) h72_75 h75_78
private theorem h78_79 : Mixed 3803 3804 := r3803
private theorem h79_80 : Mixed 3804 3821 := g3803
private theorem h80_81 : Mixed 3821 3822 := r3821
private theorem h79_81 : Mixed 3804 3822 := mixed_join (b:=3821) h79_80 h80_81
private theorem h78_81 : Mixed 3803 3822 := mixed_join (b:=3804) h78_79 h79_81
private theorem h81_82 : Mixed 3822 3823 := g3821
private theorem h82_83 : Mixed 3823 3824 := r3823
private theorem h83_84 : Mixed 3824 3833 := g3823
private theorem h82_84 : Mixed 3823 3833 := mixed_join (b:=3824) h82_83 h83_84
private theorem h81_84 : Mixed 3822 3833 := mixed_join (b:=3823) h81_82 h82_84
private theorem h78_84 : Mixed 3803 3833 := mixed_join (b:=3822) h78_81 h81_84
private theorem h72_84 : Mixed 3779 3833 := mixed_join (b:=3803) h72_78 h78_84
private theorem h84_85 : Mixed 3833 3834 := r3833
private theorem h85_86 : Mixed 3834 3847 := g3833
private theorem h86_87 : Mixed 3847 3848 := r3847
private theorem h85_87 : Mixed 3834 3848 := mixed_join (b:=3847) h85_86 h86_87
private theorem h84_87 : Mixed 3833 3848 := mixed_join (b:=3834) h84_85 h85_87
private theorem h87_88 : Mixed 3848 3851 := g3847
private theorem h88_89 : Mixed 3851 3852 := r3851
private theorem h89_90 : Mixed 3852 3853 := g3851
private theorem h88_90 : Mixed 3851 3853 := mixed_join (b:=3852) h88_89 h89_90
private theorem h87_90 : Mixed 3848 3853 := mixed_join (b:=3851) h87_88 h88_90
private theorem h84_90 : Mixed 3833 3853 := mixed_join (b:=3848) h84_87 h87_90
private theorem h90_91 : Mixed 3853 3854 := r3853
private theorem h91_92 : Mixed 3854 3863 := g3853
private theorem h92_93 : Mixed 3863 3864 := r3863
private theorem h91_93 : Mixed 3854 3864 := mixed_join (b:=3863) h91_92 h92_93
private theorem h90_93 : Mixed 3853 3864 := mixed_join (b:=3854) h90_91 h91_93
private theorem h93_94 : Mixed 3864 3877 := g3863
private theorem h94_95 : Mixed 3877 3878 := r3877
private theorem h95_96 : Mixed 3878 3881 := g3877
private theorem h94_96 : Mixed 3877 3881 := mixed_join (b:=3878) h94_95 h95_96
private theorem h93_96 : Mixed 3864 3881 := mixed_join (b:=3877) h93_94 h94_96
private theorem h90_96 : Mixed 3853 3881 := mixed_join (b:=3864) h90_93 h93_96
private theorem h84_96 : Mixed 3833 3881 := mixed_join (b:=3853) h84_90 h90_96
private theorem h72_96 : Mixed 3779 3881 := mixed_join (b:=3833) h72_84 h84_96
private theorem h48_96 : Mixed 3691 3881 := mixed_join (b:=3779) h48_72 h72_96
private theorem h0_96 : Mixed 3517 3881 := mixed_join (b:=3691) h0_48 h48_96
public theorem rows : Mixed 3517 3881 := h0_96
end ButheNumeric.Rect.RectGroup011
