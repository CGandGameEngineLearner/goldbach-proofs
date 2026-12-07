module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup090
private theorem s40429x0_1 : Sum (candidate 40429) 1 192 (-1416) := checked (by decide +kernel)
private theorem s40429x1_2 : Sum (candidate 40429) 193 14 692 := checked (by decide +kernel)
private theorem s40429x0_2 : Sum (candidate 40429) 1 206 (-724) := join (a:=1) (n:=192) (m:=14) (z:=(-1416)) (w:=692) s40429x0_1 s40429x1_2
private theorem p40429x0_1 : Sum (page 40429) 0 32 22810 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40429x1_2 : Sum (page 40429) 32 32 (-18307) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40429x0_2 : Sum (page 40429) 0 64 4503 := join (a:=0) (n:=32) (m:=32) (z:=22810) (w:=(-18307)) p40429x0_1 p40429x1_2
private theorem p40429x2_3 : Sum (page 40429) 64 32 (-23414) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40429x3_4 : Sum (page 40429) 96 21 43738 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40429x2_4 : Sum (page 40429) 64 53 20324 := join (a:=64) (n:=32) (m:=21) (z:=(-23414)) (w:=43738) p40429x2_3 p40429x3_4
private theorem p40429x0_4 : Sum (page 40429) 0 117 24827 := join (a:=0) (n:=64) (m:=53) (z:=4503) (w:=20324) p40429x0_2 p40429x2_4
private theorem r40429 : Mixed 40429 40430 := rect_one (certify (K:=206) (blocks:=117) (s:=(-724)) (t:=24827) (by decide +kernel) s40429x0_2 p40429x0_4 (by decide +kernel))
private theorem g40429 : Mixed 40430 40433 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s40433x0_1 : Sum (candidate 40433) 1 192 (-1432) := checked (by decide +kernel)
private theorem s40433x1_2 : Sum (candidate 40433) 193 14 686 := checked (by decide +kernel)
private theorem s40433x0_2 : Sum (candidate 40433) 1 206 (-746) := join (a:=1) (n:=192) (m:=14) (z:=(-1432)) (w:=686) s40433x0_1 s40433x1_2
private theorem p40433x0_1 : Sum (page 40433) 0 32 22833 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40433x1_2 : Sum (page 40433) 32 32 (-18297) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40433x0_2 : Sum (page 40433) 0 64 4536 := join (a:=0) (n:=32) (m:=32) (z:=22833) (w:=(-18297)) p40433x0_1 p40433x1_2
private theorem p40433x2_3 : Sum (page 40433) 64 32 (-23393) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40433x3_4 : Sum (page 40433) 96 21 43706 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40433x2_4 : Sum (page 40433) 64 53 20313 := join (a:=64) (n:=32) (m:=21) (z:=(-23393)) (w:=43706) p40433x2_3 p40433x3_4
private theorem p40433x0_4 : Sum (page 40433) 0 117 24849 := join (a:=0) (n:=64) (m:=53) (z:=4536) (w:=20313) p40433x0_2 p40433x2_4
private theorem r40433 : Mixed 40433 40434 := rect_one (certify (K:=206) (blocks:=117) (s:=(-746)) (t:=24849) (by decide +kernel) s40433x0_2 p40433x0_4 (by decide +kernel))
private theorem g40433 : Mixed 40434 40459 := from_sparse (skip_interval (n:=25) (w:=0x20b82012020381026020193c1602028100602128200e02048100a02) (by decide +kernel))
private theorem s40459x0_1 : Sum (candidate 40459) 1 192 (-1253) := checked (by decide +kernel)
private theorem s40459x1_2 : Sum (candidate 40459) 193 14 661 := checked (by decide +kernel)
private theorem s40459x0_2 : Sum (candidate 40459) 1 206 (-592) := join (a:=1) (n:=192) (m:=14) (z:=(-1253)) (w:=661) s40459x0_1 s40459x1_2
private theorem p40459x0_1 : Sum (page 40459) 0 32 22804 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40459x1_2 : Sum (page 40459) 32 32 (-18423) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40459x0_2 : Sum (page 40459) 0 64 4381 := join (a:=0) (n:=32) (m:=32) (z:=22804) (w:=(-18423)) p40459x0_1 p40459x1_2
private theorem p40459x2_3 : Sum (page 40459) 64 32 (-23453) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40459x3_4 : Sum (page 40459) 96 21 43767 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40459x2_4 : Sum (page 40459) 64 53 20314 := join (a:=64) (n:=32) (m:=21) (z:=(-23453)) (w:=43767) p40459x2_3 p40459x3_4
private theorem p40459x0_4 : Sum (page 40459) 0 117 24695 := join (a:=0) (n:=64) (m:=53) (z:=4381) (w:=20314) p40459x0_2 p40459x2_4
private theorem r40459 : Mixed 40459 40460 := rect_one (certify (K:=206) (blocks:=117) (s:=(-592)) (t:=24695) (by decide +kernel) s40459x0_2 p40459x0_4 (by decide +kernel))
private theorem g40459 : Mixed 40460 40471 := from_sparse (skip_interval (n:=11) (w:=0x81604018080a10158080604) (by decide +kernel))
private theorem s40471x0_1 : Sum (candidate 40471) 1 192 (-1305) := checked (by decide +kernel)
private theorem s40471x1_2 : Sum (candidate 40471) 193 14 687 := checked (by decide +kernel)
private theorem s40471x0_2 : Sum (candidate 40471) 1 206 (-618) := join (a:=1) (n:=192) (m:=14) (z:=(-1305)) (w:=687) s40471x0_1 s40471x1_2
private theorem p40471x0_1 : Sum (page 40471) 0 32 22757 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40471x1_2 : Sum (page 40471) 32 32 (-18402) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40471x0_2 : Sum (page 40471) 0 64 4355 := join (a:=0) (n:=32) (m:=32) (z:=22757) (w:=(-18402)) p40471x0_1 p40471x1_2
private theorem p40471x2_3 : Sum (page 40471) 64 32 (-23388) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40471x3_4 : Sum (page 40471) 96 21 43754 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40471x2_4 : Sum (page 40471) 64 53 20366 := join (a:=64) (n:=32) (m:=21) (z:=(-23388)) (w:=43754) p40471x2_3 p40471x3_4
private theorem p40471x0_4 : Sum (page 40471) 0 117 24721 := join (a:=0) (n:=64) (m:=53) (z:=4355) (w:=20366) p40471x0_2 p40471x2_4
private theorem r40471 : Mixed 40471 40472 := rect_one (certify (K:=206) (blocks:=117) (s:=(-618)) (t:=24721) (by decide +kernel) s40471x0_2 p40471x0_4 (by decide +kernel))
private theorem g40471 : Mixed 40472 40483 := from_sparse (skip_interval (n:=11) (w:=0x80e200180822040c8083608) (by decide +kernel))
private theorem s40483x0_1 : Sum (candidate 40483) 1 192 (-1315) := checked (by decide +kernel)
private theorem s40483x1_2 : Sum (candidate 40483) 193 14 680 := checked (by decide +kernel)
private theorem s40483x0_2 : Sum (candidate 40483) 1 206 (-635) := join (a:=1) (n:=192) (m:=14) (z:=(-1315)) (w:=680) s40483x0_1 s40483x1_2
private theorem p40483x0_1 : Sum (page 40483) 0 32 22765 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40483x1_2 : Sum (page 40483) 32 32 (-18312) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40483x0_2 : Sum (page 40483) 0 64 4453 := join (a:=0) (n:=32) (m:=32) (z:=22765) (w:=(-18312)) p40483x0_1 p40483x1_2
private theorem p40483x2_3 : Sum (page 40483) 64 32 (-23403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40483x3_4 : Sum (page 40483) 96 21 43688 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40483x2_4 : Sum (page 40483) 64 53 20285 := join (a:=64) (n:=32) (m:=21) (z:=(-23403)) (w:=43688) p40483x2_3 p40483x3_4
private theorem p40483x0_4 : Sum (page 40483) 0 117 24738 := join (a:=0) (n:=64) (m:=53) (z:=4453) (w:=20285) p40483x0_2 p40483x2_4
private theorem r40483 : Mixed 40483 40484 := rect_one (certify (K:=206) (blocks:=117) (s:=(-635)) (t:=24738) (by decide +kernel) s40483x0_2 p40483x0_4 (by decide +kernel))
private theorem g40483 : Mixed 40484 40487 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s40487x0_1 : Sum (candidate 40487) 1 192 (-1289) := checked (by decide +kernel)
private theorem s40487x1_2 : Sum (candidate 40487) 193 14 684 := checked (by decide +kernel)
private theorem s40487x0_2 : Sum (candidate 40487) 1 206 (-605) := join (a:=1) (n:=192) (m:=14) (z:=(-1289)) (w:=684) s40487x0_1 s40487x1_2
private theorem p40487x0_1 : Sum (page 40487) 0 32 22715 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40487x1_2 : Sum (page 40487) 32 32 (-18285) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40487x0_2 : Sum (page 40487) 0 64 4430 := join (a:=0) (n:=32) (m:=32) (z:=22715) (w:=(-18285)) p40487x0_1 p40487x1_2
private theorem p40487x2_3 : Sum (page 40487) 64 32 (-23403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40487x3_4 : Sum (page 40487) 96 21 43681 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40487x2_4 : Sum (page 40487) 64 53 20278 := join (a:=64) (n:=32) (m:=21) (z:=(-23403)) (w:=43681) p40487x2_3 p40487x3_4
private theorem p40487x0_4 : Sum (page 40487) 0 117 24708 := join (a:=0) (n:=64) (m:=53) (z:=4430) (w:=20278) p40487x0_2 p40487x2_4
private theorem r40487 : Mixed 40487 40488 := rect_one (certify (K:=206) (blocks:=117) (s:=(-605)) (t:=24708) (by decide +kernel) s40487x0_2 p40487x0_4 (by decide +kernel))
private theorem g40487 : Mixed 40488 40493 := from_sparse (skip_interval (n:=5) (w:=0x4048082608) (by decide +kernel))
private theorem s40493x0_1 : Sum (candidate 40493) 1 192 (-1329) := checked (by decide +kernel)
private theorem s40493x1_2 : Sum (candidate 40493) 193 14 694 := checked (by decide +kernel)
private theorem s40493x0_2 : Sum (candidate 40493) 1 206 (-635) := join (a:=1) (n:=192) (m:=14) (z:=(-1329)) (w:=694) s40493x0_1 s40493x1_2
private theorem p40493x0_1 : Sum (page 40493) 0 32 22726 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40493x1_2 : Sum (page 40493) 32 32 (-18260) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40493x0_2 : Sum (page 40493) 0 64 4466 := join (a:=0) (n:=32) (m:=32) (z:=22726) (w:=(-18260)) p40493x0_1 p40493x1_2
private theorem p40493x2_3 : Sum (page 40493) 64 32 (-23380) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40493x3_4 : Sum (page 40493) 96 21 43652 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40493x2_4 : Sum (page 40493) 64 53 20272 := join (a:=64) (n:=32) (m:=21) (z:=(-23380)) (w:=43652) p40493x2_3 p40493x3_4
private theorem p40493x0_4 : Sum (page 40493) 0 117 24738 := join (a:=0) (n:=64) (m:=53) (z:=4466) (w:=20272) p40493x0_2 p40493x2_4
private theorem r40493 : Mixed 40493 40494 := rect_one (certify (K:=206) (blocks:=117) (s:=(-635)) (t:=24738) (by decide +kernel) s40493x0_2 p40493x0_4 (by decide +kernel))
private theorem g40493 : Mixed 40494 40499 := from_sparse (skip_interval (n:=5) (w:=0x2018400a02) (by decide +kernel))
private theorem s40499x0_1 : Sum (candidate 40499) 1 192 (-1312) := checked (by decide +kernel)
private theorem s40499x1_2 : Sum (candidate 40499) 193 14 694 := checked (by decide +kernel)
private theorem s40499x0_2 : Sum (candidate 40499) 1 206 (-618) := join (a:=1) (n:=192) (m:=14) (z:=(-1312)) (w:=694) s40499x0_1 s40499x1_2
private theorem p40499x0_1 : Sum (page 40499) 0 32 22732 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40499x1_2 : Sum (page 40499) 32 32 (-18290) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40499x0_2 : Sum (page 40499) 0 64 4442 := join (a:=0) (n:=32) (m:=32) (z:=22732) (w:=(-18290)) p40499x0_1 p40499x1_2
private theorem p40499x2_3 : Sum (page 40499) 64 32 (-23374) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40499x3_4 : Sum (page 40499) 96 21 43653 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40499x2_4 : Sum (page 40499) 64 53 20279 := join (a:=64) (n:=32) (m:=21) (z:=(-23374)) (w:=43653) p40499x2_3 p40499x3_4
private theorem p40499x0_4 : Sum (page 40499) 0 117 24721 := join (a:=0) (n:=64) (m:=53) (z:=4442) (w:=20279) p40499x0_2 p40499x2_4
private theorem r40499 : Mixed 40499 40500 := rect_one (certify (K:=206) (blocks:=117) (s:=(-618)) (t:=24721) (by decide +kernel) s40499x0_2 p40499x0_4 (by decide +kernel))
private theorem g40499 : Mixed 40500 40507 := from_sparse (skip_interval (n:=7) (w:=0x80a0801808ca04) (by decide +kernel))
private theorem s40507x0_1 : Sum (candidate 40507) 1 192 (-1303) := checked (by decide +kernel)
private theorem s40507x1_2 : Sum (candidate 40507) 193 14 692 := checked (by decide +kernel)
private theorem s40507x0_2 : Sum (candidate 40507) 1 206 (-611) := join (a:=1) (n:=192) (m:=14) (z:=(-1303)) (w:=692) s40507x0_1 s40507x1_2
private theorem p40507x0_1 : Sum (page 40507) 0 32 22732 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40507x1_2 : Sum (page 40507) 32 32 (-18332) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40507x0_2 : Sum (page 40507) 0 64 4400 := join (a:=0) (n:=32) (m:=32) (z:=22732) (w:=(-18332)) p40507x0_1 p40507x1_2
private theorem p40507x2_3 : Sum (page 40507) 64 32 (-23360) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40507x3_4 : Sum (page 40507) 96 21 43674 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40507x2_4 : Sum (page 40507) 64 53 20314 := join (a:=64) (n:=32) (m:=21) (z:=(-23360)) (w:=43674) p40507x2_3 p40507x3_4
private theorem p40507x0_4 : Sum (page 40507) 0 117 24714 := join (a:=0) (n:=64) (m:=53) (z:=4400) (w:=20314) p40507x0_2 p40507x2_4
private theorem r40507 : Mixed 40507 40508 := rect_one (certify (K:=206) (blocks:=117) (s:=(-611)) (t:=24714) (by decide +kernel) s40507x0_2 p40507x0_4 (by decide +kernel))
private theorem g40507 : Mixed 40508 40519 := from_sparse (skip_interval (n:=11) (w:=0x83e04018081640088081204) (by decide +kernel))
private theorem s40519x0_1 : Sum (candidate 40519) 1 192 (-1334) := checked (by decide +kernel)
private theorem s40519x1_2 : Sum (candidate 40519) 193 13 604 := checked (by decide +kernel)
private theorem s40519x0_2 : Sum (candidate 40519) 1 205 (-730) := join (a:=1) (n:=192) (m:=13) (z:=(-1334)) (w:=604) s40519x0_1 s40519x1_2
private theorem p40519x0_1 : Sum (page 40519) 0 32 22757 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40519x1_2 : Sum (page 40519) 32 32 (-18345) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40519x0_2 : Sum (page 40519) 0 64 4412 := join (a:=0) (n:=32) (m:=32) (z:=22757) (w:=(-18345)) p40519x0_1 p40519x1_2
private theorem p40519x2_3 : Sum (page 40519) 64 32 (-23331) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40519x3_4 : Sum (page 40519) 96 21 43635 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40519x2_4 : Sum (page 40519) 64 53 20304 := join (a:=64) (n:=32) (m:=21) (z:=(-23331)) (w:=43635) p40519x2_3 p40519x3_4
private theorem p40519x0_4 : Sum (page 40519) 0 117 24716 := join (a:=0) (n:=64) (m:=53) (z:=4412) (w:=20304) p40519x0_2 p40519x2_4
private theorem r40519 : Mixed 40519 40520 := rect_one (certify (K:=205) (blocks:=117) (s:=(-730)) (t:=24716) (by decide +kernel) s40519x0_2 p40519x0_4 (by decide +kernel))
private theorem g40519 : Mixed 40520 40529 := from_sparse (skip_interval (n:=9) (w:=0x100d8083204188080608) (by decide +kernel))
private theorem s40529x0_1 : Sum (candidate 40529) 1 192 (-1200) := checked (by decide +kernel)
private theorem s40529x1_2 : Sum (candidate 40529) 193 13 612 := checked (by decide +kernel)
private theorem s40529x0_2 : Sum (candidate 40529) 1 205 (-588) := join (a:=1) (n:=192) (m:=13) (z:=(-1200)) (w:=612) s40529x0_1 s40529x1_2
private theorem p40529x0_1 : Sum (page 40529) 0 32 22706 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40529x1_2 : Sum (page 40529) 32 32 (-18332) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40529x0_2 : Sum (page 40529) 0 64 4374 := join (a:=0) (n:=32) (m:=32) (z:=22706) (w:=(-18332)) p40529x0_1 p40529x1_2
private theorem p40529x2_3 : Sum (page 40529) 64 32 (-23387) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40529x3_4 : Sum (page 40529) 96 21 43587 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40529x2_4 : Sum (page 40529) 64 53 20200 := join (a:=64) (n:=32) (m:=21) (z:=(-23387)) (w:=43587) p40529x2_3 p40529x3_4
private theorem p40529x0_4 : Sum (page 40529) 0 117 24574 := join (a:=0) (n:=64) (m:=53) (z:=4374) (w:=20200) p40529x0_2 p40529x2_4
private theorem r40529 : Mixed 40529 40530 := rect_one (certify (K:=205) (blocks:=117) (s:=(-588)) (t:=24574) (by decide +kernel) s40529x0_2 p40529x0_4 (by decide +kernel))
private theorem g40529 : Mixed 40530 40531 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s40531x0_1 : Sum (candidate 40531) 1 192 (-1237) := checked (by decide +kernel)
private theorem s40531x1_2 : Sum (candidate 40531) 193 13 620 := checked (by decide +kernel)
private theorem s40531x0_2 : Sum (candidate 40531) 1 205 (-617) := join (a:=1) (n:=192) (m:=13) (z:=(-1237)) (w:=620) s40531x0_1 s40531x1_2
private theorem p40531x0_1 : Sum (page 40531) 0 32 22702 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40531x1_2 : Sum (page 40531) 32 32 (-18360) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40531x0_2 : Sum (page 40531) 0 64 4342 := join (a:=0) (n:=32) (m:=32) (z:=22702) (w:=(-18360)) p40531x0_1 p40531x1_2
private theorem p40531x2_3 : Sum (page 40531) 64 32 (-23359) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40531x3_4 : Sum (page 40531) 96 21 43620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40531x2_4 : Sum (page 40531) 64 53 20261 := join (a:=64) (n:=32) (m:=21) (z:=(-23359)) (w:=43620) p40531x2_3 p40531x3_4
private theorem p40531x0_4 : Sum (page 40531) 0 117 24603 := join (a:=0) (n:=64) (m:=53) (z:=4342) (w:=20261) p40531x0_2 p40531x2_4
private theorem r40531 : Mixed 40531 40532 := rect_one (certify (K:=205) (blocks:=117) (s:=(-617)) (t:=24603) (by decide +kernel) s40531x0_2 p40531x0_4 (by decide +kernel))
private theorem g40531 : Mixed 40532 40543 := from_sparse (skip_interval (n:=11) (w:=0x88e04018080e08028080604) (by decide +kernel))
private theorem s40543x0_1 : Sum (candidate 40543) 1 192 (-1260) := checked (by decide +kernel)
private theorem s40543x1_2 : Sum (candidate 40543) 193 13 590 := checked (by decide +kernel)
private theorem s40543x0_2 : Sum (candidate 40543) 1 205 (-670) := join (a:=1) (n:=192) (m:=13) (z:=(-1260)) (w:=590) s40543x0_1 s40543x1_2
private theorem p40543x0_1 : Sum (page 40543) 0 32 22686 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40543x1_2 : Sum (page 40543) 32 32 (-18263) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40543x0_2 : Sum (page 40543) 0 64 4423 := join (a:=0) (n:=32) (m:=32) (z:=22686) (w:=(-18263)) p40543x0_1 p40543x1_2
private theorem p40543x2_3 : Sum (page 40543) 64 32 (-23358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40543x3_4 : Sum (page 40543) 96 21 43591 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40543x2_4 : Sum (page 40543) 64 53 20233 := join (a:=64) (n:=32) (m:=21) (z:=(-23358)) (w:=43591) p40543x2_3 p40543x3_4
private theorem p40543x0_4 : Sum (page 40543) 0 117 24656 := join (a:=0) (n:=64) (m:=53) (z:=4423) (w:=20233) p40543x0_2 p40543x2_4
private theorem r40543 : Mixed 40543 40544 := rect_one (certify (K:=205) (blocks:=117) (s:=(-670)) (t:=24656) (by decide +kernel) s40543x0_2 p40543x0_4 (by decide +kernel))
private theorem g40543 : Mixed 40544 40559 := from_sparse (skip_interval (n:=15) (w:=0x8060402808d608018082e04068081220) (by decide +kernel))
private theorem s40559x0_1 : Sum (candidate 40559) 1 192 (-1320) := checked (by decide +kernel)
private theorem s40559x1_2 : Sum (candidate 40559) 193 13 599 := checked (by decide +kernel)
private theorem s40559x0_2 : Sum (candidate 40559) 1 205 (-721) := join (a:=1) (n:=192) (m:=13) (z:=(-1320)) (w:=599) s40559x0_1 s40559x1_2
private theorem p40559x0_1 : Sum (page 40559) 0 32 22687 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40559x1_2 : Sum (page 40559) 32 32 (-18253) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40559x0_2 : Sum (page 40559) 0 64 4434 := join (a:=0) (n:=32) (m:=32) (z:=22687) (w:=(-18253)) p40559x0_1 p40559x1_2
private theorem p40559x2_3 : Sum (page 40559) 64 32 (-23340) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40559x3_4 : Sum (page 40559) 96 21 43613 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40559x2_4 : Sum (page 40559) 64 53 20273 := join (a:=64) (n:=32) (m:=21) (z:=(-23340)) (w:=43613) p40559x2_3 p40559x3_4
private theorem p40559x0_4 : Sum (page 40559) 0 117 24707 := join (a:=0) (n:=64) (m:=53) (z:=4434) (w:=20273) p40559x0_2 p40559x2_4
private theorem r40559 : Mixed 40559 40560 := rect_one (certify (K:=205) (blocks:=117) (s:=(-721)) (t:=24707) (by decide +kernel) s40559x0_2 p40559x0_4 (by decide +kernel))
private theorem g40559 : Mixed 40560 40577 := from_sparse (skip_interval (n:=17) (w:=0x80018081a040e8080608388080a04048085e10) (by decide +kernel))
private theorem s40577x0_1 : Sum (candidate 40577) 1 192 (-1368) := checked (by decide +kernel)
private theorem s40577x1_2 : Sum (candidate 40577) 193 13 616 := checked (by decide +kernel)
private theorem s40577x0_2 : Sum (candidate 40577) 1 205 (-752) := join (a:=1) (n:=192) (m:=13) (z:=(-1368)) (w:=616) s40577x0_1 s40577x1_2
private theorem p40577x0_1 : Sum (page 40577) 0 32 22735 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40577x1_2 : Sum (page 40577) 32 32 (-18278) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40577x0_2 : Sum (page 40577) 0 64 4457 := join (a:=0) (n:=32) (m:=32) (z:=22735) (w:=(-18278)) p40577x0_1 p40577x1_2
private theorem p40577x2_3 : Sum (page 40577) 64 32 (-23334) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40577x3_4 : Sum (page 40577) 96 21 43615 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40577x2_4 : Sum (page 40577) 64 53 20281 := join (a:=64) (n:=32) (m:=21) (z:=(-23334)) (w:=43615) p40577x2_3 p40577x3_4
private theorem p40577x0_4 : Sum (page 40577) 0 117 24738 := join (a:=0) (n:=64) (m:=53) (z:=4457) (w:=20281) p40577x0_2 p40577x2_4
private theorem r40577 : Mixed 40577 40578 := rect_one (certify (K:=205) (blocks:=117) (s:=(-752)) (t:=24738) (by decide +kernel) s40577x0_2 p40577x0_4 (by decide +kernel))
private theorem g40577 : Mixed 40578 40583 := from_sparse (skip_interval (n:=5) (w:=0x2538100e02) (by decide +kernel))
private theorem s40583x0_1 : Sum (candidate 40583) 1 192 (-1297) := checked (by decide +kernel)
private theorem s40583x1_2 : Sum (candidate 40583) 193 13 619 := checked (by decide +kernel)
private theorem s40583x0_2 : Sum (candidate 40583) 1 205 (-678) := join (a:=1) (n:=192) (m:=13) (z:=(-1297)) (w:=619) s40583x0_1 s40583x1_2
private theorem p40583x0_1 : Sum (page 40583) 0 32 22689 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40583x1_2 : Sum (page 40583) 32 32 (-18302) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40583x0_2 : Sum (page 40583) 0 64 4387 := join (a:=0) (n:=32) (m:=32) (z:=22689) (w:=(-18302)) p40583x0_1 p40583x1_2
private theorem p40583x2_3 : Sum (page 40583) 64 32 (-23333) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40583x3_4 : Sum (page 40583) 96 21 43610 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40583x2_4 : Sum (page 40583) 64 53 20277 := join (a:=64) (n:=32) (m:=21) (z:=(-23333)) (w:=43610) p40583x2_3 p40583x3_4
private theorem p40583x0_4 : Sum (page 40583) 0 117 24664 := join (a:=0) (n:=64) (m:=53) (z:=4387) (w:=20277) p40583x0_2 p40583x2_4
private theorem r40583 : Mixed 40583 40584 := rect_one (certify (K:=205) (blocks:=117) (s:=(-678)) (t:=24664) (by decide +kernel) s40583x0_2 p40583x0_4 (by decide +kernel))
private theorem g40583 : Mixed 40584 40591 := from_sparse (skip_interval (n:=7) (w:=0x84a04018080a08) (by decide +kernel))
private theorem s40591x0_1 : Sum (candidate 40591) 1 192 (-1264) := checked (by decide +kernel)
private theorem s40591x1_2 : Sum (candidate 40591) 193 13 621 := checked (by decide +kernel)
private theorem s40591x0_2 : Sum (candidate 40591) 1 205 (-643) := join (a:=1) (n:=192) (m:=13) (z:=(-1264)) (w:=621) s40591x0_1 s40591x1_2
private theorem p40591x0_1 : Sum (page 40591) 0 32 22649 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40591x1_2 : Sum (page 40591) 32 32 (-18269) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40591x0_2 : Sum (page 40591) 0 64 4380 := join (a:=0) (n:=32) (m:=32) (z:=22649) (w:=(-18269)) p40591x0_1 p40591x1_2
private theorem p40591x2_3 : Sum (page 40591) 64 32 (-23357) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40591x3_4 : Sum (page 40591) 96 21 43606 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40591x2_4 : Sum (page 40591) 64 53 20249 := join (a:=64) (n:=32) (m:=21) (z:=(-23357)) (w:=43606) p40591x2_3 p40591x3_4
private theorem p40591x0_4 : Sum (page 40591) 0 117 24629 := join (a:=0) (n:=64) (m:=53) (z:=4380) (w:=20249) p40591x0_2 p40591x2_4
private theorem r40591 : Mixed 40591 40592 := rect_one (certify (K:=205) (blocks:=117) (s:=(-643)) (t:=24629) (by decide +kernel) s40591x0_2 p40591x0_4 (by decide +kernel))
private theorem g40591 : Mixed 40592 40597 := from_sparse (skip_interval (n:=5) (w:=0x4028080610) (by decide +kernel))
private theorem s40597x0_1 : Sum (candidate 40597) 1 192 (-1277) := checked (by decide +kernel)
private theorem s40597x1_2 : Sum (candidate 40597) 193 13 633 := checked (by decide +kernel)
private theorem s40597x0_2 : Sum (candidate 40597) 1 205 (-644) := join (a:=1) (n:=192) (m:=13) (z:=(-1277)) (w:=633) s40597x0_1 s40597x1_2
private theorem p40597x0_1 : Sum (page 40597) 0 32 22665 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40597x1_2 : Sum (page 40597) 32 32 (-18268) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40597x0_2 : Sum (page 40597) 0 64 4397 := join (a:=0) (n:=32) (m:=32) (z:=22665) (w:=(-18268)) p40597x0_1 p40597x1_2
private theorem p40597x2_3 : Sum (page 40597) 64 32 (-23346) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40597x3_4 : Sum (page 40597) 96 21 43579 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40597x2_4 : Sum (page 40597) 64 53 20233 := join (a:=64) (n:=32) (m:=21) (z:=(-23346)) (w:=43579) p40597x2_3 p40597x3_4
private theorem p40597x0_4 : Sum (page 40597) 0 117 24630 := join (a:=0) (n:=64) (m:=53) (z:=4397) (w:=20233) p40597x0_2 p40597x2_4
private theorem r40597 : Mixed 40597 40598 := rect_one (certify (K:=205) (blocks:=117) (s:=(-644)) (t:=24630) (by decide +kernel) s40597x0_2 p40597x0_4 (by decide +kernel))
private theorem g40597 : Mixed 40598 40609 := from_sparse (skip_interval (n:=11) (w:=0x800e02018102602058201202) (by decide +kernel))
private theorem s40609x0_1 : Sum (candidate 40609) 1 192 (-1305) := checked (by decide +kernel)
private theorem s40609x1_2 : Sum (candidate 40609) 193 13 643 := checked (by decide +kernel)
private theorem s40609x0_2 : Sum (candidate 40609) 1 205 (-662) := join (a:=1) (n:=192) (m:=13) (z:=(-1305)) (w:=643) s40609x0_1 s40609x1_2
private theorem p40609x0_1 : Sum (page 40609) 0 32 22645 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40609x1_2 : Sum (page 40609) 32 32 (-18292) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40609x0_2 : Sum (page 40609) 0 64 4353 := join (a:=0) (n:=32) (m:=32) (z:=22645) (w:=(-18292)) p40609x0_1 p40609x1_2
private theorem p40609x2_3 : Sum (page 40609) 64 32 (-23304) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40609x3_4 : Sum (page 40609) 96 21 43599 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40609x2_4 : Sum (page 40609) 64 53 20295 := join (a:=64) (n:=32) (m:=21) (z:=(-23304)) (w:=43599) p40609x2_3 p40609x3_4
private theorem p40609x0_4 : Sum (page 40609) 0 117 24648 := join (a:=0) (n:=64) (m:=53) (z:=4353) (w:=20295) p40609x0_2 p40609x2_4
private theorem r40609 : Mixed 40609 40610 := rect_one (certify (K:=205) (blocks:=117) (s:=(-662)) (t:=24648) (by decide +kernel) s40609x0_2 p40609x0_4 (by decide +kernel))
private theorem g40609 : Mixed 40610 40627 := from_sparse (skip_interval (n:=17) (w:=0x2068400602188112e02048200a02088100602) (by decide +kernel))
private theorem s40627x0_1 : Sum (candidate 40627) 1 192 (-1332) := checked (by decide +kernel)
private theorem s40627x1_2 : Sum (candidate 40627) 193 13 628 := checked (by decide +kernel)
private theorem s40627x0_2 : Sum (candidate 40627) 1 205 (-704) := join (a:=1) (n:=192) (m:=13) (z:=(-1332)) (w:=628) s40627x0_1 s40627x1_2
private theorem p40627x0_1 : Sum (page 40627) 0 32 22722 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40627x1_2 : Sum (page 40627) 32 32 (-18336) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40627x0_2 : Sum (page 40627) 0 64 4386 := join (a:=0) (n:=32) (m:=32) (z:=22722) (w:=(-18336)) p40627x0_1 p40627x1_2
private theorem p40627x2_3 : Sum (page 40627) 64 32 (-23286) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40627x3_4 : Sum (page 40627) 96 21 43590 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40627x2_4 : Sum (page 40627) 64 53 20304 := join (a:=64) (n:=32) (m:=21) (z:=(-23286)) (w:=43590) p40627x2_3 p40627x3_4
private theorem p40627x0_4 : Sum (page 40627) 0 117 24690 := join (a:=0) (n:=64) (m:=53) (z:=4386) (w:=20304) p40627x0_2 p40627x2_4
private theorem r40627 : Mixed 40627 40628 := rect_one (certify (K:=205) (blocks:=117) (s:=(-704)) (t:=24690) (by decide +kernel) s40627x0_2 p40627x0_4 (by decide +kernel))
private theorem g40627 : Mixed 40628 40637 := from_sparse (skip_interval (n:=9) (w:=0x40d8096608148080604) (by decide +kernel))
private theorem s40637x0_1 : Sum (candidate 40637) 1 192 (-1252) := checked (by decide +kernel)
private theorem s40637x1_2 : Sum (candidate 40637) 193 13 614 := checked (by decide +kernel)
private theorem s40637x0_2 : Sum (candidate 40637) 1 205 (-638) := join (a:=1) (n:=192) (m:=13) (z:=(-1252)) (w:=614) s40637x0_1 s40637x1_2
private theorem p40637x0_1 : Sum (page 40637) 0 32 22624 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40637x1_2 : Sum (page 40637) 32 32 (-18306) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40637x0_2 : Sum (page 40637) 0 64 4318 := join (a:=0) (n:=32) (m:=32) (z:=22624) (w:=(-18306)) p40637x0_1 p40637x1_2
private theorem p40637x2_3 : Sum (page 40637) 64 32 (-23284) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40637x3_4 : Sum (page 40637) 96 21 43590 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40637x2_4 : Sum (page 40637) 64 53 20306 := join (a:=64) (n:=32) (m:=21) (z:=(-23284)) (w:=43590) p40637x2_3 p40637x3_4
private theorem p40637x0_4 : Sum (page 40637) 0 117 24624 := join (a:=0) (n:=64) (m:=53) (z:=4318) (w:=20306) p40637x0_2 p40637x2_4
private theorem r40637 : Mixed 40637 40638 := rect_one (certify (K:=205) (blocks:=117) (s:=(-638)) (t:=24624) (by decide +kernel) s40637x0_2 p40637x0_4 (by decide +kernel))
private theorem g40637 : Mixed 40638 40639 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s40639x0_1 : Sum (candidate 40639) 1 192 (-1292) := checked (by decide +kernel)
private theorem s40639x1_2 : Sum (candidate 40639) 193 13 609 := checked (by decide +kernel)
private theorem s40639x0_2 : Sum (candidate 40639) 1 205 (-683) := join (a:=1) (n:=192) (m:=13) (z:=(-1292)) (w:=609) s40639x0_1 s40639x1_2
private theorem p40639x0_1 : Sum (page 40639) 0 32 22607 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40639x1_2 : Sum (page 40639) 32 32 (-18245) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40639x0_2 : Sum (page 40639) 0 64 4362 := join (a:=0) (n:=32) (m:=32) (z:=22607) (w:=(-18245)) p40639x0_1 p40639x1_2
private theorem p40639x2_3 : Sum (page 40639) 64 32 (-23279) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40639x3_4 : Sum (page 40639) 96 21 43586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40639x2_4 : Sum (page 40639) 64 53 20307 := join (a:=64) (n:=32) (m:=21) (z:=(-23279)) (w:=43586) p40639x2_3 p40639x3_4
private theorem p40639x0_4 : Sum (page 40639) 0 117 24669 := join (a:=0) (n:=64) (m:=53) (z:=4362) (w:=20307) p40639x0_2 p40639x2_4
private theorem r40639 : Mixed 40639 40640 := rect_one (certify (K:=205) (blocks:=117) (s:=(-683)) (t:=24669) (by decide +kernel) s40639x0_2 p40639x0_4 (by decide +kernel))
private theorem g40639 : Mixed 40640 40693 := from_sparse (skip_interval (n:=53) (w:=0x40380836100b8080a040180822080980806040c808b22004808860405808060803808920401808da10028081204068080e08018080a04308080640) (by decide +kernel))
private theorem s40693x0_1 : Sum (candidate 40693) 1 192 (-1164) := checked (by decide +kernel)
private theorem s40693x1_2 : Sum (candidate 40693) 193 13 647 := checked (by decide +kernel)
private theorem s40693x0_2 : Sum (candidate 40693) 1 205 (-517) := join (a:=1) (n:=192) (m:=13) (z:=(-1164)) (w:=647) s40693x0_1 s40693x1_2
private theorem p40693x0_1 : Sum (page 40693) 0 32 22597 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40693x1_2 : Sum (page 40693) 32 32 (-18305) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40693x0_2 : Sum (page 40693) 0 64 4292 := join (a:=0) (n:=32) (m:=32) (z:=22597) (w:=(-18305)) p40693x0_1 p40693x1_2
private theorem p40693x2_3 : Sum (page 40693) 64 32 (-23240) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40693x3_4 : Sum (page 40693) 96 21 43451 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40693x2_4 : Sum (page 40693) 64 53 20211 := join (a:=64) (n:=32) (m:=21) (z:=(-23240)) (w:=43451) p40693x2_3 p40693x3_4
private theorem p40693x0_4 : Sum (page 40693) 0 117 24503 := join (a:=0) (n:=64) (m:=53) (z:=4292) (w:=20211) p40693x0_2 p40693x2_4
private theorem r40693 : Mixed 40693 40694 := rect_one (certify (K:=205) (blocks:=117) (s:=(-517)) (t:=24503) (by decide +kernel) s40693x0_2 p40693x0_4 (by decide +kernel))
private theorem g40693 : Mixed 40694 40697 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s40697x0_1 : Sum (candidate 40697) 1 192 (-1113) := checked (by decide +kernel)
private theorem s40697x1_2 : Sum (candidate 40697) 193 13 634 := checked (by decide +kernel)
private theorem s40697x0_2 : Sum (candidate 40697) 1 205 (-479) := join (a:=1) (n:=192) (m:=13) (z:=(-1113)) (w:=634) s40697x0_1 s40697x1_2
private theorem p40697x0_1 : Sum (page 40697) 0 32 22600 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40697x1_2 : Sum (page 40697) 32 32 (-18321) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40697x0_2 : Sum (page 40697) 0 64 4279 := join (a:=0) (n:=32) (m:=32) (z:=22600) (w:=(-18321)) p40697x0_1 p40697x1_2
private theorem p40697x2_3 : Sum (page 40697) 64 32 (-23253) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40697x3_4 : Sum (page 40697) 96 21 43439 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40697x2_4 : Sum (page 40697) 64 53 20186 := join (a:=64) (n:=32) (m:=21) (z:=(-23253)) (w:=43439) p40697x2_3 p40697x3_4
private theorem p40697x0_4 : Sum (page 40697) 0 117 24465 := join (a:=0) (n:=64) (m:=53) (z:=4279) (w:=20186) p40697x0_2 p40697x2_4
private theorem r40697 : Mixed 40697 40698 := rect_one (certify (K:=205) (blocks:=117) (s:=(-479)) (t:=24465) (by decide +kernel) s40697x0_2 p40697x0_4 (by decide +kernel))
private theorem g40697 : Mixed 40698 40699 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s40699x0_1 : Sum (candidate 40699) 1 192 (-1102) := checked (by decide +kernel)
private theorem s40699x1_2 : Sum (candidate 40699) 193 13 624 := checked (by decide +kernel)
private theorem s40699x0_2 : Sum (candidate 40699) 1 205 (-478) := join (a:=1) (n:=192) (m:=13) (z:=(-1102)) (w:=624) s40699x0_1 s40699x1_2
private theorem p40699x0_1 : Sum (page 40699) 0 32 22620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40699x1_2 : Sum (page 40699) 32 32 (-18303) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40699x0_2 : Sum (page 40699) 0 64 4317 := join (a:=0) (n:=32) (m:=32) (z:=22620) (w:=(-18303)) p40699x0_1 p40699x1_2
private theorem p40699x2_3 : Sum (page 40699) 64 32 (-23280) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40699x3_4 : Sum (page 40699) 96 21 43427 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40699x2_4 : Sum (page 40699) 64 53 20147 := join (a:=64) (n:=32) (m:=21) (z:=(-23280)) (w:=43427) p40699x2_3 p40699x3_4
private theorem p40699x0_4 : Sum (page 40699) 0 117 24464 := join (a:=0) (n:=64) (m:=53) (z:=4317) (w:=20147) p40699x0_2 p40699x2_4
private theorem r40699 : Mixed 40699 40700 := rect_one (certify (K:=205) (blocks:=117) (s:=(-478)) (t:=24464) (by decide +kernel) s40699x0_2 p40699x0_4 (by decide +kernel))
private theorem g40699 : Mixed 40700 40709 := from_sparse (skip_interval (n:=9) (w:=0x4048080a9f068080604) (by decide +kernel))
private theorem s40709x0_1 : Sum (candidate 40709) 1 192 (-1162) := checked (by decide +kernel)
private theorem s40709x1_2 : Sum (candidate 40709) 193 13 633 := checked (by decide +kernel)
private theorem s40709x0_2 : Sum (candidate 40709) 1 205 (-529) := join (a:=1) (n:=192) (m:=13) (z:=(-1162)) (w:=633) s40709x0_1 s40709x1_2
private theorem p40709x0_1 : Sum (page 40709) 0 32 22680 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40709x1_2 : Sum (page 40709) 32 32 (-18281) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40709x0_2 : Sum (page 40709) 0 64 4399 := join (a:=0) (n:=32) (m:=32) (z:=22680) (w:=(-18281)) p40709x0_1 p40709x1_2
private theorem p40709x2_3 : Sum (page 40709) 64 32 (-23274) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40709x3_4 : Sum (page 40709) 96 21 43390 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40709x2_4 : Sum (page 40709) 64 53 20116 := join (a:=64) (n:=32) (m:=21) (z:=(-23274)) (w:=43390) p40709x2_3 p40709x3_4
private theorem p40709x0_4 : Sum (page 40709) 0 117 24515 := join (a:=0) (n:=64) (m:=53) (z:=4399) (w:=20116) p40709x0_2 p40709x2_4
private theorem r40709 : Mixed 40709 40710 := rect_one (certify (K:=205) (blocks:=117) (s:=(-529)) (t:=24515) (by decide +kernel) s40709x0_2 p40709x0_4 (by decide +kernel))
private theorem g40709 : Mixed 40710 40739 := from_sparse (skip_interval (n:=29) (w:=0x2018800a02038100602548211602048118202158400602098100a02018201602) (by decide +kernel))
private theorem s40739x0_1 : Sum (candidate 40739) 1 192 (-1269) := checked (by decide +kernel)
private theorem s40739x1_2 : Sum (candidate 40739) 193 12 549 := checked (by decide +kernel)
private theorem s40739x0_2 : Sum (candidate 40739) 1 204 (-720) := join (a:=1) (n:=192) (m:=12) (z:=(-1269)) (w:=549) s40739x0_1 s40739x1_2
private theorem p40739x0_1 : Sum (page 40739) 0 32 22584 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40739x1_2 : Sum (page 40739) 32 32 (-18212) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40739x0_2 : Sum (page 40739) 0 64 4372 := join (a:=0) (n:=32) (m:=32) (z:=22584) (w:=(-18212)) p40739x0_1 p40739x1_2
private theorem p40739x2_3 : Sum (page 40739) 64 32 (-23204) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40739x3_4 : Sum (page 40739) 96 21 43421 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40739x2_4 : Sum (page 40739) 64 53 20217 := join (a:=64) (n:=32) (m:=21) (z:=(-23204)) (w:=43421) p40739x2_3 p40739x3_4
private theorem p40739x0_4 : Sum (page 40739) 0 117 24589 := join (a:=0) (n:=64) (m:=53) (z:=4372) (w:=20217) p40739x0_2 p40739x2_4
private theorem r40739 : Mixed 40739 40740 := rect_one (certify (K:=204) (blocks:=117) (s:=(-720)) (t:=24589) (by decide +kernel) s40739x0_2 p40739x0_4 (by decide +kernel))
private theorem g40739 : Mixed 40740 40751 := from_sparse (skip_interval (n:=11) (w:=0x80604038080a08288090604) (by decide +kernel))
private theorem s40751x0_1 : Sum (candidate 40751) 1 192 (-1264) := checked (by decide +kernel)
private theorem s40751x1_2 : Sum (candidate 40751) 193 12 513 := checked (by decide +kernel)
private theorem s40751x0_2 : Sum (candidate 40751) 1 204 (-751) := join (a:=1) (n:=192) (m:=12) (z:=(-1264)) (w:=513) s40751x0_1 s40751x1_2
private theorem p40751x0_1 : Sum (page 40751) 0 32 22623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40751x1_2 : Sum (page 40751) 32 32 (-18233) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40751x0_2 : Sum (page 40751) 0 64 4390 := join (a:=0) (n:=32) (m:=32) (z:=22623) (w:=(-18233)) p40751x0_1 p40751x1_2
private theorem p40751x2_3 : Sum (page 40751) 64 32 (-23212) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40751x3_4 : Sum (page 40751) 96 21 43442 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40751x2_4 : Sum (page 40751) 64 53 20230 := join (a:=64) (n:=32) (m:=21) (z:=(-23212)) (w:=43442) p40751x2_3 p40751x3_4
private theorem p40751x0_4 : Sum (page 40751) 0 117 24620 := join (a:=0) (n:=64) (m:=53) (z:=4390) (w:=20230) p40751x0_2 p40751x2_4
private theorem r40751 : Mixed 40751 40752 := rect_one (certify (K:=204) (blocks:=117) (s:=(-751)) (t:=24620) (by decide +kernel) s40751x0_2 p40751x0_4 (by decide +kernel))
private theorem g40751 : Mixed 40752 40759 := from_sparse (skip_interval (n:=7) (w:=0x86a0401808a610) (by decide +kernel))
private theorem s40759x0_1 : Sum (candidate 40759) 1 192 (-1259) := checked (by decide +kernel)
private theorem s40759x1_2 : Sum (candidate 40759) 193 12 533 := checked (by decide +kernel)
private theorem s40759x0_2 : Sum (candidate 40759) 1 204 (-726) := join (a:=1) (n:=192) (m:=12) (z:=(-1259)) (w:=533) s40759x0_1 s40759x1_2
private theorem p40759x0_1 : Sum (page 40759) 0 32 22596 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40759x1_2 : Sum (page 40759) 32 32 (-18204) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40759x0_2 : Sum (page 40759) 0 64 4392 := join (a:=0) (n:=32) (m:=32) (z:=22596) (w:=(-18204)) p40759x0_1 p40759x1_2
private theorem p40759x2_3 : Sum (page 40759) 64 32 (-23222) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40759x3_4 : Sum (page 40759) 96 21 43425 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40759x2_4 : Sum (page 40759) 64 53 20203 := join (a:=64) (n:=32) (m:=21) (z:=(-23222)) (w:=43425) p40759x2_3 p40759x3_4
private theorem p40759x0_4 : Sum (page 40759) 0 117 24595 := join (a:=0) (n:=64) (m:=53) (z:=4392) (w:=20203) p40759x0_2 p40759x2_4
private theorem r40759 : Mixed 40759 40760 := rect_one (certify (K:=204) (blocks:=117) (s:=(-726)) (t:=24595) (by decide +kernel) s40759x0_2 p40759x0_4 (by decide +kernel))
private theorem g40759 : Mixed 40760 40763 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s40763x0_1 : Sum (candidate 40763) 1 192 (-1253) := checked (by decide +kernel)
private theorem s40763x1_2 : Sum (candidate 40763) 193 12 530 := checked (by decide +kernel)
private theorem s40763x0_2 : Sum (candidate 40763) 1 204 (-723) := join (a:=1) (n:=192) (m:=12) (z:=(-1253)) (w:=530) s40763x0_1 s40763x1_2
private theorem p40763x0_1 : Sum (page 40763) 0 32 22558 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40763x1_2 : Sum (page 40763) 32 32 (-18183) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40763x0_2 : Sum (page 40763) 0 64 4375 := join (a:=0) (n:=32) (m:=32) (z:=22558) (w:=(-18183)) p40763x0_1 p40763x1_2
private theorem p40763x2_3 : Sum (page 40763) 64 32 (-23191) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40763x3_4 : Sum (page 40763) 96 21 43408 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40763x2_4 : Sum (page 40763) 64 53 20217 := join (a:=64) (n:=32) (m:=21) (z:=(-23191)) (w:=43408) p40763x2_3 p40763x3_4
private theorem p40763x0_4 : Sum (page 40763) 0 117 24592 := join (a:=0) (n:=64) (m:=53) (z:=4375) (w:=20217) p40763x0_2 p40763x2_4
private theorem r40763 : Mixed 40763 40764 := rect_one (certify (K:=204) (blocks:=117) (s:=(-723)) (t:=24592) (by decide +kernel) s40763x0_2 p40763x0_4 (by decide +kernel))
private theorem g40763 : Mixed 40764 40771 := from_sparse (skip_interval (n:=7) (w:=0x87640018080a04) (by decide +kernel))
private theorem s40771x0_1 : Sum (candidate 40771) 1 192 (-1258) := checked (by decide +kernel)
private theorem s40771x1_2 : Sum (candidate 40771) 193 12 555 := checked (by decide +kernel)
private theorem s40771x0_2 : Sum (candidate 40771) 1 204 (-703) := join (a:=1) (n:=192) (m:=12) (z:=(-1258)) (w:=555) s40771x0_1 s40771x1_2
private theorem p40771x0_1 : Sum (page 40771) 0 32 22572 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40771x1_2 : Sum (page 40771) 32 32 (-18205) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40771x0_2 : Sum (page 40771) 0 64 4367 := join (a:=0) (n:=32) (m:=32) (z:=22572) (w:=(-18205)) p40771x0_1 p40771x1_2
private theorem p40771x2_3 : Sum (page 40771) 64 32 (-23202) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40771x3_4 : Sum (page 40771) 96 21 43407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40771x2_4 : Sum (page 40771) 64 53 20205 := join (a:=64) (n:=32) (m:=21) (z:=(-23202)) (w:=43407) p40771x2_3 p40771x3_4
private theorem p40771x0_4 : Sum (page 40771) 0 117 24572 := join (a:=0) (n:=64) (m:=53) (z:=4367) (w:=20205) p40771x0_2 p40771x2_4
private theorem r40771 : Mixed 40771 40772 := rect_one (certify (K:=204) (blocks:=117) (s:=(-703)) (t:=24572) (by decide +kernel) s40771x0_2 p40771x0_4 (by decide +kernel))
private theorem g40771 : Mixed 40772 40787 := from_sparse (skip_interval (n:=15) (w:=0x80610088081a0404808f2080c8080604) (by decide +kernel))
private theorem s40787x0_1 : Sum (candidate 40787) 1 192 (-1237) := checked (by decide +kernel)
private theorem s40787x1_2 : Sum (candidate 40787) 193 12 553 := checked (by decide +kernel)
private theorem s40787x0_2 : Sum (candidate 40787) 1 204 (-684) := join (a:=1) (n:=192) (m:=12) (z:=(-1237)) (w:=553) s40787x0_1 s40787x1_2
private theorem p40787x0_1 : Sum (page 40787) 0 32 22620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40787x1_2 : Sum (page 40787) 32 32 (-18268) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40787x0_2 : Sum (page 40787) 0 64 4352 := join (a:=0) (n:=32) (m:=32) (z:=22620) (w:=(-18268)) p40787x0_1 p40787x1_2
private theorem p40787x2_3 : Sum (page 40787) 64 32 (-23239) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40787x3_4 : Sum (page 40787) 96 21 43440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40787x2_4 : Sum (page 40787) 64 53 20201 := join (a:=64) (n:=32) (m:=21) (z:=(-23239)) (w:=43440) p40787x2_3 p40787x3_4
private theorem p40787x0_4 : Sum (page 40787) 0 117 24553 := join (a:=0) (n:=64) (m:=53) (z:=4352) (w:=20201) p40787x0_2 p40787x2_4
private theorem r40787 : Mixed 40787 40788 := rect_one (certify (K:=204) (blocks:=117) (s:=(-684)) (t:=24553) (by decide +kernel) s40787x0_2 p40787x0_4 (by decide +kernel))
private theorem g40787 : Mixed 40788 40801 := from_sparse (skip_interval (n:=13) (w:=0x2005808360402808e208018080e04) (by decide +kernel))
private theorem s40801x0_1 : Sum (candidate 40801) 1 192 (-1320) := checked (by decide +kernel)
private theorem s40801x1_2 : Sum (candidate 40801) 193 12 567 := checked (by decide +kernel)
private theorem s40801x0_2 : Sum (candidate 40801) 1 204 (-753) := join (a:=1) (n:=192) (m:=12) (z:=(-1320)) (w:=567) s40801x0_1 s40801x1_2
private theorem p40801x0_1 : Sum (page 40801) 0 32 22524 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40801x1_2 : Sum (page 40801) 32 32 (-18109) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40801x0_2 : Sum (page 40801) 0 64 4415 := join (a:=0) (n:=32) (m:=32) (z:=22524) (w:=(-18109)) p40801x0_1 p40801x1_2
private theorem p40801x2_3 : Sum (page 40801) 64 32 (-23195) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40801x3_4 : Sum (page 40801) 96 21 43402 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40801x2_4 : Sum (page 40801) 64 53 20207 := join (a:=64) (n:=32) (m:=21) (z:=(-23195)) (w:=43402) p40801x2_3 p40801x3_4
private theorem p40801x0_4 : Sum (page 40801) 0 117 24622 := join (a:=0) (n:=64) (m:=53) (z:=4415) (w:=20207) p40801x0_2 p40801x2_4
private theorem r40801 : Mixed 40801 40802 := rect_one (certify (K:=204) (blocks:=117) (s:=(-753)) (t:=24622) (by decide +kernel) s40801x0_2 p40801x0_4 (by decide +kernel))
private theorem g40801 : Mixed 40802 40813 := from_sparse (skip_interval (n:=11) (w:=0x104a02018201a02028100602) (by decide +kernel))
private theorem s40813x0_1 : Sum (candidate 40813) 1 192 (-1276) := checked (by decide +kernel)
private theorem s40813x1_2 : Sum (candidate 40813) 193 14 802 := checked (by decide +kernel)
private theorem s40813x0_2 : Sum (candidate 40813) 1 206 (-474) := join (a:=1) (n:=192) (m:=14) (z:=(-1276)) (w:=802) s40813x0_1 s40813x1_2
private theorem p40813x0_1 : Sum (page 40813) 0 32 22556 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40813x1_2 : Sum (page 40813) 32 32 (-18179) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40813x0_2 : Sum (page 40813) 0 64 4377 := join (a:=0) (n:=32) (m:=32) (z:=22556) (w:=(-18179)) p40813x0_1 p40813x1_2
private theorem p40813x2_3 : Sum (page 40813) 64 32 (-23170) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40813x3_4 : Sum (page 40813) 96 20 41104 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40813x2_4 : Sum (page 40813) 64 52 17934 := join (a:=64) (n:=32) (m:=20) (z:=(-23170)) (w:=41104) p40813x2_3 p40813x3_4
private theorem p40813x0_4 : Sum (page 40813) 0 116 22311 := join (a:=0) (n:=64) (m:=52) (z:=4377) (w:=17934) p40813x0_2 p40813x2_4
private theorem r40813 : Mixed 40813 40814 := rect_one (certify (K:=206) (blocks:=116) (s:=(-474)) (t:=22311) (by decide +kernel) s40813x0_2 p40813x0_4 (by decide +kernel))
private theorem g40813 : Mixed 40814 40819 := from_sparse (skip_interval (n:=5) (w:=0x2088401202) (by decide +kernel))
private theorem s40819x0_1 : Sum (candidate 40819) 1 192 (-1227) := checked (by decide +kernel)
private theorem s40819x1_2 : Sum (candidate 40819) 193 14 803 := checked (by decide +kernel)
private theorem s40819x0_2 : Sum (candidate 40819) 1 206 (-424) := join (a:=1) (n:=192) (m:=14) (z:=(-1227)) (w:=803) s40819x0_1 s40819x1_2
private theorem p40819x0_1 : Sum (page 40819) 0 32 22552 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40819x1_2 : Sum (page 40819) 32 32 (-18153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40819x0_2 : Sum (page 40819) 0 64 4399 := join (a:=0) (n:=32) (m:=32) (z:=22552) (w:=(-18153)) p40819x0_1 p40819x1_2
private theorem p40819x2_3 : Sum (page 40819) 64 32 (-23190) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40819x3_4 : Sum (page 40819) 96 20 41052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40819x2_4 : Sum (page 40819) 64 52 17862 := join (a:=64) (n:=32) (m:=20) (z:=(-23190)) (w:=41052) p40819x2_3 p40819x3_4
private theorem p40819x0_4 : Sum (page 40819) 0 116 22261 := join (a:=0) (n:=64) (m:=52) (z:=4399) (w:=17862) p40819x0_2 p40819x2_4
private theorem r40819 : Mixed 40819 40820 := rect_one (certify (K:=206) (blocks:=116) (s:=(-424)) (t:=22261) (by decide +kernel) s40819x0_2 p40819x0_4 (by decide +kernel))
private theorem g40819 : Mixed 40820 40823 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s40823x0_1 : Sum (candidate 40823) 1 192 (-1228) := checked (by decide +kernel)
private theorem s40823x1_2 : Sum (candidate 40823) 193 14 815 := checked (by decide +kernel)
private theorem s40823x0_2 : Sum (candidate 40823) 1 206 (-413) := join (a:=1) (n:=192) (m:=14) (z:=(-1228)) (w:=815) s40823x0_1 s40823x1_2
private theorem p40823x0_1 : Sum (page 40823) 0 32 22602 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40823x1_2 : Sum (page 40823) 32 32 (-18228) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40823x0_2 : Sum (page 40823) 0 64 4374 := join (a:=0) (n:=32) (m:=32) (z:=22602) (w:=(-18228)) p40823x0_1 p40823x1_2
private theorem p40823x2_3 : Sum (page 40823) 64 32 (-23193) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40823x3_4 : Sum (page 40823) 96 20 41069 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40823x2_4 : Sum (page 40823) 64 52 17876 := join (a:=64) (n:=32) (m:=20) (z:=(-23193)) (w:=41069) p40823x2_3 p40823x3_4
private theorem p40823x0_4 : Sum (page 40823) 0 116 22250 := join (a:=0) (n:=64) (m:=52) (z:=4374) (w:=17876) p40823x0_2 p40823x2_4
private theorem r40823 : Mixed 40823 40824 := rect_one (certify (K:=206) (blocks:=116) (s:=(-413)) (t:=22250) (by decide +kernel) s40823x0_2 p40823x0_4 (by decide +kernel))
private theorem g40823 : Mixed 40824 40829 := from_sparse (skip_interval (n:=5) (w:=0x4018083208) (by decide +kernel))
private theorem s40829x0_1 : Sum (candidate 40829) 1 192 (-1244) := checked (by decide +kernel)
private theorem s40829x1_2 : Sum (candidate 40829) 193 14 813 := checked (by decide +kernel)
private theorem s40829x0_2 : Sum (candidate 40829) 1 206 (-431) := join (a:=1) (n:=192) (m:=14) (z:=(-1244)) (w:=813) s40829x0_1 s40829x1_2
private theorem p40829x0_1 : Sum (page 40829) 0 32 22552 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40829x1_2 : Sum (page 40829) 32 32 (-18203) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40829x0_2 : Sum (page 40829) 0 64 4349 := join (a:=0) (n:=32) (m:=32) (z:=22552) (w:=(-18203)) p40829x0_1 p40829x1_2
private theorem p40829x2_3 : Sum (page 40829) 64 32 (-23164) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40829x3_4 : Sum (page 40829) 96 20 41083 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40829x2_4 : Sum (page 40829) 64 52 17919 := join (a:=64) (n:=32) (m:=20) (z:=(-23164)) (w:=41083) p40829x2_3 p40829x3_4
private theorem p40829x0_4 : Sum (page 40829) 0 116 22268 := join (a:=0) (n:=64) (m:=52) (z:=4349) (w:=17919) p40829x0_2 p40829x2_4
private theorem r40829 : Mixed 40829 40830 := rect_one (certify (K:=206) (blocks:=116) (s:=(-431)) (t:=22268) (by decide +kernel) s40829x0_2 p40829x0_4 (by decide +kernel))
private theorem g40829 : Mixed 40830 40841 := from_sparse (skip_interval (n:=11) (w:=0x200602308100a0204a000e02) (by decide +kernel))
private theorem s40841x0_1 : Sum (candidate 40841) 1 192 (-1137) := checked (by decide +kernel)
private theorem s40841x1_2 : Sum (candidate 40841) 193 14 778 := checked (by decide +kernel)
private theorem s40841x0_2 : Sum (candidate 40841) 1 206 (-359) := join (a:=1) (n:=192) (m:=14) (z:=(-1137)) (w:=778) s40841x0_1 s40841x1_2
private theorem p40841x0_1 : Sum (page 40841) 0 32 22538 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40841x1_2 : Sum (page 40841) 32 32 (-18187) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40841x0_2 : Sum (page 40841) 0 64 4351 := join (a:=0) (n:=32) (m:=32) (z:=22538) (w:=(-18187)) p40841x0_1 p40841x1_2
private theorem p40841x2_3 : Sum (page 40841) 64 32 (-23191) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40841x3_4 : Sum (page 40841) 96 20 41036 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40841x2_4 : Sum (page 40841) 64 52 17845 := join (a:=64) (n:=32) (m:=20) (z:=(-23191)) (w:=41036) p40841x2_3 p40841x3_4
private theorem p40841x0_4 : Sum (page 40841) 0 116 22196 := join (a:=0) (n:=64) (m:=52) (z:=4351) (w:=17845) p40841x0_2 p40841x2_4
private theorem r40841 : Mixed 40841 40842 := rect_one (certify (K:=206) (blocks:=116) (s:=(-359)) (t:=22196) (by decide +kernel) s40841x0_2 p40841x0_4 (by decide +kernel))
private theorem g40841 : Mixed 40842 40847 := from_sparse (skip_interval (n:=5) (w:=0x2018101602) (by decide +kernel))
private theorem s40847x0_1 : Sum (candidate 40847) 1 192 (-1166) := checked (by decide +kernel)
private theorem s40847x1_2 : Sum (candidate 40847) 193 14 771 := checked (by decide +kernel)
private theorem s40847x0_2 : Sum (candidate 40847) 1 206 (-395) := join (a:=1) (n:=192) (m:=14) (z:=(-1166)) (w:=771) s40847x0_1 s40847x1_2
private theorem p40847x0_1 : Sum (page 40847) 0 32 22518 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40847x1_2 : Sum (page 40847) 32 32 (-18187) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40847x0_2 : Sum (page 40847) 0 64 4331 := join (a:=0) (n:=32) (m:=32) (z:=22518) (w:=(-18187)) p40847x0_1 p40847x1_2
private theorem p40847x2_3 : Sum (page 40847) 64 32 (-23118) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40847x3_4 : Sum (page 40847) 96 20 41019 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40847x2_4 : Sum (page 40847) 64 52 17901 := join (a:=64) (n:=32) (m:=20) (z:=(-23118)) (w:=41019) p40847x2_3 p40847x3_4
private theorem p40847x0_4 : Sum (page 40847) 0 116 22232 := join (a:=0) (n:=64) (m:=52) (z:=4331) (w:=17901) p40847x0_2 p40847x2_4
private theorem r40847 : Mixed 40847 40848 := rect_one (certify (K:=206) (blocks:=116) (s:=(-395)) (t:=22232) (by decide +kernel) s40847x0_2 p40847x0_4 (by decide +kernel))
private theorem g40847 : Mixed 40848 40849 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s40849x0_1 : Sum (candidate 40849) 1 192 (-1174) := checked (by decide +kernel)
private theorem s40849x1_2 : Sum (candidate 40849) 193 14 755 := checked (by decide +kernel)
private theorem s40849x0_2 : Sum (candidate 40849) 1 206 (-419) := join (a:=1) (n:=192) (m:=14) (z:=(-1174)) (w:=755) s40849x0_1 s40849x1_2
private theorem p40849x0_1 : Sum (page 40849) 0 32 22527 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40849x1_2 : Sum (page 40849) 32 32 (-18165) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40849x0_2 : Sum (page 40849) 0 64 4362 := join (a:=0) (n:=32) (m:=32) (z:=22527) (w:=(-18165)) p40849x0_1 p40849x1_2
private theorem p40849x2_3 : Sum (page 40849) 64 32 (-23121) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40849x3_4 : Sum (page 40849) 96 20 41015 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40849x2_4 : Sum (page 40849) 64 52 17894 := join (a:=64) (n:=32) (m:=20) (z:=(-23121)) (w:=41015) p40849x2_3 p40849x3_4
private theorem p40849x0_4 : Sum (page 40849) 0 116 22256 := join (a:=0) (n:=64) (m:=52) (z:=4362) (w:=17894) p40849x0_2 p40849x2_4
private theorem r40849 : Mixed 40849 40850 := rect_one (certify (K:=206) (blocks:=116) (s:=(-419)) (t:=22256) (by decide +kernel) s40849x0_2 p40849x0_4 (by decide +kernel))
private theorem g40849 : Mixed 40850 40853 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s40853x0_1 : Sum (candidate 40853) 1 192 (-1180) := checked (by decide +kernel)
private theorem s40853x1_2 : Sum (candidate 40853) 193 14 754 := checked (by decide +kernel)
private theorem s40853x0_2 : Sum (candidate 40853) 1 206 (-426) := join (a:=1) (n:=192) (m:=14) (z:=(-1180)) (w:=754) s40853x0_1 s40853x1_2
private theorem p40853x0_1 : Sum (page 40853) 0 32 22493 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40853x1_2 : Sum (page 40853) 32 32 (-18139) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40853x0_2 : Sum (page 40853) 0 64 4354 := join (a:=0) (n:=32) (m:=32) (z:=22493) (w:=(-18139)) p40853x0_1 p40853x1_2
private theorem p40853x2_3 : Sum (page 40853) 64 32 (-23124) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40853x3_4 : Sum (page 40853) 96 20 41033 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40853x2_4 : Sum (page 40853) 64 52 17909 := join (a:=64) (n:=32) (m:=20) (z:=(-23124)) (w:=41033) p40853x2_3 p40853x3_4
private theorem p40853x0_4 : Sum (page 40853) 0 116 22263 := join (a:=0) (n:=64) (m:=52) (z:=4354) (w:=17909) p40853x0_2 p40853x2_4
private theorem r40853 : Mixed 40853 40854 := rect_one (certify (K:=206) (blocks:=116) (s:=(-426)) (t:=22263) (by decide +kernel) s40853x0_2 p40853x0_4 (by decide +kernel))
private theorem g40853 : Mixed 40854 40867 := from_sparse (skip_interval (n:=13) (w:=0x20288006020e8100e02018200a02) (by decide +kernel))
private theorem s40867x0_1 : Sum (candidate 40867) 1 192 (-1140) := checked (by decide +kernel)
private theorem s40867x1_2 : Sum (candidate 40867) 193 14 757 := checked (by decide +kernel)
private theorem s40867x0_2 : Sum (candidate 40867) 1 206 (-383) := join (a:=1) (n:=192) (m:=14) (z:=(-1140)) (w:=757) s40867x0_1 s40867x1_2
private theorem p40867x0_1 : Sum (page 40867) 0 32 22505 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40867x1_2 : Sum (page 40867) 32 32 (-18107) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40867x0_2 : Sum (page 40867) 0 64 4398 := join (a:=0) (n:=32) (m:=32) (z:=22505) (w:=(-18107)) p40867x0_1 p40867x1_2
private theorem p40867x2_3 : Sum (page 40867) 64 32 (-23194) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40867x3_4 : Sum (page 40867) 96 20 41016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40867x2_4 : Sum (page 40867) 64 52 17822 := join (a:=64) (n:=32) (m:=20) (z:=(-23194)) (w:=41016) p40867x2_3 p40867x3_4
private theorem p40867x0_4 : Sum (page 40867) 0 116 22220 := join (a:=0) (n:=64) (m:=52) (z:=4398) (w:=17822) p40867x0_2 p40867x2_4
private theorem r40867 : Mixed 40867 40868 := rect_one (certify (K:=206) (blocks:=116) (s:=(-383)) (t:=22220) (by decide +kernel) s40867x0_2 p40867x0_4 (by decide +kernel))
private theorem g40867 : Mixed 40868 40879 := from_sparse (skip_interval (n:=11) (w:=0x85204018080e080b8081204) (by decide +kernel))
private theorem s40879x0_1 : Sum (candidate 40879) 1 192 (-1100) := checked (by decide +kernel)
private theorem s40879x1_2 : Sum (candidate 40879) 193 13 664 := checked (by decide +kernel)
private theorem s40879x0_2 : Sum (candidate 40879) 1 205 (-436) := join (a:=1) (n:=192) (m:=13) (z:=(-1100)) (w:=664) s40879x0_1 s40879x1_2
private theorem p40879x0_1 : Sum (page 40879) 0 32 22518 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40879x1_2 : Sum (page 40879) 32 32 (-18144) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40879x0_2 : Sum (page 40879) 0 64 4374 := join (a:=0) (n:=32) (m:=32) (z:=22518) (w:=(-18144)) p40879x0_1 p40879x1_2
private theorem p40879x2_3 : Sum (page 40879) 64 32 (-23195) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40879x3_4 : Sum (page 40879) 96 20 40988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40879x2_4 : Sum (page 40879) 64 52 17793 := join (a:=64) (n:=32) (m:=20) (z:=(-23195)) (w:=40988) p40879x2_3 p40879x3_4
private theorem p40879x0_4 : Sum (page 40879) 0 116 22167 := join (a:=0) (n:=64) (m:=52) (z:=4374) (w:=17793) p40879x0_2 p40879x2_4
private theorem r40879 : Mixed 40879 40880 := rect_one (certify (K:=205) (blocks:=116) (s:=(-436)) (t:=22167) (by decide +kernel) s40879x0_2 p40879x0_4 (by decide +kernel))
private theorem g40879 : Mixed 40880 40883 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s40883x0_1 : Sum (candidate 40883) 1 192 (-1089) := checked (by decide +kernel)
private theorem s40883x1_2 : Sum (candidate 40883) 193 13 666 := checked (by decide +kernel)
private theorem s40883x0_2 : Sum (candidate 40883) 1 205 (-423) := join (a:=1) (n:=192) (m:=13) (z:=(-1089)) (w:=666) s40883x0_1 s40883x1_2
private theorem p40883x0_1 : Sum (page 40883) 0 32 22520 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40883x1_2 : Sum (page 40883) 32 32 (-18177) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40883x0_2 : Sum (page 40883) 0 64 4343 := join (a:=0) (n:=32) (m:=32) (z:=22520) (w:=(-18177)) p40883x0_1 p40883x1_2
private theorem p40883x2_3 : Sum (page 40883) 64 32 (-23185) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40883x3_4 : Sum (page 40883) 96 20 40996 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40883x2_4 : Sum (page 40883) 64 52 17811 := join (a:=64) (n:=32) (m:=20) (z:=(-23185)) (w:=40996) p40883x2_3 p40883x3_4
private theorem p40883x0_4 : Sum (page 40883) 0 116 22154 := join (a:=0) (n:=64) (m:=52) (z:=4343) (w:=17811) p40883x0_2 p40883x2_4
private theorem r40883 : Mixed 40883 40884 := rect_one (certify (K:=205) (blocks:=116) (s:=(-423)) (t:=22154) (by decide +kernel) s40883x0_2 p40883x0_4 (by decide +kernel))
private theorem g40883 : Mixed 40884 40897 := from_sparse (skip_interval (n:=13) (w:=0x40028080604338083e08048080a04) (by decide +kernel))
private theorem s40897x0_1 : Sum (candidate 40897) 1 192 (-1048) := checked (by decide +kernel)
private theorem s40897x1_2 : Sum (candidate 40897) 193 13 695 := checked (by decide +kernel)
private theorem s40897x0_2 : Sum (candidate 40897) 1 205 (-353) := join (a:=1) (n:=192) (m:=13) (z:=(-1048)) (w:=695) s40897x0_1 s40897x1_2
private theorem p40897x0_1 : Sum (page 40897) 0 32 22499 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40897x1_2 : Sum (page 40897) 32 32 (-18160) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40897x0_2 : Sum (page 40897) 0 64 4339 := join (a:=0) (n:=32) (m:=32) (z:=22499) (w:=(-18160)) p40897x0_1 p40897x1_2
private theorem p40897x2_3 : Sum (page 40897) 64 32 (-23167) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40897x3_4 : Sum (page 40897) 96 20 40912 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40897x2_4 : Sum (page 40897) 64 52 17745 := join (a:=64) (n:=32) (m:=20) (z:=(-23167)) (w:=40912) p40897x2_3 p40897x3_4
private theorem p40897x0_4 : Sum (page 40897) 0 116 22084 := join (a:=0) (n:=64) (m:=52) (z:=4339) (w:=17745) p40897x0_2 p40897x2_4
private theorem r40897 : Mixed 40897 40898 := rect_one (certify (K:=205) (blocks:=116) (s:=(-353)) (t:=22084) (by decide +kernel) s40897x0_2 p40897x0_4 (by decide +kernel))
private theorem g40897 : Mixed 40898 40903 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s40903x0_1 : Sum (candidate 40903) 1 192 (-1085) := checked (by decide +kernel)
private theorem s40903x1_2 : Sum (candidate 40903) 193 13 698 := checked (by decide +kernel)
private theorem s40903x0_2 : Sum (candidate 40903) 1 205 (-387) := join (a:=1) (n:=192) (m:=13) (z:=(-1085)) (w:=698) s40903x0_1 s40903x1_2
private theorem p40903x0_1 : Sum (page 40903) 0 32 22440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40903x1_2 : Sum (page 40903) 32 32 (-18079) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40903x0_2 : Sum (page 40903) 0 64 4361 := join (a:=0) (n:=32) (m:=32) (z:=22440) (w:=(-18079)) p40903x0_1 p40903x1_2
private theorem p40903x2_3 : Sum (page 40903) 64 32 (-23146) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40903x3_4 : Sum (page 40903) 96 20 40903 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40903x2_4 : Sum (page 40903) 64 52 17757 := join (a:=64) (n:=32) (m:=20) (z:=(-23146)) (w:=40903) p40903x2_3 p40903x3_4
private theorem p40903x0_4 : Sum (page 40903) 0 116 22118 := join (a:=0) (n:=64) (m:=52) (z:=4361) (w:=17757) p40903x0_2 p40903x2_4
private theorem r40903 : Mixed 40903 40904 := rect_one (certify (K:=205) (blocks:=116) (s:=(-387)) (t:=22118) (by decide +kernel) s40903x0_2 p40903x0_4 (by decide +kernel))
private theorem g40903 : Mixed 40904 40927 := from_sparse (skip_interval (n:=23) (w:=0x83204048092e0808808060402809461001808160409808a208) (by decide +kernel))
private theorem s40927x0_1 : Sum (candidate 40927) 1 192 (-1215) := checked (by decide +kernel)
private theorem s40927x1_2 : Sum (candidate 40927) 193 13 729 := checked (by decide +kernel)
private theorem s40927x0_2 : Sum (candidate 40927) 1 205 (-486) := join (a:=1) (n:=192) (m:=13) (z:=(-1215)) (w:=729) s40927x0_1 s40927x1_2
private theorem p40927x0_1 : Sum (page 40927) 0 32 22516 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40927x1_2 : Sum (page 40927) 32 32 (-18121) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40927x0_2 : Sum (page 40927) 0 64 4395 := join (a:=0) (n:=32) (m:=32) (z:=22516) (w:=(-18121)) p40927x0_1 p40927x1_2
private theorem p40927x2_3 : Sum (page 40927) 64 32 (-23135) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40927x3_4 : Sum (page 40927) 96 20 40957 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40927x2_4 : Sum (page 40927) 64 52 17822 := join (a:=64) (n:=32) (m:=20) (z:=(-23135)) (w:=40957) p40927x2_3 p40927x3_4
private theorem p40927x0_4 : Sum (page 40927) 0 116 22217 := join (a:=0) (n:=64) (m:=52) (z:=4395) (w:=17822) p40927x0_2 p40927x2_4
private theorem r40927 : Mixed 40927 40928 := rect_one (certify (K:=205) (blocks:=116) (s:=(-486)) (t:=22217) (by decide +kernel) s40927x0_2 p40927x0_4 (by decide +kernel))
private theorem g40927 : Mixed 40928 40933 := from_sparse (skip_interval (n:=5) (w:=0x4058080620) (by decide +kernel))
private theorem s40933x0_1 : Sum (candidate 40933) 1 192 (-1193) := checked (by decide +kernel)
private theorem s40933x1_2 : Sum (candidate 40933) 193 13 740 := checked (by decide +kernel)
private theorem s40933x0_2 : Sum (candidate 40933) 1 205 (-453) := join (a:=1) (n:=192) (m:=13) (z:=(-1193)) (w:=740) s40933x0_1 s40933x1_2
private theorem p40933x0_1 : Sum (page 40933) 0 32 22499 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40933x1_2 : Sum (page 40933) 32 32 (-18153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40933x0_2 : Sum (page 40933) 0 64 4346 := join (a:=0) (n:=32) (m:=32) (z:=22499) (w:=(-18153)) p40933x0_1 p40933x1_2
private theorem p40933x2_3 : Sum (page 40933) 64 32 (-23138) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40933x3_4 : Sum (page 40933) 96 20 40976 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40933x2_4 : Sum (page 40933) 64 52 17838 := join (a:=64) (n:=32) (m:=20) (z:=(-23138)) (w:=40976) p40933x2_3 p40933x3_4
private theorem p40933x0_4 : Sum (page 40933) 0 116 22184 := join (a:=0) (n:=64) (m:=52) (z:=4346) (w:=17838) p40933x0_2 p40933x2_4
private theorem r40933 : Mixed 40933 40934 := rect_one (certify (K:=205) (blocks:=116) (s:=(-453)) (t:=22184) (by decide +kernel) s40933x0_2 p40933x0_4 (by decide +kernel))
private theorem g40933 : Mixed 40934 40939 := from_sparse (skip_interval (n:=5) (w:=0x2068200602) (by decide +kernel))
private theorem h0_1 : Mixed 40429 40430 := r40429
private theorem h1_2 : Mixed 40430 40433 := g40429
private theorem h2_3 : Mixed 40433 40434 := r40433
private theorem h1_3 : Mixed 40430 40434 := mixed_join (b:=40433) h1_2 h2_3
private theorem h0_3 : Mixed 40429 40434 := mixed_join (b:=40430) h0_1 h1_3
private theorem h3_4 : Mixed 40434 40459 := g40433
private theorem h4_5 : Mixed 40459 40460 := r40459
private theorem h5_6 : Mixed 40460 40471 := g40459
private theorem h4_6 : Mixed 40459 40471 := mixed_join (b:=40460) h4_5 h5_6
private theorem h3_6 : Mixed 40434 40471 := mixed_join (b:=40459) h3_4 h4_6
private theorem h0_6 : Mixed 40429 40471 := mixed_join (b:=40434) h0_3 h3_6
private theorem h6_7 : Mixed 40471 40472 := r40471
private theorem h7_8 : Mixed 40472 40483 := g40471
private theorem h8_9 : Mixed 40483 40484 := r40483
private theorem h7_9 : Mixed 40472 40484 := mixed_join (b:=40483) h7_8 h8_9
private theorem h6_9 : Mixed 40471 40484 := mixed_join (b:=40472) h6_7 h7_9
private theorem h9_10 : Mixed 40484 40487 := g40483
private theorem h10_11 : Mixed 40487 40488 := r40487
private theorem h11_12 : Mixed 40488 40493 := g40487
private theorem h10_12 : Mixed 40487 40493 := mixed_join (b:=40488) h10_11 h11_12
private theorem h9_12 : Mixed 40484 40493 := mixed_join (b:=40487) h9_10 h10_12
private theorem h6_12 : Mixed 40471 40493 := mixed_join (b:=40484) h6_9 h9_12
private theorem h0_12 : Mixed 40429 40493 := mixed_join (b:=40471) h0_6 h6_12
private theorem h12_13 : Mixed 40493 40494 := r40493
private theorem h13_14 : Mixed 40494 40499 := g40493
private theorem h14_15 : Mixed 40499 40500 := r40499
private theorem h13_15 : Mixed 40494 40500 := mixed_join (b:=40499) h13_14 h14_15
private theorem h12_15 : Mixed 40493 40500 := mixed_join (b:=40494) h12_13 h13_15
private theorem h15_16 : Mixed 40500 40507 := g40499
private theorem h16_17 : Mixed 40507 40508 := r40507
private theorem h17_18 : Mixed 40508 40519 := g40507
private theorem h16_18 : Mixed 40507 40519 := mixed_join (b:=40508) h16_17 h17_18
private theorem h15_18 : Mixed 40500 40519 := mixed_join (b:=40507) h15_16 h16_18
private theorem h12_18 : Mixed 40493 40519 := mixed_join (b:=40500) h12_15 h15_18
private theorem h18_19 : Mixed 40519 40520 := r40519
private theorem h19_20 : Mixed 40520 40529 := g40519
private theorem h20_21 : Mixed 40529 40530 := r40529
private theorem h19_21 : Mixed 40520 40530 := mixed_join (b:=40529) h19_20 h20_21
private theorem h18_21 : Mixed 40519 40530 := mixed_join (b:=40520) h18_19 h19_21
private theorem h21_22 : Mixed 40530 40531 := g40529
private theorem h22_23 : Mixed 40531 40532 := r40531
private theorem h23_24 : Mixed 40532 40543 := g40531
private theorem h22_24 : Mixed 40531 40543 := mixed_join (b:=40532) h22_23 h23_24
private theorem h21_24 : Mixed 40530 40543 := mixed_join (b:=40531) h21_22 h22_24
private theorem h18_24 : Mixed 40519 40543 := mixed_join (b:=40530) h18_21 h21_24
private theorem h12_24 : Mixed 40493 40543 := mixed_join (b:=40519) h12_18 h18_24
private theorem h0_24 : Mixed 40429 40543 := mixed_join (b:=40493) h0_12 h12_24
private theorem h24_25 : Mixed 40543 40544 := r40543
private theorem h25_26 : Mixed 40544 40559 := g40543
private theorem h26_27 : Mixed 40559 40560 := r40559
private theorem h25_27 : Mixed 40544 40560 := mixed_join (b:=40559) h25_26 h26_27
private theorem h24_27 : Mixed 40543 40560 := mixed_join (b:=40544) h24_25 h25_27
private theorem h27_28 : Mixed 40560 40577 := g40559
private theorem h28_29 : Mixed 40577 40578 := r40577
private theorem h29_30 : Mixed 40578 40583 := g40577
private theorem h28_30 : Mixed 40577 40583 := mixed_join (b:=40578) h28_29 h29_30
private theorem h27_30 : Mixed 40560 40583 := mixed_join (b:=40577) h27_28 h28_30
private theorem h24_30 : Mixed 40543 40583 := mixed_join (b:=40560) h24_27 h27_30
private theorem h30_31 : Mixed 40583 40584 := r40583
private theorem h31_32 : Mixed 40584 40591 := g40583
private theorem h32_33 : Mixed 40591 40592 := r40591
private theorem h31_33 : Mixed 40584 40592 := mixed_join (b:=40591) h31_32 h32_33
private theorem h30_33 : Mixed 40583 40592 := mixed_join (b:=40584) h30_31 h31_33
private theorem h33_34 : Mixed 40592 40597 := g40591
private theorem h34_35 : Mixed 40597 40598 := r40597
private theorem h35_36 : Mixed 40598 40609 := g40597
private theorem h34_36 : Mixed 40597 40609 := mixed_join (b:=40598) h34_35 h35_36
private theorem h33_36 : Mixed 40592 40609 := mixed_join (b:=40597) h33_34 h34_36
private theorem h30_36 : Mixed 40583 40609 := mixed_join (b:=40592) h30_33 h33_36
private theorem h24_36 : Mixed 40543 40609 := mixed_join (b:=40583) h24_30 h30_36
private theorem h36_37 : Mixed 40609 40610 := r40609
private theorem h37_38 : Mixed 40610 40627 := g40609
private theorem h38_39 : Mixed 40627 40628 := r40627
private theorem h37_39 : Mixed 40610 40628 := mixed_join (b:=40627) h37_38 h38_39
private theorem h36_39 : Mixed 40609 40628 := mixed_join (b:=40610) h36_37 h37_39
private theorem h39_40 : Mixed 40628 40637 := g40627
private theorem h40_41 : Mixed 40637 40638 := r40637
private theorem h41_42 : Mixed 40638 40639 := g40637
private theorem h40_42 : Mixed 40637 40639 := mixed_join (b:=40638) h40_41 h41_42
private theorem h39_42 : Mixed 40628 40639 := mixed_join (b:=40637) h39_40 h40_42
private theorem h36_42 : Mixed 40609 40639 := mixed_join (b:=40628) h36_39 h39_42
private theorem h42_43 : Mixed 40639 40640 := r40639
private theorem h43_44 : Mixed 40640 40693 := g40639
private theorem h44_45 : Mixed 40693 40694 := r40693
private theorem h43_45 : Mixed 40640 40694 := mixed_join (b:=40693) h43_44 h44_45
private theorem h42_45 : Mixed 40639 40694 := mixed_join (b:=40640) h42_43 h43_45
private theorem h45_46 : Mixed 40694 40697 := g40693
private theorem h46_47 : Mixed 40697 40698 := r40697
private theorem h47_48 : Mixed 40698 40699 := g40697
private theorem h46_48 : Mixed 40697 40699 := mixed_join (b:=40698) h46_47 h47_48
private theorem h45_48 : Mixed 40694 40699 := mixed_join (b:=40697) h45_46 h46_48
private theorem h42_48 : Mixed 40639 40699 := mixed_join (b:=40694) h42_45 h45_48
private theorem h36_48 : Mixed 40609 40699 := mixed_join (b:=40639) h36_42 h42_48
private theorem h24_48 : Mixed 40543 40699 := mixed_join (b:=40609) h24_36 h36_48
private theorem h0_48 : Mixed 40429 40699 := mixed_join (b:=40543) h0_24 h24_48
private theorem h48_49 : Mixed 40699 40700 := r40699
private theorem h49_50 : Mixed 40700 40709 := g40699
private theorem h50_51 : Mixed 40709 40710 := r40709
private theorem h49_51 : Mixed 40700 40710 := mixed_join (b:=40709) h49_50 h50_51
private theorem h48_51 : Mixed 40699 40710 := mixed_join (b:=40700) h48_49 h49_51
private theorem h51_52 : Mixed 40710 40739 := g40709
private theorem h52_53 : Mixed 40739 40740 := r40739
private theorem h53_54 : Mixed 40740 40751 := g40739
private theorem h52_54 : Mixed 40739 40751 := mixed_join (b:=40740) h52_53 h53_54
private theorem h51_54 : Mixed 40710 40751 := mixed_join (b:=40739) h51_52 h52_54
private theorem h48_54 : Mixed 40699 40751 := mixed_join (b:=40710) h48_51 h51_54
private theorem h54_55 : Mixed 40751 40752 := r40751
private theorem h55_56 : Mixed 40752 40759 := g40751
private theorem h56_57 : Mixed 40759 40760 := r40759
private theorem h55_57 : Mixed 40752 40760 := mixed_join (b:=40759) h55_56 h56_57
private theorem h54_57 : Mixed 40751 40760 := mixed_join (b:=40752) h54_55 h55_57
private theorem h57_58 : Mixed 40760 40763 := g40759
private theorem h58_59 : Mixed 40763 40764 := r40763
private theorem h59_60 : Mixed 40764 40771 := g40763
private theorem h58_60 : Mixed 40763 40771 := mixed_join (b:=40764) h58_59 h59_60
private theorem h57_60 : Mixed 40760 40771 := mixed_join (b:=40763) h57_58 h58_60
private theorem h54_60 : Mixed 40751 40771 := mixed_join (b:=40760) h54_57 h57_60
private theorem h48_60 : Mixed 40699 40771 := mixed_join (b:=40751) h48_54 h54_60
private theorem h60_61 : Mixed 40771 40772 := r40771
private theorem h61_62 : Mixed 40772 40787 := g40771
private theorem h62_63 : Mixed 40787 40788 := r40787
private theorem h61_63 : Mixed 40772 40788 := mixed_join (b:=40787) h61_62 h62_63
private theorem h60_63 : Mixed 40771 40788 := mixed_join (b:=40772) h60_61 h61_63
private theorem h63_64 : Mixed 40788 40801 := g40787
private theorem h64_65 : Mixed 40801 40802 := r40801
private theorem h65_66 : Mixed 40802 40813 := g40801
private theorem h64_66 : Mixed 40801 40813 := mixed_join (b:=40802) h64_65 h65_66
private theorem h63_66 : Mixed 40788 40813 := mixed_join (b:=40801) h63_64 h64_66
private theorem h60_66 : Mixed 40771 40813 := mixed_join (b:=40788) h60_63 h63_66
private theorem h66_67 : Mixed 40813 40814 := r40813
private theorem h67_68 : Mixed 40814 40819 := g40813
private theorem h68_69 : Mixed 40819 40820 := r40819
private theorem h67_69 : Mixed 40814 40820 := mixed_join (b:=40819) h67_68 h68_69
private theorem h66_69 : Mixed 40813 40820 := mixed_join (b:=40814) h66_67 h67_69
private theorem h69_70 : Mixed 40820 40823 := g40819
private theorem h70_71 : Mixed 40823 40824 := r40823
private theorem h71_72 : Mixed 40824 40829 := g40823
private theorem h70_72 : Mixed 40823 40829 := mixed_join (b:=40824) h70_71 h71_72
private theorem h69_72 : Mixed 40820 40829 := mixed_join (b:=40823) h69_70 h70_72
private theorem h66_72 : Mixed 40813 40829 := mixed_join (b:=40820) h66_69 h69_72
private theorem h60_72 : Mixed 40771 40829 := mixed_join (b:=40813) h60_66 h66_72
private theorem h48_72 : Mixed 40699 40829 := mixed_join (b:=40771) h48_60 h60_72
private theorem h72_73 : Mixed 40829 40830 := r40829
private theorem h73_74 : Mixed 40830 40841 := g40829
private theorem h74_75 : Mixed 40841 40842 := r40841
private theorem h73_75 : Mixed 40830 40842 := mixed_join (b:=40841) h73_74 h74_75
private theorem h72_75 : Mixed 40829 40842 := mixed_join (b:=40830) h72_73 h73_75
private theorem h75_76 : Mixed 40842 40847 := g40841
private theorem h76_77 : Mixed 40847 40848 := r40847
private theorem h77_78 : Mixed 40848 40849 := g40847
private theorem h76_78 : Mixed 40847 40849 := mixed_join (b:=40848) h76_77 h77_78
private theorem h75_78 : Mixed 40842 40849 := mixed_join (b:=40847) h75_76 h76_78
private theorem h72_78 : Mixed 40829 40849 := mixed_join (b:=40842) h72_75 h75_78
private theorem h78_79 : Mixed 40849 40850 := r40849
private theorem h79_80 : Mixed 40850 40853 := g40849
private theorem h80_81 : Mixed 40853 40854 := r40853
private theorem h79_81 : Mixed 40850 40854 := mixed_join (b:=40853) h79_80 h80_81
private theorem h78_81 : Mixed 40849 40854 := mixed_join (b:=40850) h78_79 h79_81
private theorem h81_82 : Mixed 40854 40867 := g40853
private theorem h82_83 : Mixed 40867 40868 := r40867
private theorem h83_84 : Mixed 40868 40879 := g40867
private theorem h82_84 : Mixed 40867 40879 := mixed_join (b:=40868) h82_83 h83_84
private theorem h81_84 : Mixed 40854 40879 := mixed_join (b:=40867) h81_82 h82_84
private theorem h78_84 : Mixed 40849 40879 := mixed_join (b:=40854) h78_81 h81_84
private theorem h72_84 : Mixed 40829 40879 := mixed_join (b:=40849) h72_78 h78_84
private theorem h84_85 : Mixed 40879 40880 := r40879
private theorem h85_86 : Mixed 40880 40883 := g40879
private theorem h86_87 : Mixed 40883 40884 := r40883
private theorem h85_87 : Mixed 40880 40884 := mixed_join (b:=40883) h85_86 h86_87
private theorem h84_87 : Mixed 40879 40884 := mixed_join (b:=40880) h84_85 h85_87
private theorem h87_88 : Mixed 40884 40897 := g40883
private theorem h88_89 : Mixed 40897 40898 := r40897
private theorem h89_90 : Mixed 40898 40903 := g40897
private theorem h88_90 : Mixed 40897 40903 := mixed_join (b:=40898) h88_89 h89_90
private theorem h87_90 : Mixed 40884 40903 := mixed_join (b:=40897) h87_88 h88_90
private theorem h84_90 : Mixed 40879 40903 := mixed_join (b:=40884) h84_87 h87_90
private theorem h90_91 : Mixed 40903 40904 := r40903
private theorem h91_92 : Mixed 40904 40927 := g40903
private theorem h92_93 : Mixed 40927 40928 := r40927
private theorem h91_93 : Mixed 40904 40928 := mixed_join (b:=40927) h91_92 h92_93
private theorem h90_93 : Mixed 40903 40928 := mixed_join (b:=40904) h90_91 h91_93
private theorem h93_94 : Mixed 40928 40933 := g40927
private theorem h94_95 : Mixed 40933 40934 := r40933
private theorem h95_96 : Mixed 40934 40939 := g40933
private theorem h94_96 : Mixed 40933 40939 := mixed_join (b:=40934) h94_95 h95_96
private theorem h93_96 : Mixed 40928 40939 := mixed_join (b:=40933) h93_94 h94_96
private theorem h90_96 : Mixed 40903 40939 := mixed_join (b:=40928) h90_93 h93_96
private theorem h84_96 : Mixed 40879 40939 := mixed_join (b:=40903) h84_90 h90_96
private theorem h72_96 : Mixed 40829 40939 := mixed_join (b:=40879) h72_84 h84_96
private theorem h48_96 : Mixed 40699 40939 := mixed_join (b:=40829) h48_72 h72_96
private theorem h0_96 : Mixed 40429 40939 := mixed_join (b:=40699) h0_48 h48_96
public theorem rows : Mixed 40429 40939 := h0_96
end ButheNumeric.Rect.RectGroup090
