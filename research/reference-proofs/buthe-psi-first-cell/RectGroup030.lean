module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup030
private theorem s11497x0_1 : Sum (candidate 11497) 1 192 (-346) := checked (by decide +kernel)
private theorem s11497x1_2 : Sum (candidate 11497) 193 192 (-923) := checked (by decide +kernel)
private theorem s11497x2_3 : Sum (candidate 11497) 385 3 (-210) := checked (by decide +kernel)
private theorem s11497x1_3 : Sum (candidate 11497) 193 195 (-1133) := join (a:=193) (n:=192) (m:=3) (z:=(-923)) (w:=(-210)) s11497x1_2 s11497x2_3
private theorem s11497x0_3 : Sum (candidate 11497) 1 387 (-1479) := join (a:=1) (n:=192) (m:=195) (z:=(-346)) (w:=(-1133)) s11497x0_1 s11497x1_3
private theorem p11497x0_1 : Sum (page 11497) 0 32 80091 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11497x1_2 : Sum (page 11497) 32 32 (-64500) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11497x2_3 : Sum (page 11497) 64 32 (-82492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11497x1_3 : Sum (page 11497) 32 64 (-146992) := join (a:=32) (n:=32) (m:=32) (z:=(-64500)) (w:=(-82492)) p11497x1_2 p11497x2_3
private theorem p11497x0_3 : Sum (page 11497) 0 96 (-66901) := join (a:=0) (n:=32) (m:=64) (z:=80091) (w:=(-146992)) p11497x0_1 p11497x1_3
private theorem p11497x3_4 : Sum (page 11497) 96 32 58510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11497x4_5 : Sum (page 11497) 128 32 8625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11497x3_5 : Sum (page 11497) 96 64 67135 := join (a:=96) (n:=32) (m:=32) (z:=58510) (w:=8625) p11497x3_4 p11497x4_5
private theorem p11497x5_6 : Sum (page 11497) 160 32 2824 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11497x6_7 : Sum (page 11497) 192 27 (-33312) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11497x5_7 : Sum (page 11497) 160 59 (-30488) := join (a:=160) (n:=32) (m:=27) (z:=2824) (w:=(-33312)) p11497x5_6 p11497x6_7
private theorem p11497x3_7 : Sum (page 11497) 96 123 36647 := join (a:=96) (n:=64) (m:=59) (z:=67135) (w:=(-30488)) p11497x3_5 p11497x5_7
private theorem p11497x0_7 : Sum (page 11497) 0 219 (-30254) := join (a:=0) (n:=96) (m:=123) (z:=(-66901)) (w:=36647) p11497x0_3 p11497x3_7
private theorem r11497 : Mixed 11497 11498 := rect_one (certify (K:=387) (blocks:=219) (s:=(-1479)) (t:=(-30254)) (by decide +kernel) s11497x0_3 p11497x0_7 (by decide +kernel))
private theorem g11497 : Mixed 11498 11503 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s11503x0_1 : Sum (candidate 11503) 1 192 (-390) := checked (by decide +kernel)
private theorem s11503x1_2 : Sum (candidate 11503) 193 192 (-939) := checked (by decide +kernel)
private theorem s11503x2_3 : Sum (candidate 11503) 385 3 (-211) := checked (by decide +kernel)
private theorem s11503x1_3 : Sum (candidate 11503) 193 195 (-1150) := join (a:=193) (n:=192) (m:=3) (z:=(-939)) (w:=(-211)) s11503x1_2 s11503x2_3
private theorem s11503x0_3 : Sum (candidate 11503) 1 387 (-1540) := join (a:=1) (n:=192) (m:=195) (z:=(-390)) (w:=(-1150)) s11503x0_1 s11503x1_3
private theorem p11503x0_1 : Sum (page 11503) 0 32 80135 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11503x1_2 : Sum (page 11503) 32 32 (-64480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11503x2_3 : Sum (page 11503) 64 32 (-82480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11503x1_3 : Sum (page 11503) 32 64 (-146960) := join (a:=32) (n:=32) (m:=32) (z:=(-64480)) (w:=(-82480)) p11503x1_2 p11503x2_3
private theorem p11503x0_3 : Sum (page 11503) 0 96 (-66825) := join (a:=0) (n:=32) (m:=64) (z:=80135) (w:=(-146960)) p11503x0_1 p11503x1_3
private theorem p11503x3_4 : Sum (page 11503) 96 32 58432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11503x4_5 : Sum (page 11503) 128 32 8671 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11503x3_5 : Sum (page 11503) 96 64 67103 := join (a:=96) (n:=32) (m:=32) (z:=58432) (w:=8671) p11503x3_4 p11503x4_5
private theorem p11503x5_6 : Sum (page 11503) 160 32 2818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11503x6_7 : Sum (page 11503) 192 27 (-33289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11503x5_7 : Sum (page 11503) 160 59 (-30471) := join (a:=160) (n:=32) (m:=27) (z:=2818) (w:=(-33289)) p11503x5_6 p11503x6_7
private theorem p11503x3_7 : Sum (page 11503) 96 123 36632 := join (a:=96) (n:=64) (m:=59) (z:=67103) (w:=(-30471)) p11503x3_5 p11503x5_7
private theorem p11503x0_7 : Sum (page 11503) 0 219 (-30193) := join (a:=0) (n:=96) (m:=123) (z:=(-66825)) (w:=36632) p11503x0_3 p11503x3_7
private theorem r11503 : Mixed 11503 11504 := rect_one (certify (K:=387) (blocks:=219) (s:=(-1540)) (t:=(-30193)) (by decide +kernel) s11503x0_3 p11503x0_7 (by decide +kernel))
private theorem g11503 : Mixed 11504 11519 := from_sparse (skip_interval (n:=15) (w:=0x80604028083a08048082204128080610) (by decide +kernel))
private theorem s11519x0_1 : Sum (candidate 11519) 1 192 (-375) := checked (by decide +kernel)
private theorem s11519x1_2 : Sum (candidate 11519) 193 192 (-994) := checked (by decide +kernel)
private theorem s11519x2_3 : Sum (candidate 11519) 385 3 (-225) := checked (by decide +kernel)
private theorem s11519x1_3 : Sum (candidate 11519) 193 195 (-1219) := join (a:=193) (n:=192) (m:=3) (z:=(-994)) (w:=(-225)) s11519x1_2 s11519x2_3
private theorem s11519x0_3 : Sum (candidate 11519) 1 387 (-1594) := join (a:=1) (n:=192) (m:=195) (z:=(-375)) (w:=(-1219)) s11519x0_1 s11519x1_3
private theorem p11519x0_1 : Sum (page 11519) 0 32 79951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11519x1_2 : Sum (page 11519) 32 32 (-64389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11519x2_3 : Sum (page 11519) 64 32 (-82269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11519x1_3 : Sum (page 11519) 32 64 (-146658) := join (a:=32) (n:=32) (m:=32) (z:=(-64389)) (w:=(-82269)) p11519x1_2 p11519x2_3
private theorem p11519x0_3 : Sum (page 11519) 0 96 (-66707) := join (a:=0) (n:=32) (m:=64) (z:=79951) (w:=(-146658)) p11519x0_1 p11519x1_3
private theorem p11519x3_4 : Sum (page 11519) 96 32 58306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11519x4_5 : Sum (page 11519) 128 32 8663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11519x3_5 : Sum (page 11519) 96 64 66969 := join (a:=96) (n:=32) (m:=32) (z:=58306) (w:=8663) p11519x3_4 p11519x4_5
private theorem p11519x5_6 : Sum (page 11519) 160 32 2833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11519x6_7 : Sum (page 11519) 192 27 (-33234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11519x5_7 : Sum (page 11519) 160 59 (-30401) := join (a:=160) (n:=32) (m:=27) (z:=2833) (w:=(-33234)) p11519x5_6 p11519x6_7
private theorem p11519x3_7 : Sum (page 11519) 96 123 36568 := join (a:=96) (n:=64) (m:=59) (z:=66969) (w:=(-30401)) p11519x3_5 p11519x5_7
private theorem p11519x0_7 : Sum (page 11519) 0 219 (-30139) := join (a:=0) (n:=96) (m:=123) (z:=(-66707)) (w:=36568) p11519x0_3 p11519x3_7
private theorem r11519 : Mixed 11519 11520 := rect_one (certify (K:=387) (blocks:=219) (s:=(-1594)) (t:=(-30139)) (by decide +kernel) s11519x0_3 p11519x0_7 (by decide +kernel))
private theorem g11519 : Mixed 11520 11527 := from_sparse (skip_interval (n:=7) (w:=0x8320401808522d) (by decide +kernel))
private theorem s11527x0_1 : Sum (candidate 11527) 1 192 (-327) := checked (by decide +kernel)
private theorem s11527x1_2 : Sum (candidate 11527) 193 192 (-1147) := checked (by decide +kernel)
private theorem s11527x2_3 : Sum (candidate 11527) 385 2 (-124) := checked (by decide +kernel)
private theorem s11527x1_3 : Sum (candidate 11527) 193 194 (-1271) := join (a:=193) (n:=192) (m:=2) (z:=(-1147)) (w:=(-124)) s11527x1_2 s11527x2_3
private theorem s11527x0_3 : Sum (candidate 11527) 1 386 (-1598) := join (a:=1) (n:=192) (m:=194) (z:=(-327)) (w:=(-1271)) s11527x0_1 s11527x1_3
private theorem p11527x0_1 : Sum (page 11527) 0 32 79877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11527x1_2 : Sum (page 11527) 32 32 (-64368) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11527x2_3 : Sum (page 11527) 64 32 (-82234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11527x1_3 : Sum (page 11527) 32 64 (-146602) := join (a:=32) (n:=32) (m:=32) (z:=(-64368)) (w:=(-82234)) p11527x1_2 p11527x2_3
private theorem p11527x0_3 : Sum (page 11527) 0 96 (-66725) := join (a:=0) (n:=32) (m:=64) (z:=79877) (w:=(-146602)) p11527x0_1 p11527x1_3
private theorem p11527x3_4 : Sum (page 11527) 96 32 58373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11527x4_5 : Sum (page 11527) 128 32 8691 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11527x3_5 : Sum (page 11527) 96 64 67064 := join (a:=96) (n:=32) (m:=32) (z:=58373) (w:=8691) p11527x3_4 p11527x4_5
private theorem p11527x5_6 : Sum (page 11527) 160 32 2791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11527x6_7 : Sum (page 11527) 192 27 (-33183) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11527x5_7 : Sum (page 11527) 160 59 (-30392) := join (a:=160) (n:=32) (m:=27) (z:=2791) (w:=(-33183)) p11527x5_6 p11527x6_7
private theorem p11527x3_7 : Sum (page 11527) 96 123 36672 := join (a:=96) (n:=64) (m:=59) (z:=67064) (w:=(-30392)) p11527x3_5 p11527x5_7
private theorem p11527x0_7 : Sum (page 11527) 0 219 (-30053) := join (a:=0) (n:=96) (m:=123) (z:=(-66725)) (w:=36672) p11527x0_3 p11527x3_7
private theorem r11527 : Mixed 11527 11528 := rect_one (certify (K:=386) (blocks:=219) (s:=(-1598)) (t:=(-30053)) (by decide +kernel) s11527x0_3 p11527x0_7 (by decide +kernel))
private theorem g11527 : Mixed 11528 11549 := from_sparse (skip_interval (n:=21) (w:=0x4048080a0803808060405808a610018082604068083608) (by decide +kernel))
private theorem s11549x0_1 : Sum (candidate 11549) 1 192 (-309) := checked (by decide +kernel)
private theorem s11549x1_2 : Sum (candidate 11549) 193 192 (-1029) := checked (by decide +kernel)
private theorem s11549x2_3 : Sum (candidate 11549) 385 2 (-141) := checked (by decide +kernel)
private theorem s11549x1_3 : Sum (candidate 11549) 193 194 (-1170) := join (a:=193) (n:=192) (m:=2) (z:=(-1029)) (w:=(-141)) s11549x1_2 s11549x2_3
private theorem s11549x0_3 : Sum (candidate 11549) 1 386 (-1479) := join (a:=1) (n:=192) (m:=194) (z:=(-309)) (w:=(-1170)) s11549x0_1 s11549x1_3
private theorem p11549x0_1 : Sum (page 11549) 0 32 79771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11549x1_2 : Sum (page 11549) 32 32 (-64268) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11549x2_3 : Sum (page 11549) 64 32 (-82170) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11549x1_3 : Sum (page 11549) 32 64 (-146438) := join (a:=32) (n:=32) (m:=32) (z:=(-64268)) (w:=(-82170)) p11549x1_2 p11549x2_3
private theorem p11549x0_3 : Sum (page 11549) 0 96 (-66667) := join (a:=0) (n:=32) (m:=64) (z:=79771) (w:=(-146438)) p11549x0_1 p11549x1_3
private theorem p11549x3_4 : Sum (page 11549) 96 32 58214 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11549x4_5 : Sum (page 11549) 128 32 8676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11549x3_5 : Sum (page 11549) 96 64 66890 := join (a:=96) (n:=32) (m:=32) (z:=58214) (w:=8676) p11549x3_4 p11549x4_5
private theorem p11549x5_6 : Sum (page 11549) 160 32 2793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11549x6_7 : Sum (page 11549) 192 27 (-33188) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11549x5_7 : Sum (page 11549) 160 59 (-30395) := join (a:=160) (n:=32) (m:=27) (z:=2793) (w:=(-33188)) p11549x5_6 p11549x6_7
private theorem p11549x3_7 : Sum (page 11549) 96 123 36495 := join (a:=96) (n:=64) (m:=59) (z:=66890) (w:=(-30395)) p11549x3_5 p11549x5_7
private theorem p11549x0_7 : Sum (page 11549) 0 219 (-30172) := join (a:=0) (n:=96) (m:=123) (z:=(-66667)) (w:=36495) p11549x0_3 p11549x3_7
private theorem r11549 : Mixed 11549 11550 := rect_one (certify (K:=386) (blocks:=219) (s:=(-1479)) (t:=(-30172)) (by decide +kernel) s11549x0_3 p11549x0_7 (by decide +kernel))
private theorem g11549 : Mixed 11550 11551 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s11551x0_1 : Sum (candidate 11551) 1 192 (-441) := checked (by decide +kernel)
private theorem s11551x1_2 : Sum (candidate 11551) 193 192 (-1012) := checked (by decide +kernel)
private theorem s11551x2_3 : Sum (candidate 11551) 385 2 (-136) := checked (by decide +kernel)
private theorem s11551x1_3 : Sum (candidate 11551) 193 194 (-1148) := join (a:=193) (n:=192) (m:=2) (z:=(-1012)) (w:=(-136)) s11551x1_2 s11551x2_3
private theorem s11551x0_3 : Sum (candidate 11551) 1 386 (-1589) := join (a:=1) (n:=192) (m:=194) (z:=(-441)) (w:=(-1148)) s11551x0_1 s11551x1_3
private theorem p11551x0_1 : Sum (page 11551) 0 32 79768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11551x1_2 : Sum (page 11551) 32 32 (-64224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11551x2_3 : Sum (page 11551) 64 32 (-81996) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11551x1_3 : Sum (page 11551) 32 64 (-146220) := join (a:=32) (n:=32) (m:=32) (z:=(-64224)) (w:=(-81996)) p11551x1_2 p11551x2_3
private theorem p11551x0_3 : Sum (page 11551) 0 96 (-66452) := join (a:=0) (n:=32) (m:=64) (z:=79768) (w:=(-146220)) p11551x0_1 p11551x1_3
private theorem p11551x3_4 : Sum (page 11551) 96 32 58138 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11551x4_5 : Sum (page 11551) 128 32 8641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11551x3_5 : Sum (page 11551) 96 64 66779 := join (a:=96) (n:=32) (m:=32) (z:=58138) (w:=8641) p11551x3_4 p11551x4_5
private theorem p11551x5_6 : Sum (page 11551) 160 32 2761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11551x6_7 : Sum (page 11551) 192 27 (-33150) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11551x5_7 : Sum (page 11551) 160 59 (-30389) := join (a:=160) (n:=32) (m:=27) (z:=2761) (w:=(-33150)) p11551x5_6 p11551x6_7
private theorem p11551x3_7 : Sum (page 11551) 96 123 36390 := join (a:=96) (n:=64) (m:=59) (z:=66779) (w:=(-30389)) p11551x3_5 p11551x5_7
private theorem p11551x0_7 : Sum (page 11551) 0 219 (-30062) := join (a:=0) (n:=96) (m:=123) (z:=(-66452)) (w:=36390) p11551x0_3 p11551x3_7
private theorem r11551 : Mixed 11551 11552 := rect_one (certify (K:=386) (blocks:=219) (s:=(-1589)) (t:=(-30062)) (by decide +kernel) s11551x0_3 p11551x0_7 (by decide +kernel))
private theorem g11551 : Mixed 11552 11579 := from_sparse (skip_interval (n:=27) (w:=0x806080c8088e04018082e101580812040f8081608018080e04028080620) (by decide +kernel))
private theorem s11579x0_1 : Sum (candidate 11579) 1 192 (-295) := checked (by decide +kernel)
private theorem s11579x1_2 : Sum (candidate 11579) 193 192 (-1096) := checked (by decide +kernel)
private theorem s11579x2_3 : Sum (candidate 11579) 385 2 (-162) := checked (by decide +kernel)
private theorem s11579x1_3 : Sum (candidate 11579) 193 194 (-1258) := join (a:=193) (n:=192) (m:=2) (z:=(-1096)) (w:=(-162)) s11579x1_2 s11579x2_3
private theorem s11579x0_3 : Sum (candidate 11579) 1 386 (-1553) := join (a:=1) (n:=192) (m:=194) (z:=(-295)) (w:=(-1258)) s11579x0_1 s11579x1_3
private theorem p11579x0_1 : Sum (page 11579) 0 32 79556 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11579x1_2 : Sum (page 11579) 32 32 (-64119) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11579x2_3 : Sum (page 11579) 64 32 (-81882) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11579x1_3 : Sum (page 11579) 32 64 (-146001) := join (a:=32) (n:=32) (m:=32) (z:=(-64119)) (w:=(-81882)) p11579x1_2 p11579x2_3
private theorem p11579x0_3 : Sum (page 11579) 0 96 (-66445) := join (a:=0) (n:=32) (m:=64) (z:=79556) (w:=(-146001)) p11579x0_1 p11579x1_3
private theorem p11579x3_4 : Sum (page 11579) 96 32 58082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11579x4_5 : Sum (page 11579) 128 32 8553 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11579x3_5 : Sum (page 11579) 96 64 66635 := join (a:=96) (n:=32) (m:=32) (z:=58082) (w:=8553) p11579x3_4 p11579x4_5
private theorem p11579x5_6 : Sum (page 11579) 160 32 2801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11579x6_7 : Sum (page 11579) 192 26 (-34633) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11579x5_7 : Sum (page 11579) 160 58 (-31832) := join (a:=160) (n:=32) (m:=26) (z:=2801) (w:=(-34633)) p11579x5_6 p11579x6_7
private theorem p11579x3_7 : Sum (page 11579) 96 122 34803 := join (a:=96) (n:=64) (m:=58) (z:=66635) (w:=(-31832)) p11579x3_5 p11579x5_7
private theorem p11579x0_7 : Sum (page 11579) 0 218 (-31642) := join (a:=0) (n:=96) (m:=122) (z:=(-66445)) (w:=34803) p11579x0_3 p11579x3_7
private theorem r11579 : Mixed 11579 11580 := rect_one (certify (K:=386) (blocks:=218) (s:=(-1553)) (t:=(-31642)) (by decide +kernel) s11579x0_3 p11579x0_7 (by decide +kernel))
private theorem g11579 : Mixed 11580 11587 := from_sparse (skip_interval (n:=7) (w:=0x80a40288084a04) (by decide +kernel))
private theorem s11587x0_1 : Sum (candidate 11587) 1 192 (-417) := checked (by decide +kernel)
private theorem s11587x1_2 : Sum (candidate 11587) 193 192 (-1140) := checked (by decide +kernel)
private theorem s11587x2_3 : Sum (candidate 11587) 385 2 (-156) := checked (by decide +kernel)
private theorem s11587x1_3 : Sum (candidate 11587) 193 194 (-1296) := join (a:=193) (n:=192) (m:=2) (z:=(-1140)) (w:=(-156)) s11587x1_2 s11587x2_3
private theorem s11587x0_3 : Sum (candidate 11587) 1 386 (-1713) := join (a:=1) (n:=192) (m:=194) (z:=(-417)) (w:=(-1296)) s11587x0_1 s11587x1_3
private theorem p11587x0_1 : Sum (page 11587) 0 32 79490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11587x1_2 : Sum (page 11587) 32 32 (-64074) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11587x2_3 : Sum (page 11587) 64 32 (-81809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11587x1_3 : Sum (page 11587) 32 64 (-145883) := join (a:=32) (n:=32) (m:=32) (z:=(-64074)) (w:=(-81809)) p11587x1_2 p11587x2_3
private theorem p11587x0_3 : Sum (page 11587) 0 96 (-66393) := join (a:=0) (n:=32) (m:=64) (z:=79490) (w:=(-145883)) p11587x0_1 p11587x1_3
private theorem p11587x3_4 : Sum (page 11587) 96 32 58028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11587x4_5 : Sum (page 11587) 128 32 8596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11587x3_5 : Sum (page 11587) 96 64 66624 := join (a:=96) (n:=32) (m:=32) (z:=58028) (w:=8596) p11587x3_4 p11587x4_5
private theorem p11587x5_6 : Sum (page 11587) 160 32 2837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11587x6_7 : Sum (page 11587) 192 26 (-34550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11587x5_7 : Sum (page 11587) 160 58 (-31713) := join (a:=160) (n:=32) (m:=26) (z:=2837) (w:=(-34550)) p11587x5_6 p11587x6_7
private theorem p11587x3_7 : Sum (page 11587) 96 122 34911 := join (a:=96) (n:=64) (m:=58) (z:=66624) (w:=(-31713)) p11587x3_5 p11587x5_7
private theorem p11587x0_7 : Sum (page 11587) 0 218 (-31482) := join (a:=0) (n:=96) (m:=122) (z:=(-66393)) (w:=34911) p11587x0_3 p11587x3_7
private theorem r11587 : Mixed 11587 11588 := rect_one (certify (K:=386) (blocks:=218) (s:=(-1713)) (t:=(-31482)) (by decide +kernel) s11587x0_3 p11587x0_7 (by decide +kernel))
private theorem g11587 : Mixed 11588 11593 := from_sparse (skip_interval (n:=5) (w:=0x8218080604) (by decide +kernel))
private theorem s11593x0_1 : Sum (candidate 11593) 1 192 (-358) := checked (by decide +kernel)
private theorem s11593x1_2 : Sum (candidate 11593) 193 192 (-1201) := checked (by decide +kernel)
private theorem s11593x2_3 : Sum (candidate 11593) 385 2 (-168) := checked (by decide +kernel)
private theorem s11593x1_3 : Sum (candidate 11593) 193 194 (-1369) := join (a:=193) (n:=192) (m:=2) (z:=(-1201)) (w:=(-168)) s11593x1_2 s11593x2_3
private theorem s11593x0_3 : Sum (candidate 11593) 1 386 (-1727) := join (a:=1) (n:=192) (m:=194) (z:=(-358)) (w:=(-1369)) s11593x0_1 s11593x1_3
private theorem p11593x0_1 : Sum (page 11593) 0 32 79447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11593x1_2 : Sum (page 11593) 32 32 (-64047) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11593x2_3 : Sum (page 11593) 64 32 (-81768) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11593x1_3 : Sum (page 11593) 32 64 (-145815) := join (a:=32) (n:=32) (m:=32) (z:=(-64047)) (w:=(-81768)) p11593x1_2 p11593x2_3
private theorem p11593x0_3 : Sum (page 11593) 0 96 (-66368) := join (a:=0) (n:=32) (m:=64) (z:=79447) (w:=(-145815)) p11593x0_1 p11593x1_3
private theorem p11593x3_4 : Sum (page 11593) 96 32 58017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11593x4_5 : Sum (page 11593) 128 32 8641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11593x3_5 : Sum (page 11593) 96 64 66658 := join (a:=96) (n:=32) (m:=32) (z:=58017) (w:=8641) p11593x3_4 p11593x4_5
private theorem p11593x5_6 : Sum (page 11593) 160 32 2794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11593x6_7 : Sum (page 11593) 192 26 (-34552) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11593x5_7 : Sum (page 11593) 160 58 (-31758) := join (a:=160) (n:=32) (m:=26) (z:=2794) (w:=(-34552)) p11593x5_6 p11593x6_7
private theorem p11593x3_7 : Sum (page 11593) 96 122 34900 := join (a:=96) (n:=64) (m:=58) (z:=66658) (w:=(-31758)) p11593x3_5 p11593x5_7
private theorem p11593x0_7 : Sum (page 11593) 0 218 (-31468) := join (a:=0) (n:=96) (m:=122) (z:=(-66368)) (w:=34900) p11593x0_3 p11593x3_7
private theorem r11593 : Mixed 11593 11594 := rect_one (certify (K:=386) (blocks:=218) (s:=(-1727)) (t:=(-31468)) (by decide +kernel) s11593x0_3 p11593x0_7 (by decide +kernel))
private theorem g11593 : Mixed 11594 11597 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s11597x0_1 : Sum (candidate 11597) 1 192 (-343) := checked (by decide +kernel)
private theorem s11597x1_2 : Sum (candidate 11597) 193 192 (-1176) := checked (by decide +kernel)
private theorem s11597x2_3 : Sum (candidate 11597) 385 2 (-171) := checked (by decide +kernel)
private theorem s11597x1_3 : Sum (candidate 11597) 193 194 (-1347) := join (a:=193) (n:=192) (m:=2) (z:=(-1176)) (w:=(-171)) s11597x1_2 s11597x2_3
private theorem s11597x0_3 : Sum (candidate 11597) 1 386 (-1690) := join (a:=1) (n:=192) (m:=194) (z:=(-343)) (w:=(-1347)) s11597x0_1 s11597x1_3
private theorem p11597x0_1 : Sum (page 11597) 0 32 79409 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11597x1_2 : Sum (page 11597) 32 32 (-63962) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11597x2_3 : Sum (page 11597) 64 32 (-81727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11597x1_3 : Sum (page 11597) 32 64 (-145689) := join (a:=32) (n:=32) (m:=32) (z:=(-63962)) (w:=(-81727)) p11597x1_2 p11597x2_3
private theorem p11597x0_3 : Sum (page 11597) 0 96 (-66280) := join (a:=0) (n:=32) (m:=64) (z:=79409) (w:=(-145689)) p11597x0_1 p11597x1_3
private theorem p11597x3_4 : Sum (page 11597) 96 32 57976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11597x4_5 : Sum (page 11597) 128 32 8551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11597x3_5 : Sum (page 11597) 96 64 66527 := join (a:=96) (n:=32) (m:=32) (z:=57976) (w:=8551) p11597x3_4 p11597x4_5
private theorem p11597x5_6 : Sum (page 11597) 160 32 2783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11597x6_7 : Sum (page 11597) 192 26 (-34535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11597x5_7 : Sum (page 11597) 160 58 (-31752) := join (a:=160) (n:=32) (m:=26) (z:=2783) (w:=(-34535)) p11597x5_6 p11597x6_7
private theorem p11597x3_7 : Sum (page 11597) 96 122 34775 := join (a:=96) (n:=64) (m:=58) (z:=66527) (w:=(-31752)) p11597x3_5 p11597x5_7
private theorem p11597x0_7 : Sum (page 11597) 0 218 (-31505) := join (a:=0) (n:=96) (m:=122) (z:=(-66280)) (w:=34775) p11597x0_3 p11597x3_7
private theorem r11597 : Mixed 11597 11598 := rect_one (certify (K:=386) (blocks:=218) (s:=(-1690)) (t:=(-31505)) (by decide +kernel) s11597x0_3 p11597x0_7 (by decide +kernel))
private theorem g11597 : Mixed 11598 11617 := from_sparse (skip_interval (n:=19) (w:=0x800a02018102202068200602028105202048400e02) (by decide +kernel))
private theorem s11617x0_1 : Sum (candidate 11617) 1 192 (-244) := checked (by decide +kernel)
private theorem s11617x1_2 : Sum (candidate 11617) 193 192 (-1404) := checked (by decide +kernel)
private theorem s11617x2_3 : Sum (candidate 11617) 385 1 (-81) := checked (by decide +kernel)
private theorem s11617x1_3 : Sum (candidate 11617) 193 193 (-1485) := join (a:=193) (n:=192) (m:=1) (z:=(-1404)) (w:=(-81)) s11617x1_2 s11617x2_3
private theorem s11617x0_3 : Sum (candidate 11617) 1 385 (-1729) := join (a:=1) (n:=192) (m:=193) (z:=(-244)) (w:=(-1485)) s11617x0_1 s11617x1_3
private theorem p11617x0_1 : Sum (page 11617) 0 32 79287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11617x1_2 : Sum (page 11617) 32 32 (-63841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11617x2_3 : Sum (page 11617) 64 32 (-81668) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11617x1_3 : Sum (page 11617) 32 64 (-145509) := join (a:=32) (n:=32) (m:=32) (z:=(-63841)) (w:=(-81668)) p11617x1_2 p11617x2_3
private theorem p11617x0_3 : Sum (page 11617) 0 96 (-66222) := join (a:=0) (n:=32) (m:=64) (z:=79287) (w:=(-145509)) p11617x0_1 p11617x1_3
private theorem p11617x3_4 : Sum (page 11617) 96 32 57896 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11617x4_5 : Sum (page 11617) 128 32 8596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11617x3_5 : Sum (page 11617) 96 64 66492 := join (a:=96) (n:=32) (m:=32) (z:=57896) (w:=8596) p11617x3_4 p11617x4_5
private theorem p11617x5_6 : Sum (page 11617) 160 32 2805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11617x6_7 : Sum (page 11617) 192 26 (-34455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11617x5_7 : Sum (page 11617) 160 58 (-31650) := join (a:=160) (n:=32) (m:=26) (z:=2805) (w:=(-34455)) p11617x5_6 p11617x6_7
private theorem p11617x3_7 : Sum (page 11617) 96 122 34842 := join (a:=96) (n:=64) (m:=58) (z:=66492) (w:=(-31650)) p11617x3_5 p11617x5_7
private theorem p11617x0_7 : Sum (page 11617) 0 218 (-31380) := join (a:=0) (n:=96) (m:=122) (z:=(-66222)) (w:=34842) p11617x0_3 p11617x3_7
private theorem r11617 : Mixed 11617 11618 := rect_one (certify (K:=385) (blocks:=218) (s:=(-1729)) (t:=(-31380)) (by decide +kernel) s11617x0_3 p11617x0_7 (by decide +kernel))
private theorem g11617 : Mixed 11618 11621 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s11621x0_1 : Sum (candidate 11621) 1 192 (-244) := checked (by decide +kernel)
private theorem s11621x1_2 : Sum (candidate 11621) 193 192 (-1318) := checked (by decide +kernel)
private theorem s11621x2_3 : Sum (candidate 11621) 385 1 (-86) := checked (by decide +kernel)
private theorem s11621x1_3 : Sum (candidate 11621) 193 193 (-1404) := join (a:=193) (n:=192) (m:=1) (z:=(-1318)) (w:=(-86)) s11621x1_2 s11621x2_3
private theorem s11621x0_3 : Sum (candidate 11621) 1 385 (-1648) := join (a:=1) (n:=192) (m:=193) (z:=(-244)) (w:=(-1404)) s11621x0_1 s11621x1_3
private theorem p11621x0_1 : Sum (page 11621) 0 32 79228 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11621x1_2 : Sum (page 11621) 32 32 (-63846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11621x2_3 : Sum (page 11621) 64 32 (-81612) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11621x1_3 : Sum (page 11621) 32 64 (-145458) := join (a:=32) (n:=32) (m:=32) (z:=(-63846)) (w:=(-81612)) p11621x1_2 p11621x2_3
private theorem p11621x0_3 : Sum (page 11621) 0 96 (-66230) := join (a:=0) (n:=32) (m:=64) (z:=79228) (w:=(-145458)) p11621x0_1 p11621x1_3
private theorem p11621x3_4 : Sum (page 11621) 96 32 57874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11621x4_5 : Sum (page 11621) 128 32 8574 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11621x3_5 : Sum (page 11621) 96 64 66448 := join (a:=96) (n:=32) (m:=32) (z:=57874) (w:=8574) p11621x3_4 p11621x4_5
private theorem p11621x5_6 : Sum (page 11621) 160 32 2816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11621x6_7 : Sum (page 11621) 192 26 (-34495) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11621x5_7 : Sum (page 11621) 160 58 (-31679) := join (a:=160) (n:=32) (m:=26) (z:=2816) (w:=(-34495)) p11621x5_6 p11621x6_7
private theorem p11621x3_7 : Sum (page 11621) 96 122 34769 := join (a:=96) (n:=64) (m:=58) (z:=66448) (w:=(-31679)) p11621x3_5 p11621x5_7
private theorem p11621x0_7 : Sum (page 11621) 0 218 (-31461) := join (a:=0) (n:=96) (m:=122) (z:=(-66230)) (w:=34769) p11621x0_3 p11621x3_7
private theorem r11621 : Mixed 11621 11622 := rect_one (certify (K:=385) (blocks:=218) (s:=(-1648)) (t:=(-31461)) (by decide +kernel) s11621x0_3 p11621x0_7 (by decide +kernel))
private theorem g11621 : Mixed 11622 11633 := from_sparse (skip_interval (n:=11) (w:=0x4006020e8100e02018207602) (by decide +kernel))
private theorem s11633x0_1 : Sum (candidate 11633) 1 192 (-218) := checked (by decide +kernel)
private theorem s11633x1_2 : Sum (candidate 11633) 193 192 (-1477) := checked (by decide +kernel)
private theorem s11633x2_3 : Sum (candidate 11633) 385 1 (-82) := checked (by decide +kernel)
private theorem s11633x1_3 : Sum (candidate 11633) 193 193 (-1559) := join (a:=193) (n:=192) (m:=1) (z:=(-1477)) (w:=(-82)) s11633x1_2 s11633x2_3
private theorem s11633x0_3 : Sum (candidate 11633) 1 385 (-1777) := join (a:=1) (n:=192) (m:=193) (z:=(-218)) (w:=(-1559)) s11633x0_1 s11633x1_3
private theorem p11633x0_1 : Sum (page 11633) 0 32 79179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11633x1_2 : Sum (page 11633) 32 32 (-63788) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11633x2_3 : Sum (page 11633) 64 32 (-81505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11633x1_3 : Sum (page 11633) 32 64 (-145293) := join (a:=32) (n:=32) (m:=32) (z:=(-63788)) (w:=(-81505)) p11633x1_2 p11633x2_3
private theorem p11633x0_3 : Sum (page 11633) 0 96 (-66114) := join (a:=0) (n:=32) (m:=64) (z:=79179) (w:=(-145293)) p11633x0_1 p11633x1_3
private theorem p11633x3_4 : Sum (page 11633) 96 32 57829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11633x4_5 : Sum (page 11633) 128 32 8594 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11633x3_5 : Sum (page 11633) 96 64 66423 := join (a:=96) (n:=32) (m:=32) (z:=57829) (w:=8594) p11633x3_4 p11633x4_5
private theorem p11633x5_6 : Sum (page 11633) 160 32 2827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11633x6_7 : Sum (page 11633) 192 26 (-34468) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11633x5_7 : Sum (page 11633) 160 58 (-31641) := join (a:=160) (n:=32) (m:=26) (z:=2827) (w:=(-34468)) p11633x5_6 p11633x6_7
private theorem p11633x3_7 : Sum (page 11633) 96 122 34782 := join (a:=96) (n:=64) (m:=58) (z:=66423) (w:=(-31641)) p11633x3_5 p11633x5_7
private theorem p11633x0_7 : Sum (page 11633) 0 218 (-31332) := join (a:=0) (n:=96) (m:=122) (z:=(-66114)) (w:=34782) p11633x0_3 p11633x3_7
private theorem r11633 : Mixed 11633 11634 := rect_one (certify (K:=385) (blocks:=218) (s:=(-1777)) (t:=(-31332)) (by decide +kernel) s11633x0_3 p11633x0_7 (by decide +kernel))
private theorem g11633 : Mixed 11634 11657 := from_sparse (skip_interval (n:=23) (w:=0x201202158107a020196c260202810060203820ce020d8100a02) (by decide +kernel))
private theorem s11657x0_1 : Sum (candidate 11657) 1 192 (-307) := checked (by decide +kernel)
private theorem s11657x1_2 : Sum (candidate 11657) 193 192 (-1462) := checked (by decide +kernel)
private theorem s11657x0_2 : Sum (candidate 11657) 1 384 (-1769) := join (a:=1) (n:=192) (m:=192) (z:=(-307)) (w:=(-1462)) s11657x0_1 s11657x1_2
private theorem p11657x0_1 : Sum (page 11657) 0 32 79024 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11657x1_2 : Sum (page 11657) 32 32 (-63704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11657x2_3 : Sum (page 11657) 64 32 (-81346) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11657x1_3 : Sum (page 11657) 32 64 (-145050) := join (a:=32) (n:=32) (m:=32) (z:=(-63704)) (w:=(-81346)) p11657x1_2 p11657x2_3
private theorem p11657x0_3 : Sum (page 11657) 0 96 (-66026) := join (a:=0) (n:=32) (m:=64) (z:=79024) (w:=(-145050)) p11657x0_1 p11657x1_3
private theorem p11657x3_4 : Sum (page 11657) 96 32 57687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11657x4_5 : Sum (page 11657) 128 32 8637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11657x3_5 : Sum (page 11657) 96 64 66324 := join (a:=96) (n:=32) (m:=32) (z:=57687) (w:=8637) p11657x3_4 p11657x4_5
private theorem p11657x5_6 : Sum (page 11657) 160 32 2791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11657x6_7 : Sum (page 11657) 192 26 (-34343) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11657x5_7 : Sum (page 11657) 160 58 (-31552) := join (a:=160) (n:=32) (m:=26) (z:=2791) (w:=(-34343)) p11657x5_6 p11657x6_7
private theorem p11657x3_7 : Sum (page 11657) 96 122 34772 := join (a:=96) (n:=64) (m:=58) (z:=66324) (w:=(-31552)) p11657x3_5 p11657x5_7
private theorem p11657x0_7 : Sum (page 11657) 0 218 (-31254) := join (a:=0) (n:=96) (m:=122) (z:=(-66026)) (w:=34772) p11657x0_3 p11657x3_7
private theorem r11657 : Mixed 11657 11658 := rect_one (certify (K:=384) (blocks:=218) (s:=(-1769)) (t:=(-31254)) (by decide +kernel) s11657x0_2 p11657x0_7 (by decide +kernel))
private theorem g11657 : Mixed 11658 11677 := from_sparse (skip_interval (n:=19) (w:=0x10320204820160203810060202840d60201810b202) (by decide +kernel))
private theorem s11677x0_1 : Sum (candidate 11677) 1 192 (-299) := checked (by decide +kernel)
private theorem s11677x1_2 : Sum (candidate 11677) 193 192 (-1519) := checked (by decide +kernel)
private theorem s11677x2_3 : Sum (candidate 11677) 385 1 (-84) := checked (by decide +kernel)
private theorem s11677x1_3 : Sum (candidate 11677) 193 193 (-1603) := join (a:=193) (n:=192) (m:=1) (z:=(-1519)) (w:=(-84)) s11677x1_2 s11677x2_3
private theorem s11677x0_3 : Sum (candidate 11677) 1 385 (-1902) := join (a:=1) (n:=192) (m:=193) (z:=(-299)) (w:=(-1603)) s11677x0_1 s11677x1_3
private theorem p11677x0_1 : Sum (page 11677) 0 32 78855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11677x1_2 : Sum (page 11677) 32 32 (-63551) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11677x2_3 : Sum (page 11677) 64 32 (-81148) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11677x1_3 : Sum (page 11677) 32 64 (-144699) := join (a:=32) (n:=32) (m:=32) (z:=(-63551)) (w:=(-81148)) p11677x1_2 p11677x2_3
private theorem p11677x0_3 : Sum (page 11677) 0 96 (-65844) := join (a:=0) (n:=32) (m:=64) (z:=78855) (w:=(-144699)) p11677x0_1 p11677x1_3
private theorem p11677x3_4 : Sum (page 11677) 96 32 57637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11677x4_5 : Sum (page 11677) 128 32 8596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11677x3_5 : Sum (page 11677) 96 64 66233 := join (a:=96) (n:=32) (m:=32) (z:=57637) (w:=8596) p11677x3_4 p11677x4_5
private theorem p11677x5_6 : Sum (page 11677) 160 32 2742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11677x6_7 : Sum (page 11677) 192 25 (-32413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11677x5_7 : Sum (page 11677) 160 57 (-29671) := join (a:=160) (n:=32) (m:=25) (z:=2742) (w:=(-32413)) p11677x5_6 p11677x6_7
private theorem p11677x3_7 : Sum (page 11677) 96 121 36562 := join (a:=96) (n:=64) (m:=57) (z:=66233) (w:=(-29671)) p11677x3_5 p11677x5_7
private theorem p11677x0_7 : Sum (page 11677) 0 217 (-29282) := join (a:=0) (n:=96) (m:=121) (z:=(-65844)) (w:=36562) p11677x0_3 p11677x3_7
private theorem r11677 : Mixed 11677 11678 := rect_one (certify (K:=385) (blocks:=217) (s:=(-1902)) (t:=(-29282)) (by decide +kernel) s11677x0_3 p11677x0_7 (by decide +kernel))
private theorem g11677 : Mixed 11678 11681 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s11681x0_1 : Sum (candidate 11681) 1 192 (-260) := checked (by decide +kernel)
private theorem s11681x1_2 : Sum (candidate 11681) 193 192 (-1576) := checked (by decide +kernel)
private theorem s11681x2_3 : Sum (candidate 11681) 385 1 (-91) := checked (by decide +kernel)
private theorem s11681x1_3 : Sum (candidate 11681) 193 193 (-1667) := join (a:=193) (n:=192) (m:=1) (z:=(-1576)) (w:=(-91)) s11681x1_2 s11681x2_3
private theorem s11681x0_3 : Sum (candidate 11681) 1 385 (-1927) := join (a:=1) (n:=192) (m:=193) (z:=(-260)) (w:=(-1667)) s11681x0_1 s11681x1_3
private theorem p11681x0_1 : Sum (page 11681) 0 32 78840 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11681x1_2 : Sum (page 11681) 32 32 (-63556) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11681x2_3 : Sum (page 11681) 64 32 (-81131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11681x1_3 : Sum (page 11681) 32 64 (-144687) := join (a:=32) (n:=32) (m:=32) (z:=(-63556)) (w:=(-81131)) p11681x1_2 p11681x2_3
private theorem p11681x0_3 : Sum (page 11681) 0 96 (-65847) := join (a:=0) (n:=32) (m:=64) (z:=78840) (w:=(-144687)) p11681x0_1 p11681x1_3
private theorem p11681x3_4 : Sum (page 11681) 96 32 57640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11681x4_5 : Sum (page 11681) 128 32 8514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11681x3_5 : Sum (page 11681) 96 64 66154 := join (a:=96) (n:=32) (m:=32) (z:=57640) (w:=8514) p11681x3_4 p11681x4_5
private theorem p11681x5_6 : Sum (page 11681) 160 32 2805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11681x6_7 : Sum (page 11681) 192 25 (-32369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11681x5_7 : Sum (page 11681) 160 57 (-29564) := join (a:=160) (n:=32) (m:=25) (z:=2805) (w:=(-32369)) p11681x5_6 p11681x6_7
private theorem p11681x3_7 : Sum (page 11681) 96 121 36590 := join (a:=96) (n:=64) (m:=57) (z:=66154) (w:=(-29564)) p11681x3_5 p11681x5_7
private theorem p11681x0_7 : Sum (page 11681) 0 217 (-29257) := join (a:=0) (n:=96) (m:=121) (z:=(-65847)) (w:=36590) p11681x0_3 p11681x3_7
private theorem r11681 : Mixed 11681 11682 := rect_one (certify (K:=385) (blocks:=217) (s:=(-1927)) (t:=(-29257)) (by decide +kernel) s11681x0_3 p11681x0_7 (by decide +kernel))
private theorem g11681 : Mixed 11682 11689 := from_sparse (skip_interval (n:=7) (w:=0x201a02018100e02) (by decide +kernel))
private theorem s11689x0_1 : Sum (candidate 11689) 1 192 (-364) := checked (by decide +kernel)
private theorem s11689x1_2 : Sum (candidate 11689) 193 192 (-1386) := checked (by decide +kernel)
private theorem s11689x2_3 : Sum (candidate 11689) 385 1 (-80) := checked (by decide +kernel)
private theorem s11689x1_3 : Sum (candidate 11689) 193 193 (-1466) := join (a:=193) (n:=192) (m:=1) (z:=(-1386)) (w:=(-80)) s11689x1_2 s11689x2_3
private theorem s11689x0_3 : Sum (candidate 11689) 1 385 (-1830) := join (a:=1) (n:=192) (m:=193) (z:=(-364)) (w:=(-1466)) s11689x0_1 s11689x1_3
private theorem p11689x0_1 : Sum (page 11689) 0 32 78798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11689x1_2 : Sum (page 11689) 32 32 (-63467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11689x2_3 : Sum (page 11689) 64 32 (-81098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11689x1_3 : Sum (page 11689) 32 64 (-144565) := join (a:=32) (n:=32) (m:=32) (z:=(-63467)) (w:=(-81098)) p11689x1_2 p11689x2_3
private theorem p11689x0_3 : Sum (page 11689) 0 96 (-65767) := join (a:=0) (n:=32) (m:=64) (z:=78798) (w:=(-144565)) p11689x0_1 p11689x1_3
private theorem p11689x3_4 : Sum (page 11689) 96 32 57531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11689x4_5 : Sum (page 11689) 128 32 8482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11689x3_5 : Sum (page 11689) 96 64 66013 := join (a:=96) (n:=32) (m:=32) (z:=57531) (w:=8482) p11689x3_4 p11689x4_5
private theorem p11689x5_6 : Sum (page 11689) 160 32 2753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11689x6_7 : Sum (page 11689) 192 25 (-32353) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11689x5_7 : Sum (page 11689) 160 57 (-29600) := join (a:=160) (n:=32) (m:=25) (z:=2753) (w:=(-32353)) p11689x5_6 p11689x6_7
private theorem p11689x3_7 : Sum (page 11689) 96 121 36413 := join (a:=96) (n:=64) (m:=57) (z:=66013) (w:=(-29600)) p11689x3_5 p11689x5_7
private theorem p11689x0_7 : Sum (page 11689) 0 217 (-29354) := join (a:=0) (n:=96) (m:=121) (z:=(-65767)) (w:=36413) p11689x0_3 p11689x3_7
private theorem r11689 : Mixed 11689 11690 := rect_one (certify (K:=385) (blocks:=217) (s:=(-1830)) (t:=(-29354)) (by decide +kernel) s11689x0_3 p11689x0_7 (by decide +kernel))
private theorem g11689 : Mixed 11690 11699 := from_sparse (skip_interval (n:=9) (w:=0x2018400a02058103602) (by decide +kernel))
private theorem s11699x0_1 : Sum (candidate 11699) 1 192 (-394) := checked (by decide +kernel)
private theorem s11699x1_2 : Sum (candidate 11699) 193 192 (-1435) := checked (by decide +kernel)
private theorem s11699x0_2 : Sum (candidate 11699) 1 384 (-1829) := join (a:=1) (n:=192) (m:=192) (z:=(-394)) (w:=(-1435)) s11699x0_1 s11699x1_2
private theorem p11699x0_1 : Sum (page 11699) 0 32 78770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11699x1_2 : Sum (page 11699) 32 32 (-63442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11699x2_3 : Sum (page 11699) 64 32 (-81072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11699x1_3 : Sum (page 11699) 32 64 (-144514) := join (a:=32) (n:=32) (m:=32) (z:=(-63442)) (w:=(-81072)) p11699x1_2 p11699x2_3
private theorem p11699x0_3 : Sum (page 11699) 0 96 (-65744) := join (a:=0) (n:=32) (m:=64) (z:=78770) (w:=(-144514)) p11699x0_1 p11699x1_3
private theorem p11699x3_4 : Sum (page 11699) 96 32 57456 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11699x4_5 : Sum (page 11699) 128 32 8568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11699x3_5 : Sum (page 11699) 96 64 66024 := join (a:=96) (n:=32) (m:=32) (z:=57456) (w:=8568) p11699x3_4 p11699x4_5
private theorem p11699x5_6 : Sum (page 11699) 160 32 2747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11699x6_7 : Sum (page 11699) 192 25 (-32301) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11699x5_7 : Sum (page 11699) 160 57 (-29554) := join (a:=160) (n:=32) (m:=25) (z:=2747) (w:=(-32301)) p11699x5_6 p11699x6_7
private theorem p11699x3_7 : Sum (page 11699) 96 121 36470 := join (a:=96) (n:=64) (m:=57) (z:=66024) (w:=(-29554)) p11699x3_5 p11699x5_7
private theorem p11699x0_7 : Sum (page 11699) 0 217 (-29274) := join (a:=0) (n:=96) (m:=121) (z:=(-65744)) (w:=36470) p11699x0_3 p11699x3_7
private theorem r11699 : Mixed 11699 11700 := rect_one (certify (K:=384) (blocks:=217) (s:=(-1829)) (t:=(-29274)) (by decide +kernel) s11699x0_2 p11699x0_7 (by decide +kernel))
private theorem g11699 : Mixed 11700 11701 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s11701x0_1 : Sum (candidate 11701) 1 192 (-436) := checked (by decide +kernel)
private theorem s11701x1_2 : Sum (candidate 11701) 193 192 (-1387) := checked (by decide +kernel)
private theorem s11701x0_2 : Sum (candidate 11701) 1 384 (-1823) := join (a:=1) (n:=192) (m:=192) (z:=(-436)) (w:=(-1387)) s11701x0_1 s11701x1_2
private theorem p11701x0_1 : Sum (page 11701) 0 32 78711 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11701x1_2 : Sum (page 11701) 32 32 (-63375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11701x2_3 : Sum (page 11701) 64 32 (-81045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11701x1_3 : Sum (page 11701) 32 64 (-144420) := join (a:=32) (n:=32) (m:=32) (z:=(-63375)) (w:=(-81045)) p11701x1_2 p11701x2_3
private theorem p11701x0_3 : Sum (page 11701) 0 96 (-65709) := join (a:=0) (n:=32) (m:=64) (z:=78711) (w:=(-144420)) p11701x0_1 p11701x1_3
private theorem p11701x3_4 : Sum (page 11701) 96 32 57453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11701x4_5 : Sum (page 11701) 128 32 8538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11701x3_5 : Sum (page 11701) 96 64 65991 := join (a:=96) (n:=32) (m:=32) (z:=57453) (w:=8538) p11701x3_4 p11701x4_5
private theorem p11701x5_6 : Sum (page 11701) 160 32 2748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11701x6_7 : Sum (page 11701) 192 25 (-32310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11701x5_7 : Sum (page 11701) 160 57 (-29562) := join (a:=160) (n:=32) (m:=25) (z:=2748) (w:=(-32310)) p11701x5_6 p11701x6_7
private theorem p11701x3_7 : Sum (page 11701) 96 121 36429 := join (a:=96) (n:=64) (m:=57) (z:=65991) (w:=(-29562)) p11701x3_5 p11701x5_7
private theorem p11701x0_7 : Sum (page 11701) 0 217 (-29280) := join (a:=0) (n:=96) (m:=121) (z:=(-65709)) (w:=36429) p11701x0_3 p11701x3_7
private theorem r11701 : Mixed 11701 11702 := rect_one (certify (K:=384) (blocks:=217) (s:=(-1823)) (t:=(-29280)) (by decide +kernel) s11701x0_2 p11701x0_7 (by decide +kernel))
private theorem g11701 : Mixed 11702 11717 := from_sparse (skip_interval (n:=15) (w:=0x100602069006202048102e02028200602) (by decide +kernel))
private theorem s11717x0_1 : Sum (candidate 11717) 1 192 (-400) := checked (by decide +kernel)
private theorem s11717x1_2 : Sum (candidate 11717) 193 192 (-1508) := checked (by decide +kernel)
private theorem s11717x0_2 : Sum (candidate 11717) 1 384 (-1908) := join (a:=1) (n:=192) (m:=192) (z:=(-400)) (w:=(-1508)) s11717x0_1 s11717x1_2
private theorem p11717x0_1 : Sum (page 11717) 0 32 78600 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11717x1_2 : Sum (page 11717) 32 32 (-63303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11717x2_3 : Sum (page 11717) 64 32 (-80828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11717x1_3 : Sum (page 11717) 32 64 (-144131) := join (a:=32) (n:=32) (m:=32) (z:=(-63303)) (w:=(-80828)) p11717x1_2 p11717x2_3
private theorem p11717x0_3 : Sum (page 11717) 0 96 (-65531) := join (a:=0) (n:=32) (m:=64) (z:=78600) (w:=(-144131)) p11717x0_1 p11717x1_3
private theorem p11717x3_4 : Sum (page 11717) 96 32 57415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11717x4_5 : Sum (page 11717) 128 32 8524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11717x3_5 : Sum (page 11717) 96 64 65939 := join (a:=96) (n:=32) (m:=32) (z:=57415) (w:=8524) p11717x3_4 p11717x4_5
private theorem p11717x5_6 : Sum (page 11717) 160 32 2693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11717x6_7 : Sum (page 11717) 192 25 (-32296) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11717x5_7 : Sum (page 11717) 160 57 (-29603) := join (a:=160) (n:=32) (m:=25) (z:=2693) (w:=(-32296)) p11717x5_6 p11717x6_7
private theorem p11717x3_7 : Sum (page 11717) 96 121 36336 := join (a:=96) (n:=64) (m:=57) (z:=65939) (w:=(-29603)) p11717x3_5 p11717x5_7
private theorem p11717x0_7 : Sum (page 11717) 0 217 (-29195) := join (a:=0) (n:=96) (m:=121) (z:=(-65531)) (w:=36336) p11717x0_3 p11717x3_7
private theorem r11717 : Mixed 11717 11718 := rect_one (certify (K:=384) (blocks:=217) (s:=(-1908)) (t:=(-29195)) (by decide +kernel) s11717x0_2 p11717x0_7 (by decide +kernel))
private theorem g11717 : Mixed 11718 11719 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s11719x0_1 : Sum (candidate 11719) 1 192 (-380) := checked (by decide +kernel)
private theorem s11719x1_2 : Sum (candidate 11719) 193 192 (-1455) := checked (by decide +kernel)
private theorem s11719x0_2 : Sum (candidate 11719) 1 384 (-1835) := join (a:=1) (n:=192) (m:=192) (z:=(-380)) (w:=(-1455)) s11719x0_1 s11719x1_2
private theorem p11719x0_1 : Sum (page 11719) 0 32 78591 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11719x1_2 : Sum (page 11719) 32 32 (-63406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11719x2_3 : Sum (page 11719) 64 32 (-80941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11719x1_3 : Sum (page 11719) 32 64 (-144347) := join (a:=32) (n:=32) (m:=32) (z:=(-63406)) (w:=(-80941)) p11719x1_2 p11719x2_3
private theorem p11719x0_3 : Sum (page 11719) 0 96 (-65756) := join (a:=0) (n:=32) (m:=64) (z:=78591) (w:=(-144347)) p11719x0_1 p11719x1_3
private theorem p11719x3_4 : Sum (page 11719) 96 32 57391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11719x4_5 : Sum (page 11719) 128 32 8590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11719x3_5 : Sum (page 11719) 96 64 65981 := join (a:=96) (n:=32) (m:=32) (z:=57391) (w:=8590) p11719x3_4 p11719x4_5
private theorem p11719x5_6 : Sum (page 11719) 160 32 2787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11719x6_7 : Sum (page 11719) 192 25 (-32280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11719x5_7 : Sum (page 11719) 160 57 (-29493) := join (a:=160) (n:=32) (m:=25) (z:=2787) (w:=(-32280)) p11719x5_6 p11719x6_7
private theorem p11719x3_7 : Sum (page 11719) 96 121 36488 := join (a:=96) (n:=64) (m:=57) (z:=65981) (w:=(-29493)) p11719x3_5 p11719x5_7
private theorem p11719x0_7 : Sum (page 11719) 0 217 (-29268) := join (a:=0) (n:=96) (m:=121) (z:=(-65756)) (w:=36488) p11719x0_3 p11719x3_7
private theorem r11719 : Mixed 11719 11720 := rect_one (certify (K:=384) (blocks:=217) (s:=(-1835)) (t:=(-29268)) (by decide +kernel) s11719x0_2 p11719x0_7 (by decide +kernel))
private theorem g11719 : Mixed 11720 11731 := from_sparse (skip_interval (n:=11) (w:=0x84a10048083204098080608) (by decide +kernel))
private theorem s11731x0_1 : Sum (candidate 11731) 1 192 (-334) := checked (by decide +kernel)
private theorem s11731x1_2 : Sum (candidate 11731) 193 191 (-1566) := checked (by decide +kernel)
private theorem s11731x0_2 : Sum (candidate 11731) 1 383 (-1900) := join (a:=1) (n:=192) (m:=191) (z:=(-334)) (w:=(-1566)) s11731x0_1 s11731x1_2
private theorem p11731x0_1 : Sum (page 11731) 0 32 78489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11731x1_2 : Sum (page 11731) 32 32 (-63238) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11731x2_3 : Sum (page 11731) 64 32 (-80826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11731x1_3 : Sum (page 11731) 32 64 (-144064) := join (a:=32) (n:=32) (m:=32) (z:=(-63238)) (w:=(-80826)) p11731x1_2 p11731x2_3
private theorem p11731x0_3 : Sum (page 11731) 0 96 (-65575) := join (a:=0) (n:=32) (m:=64) (z:=78489) (w:=(-144064)) p11731x0_1 p11731x1_3
private theorem p11731x3_4 : Sum (page 11731) 96 32 57348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11731x4_5 : Sum (page 11731) 128 32 8517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11731x3_5 : Sum (page 11731) 96 64 65865 := join (a:=96) (n:=32) (m:=32) (z:=57348) (w:=8517) p11731x3_4 p11731x4_5
private theorem p11731x5_6 : Sum (page 11731) 160 32 2801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11731x6_7 : Sum (page 11731) 192 25 (-32213) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11731x5_7 : Sum (page 11731) 160 57 (-29412) := join (a:=160) (n:=32) (m:=25) (z:=2801) (w:=(-32213)) p11731x5_6 p11731x6_7
private theorem p11731x3_7 : Sum (page 11731) 96 121 36453 := join (a:=96) (n:=64) (m:=57) (z:=65865) (w:=(-29412)) p11731x3_5 p11731x5_7
private theorem p11731x0_7 : Sum (page 11731) 0 217 (-29122) := join (a:=0) (n:=96) (m:=121) (z:=(-65575)) (w:=36453) p11731x0_3 p11731x3_7
private theorem r11731 : Mixed 11731 11732 := rect_one (certify (K:=383) (blocks:=217) (s:=(-1900)) (t:=(-29122)) (by decide +kernel) s11731x0_2 p11731x0_7 (by decide +kernel))
private theorem g11731 : Mixed 11732 11743 := from_sparse (skip_interval (n:=11) (w:=0x8760401808c208028080604) (by decide +kernel))
private theorem s11743x0_1 : Sum (candidate 11743) 1 192 (-405) := checked (by decide +kernel)
private theorem s11743x1_2 : Sum (candidate 11743) 193 191 (-1476) := checked (by decide +kernel)
private theorem s11743x0_2 : Sum (candidate 11743) 1 383 (-1881) := join (a:=1) (n:=192) (m:=191) (z:=(-405)) (w:=(-1476)) s11743x0_1 s11743x1_2
private theorem p11743x0_1 : Sum (page 11743) 0 32 78433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11743x1_2 : Sum (page 11743) 32 32 (-63259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11743x2_3 : Sum (page 11743) 64 32 (-80744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11743x1_3 : Sum (page 11743) 32 64 (-144003) := join (a:=32) (n:=32) (m:=32) (z:=(-63259)) (w:=(-80744)) p11743x1_2 p11743x2_3
private theorem p11743x0_3 : Sum (page 11743) 0 96 (-65570) := join (a:=0) (n:=32) (m:=64) (z:=78433) (w:=(-144003)) p11743x0_1 p11743x1_3
private theorem p11743x3_4 : Sum (page 11743) 96 32 57318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11743x4_5 : Sum (page 11743) 128 32 8532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11743x3_5 : Sum (page 11743) 96 64 65850 := join (a:=96) (n:=32) (m:=32) (z:=57318) (w:=8532) p11743x3_4 p11743x4_5
private theorem p11743x5_6 : Sum (page 11743) 160 32 2774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11743x6_7 : Sum (page 11743) 192 25 (-32195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11743x5_7 : Sum (page 11743) 160 57 (-29421) := join (a:=160) (n:=32) (m:=25) (z:=2774) (w:=(-32195)) p11743x5_6 p11743x6_7
private theorem p11743x3_7 : Sum (page 11743) 96 121 36429 := join (a:=96) (n:=64) (m:=57) (z:=65850) (w:=(-29421)) p11743x3_5 p11743x5_7
private theorem p11743x0_7 : Sum (page 11743) 0 217 (-29141) := join (a:=0) (n:=96) (m:=121) (z:=(-65570)) (w:=36429) p11743x0_3 p11743x3_7
private theorem r11743 : Mixed 11743 11744 := rect_one (certify (K:=383) (blocks:=217) (s:=(-1881)) (t:=(-29141)) (by decide +kernel) s11743x0_2 p11743x0_7 (by decide +kernel))
private theorem g11743 : Mixed 11744 11777 := from_sparse (skip_interval (n:=33) (w:=0x17018087a04278080608038080a04048082610058080604028080e08018083e0408808a220) (by decide +kernel))
private theorem s11777x0_1 : Sum (candidate 11777) 1 192 (-337) := checked (by decide +kernel)
private theorem s11777x1_2 : Sum (candidate 11777) 193 191 (-1523) := checked (by decide +kernel)
private theorem s11777x0_2 : Sum (candidate 11777) 1 383 (-1860) := join (a:=1) (n:=192) (m:=191) (z:=(-337)) (w:=(-1523)) s11777x0_1 s11777x1_2
private theorem p11777x0_1 : Sum (page 11777) 0 32 78228 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11777x1_2 : Sum (page 11777) 32 32 (-63028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11777x2_3 : Sum (page 11777) 64 32 (-80500) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11777x1_3 : Sum (page 11777) 32 64 (-143528) := join (a:=32) (n:=32) (m:=32) (z:=(-63028)) (w:=(-80500)) p11777x1_2 p11777x2_3
private theorem p11777x0_3 : Sum (page 11777) 0 96 (-65300) := join (a:=0) (n:=32) (m:=64) (z:=78228) (w:=(-143528)) p11777x0_1 p11777x1_3
private theorem p11777x3_4 : Sum (page 11777) 96 32 57053 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11777x4_5 : Sum (page 11777) 128 32 8484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11777x3_5 : Sum (page 11777) 96 64 65537 := join (a:=96) (n:=32) (m:=32) (z:=57053) (w:=8484) p11777x3_4 p11777x4_5
private theorem p11777x5_6 : Sum (page 11777) 160 32 2745 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11777x6_7 : Sum (page 11777) 192 24 (-16824) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11777x5_7 : Sum (page 11777) 160 56 (-14079) := join (a:=160) (n:=32) (m:=24) (z:=2745) (w:=(-16824)) p11777x5_6 p11777x6_7
private theorem p11777x3_7 : Sum (page 11777) 96 120 51458 := join (a:=96) (n:=64) (m:=56) (z:=65537) (w:=(-14079)) p11777x3_5 p11777x5_7
private theorem p11777x0_7 : Sum (page 11777) 0 216 (-13842) := join (a:=0) (n:=96) (m:=120) (z:=(-65300)) (w:=51458) p11777x0_3 p11777x3_7
private theorem r11777 : Mixed 11777 11778 := rect_one (certify (K:=383) (blocks:=216) (s:=(-1860)) (t:=(-13842)) (by decide +kernel) s11777x0_2 p11777x0_7 (by decide +kernel))
private theorem g11777 : Mixed 11778 11779 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s11779x0_1 : Sum (candidate 11779) 1 192 (-395) := checked (by decide +kernel)
private theorem s11779x1_2 : Sum (candidate 11779) 193 191 (-1482) := checked (by decide +kernel)
private theorem s11779x0_2 : Sum (candidate 11779) 1 383 (-1877) := join (a:=1) (n:=192) (m:=191) (z:=(-395)) (w:=(-1482)) s11779x0_1 s11779x1_2
private theorem p11779x0_1 : Sum (page 11779) 0 32 78163 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11779x1_2 : Sum (page 11779) 32 32 (-62945) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11779x2_3 : Sum (page 11779) 64 32 (-80562) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11779x1_3 : Sum (page 11779) 32 64 (-143507) := join (a:=32) (n:=32) (m:=32) (z:=(-62945)) (w:=(-80562)) p11779x1_2 p11779x2_3
private theorem p11779x0_3 : Sum (page 11779) 0 96 (-65344) := join (a:=0) (n:=32) (m:=64) (z:=78163) (w:=(-143507)) p11779x0_1 p11779x1_3
private theorem p11779x3_4 : Sum (page 11779) 96 32 57127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11779x4_5 : Sum (page 11779) 128 32 8486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11779x3_5 : Sum (page 11779) 96 64 65613 := join (a:=96) (n:=32) (m:=32) (z:=57127) (w:=8486) p11779x3_4 p11779x4_5
private theorem p11779x5_6 : Sum (page 11779) 160 32 2739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11779x6_7 : Sum (page 11779) 192 24 (-16833) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11779x5_7 : Sum (page 11779) 160 56 (-14094) := join (a:=160) (n:=32) (m:=24) (z:=2739) (w:=(-16833)) p11779x5_6 p11779x6_7
private theorem p11779x3_7 : Sum (page 11779) 96 120 51519 := join (a:=96) (n:=64) (m:=56) (z:=65613) (w:=(-14094)) p11779x3_5 p11779x5_7
private theorem p11779x0_7 : Sum (page 11779) 0 216 (-13825) := join (a:=0) (n:=96) (m:=120) (z:=(-65344)) (w:=51519) p11779x0_3 p11779x3_7
private theorem r11779 : Mixed 11779 11780 := rect_one (certify (K:=383) (blocks:=216) (s:=(-1877)) (t:=(-13825)) (by decide +kernel) s11779x0_2 p11779x0_7 (by decide +kernel))
private theorem g11779 : Mixed 11780 11783 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s11783x0_1 : Sum (candidate 11783) 1 192 (-366) := checked (by decide +kernel)
private theorem s11783x1_2 : Sum (candidate 11783) 193 191 (-1608) := checked (by decide +kernel)
private theorem s11783x0_2 : Sum (candidate 11783) 1 383 (-1974) := join (a:=1) (n:=192) (m:=191) (z:=(-366)) (w:=(-1608)) s11783x0_1 s11783x1_2
private theorem p11783x0_1 : Sum (page 11783) 0 32 78127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11783x1_2 : Sum (page 11783) 32 32 (-62935) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11783x2_3 : Sum (page 11783) 64 32 (-80437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11783x1_3 : Sum (page 11783) 32 64 (-143372) := join (a:=32) (n:=32) (m:=32) (z:=(-62935)) (w:=(-80437)) p11783x1_2 p11783x2_3
private theorem p11783x0_3 : Sum (page 11783) 0 96 (-65245) := join (a:=0) (n:=32) (m:=64) (z:=78127) (w:=(-143372)) p11783x0_1 p11783x1_3
private theorem p11783x3_4 : Sum (page 11783) 96 32 57128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11783x4_5 : Sum (page 11783) 128 32 8469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11783x3_5 : Sum (page 11783) 96 64 65597 := join (a:=96) (n:=32) (m:=32) (z:=57128) (w:=8469) p11783x3_4 p11783x4_5
private theorem p11783x5_6 : Sum (page 11783) 160 32 2771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11783x6_7 : Sum (page 11783) 192 24 (-16851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11783x5_7 : Sum (page 11783) 160 56 (-14080) := join (a:=160) (n:=32) (m:=24) (z:=2771) (w:=(-16851)) p11783x5_6 p11783x6_7
private theorem p11783x3_7 : Sum (page 11783) 96 120 51517 := join (a:=96) (n:=64) (m:=56) (z:=65597) (w:=(-14080)) p11783x3_5 p11783x5_7
private theorem p11783x0_7 : Sum (page 11783) 0 216 (-13728) := join (a:=0) (n:=96) (m:=120) (z:=(-65245)) (w:=51517) p11783x0_3 p11783x3_7
private theorem r11783 : Mixed 11783 11784 := rect_one (certify (K:=383) (blocks:=216) (s:=(-1974)) (t:=(-13728)) (by decide +kernel) s11783x0_2 p11783x0_7 (by decide +kernel))
private theorem g11783 : Mixed 11784 11789 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s11789x0_1 : Sum (candidate 11789) 1 192 (-295) := checked (by decide +kernel)
private theorem s11789x1_2 : Sum (candidate 11789) 193 191 (-1549) := checked (by decide +kernel)
private theorem s11789x0_2 : Sum (candidate 11789) 1 383 (-1844) := join (a:=1) (n:=192) (m:=191) (z:=(-295)) (w:=(-1549)) s11789x0_1 s11789x1_2
private theorem p11789x0_1 : Sum (page 11789) 0 32 78136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11789x1_2 : Sum (page 11789) 32 32 (-63008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11789x2_3 : Sum (page 11789) 64 32 (-80415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11789x1_3 : Sum (page 11789) 32 64 (-143423) := join (a:=32) (n:=32) (m:=32) (z:=(-63008)) (w:=(-80415)) p11789x1_2 p11789x2_3
private theorem p11789x0_3 : Sum (page 11789) 0 96 (-65287) := join (a:=0) (n:=32) (m:=64) (z:=78136) (w:=(-143423)) p11789x0_1 p11789x1_3
private theorem p11789x3_4 : Sum (page 11789) 96 32 56987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11789x4_5 : Sum (page 11789) 128 32 8458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11789x3_5 : Sum (page 11789) 96 64 65445 := join (a:=96) (n:=32) (m:=32) (z:=56987) (w:=8458) p11789x3_4 p11789x4_5
private theorem p11789x5_6 : Sum (page 11789) 160 32 2792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11789x6_7 : Sum (page 11789) 192 24 (-16808) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11789x5_7 : Sum (page 11789) 160 56 (-14016) := join (a:=160) (n:=32) (m:=24) (z:=2792) (w:=(-16808)) p11789x5_6 p11789x6_7
private theorem p11789x3_7 : Sum (page 11789) 96 120 51429 := join (a:=96) (n:=64) (m:=56) (z:=65445) (w:=(-14016)) p11789x3_5 p11789x5_7
private theorem p11789x0_7 : Sum (page 11789) 0 216 (-13858) := join (a:=0) (n:=96) (m:=120) (z:=(-65287)) (w:=51429) p11789x0_3 p11789x3_7
private theorem r11789 : Mixed 11789 11790 := rect_one (certify (K:=383) (blocks:=216) (s:=(-1844)) (t:=(-13858)) (by decide +kernel) s11789x0_2 p11789x0_7 (by decide +kernel))
private theorem g11789 : Mixed 11790 11801 := from_sparse (skip_interval (n:=11) (w:=0x203602178100a02018401a02) (by decide +kernel))
private theorem s11801x0_1 : Sum (candidate 11801) 1 192 (-370) := checked (by decide +kernel)
private theorem s11801x1_2 : Sum (candidate 11801) 193 191 (-1602) := checked (by decide +kernel)
private theorem s11801x0_2 : Sum (candidate 11801) 1 383 (-1972) := join (a:=1) (n:=192) (m:=191) (z:=(-370)) (w:=(-1602)) s11801x0_1 s11801x1_2
private theorem p11801x0_1 : Sum (page 11801) 0 32 78042 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11801x1_2 : Sum (page 11801) 32 32 (-62904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11801x2_3 : Sum (page 11801) 64 32 (-80350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11801x1_3 : Sum (page 11801) 32 64 (-143254) := join (a:=32) (n:=32) (m:=32) (z:=(-62904)) (w:=(-80350)) p11801x1_2 p11801x2_3
private theorem p11801x0_3 : Sum (page 11801) 0 96 (-65212) := join (a:=0) (n:=32) (m:=64) (z:=78042) (w:=(-143254)) p11801x0_1 p11801x1_3
private theorem p11801x3_4 : Sum (page 11801) 96 32 57022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11801x4_5 : Sum (page 11801) 128 32 8467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11801x3_5 : Sum (page 11801) 96 64 65489 := join (a:=96) (n:=32) (m:=32) (z:=57022) (w:=8467) p11801x3_4 p11801x4_5
private theorem p11801x5_6 : Sum (page 11801) 160 32 2737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11801x6_7 : Sum (page 11801) 192 24 (-16744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11801x5_7 : Sum (page 11801) 160 56 (-14007) := join (a:=160) (n:=32) (m:=24) (z:=2737) (w:=(-16744)) p11801x5_6 p11801x6_7
private theorem p11801x3_7 : Sum (page 11801) 96 120 51482 := join (a:=96) (n:=64) (m:=56) (z:=65489) (w:=(-14007)) p11801x3_5 p11801x5_7
private theorem p11801x0_7 : Sum (page 11801) 0 216 (-13730) := join (a:=0) (n:=96) (m:=120) (z:=(-65212)) (w:=51482) p11801x0_3 p11801x3_7
private theorem r11801 : Mixed 11801 11802 := rect_one (certify (K:=383) (blocks:=216) (s:=(-1972)) (t:=(-13730)) (by decide +kernel) s11801x0_2 p11801x0_7 (by decide +kernel))
private theorem g11801 : Mixed 11802 11807 := from_sparse (skip_interval (n:=5) (w:=0x2018101602) (by decide +kernel))
private theorem s11807x0_1 : Sum (candidate 11807) 1 192 (-459) := checked (by decide +kernel)
private theorem s11807x1_2 : Sum (candidate 11807) 193 190 (-1377) := checked (by decide +kernel)
private theorem s11807x0_2 : Sum (candidate 11807) 1 382 (-1836) := join (a:=1) (n:=192) (m:=190) (z:=(-459)) (w:=(-1377)) s11807x0_1 s11807x1_2
private theorem p11807x0_1 : Sum (page 11807) 0 32 77941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11807x1_2 : Sum (page 11807) 32 32 (-62798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11807x2_3 : Sum (page 11807) 64 32 (-80290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11807x1_3 : Sum (page 11807) 32 64 (-143088) := join (a:=32) (n:=32) (m:=32) (z:=(-62798)) (w:=(-80290)) p11807x1_2 p11807x2_3
private theorem p11807x0_3 : Sum (page 11807) 0 96 (-65147) := join (a:=0) (n:=32) (m:=64) (z:=77941) (w:=(-143088)) p11807x0_1 p11807x1_3
private theorem p11807x3_4 : Sum (page 11807) 96 32 56889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11807x4_5 : Sum (page 11807) 128 32 8459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11807x3_5 : Sum (page 11807) 96 64 65348 := join (a:=96) (n:=32) (m:=32) (z:=56889) (w:=8459) p11807x3_4 p11807x4_5
private theorem p11807x5_6 : Sum (page 11807) 160 32 2757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11807x6_7 : Sum (page 11807) 192 24 (-16783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11807x5_7 : Sum (page 11807) 160 56 (-14026) := join (a:=160) (n:=32) (m:=24) (z:=2757) (w:=(-16783)) p11807x5_6 p11807x6_7
private theorem p11807x3_7 : Sum (page 11807) 96 120 51322 := join (a:=96) (n:=64) (m:=56) (z:=65348) (w:=(-14026)) p11807x3_5 p11807x5_7
private theorem p11807x0_7 : Sum (page 11807) 0 216 (-13825) := join (a:=0) (n:=96) (m:=120) (z:=(-65147)) (w:=51322) p11807x0_3 p11807x3_7
private theorem r11807 : Mixed 11807 11808 := rect_one (certify (K:=382) (blocks:=216) (s:=(-1836)) (t:=(-13825)) (by decide +kernel) s11807x0_2 p11807x0_7 (by decide +kernel))
private theorem g11807 : Mixed 11808 11813 := from_sparse (skip_interval (n:=5) (w:=0x4018086220) (by decide +kernel))
private theorem s11813x0_1 : Sum (candidate 11813) 1 192 (-455) := checked (by decide +kernel)
private theorem s11813x1_2 : Sum (candidate 11813) 193 190 (-1530) := checked (by decide +kernel)
private theorem s11813x0_2 : Sum (candidate 11813) 1 382 (-1985) := join (a:=1) (n:=192) (m:=190) (z:=(-455)) (w:=(-1530)) s11813x0_1 s11813x1_2
private theorem p11813x0_1 : Sum (page 11813) 0 32 78004 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11813x1_2 : Sum (page 11813) 32 32 (-62824) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11813x2_3 : Sum (page 11813) 64 32 (-80279) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11813x1_3 : Sum (page 11813) 32 64 (-143103) := join (a:=32) (n:=32) (m:=32) (z:=(-62824)) (w:=(-80279)) p11813x1_2 p11813x2_3
private theorem p11813x0_3 : Sum (page 11813) 0 96 (-65099) := join (a:=0) (n:=32) (m:=64) (z:=78004) (w:=(-143103)) p11813x0_1 p11813x1_3
private theorem p11813x3_4 : Sum (page 11813) 96 32 56966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11813x4_5 : Sum (page 11813) 128 32 8462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11813x3_5 : Sum (page 11813) 96 64 65428 := join (a:=96) (n:=32) (m:=32) (z:=56966) (w:=8462) p11813x3_4 p11813x4_5
private theorem p11813x5_6 : Sum (page 11813) 160 32 2808 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11813x6_7 : Sum (page 11813) 192 24 (-16813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11813x5_7 : Sum (page 11813) 160 56 (-14005) := join (a:=160) (n:=32) (m:=24) (z:=2808) (w:=(-16813)) p11813x5_6 p11813x6_7
private theorem p11813x3_7 : Sum (page 11813) 96 120 51423 := join (a:=96) (n:=64) (m:=56) (z:=65428) (w:=(-14005)) p11813x3_5 p11813x5_7
private theorem p11813x0_7 : Sum (page 11813) 0 216 (-13676) := join (a:=0) (n:=96) (m:=120) (z:=(-65099)) (w:=51423) p11813x0_3 p11813x3_7
private theorem r11813 : Mixed 11813 11814 := rect_one (certify (K:=382) (blocks:=216) (s:=(-1985)) (t:=(-13676)) (by decide +kernel) s11813x0_2 p11813x0_7 (by decide +kernel))
private theorem g11813 : Mixed 11814 11821 := from_sparse (skip_interval (n:=7) (w:=0x106a02048200a02) (by decide +kernel))
private theorem s11821x0_1 : Sum (candidate 11821) 1 192 (-229) := checked (by decide +kernel)
private theorem s11821x1_2 : Sum (candidate 11821) 193 190 (-1610) := checked (by decide +kernel)
private theorem s11821x0_2 : Sum (candidate 11821) 1 382 (-1839) := join (a:=1) (n:=192) (m:=190) (z:=(-229)) (w:=(-1610)) s11821x0_1 s11821x1_2
private theorem p11821x0_1 : Sum (page 11821) 0 32 77894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11821x1_2 : Sum (page 11821) 32 32 (-62832) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11821x2_3 : Sum (page 11821) 64 32 (-80128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11821x1_3 : Sum (page 11821) 32 64 (-142960) := join (a:=32) (n:=32) (m:=32) (z:=(-62832)) (w:=(-80128)) p11821x1_2 p11821x2_3
private theorem p11821x0_3 : Sum (page 11821) 0 96 (-65066) := join (a:=0) (n:=32) (m:=64) (z:=77894) (w:=(-142960)) p11821x0_1 p11821x1_3
private theorem p11821x3_4 : Sum (page 11821) 96 32 56887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11821x4_5 : Sum (page 11821) 128 32 8437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11821x3_5 : Sum (page 11821) 96 64 65324 := join (a:=96) (n:=32) (m:=32) (z:=56887) (w:=8437) p11821x3_4 p11821x4_5
private theorem p11821x5_6 : Sum (page 11821) 160 32 2684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11821x6_7 : Sum (page 11821) 192 24 (-16764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11821x5_7 : Sum (page 11821) 160 56 (-14080) := join (a:=160) (n:=32) (m:=24) (z:=2684) (w:=(-16764)) p11821x5_6 p11821x6_7
private theorem p11821x3_7 : Sum (page 11821) 96 120 51244 := join (a:=96) (n:=64) (m:=56) (z:=65324) (w:=(-14080)) p11821x3_5 p11821x5_7
private theorem p11821x0_7 : Sum (page 11821) 0 216 (-13822) := join (a:=0) (n:=96) (m:=120) (z:=(-65066)) (w:=51244) p11821x0_3 p11821x3_7
private theorem r11821 : Mixed 11821 11822 := rect_one (certify (K:=382) (blocks:=216) (s:=(-1839)) (t:=(-13822)) (by decide +kernel) s11821x0_2 p11821x0_7 (by decide +kernel))
private theorem g11821 : Mixed 11822 11827 := from_sparse (skip_interval (n:=5) (w:=0x20c8400602) (by decide +kernel))
private theorem s11827x0_1 : Sum (candidate 11827) 1 192 (-311) := checked (by decide +kernel)
private theorem s11827x1_2 : Sum (candidate 11827) 193 190 (-1581) := checked (by decide +kernel)
private theorem s11827x0_2 : Sum (candidate 11827) 1 382 (-1892) := join (a:=1) (n:=192) (m:=190) (z:=(-311)) (w:=(-1581)) s11827x0_1 s11827x1_2
private theorem p11827x0_1 : Sum (page 11827) 0 32 77871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11827x1_2 : Sum (page 11827) 32 32 (-62762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11827x2_3 : Sum (page 11827) 64 32 (-80136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11827x1_3 : Sum (page 11827) 32 64 (-142898) := join (a:=32) (n:=32) (m:=32) (z:=(-62762)) (w:=(-80136)) p11827x1_2 p11827x2_3
private theorem p11827x0_3 : Sum (page 11827) 0 96 (-65027) := join (a:=0) (n:=32) (m:=64) (z:=77871) (w:=(-142898)) p11827x0_1 p11827x1_3
private theorem p11827x3_4 : Sum (page 11827) 96 32 56805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11827x4_5 : Sum (page 11827) 128 32 8447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11827x3_5 : Sum (page 11827) 96 64 65252 := join (a:=96) (n:=32) (m:=32) (z:=56805) (w:=8447) p11827x3_4 p11827x4_5
private theorem p11827x5_6 : Sum (page 11827) 160 32 2721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11827x6_7 : Sum (page 11827) 192 24 (-16715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11827x5_7 : Sum (page 11827) 160 56 (-13994) := join (a:=160) (n:=32) (m:=24) (z:=2721) (w:=(-16715)) p11827x5_6 p11827x6_7
private theorem p11827x3_7 : Sum (page 11827) 96 120 51258 := join (a:=96) (n:=64) (m:=56) (z:=65252) (w:=(-13994)) p11827x3_5 p11827x5_7
private theorem p11827x0_7 : Sum (page 11827) 0 216 (-13769) := join (a:=0) (n:=96) (m:=120) (z:=(-65027)) (w:=51258) p11827x0_3 p11827x3_7
private theorem r11827 : Mixed 11827 11828 := rect_one (certify (K:=382) (blocks:=216) (s:=(-1892)) (t:=(-13769)) (by decide +kernel) s11827x0_2 p11827x0_7 (by decide +kernel))
private theorem g11827 : Mixed 11828 11831 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s11831x0_1 : Sum (candidate 11831) 1 192 (-340) := checked (by decide +kernel)
private theorem s11831x1_2 : Sum (candidate 11831) 193 190 (-1571) := checked (by decide +kernel)
private theorem s11831x0_2 : Sum (candidate 11831) 1 382 (-1911) := join (a:=1) (n:=192) (m:=190) (z:=(-340)) (w:=(-1571)) s11831x0_1 s11831x1_2
private theorem p11831x0_1 : Sum (page 11831) 0 32 77892 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11831x1_2 : Sum (page 11831) 32 32 (-62749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11831x2_3 : Sum (page 11831) 64 32 (-80137) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11831x1_3 : Sum (page 11831) 32 64 (-142886) := join (a:=32) (n:=32) (m:=32) (z:=(-62749)) (w:=(-80137)) p11831x1_2 p11831x2_3
private theorem p11831x0_3 : Sum (page 11831) 0 96 (-64994) := join (a:=0) (n:=32) (m:=64) (z:=77892) (w:=(-142886)) p11831x0_1 p11831x1_3
private theorem p11831x3_4 : Sum (page 11831) 96 32 56790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11831x4_5 : Sum (page 11831) 128 32 8442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11831x3_5 : Sum (page 11831) 96 64 65232 := join (a:=96) (n:=32) (m:=32) (z:=56790) (w:=8442) p11831x3_4 p11831x4_5
private theorem p11831x5_6 : Sum (page 11831) 160 32 2708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11831x6_7 : Sum (page 11831) 192 24 (-16696) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11831x5_7 : Sum (page 11831) 160 56 (-13988) := join (a:=160) (n:=32) (m:=24) (z:=2708) (w:=(-16696)) p11831x5_6 p11831x6_7
private theorem p11831x3_7 : Sum (page 11831) 96 120 51244 := join (a:=96) (n:=64) (m:=56) (z:=65232) (w:=(-13988)) p11831x3_5 p11831x5_7
private theorem p11831x0_7 : Sum (page 11831) 0 216 (-13750) := join (a:=0) (n:=96) (m:=120) (z:=(-64994)) (w:=51244) p11831x0_3 p11831x3_7
private theorem r11831 : Mixed 11831 11832 := rect_one (certify (K:=382) (blocks:=216) (s:=(-1911)) (t:=(-13750)) (by decide +kernel) s11831x0_2 p11831x0_7 (by decide +kernel))
private theorem g11831 : Mixed 11832 11833 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s11833x0_1 : Sum (candidate 11833) 1 192 (-398) := checked (by decide +kernel)
private theorem s11833x1_2 : Sum (candidate 11833) 193 190 (-1598) := checked (by decide +kernel)
private theorem s11833x0_2 : Sum (candidate 11833) 1 382 (-1996) := join (a:=1) (n:=192) (m:=190) (z:=(-398)) (w:=(-1598)) s11833x0_1 s11833x1_2
private theorem p11833x0_1 : Sum (page 11833) 0 32 77805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11833x1_2 : Sum (page 11833) 32 32 (-62707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11833x2_3 : Sum (page 11833) 64 32 (-80100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11833x1_3 : Sum (page 11833) 32 64 (-142807) := join (a:=32) (n:=32) (m:=32) (z:=(-62707)) (w:=(-80100)) p11833x1_2 p11833x2_3
private theorem p11833x0_3 : Sum (page 11833) 0 96 (-65002) := join (a:=0) (n:=32) (m:=64) (z:=77805) (w:=(-142807)) p11833x0_1 p11833x1_3
private theorem p11833x3_4 : Sum (page 11833) 96 32 56848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11833x4_5 : Sum (page 11833) 128 32 8462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11833x3_5 : Sum (page 11833) 96 64 65310 := join (a:=96) (n:=32) (m:=32) (z:=56848) (w:=8462) p11833x3_4 p11833x4_5
private theorem p11833x5_6 : Sum (page 11833) 160 32 2731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11833x6_7 : Sum (page 11833) 192 24 (-16704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11833x5_7 : Sum (page 11833) 160 56 (-13973) := join (a:=160) (n:=32) (m:=24) (z:=2731) (w:=(-16704)) p11833x5_6 p11833x6_7
private theorem p11833x3_7 : Sum (page 11833) 96 120 51337 := join (a:=96) (n:=64) (m:=56) (z:=65310) (w:=(-13973)) p11833x3_5 p11833x5_7
private theorem p11833x0_7 : Sum (page 11833) 0 216 (-13665) := join (a:=0) (n:=96) (m:=120) (z:=(-65002)) (w:=51337) p11833x0_3 p11833x3_7
private theorem r11833 : Mixed 11833 11834 := rect_one (certify (K:=382) (blocks:=216) (s:=(-1996)) (t:=(-13665)) (by decide +kernel) s11833x0_2 p11833x0_7 (by decide +kernel))
private theorem g11833 : Mixed 11834 11839 := from_sparse (skip_interval (n:=5) (w:=0x2038101202) (by decide +kernel))
private theorem s11839x0_1 : Sum (candidate 11839) 1 192 (-413) := checked (by decide +kernel)
private theorem s11839x1_2 : Sum (candidate 11839) 193 189 (-1551) := checked (by decide +kernel)
private theorem s11839x0_2 : Sum (candidate 11839) 1 381 (-1964) := join (a:=1) (n:=192) (m:=189) (z:=(-413)) (w:=(-1551)) s11839x0_1 s11839x1_2
private theorem p11839x0_1 : Sum (page 11839) 0 32 77769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11839x1_2 : Sum (page 11839) 32 32 (-62641) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11839x2_3 : Sum (page 11839) 64 32 (-80044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11839x1_3 : Sum (page 11839) 32 64 (-142685) := join (a:=32) (n:=32) (m:=32) (z:=(-62641)) (w:=(-80044)) p11839x1_2 p11839x2_3
private theorem p11839x0_3 : Sum (page 11839) 0 96 (-64916) := join (a:=0) (n:=32) (m:=64) (z:=77769) (w:=(-142685)) p11839x0_1 p11839x1_3
private theorem p11839x3_4 : Sum (page 11839) 96 32 56812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11839x4_5 : Sum (page 11839) 128 32 8422 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11839x3_5 : Sum (page 11839) 96 64 65234 := join (a:=96) (n:=32) (m:=32) (z:=56812) (w:=8422) p11839x3_4 p11839x4_5
private theorem p11839x5_6 : Sum (page 11839) 160 32 2774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11839x6_7 : Sum (page 11839) 192 24 (-16748) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11839x5_7 : Sum (page 11839) 160 56 (-13974) := join (a:=160) (n:=32) (m:=24) (z:=2774) (w:=(-16748)) p11839x5_6 p11839x6_7
private theorem p11839x3_7 : Sum (page 11839) 96 120 51260 := join (a:=96) (n:=64) (m:=56) (z:=65234) (w:=(-13974)) p11839x3_5 p11839x5_7
private theorem p11839x0_7 : Sum (page 11839) 0 216 (-13656) := join (a:=0) (n:=96) (m:=120) (z:=(-64916)) (w:=51260) p11839x0_3 p11839x3_7
private theorem r11839 : Mixed 11839 11840 := rect_one (certify (K:=381) (blocks:=216) (s:=(-1964)) (t:=(-13656)) (by decide +kernel) s11839x0_2 p11839x0_7 (by decide +kernel))
private theorem g11839 : Mixed 11840 11863 := from_sparse (skip_interval (n:=23) (w:=0x83a04018088e10028083604038085208018080a04068080640) (by decide +kernel))
private theorem s11863x0_1 : Sum (candidate 11863) 1 192 (-392) := checked (by decide +kernel)
private theorem s11863x1_2 : Sum (candidate 11863) 193 189 (-1530) := checked (by decide +kernel)
private theorem s11863x0_2 : Sum (candidate 11863) 1 381 (-1922) := join (a:=1) (n:=192) (m:=189) (z:=(-392)) (w:=(-1530)) s11863x0_1 s11863x1_2
private theorem p11863x0_1 : Sum (page 11863) 0 32 77649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11863x1_2 : Sum (page 11863) 32 32 (-62570) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11863x2_3 : Sum (page 11863) 64 32 (-79933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11863x1_3 : Sum (page 11863) 32 64 (-142503) := join (a:=32) (n:=32) (m:=32) (z:=(-62570)) (w:=(-79933)) p11863x1_2 p11863x2_3
private theorem p11863x0_3 : Sum (page 11863) 0 96 (-64854) := join (a:=0) (n:=32) (m:=64) (z:=77649) (w:=(-142503)) p11863x0_1 p11863x1_3
private theorem p11863x3_4 : Sum (page 11863) 96 32 56594 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11863x4_5 : Sum (page 11863) 128 32 8415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11863x3_5 : Sum (page 11863) 96 64 65009 := join (a:=96) (n:=32) (m:=32) (z:=56594) (w:=8415) p11863x3_4 p11863x4_5
private theorem p11863x5_6 : Sum (page 11863) 160 32 2791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11863x6_7 : Sum (page 11863) 192 24 (-16644) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11863x5_7 : Sum (page 11863) 160 56 (-13853) := join (a:=160) (n:=32) (m:=24) (z:=2791) (w:=(-16644)) p11863x5_6 p11863x6_7
private theorem p11863x3_7 : Sum (page 11863) 96 120 51156 := join (a:=96) (n:=64) (m:=56) (z:=65009) (w:=(-13853)) p11863x3_5 p11863x5_7
private theorem p11863x0_7 : Sum (page 11863) 0 216 (-13698) := join (a:=0) (n:=96) (m:=120) (z:=(-64854)) (w:=51156) p11863x0_3 p11863x3_7
private theorem r11863 : Mixed 11863 11864 := rect_one (certify (K:=381) (blocks:=216) (s:=(-1922)) (t:=(-13698)) (by decide +kernel) s11863x0_2 p11863x0_7 (by decide +kernel))
private theorem g11863 : Mixed 11864 11867 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s11867x0_1 : Sum (candidate 11867) 1 192 (-381) := checked (by decide +kernel)
private theorem s11867x1_2 : Sum (candidate 11867) 193 188 (-1651) := checked (by decide +kernel)
private theorem s11867x0_2 : Sum (candidate 11867) 1 380 (-2032) := join (a:=1) (n:=192) (m:=188) (z:=(-381)) (w:=(-1651)) s11867x0_1 s11867x1_2
private theorem p11867x0_1 : Sum (page 11867) 0 32 77607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11867x1_2 : Sum (page 11867) 32 32 (-62540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11867x2_3 : Sum (page 11867) 64 32 (-79864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11867x1_3 : Sum (page 11867) 32 64 (-142404) := join (a:=32) (n:=32) (m:=32) (z:=(-62540)) (w:=(-79864)) p11867x1_2 p11867x2_3
private theorem p11867x0_3 : Sum (page 11867) 0 96 (-64797) := join (a:=0) (n:=32) (m:=64) (z:=77607) (w:=(-142404)) p11867x0_1 p11867x1_3
private theorem p11867x3_4 : Sum (page 11867) 96 32 56775 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11867x4_5 : Sum (page 11867) 128 32 8393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11867x3_5 : Sum (page 11867) 96 64 65168 := join (a:=96) (n:=32) (m:=32) (z:=56775) (w:=8393) p11867x3_4 p11867x4_5
private theorem p11867x5_6 : Sum (page 11867) 160 32 2765 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11867x6_7 : Sum (page 11867) 192 24 (-16683) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11867x5_7 : Sum (page 11867) 160 56 (-13918) := join (a:=160) (n:=32) (m:=24) (z:=2765) (w:=(-16683)) p11867x5_6 p11867x6_7
private theorem p11867x3_7 : Sum (page 11867) 96 120 51250 := join (a:=96) (n:=64) (m:=56) (z:=65168) (w:=(-13918)) p11867x3_5 p11867x5_7
private theorem p11867x0_7 : Sum (page 11867) 0 216 (-13547) := join (a:=0) (n:=96) (m:=120) (z:=(-64797)) (w:=51250) p11867x0_3 p11867x3_7
private theorem r11867 : Mixed 11867 11868 := rect_one (certify (K:=380) (blocks:=216) (s:=(-2032)) (t:=(-13547)) (by decide +kernel) s11867x0_2 p11867x0_7 (by decide +kernel))
private theorem g11867 : Mixed 11868 11881 := from_sparse (skip_interval (n:=13) (w:=0x8038080604098083e20048081604) (by decide +kernel))
private theorem s11881x0_1 : Sum (candidate 11881) 1 192 (-391) := checked (by decide +kernel)
private theorem s11881x1_2 : Sum (candidate 11881) 193 188 (-1480) := checked (by decide +kernel)
private theorem s11881x0_2 : Sum (candidate 11881) 1 380 (-1871) := join (a:=1) (n:=192) (m:=188) (z:=(-391)) (w:=(-1480)) s11881x0_1 s11881x1_2
private theorem p11881x0_1 : Sum (page 11881) 0 32 77496 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11881x1_2 : Sum (page 11881) 32 32 (-62403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11881x2_3 : Sum (page 11881) 64 32 (-79817) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11881x1_3 : Sum (page 11881) 32 64 (-142220) := join (a:=32) (n:=32) (m:=32) (z:=(-62403)) (w:=(-79817)) p11881x1_2 p11881x2_3
private theorem p11881x0_3 : Sum (page 11881) 0 96 (-64724) := join (a:=0) (n:=32) (m:=64) (z:=77496) (w:=(-142220)) p11881x0_1 p11881x1_3
private theorem p11881x3_4 : Sum (page 11881) 96 32 56552 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11881x4_5 : Sum (page 11881) 128 32 8410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11881x3_5 : Sum (page 11881) 96 64 64962 := join (a:=96) (n:=32) (m:=32) (z:=56552) (w:=8410) p11881x3_4 p11881x4_5
private theorem p11881x5_6 : Sum (page 11881) 160 32 2716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11881x6_7 : Sum (page 11881) 192 24 (-16662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11881x5_7 : Sum (page 11881) 160 56 (-13946) := join (a:=160) (n:=32) (m:=24) (z:=2716) (w:=(-16662)) p11881x5_6 p11881x6_7
private theorem p11881x3_7 : Sum (page 11881) 96 120 51016 := join (a:=96) (n:=64) (m:=56) (z:=64962) (w:=(-13946)) p11881x3_5 p11881x5_7
private theorem p11881x0_7 : Sum (page 11881) 0 216 (-13708) := join (a:=0) (n:=96) (m:=120) (z:=(-64724)) (w:=51016) p11881x0_3 p11881x3_7
private theorem r11881 : Mixed 11881 11882 := rect_one (certify (K:=380) (blocks:=216) (s:=(-1871)) (t:=(-13708)) (by decide +kernel) s11881x0_2 p11881x0_7 (by decide +kernel))
private theorem g11881 : Mixed 11882 11887 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s11887x0_1 : Sum (candidate 11887) 1 192 (-475) := checked (by decide +kernel)
private theorem s11887x1_2 : Sum (candidate 11887) 193 190 (-1592) := checked (by decide +kernel)
private theorem s11887x0_2 : Sum (candidate 11887) 1 382 (-2067) := join (a:=1) (n:=192) (m:=190) (z:=(-475)) (w:=(-1592)) s11887x0_1 s11887x1_2
private theorem p11887x0_1 : Sum (page 11887) 0 32 77448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11887x1_2 : Sum (page 11887) 32 32 (-62477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11887x2_3 : Sum (page 11887) 64 32 (-79706) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11887x1_3 : Sum (page 11887) 32 64 (-142183) := join (a:=32) (n:=32) (m:=32) (z:=(-62477)) (w:=(-79706)) p11887x1_2 p11887x2_3
private theorem p11887x0_3 : Sum (page 11887) 0 96 (-64735) := join (a:=0) (n:=32) (m:=64) (z:=77448) (w:=(-142183)) p11887x0_1 p11887x1_3
private theorem p11887x3_4 : Sum (page 11887) 96 32 56665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11887x4_5 : Sum (page 11887) 128 32 8338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11887x3_5 : Sum (page 11887) 96 64 65003 := join (a:=96) (n:=32) (m:=32) (z:=56665) (w:=8338) p11887x3_4 p11887x4_5
private theorem p11887x5_6 : Sum (page 11887) 160 32 2804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11887x6_7 : Sum (page 11887) 192 23 (-7880) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11887x5_7 : Sum (page 11887) 160 55 (-5076) := join (a:=160) (n:=32) (m:=23) (z:=2804) (w:=(-7880)) p11887x5_6 p11887x6_7
private theorem p11887x3_7 : Sum (page 11887) 96 119 59927 := join (a:=96) (n:=64) (m:=55) (z:=65003) (w:=(-5076)) p11887x3_5 p11887x5_7
private theorem p11887x0_7 : Sum (page 11887) 0 215 (-4808) := join (a:=0) (n:=96) (m:=119) (z:=(-64735)) (w:=59927) p11887x0_3 p11887x3_7
private theorem r11887 : Mixed 11887 11888 := rect_one (certify (K:=382) (blocks:=215) (s:=(-2067)) (t:=(-4808)) (by decide +kernel) s11887x0_2 p11887x0_7 (by decide +kernel))
private theorem g11887 : Mixed 11888 11897 := from_sparse (skip_interval (n:=9) (w:=0x8018080e04058081210) (by decide +kernel))
private theorem s11897x0_1 : Sum (candidate 11897) 1 192 (-343) := checked (by decide +kernel)
private theorem s11897x1_2 : Sum (candidate 11897) 193 189 (-1540) := checked (by decide +kernel)
private theorem s11897x0_2 : Sum (candidate 11897) 1 381 (-1883) := join (a:=1) (n:=192) (m:=189) (z:=(-343)) (w:=(-1540)) s11897x0_1 s11897x1_2
private theorem p11897x0_1 : Sum (page 11897) 0 32 77371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11897x1_2 : Sum (page 11897) 32 32 (-62352) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11897x2_3 : Sum (page 11897) 64 32 (-79628) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11897x1_3 : Sum (page 11897) 32 64 (-141980) := join (a:=32) (n:=32) (m:=32) (z:=(-62352)) (w:=(-79628)) p11897x1_2 p11897x2_3
private theorem p11897x0_3 : Sum (page 11897) 0 96 (-64609) := join (a:=0) (n:=32) (m:=64) (z:=77371) (w:=(-141980)) p11897x0_1 p11897x1_3
private theorem p11897x3_4 : Sum (page 11897) 96 32 56514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11897x4_5 : Sum (page 11897) 128 32 8382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11897x3_5 : Sum (page 11897) 96 64 64896 := join (a:=96) (n:=32) (m:=32) (z:=56514) (w:=8382) p11897x3_4 p11897x4_5
private theorem p11897x5_6 : Sum (page 11897) 160 32 2612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11897x6_7 : Sum (page 11897) 192 23 (-7873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11897x5_7 : Sum (page 11897) 160 55 (-5261) := join (a:=160) (n:=32) (m:=23) (z:=2612) (w:=(-7873)) p11897x5_6 p11897x6_7
private theorem p11897x3_7 : Sum (page 11897) 96 119 59635 := join (a:=96) (n:=64) (m:=55) (z:=64896) (w:=(-5261)) p11897x3_5 p11897x5_7
private theorem p11897x0_7 : Sum (page 11897) 0 215 (-4974) := join (a:=0) (n:=96) (m:=119) (z:=(-64609)) (w:=59635) p11897x0_3 p11897x3_7
private theorem r11897 : Mixed 11897 11898 := rect_one (certify (K:=381) (blocks:=215) (s:=(-1883)) (t:=(-4974)) (by decide +kernel) s11897x0_2 p11897x0_7 (by decide +kernel))
private theorem g11897 : Mixed 11898 11903 := from_sparse (skip_interval (n:=5) (w:=0x2018109202) (by decide +kernel))
private theorem s11903x0_1 : Sum (candidate 11903) 1 192 (-416) := checked (by decide +kernel)
private theorem s11903x1_2 : Sum (candidate 11903) 193 189 (-1601) := checked (by decide +kernel)
private theorem s11903x0_2 : Sum (candidate 11903) 1 381 (-2017) := join (a:=1) (n:=192) (m:=189) (z:=(-416)) (w:=(-1601)) s11903x0_1 s11903x1_2
private theorem p11903x0_1 : Sum (page 11903) 0 32 77401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11903x1_2 : Sum (page 11903) 32 32 (-62339) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11903x2_3 : Sum (page 11903) 64 32 (-79652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11903x1_3 : Sum (page 11903) 32 64 (-141991) := join (a:=32) (n:=32) (m:=32) (z:=(-62339)) (w:=(-79652)) p11903x1_2 p11903x2_3
private theorem p11903x0_3 : Sum (page 11903) 0 96 (-64590) := join (a:=0) (n:=32) (m:=64) (z:=77401) (w:=(-141991)) p11903x0_1 p11903x1_3
private theorem p11903x3_4 : Sum (page 11903) 96 32 56515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11903x4_5 : Sum (page 11903) 128 32 8403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11903x3_5 : Sum (page 11903) 96 64 64918 := join (a:=96) (n:=32) (m:=32) (z:=56515) (w:=8403) p11903x3_4 p11903x4_5
private theorem p11903x5_6 : Sum (page 11903) 160 32 2707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11903x6_7 : Sum (page 11903) 192 23 (-7875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11903x5_7 : Sum (page 11903) 160 55 (-5168) := join (a:=160) (n:=32) (m:=23) (z:=2707) (w:=(-7875)) p11903x5_6 p11903x6_7
private theorem p11903x3_7 : Sum (page 11903) 96 119 59750 := join (a:=96) (n:=64) (m:=55) (z:=64918) (w:=(-5168)) p11903x3_5 p11903x5_7
private theorem p11903x0_7 : Sum (page 11903) 0 215 (-4840) := join (a:=0) (n:=96) (m:=119) (z:=(-64590)) (w:=59750) p11903x0_3 p11903x3_7
private theorem r11903 : Mixed 11903 11904 := rect_one (certify (K:=381) (blocks:=215) (s:=(-2017)) (t:=(-4840)) (by decide +kernel) s11903x0_2 p11903x0_7 (by decide +kernel))
private theorem g11903 : Mixed 11904 11909 := from_sparse (skip_interval (n:=5) (w:=0x4188080a5d) (by decide +kernel))
private theorem s11909x0_1 : Sum (candidate 11909) 1 192 (-460) := checked (by decide +kernel)
private theorem s11909x1_2 : Sum (candidate 11909) 193 189 (-1469) := checked (by decide +kernel)
private theorem s11909x0_2 : Sum (candidate 11909) 1 381 (-1929) := join (a:=1) (n:=192) (m:=189) (z:=(-460)) (w:=(-1469)) s11909x0_1 s11909x1_2
private theorem p11909x0_1 : Sum (page 11909) 0 32 77378 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11909x1_2 : Sum (page 11909) 32 32 (-62367) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11909x2_3 : Sum (page 11909) 64 32 (-79657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11909x1_3 : Sum (page 11909) 32 64 (-142024) := join (a:=32) (n:=32) (m:=32) (z:=(-62367)) (w:=(-79657)) p11909x1_2 p11909x2_3
private theorem p11909x0_3 : Sum (page 11909) 0 96 (-64646) := join (a:=0) (n:=32) (m:=64) (z:=77378) (w:=(-142024)) p11909x0_1 p11909x1_3
private theorem p11909x3_4 : Sum (page 11909) 96 32 56445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11909x4_5 : Sum (page 11909) 128 32 8366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11909x3_5 : Sum (page 11909) 96 64 64811 := join (a:=96) (n:=32) (m:=32) (z:=56445) (w:=8366) p11909x3_4 p11909x4_5
private theorem p11909x5_6 : Sum (page 11909) 160 32 2777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11909x6_7 : Sum (page 11909) 192 23 (-7870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11909x5_7 : Sum (page 11909) 160 55 (-5093) := join (a:=160) (n:=32) (m:=23) (z:=2777) (w:=(-7870)) p11909x5_6 p11909x6_7
private theorem p11909x3_7 : Sum (page 11909) 96 119 59718 := join (a:=96) (n:=64) (m:=55) (z:=64811) (w:=(-5093)) p11909x3_5 p11909x5_7
private theorem p11909x0_7 : Sum (page 11909) 0 215 (-4928) := join (a:=0) (n:=96) (m:=119) (z:=(-64646)) (w:=59718) p11909x0_3 p11909x3_7
private theorem r11909 : Mixed 11909 11910 := rect_one (certify (K:=381) (blocks:=215) (s:=(-1929)) (t:=(-4928)) (by decide +kernel) s11909x0_2 p11909x0_7 (by decide +kernel))
private theorem g11909 : Mixed 11910 11923 := from_sparse (skip_interval (n:=13) (w:=0x2038400602088100a02018205602) (by decide +kernel))
private theorem s11923x0_1 : Sum (candidate 11923) 1 192 (-238) := checked (by decide +kernel)
private theorem s11923x1_2 : Sum (candidate 11923) 193 188 (-1697) := checked (by decide +kernel)
private theorem s11923x0_2 : Sum (candidate 11923) 1 380 (-1935) := join (a:=1) (n:=192) (m:=188) (z:=(-238)) (w:=(-1697)) s11923x0_1 s11923x1_2
private theorem p11923x0_1 : Sum (page 11923) 0 32 77234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11923x1_2 : Sum (page 11923) 32 32 (-62177) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11923x2_3 : Sum (page 11923) 64 32 (-79493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11923x1_3 : Sum (page 11923) 32 64 (-141670) := join (a:=32) (n:=32) (m:=32) (z:=(-62177)) (w:=(-79493)) p11923x1_2 p11923x2_3
private theorem p11923x0_3 : Sum (page 11923) 0 96 (-64436) := join (a:=0) (n:=32) (m:=64) (z:=77234) (w:=(-141670)) p11923x0_1 p11923x1_3
private theorem p11923x3_4 : Sum (page 11923) 96 32 56410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11923x4_5 : Sum (page 11923) 128 32 8379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11923x3_5 : Sum (page 11923) 96 64 64789 := join (a:=96) (n:=32) (m:=32) (z:=56410) (w:=8379) p11923x3_4 p11923x4_5
private theorem p11923x5_6 : Sum (page 11923) 160 32 2592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11923x6_7 : Sum (page 11923) 192 23 (-7849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11923x5_7 : Sum (page 11923) 160 55 (-5257) := join (a:=160) (n:=32) (m:=23) (z:=2592) (w:=(-7849)) p11923x5_6 p11923x6_7
private theorem p11923x3_7 : Sum (page 11923) 96 119 59532 := join (a:=96) (n:=64) (m:=55) (z:=64789) (w:=(-5257)) p11923x3_5 p11923x5_7
private theorem p11923x0_7 : Sum (page 11923) 0 215 (-4904) := join (a:=0) (n:=96) (m:=119) (z:=(-64436)) (w:=59532) p11923x0_3 p11923x3_7
private theorem r11923 : Mixed 11923 11924 := rect_one (certify (K:=380) (blocks:=215) (s:=(-1935)) (t:=(-4904)) (by decide +kernel) s11923x0_2 p11923x0_7 (by decide +kernel))
private theorem g11923 : Mixed 11924 11927 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s11927x0_1 : Sum (candidate 11927) 1 192 (-387) := checked (by decide +kernel)
private theorem s11927x1_2 : Sum (candidate 11927) 193 188 (-1509) := checked (by decide +kernel)
private theorem s11927x0_2 : Sum (candidate 11927) 1 380 (-1896) := join (a:=1) (n:=192) (m:=188) (z:=(-387)) (w:=(-1509)) s11927x0_1 s11927x1_2
private theorem p11927x0_1 : Sum (page 11927) 0 32 77244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11927x1_2 : Sum (page 11927) 32 32 (-62286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11927x2_3 : Sum (page 11927) 64 32 (-79460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11927x1_3 : Sum (page 11927) 32 64 (-141746) := join (a:=32) (n:=32) (m:=32) (z:=(-62286)) (w:=(-79460)) p11927x1_2 p11927x2_3
private theorem p11927x0_3 : Sum (page 11927) 0 96 (-64502) := join (a:=0) (n:=32) (m:=64) (z:=77244) (w:=(-141746)) p11927x0_1 p11927x1_3
private theorem p11927x3_4 : Sum (page 11927) 96 32 56397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11927x4_5 : Sum (page 11927) 128 32 8347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11927x3_5 : Sum (page 11927) 96 64 64744 := join (a:=96) (n:=32) (m:=32) (z:=56397) (w:=8347) p11927x3_4 p11927x4_5
private theorem p11927x5_6 : Sum (page 11927) 160 32 2689 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11927x6_7 : Sum (page 11927) 192 23 (-7874) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11927x5_7 : Sum (page 11927) 160 55 (-5185) := join (a:=160) (n:=32) (m:=23) (z:=2689) (w:=(-7874)) p11927x5_6 p11927x6_7
private theorem p11927x3_7 : Sum (page 11927) 96 119 59559 := join (a:=96) (n:=64) (m:=55) (z:=64744) (w:=(-5185)) p11927x3_5 p11927x5_7
private theorem p11927x0_7 : Sum (page 11927) 0 215 (-4943) := join (a:=0) (n:=96) (m:=119) (z:=(-64502)) (w:=59559) p11927x0_3 p11927x3_7
private theorem r11927 : Mixed 11927 11928 := rect_one (certify (K:=380) (blocks:=215) (s:=(-1896)) (t:=(-4943)) (by decide +kernel) s11927x0_2 p11927x0_7 (by decide +kernel))
private theorem g11927 : Mixed 11928 11933 := from_sparse (skip_interval (n:=5) (w:=0x4018089e08) (by decide +kernel))
private theorem s11933x0_1 : Sum (candidate 11933) 1 192 (-508) := checked (by decide +kernel)
private theorem s11933x1_2 : Sum (candidate 11933) 193 188 (-1376) := checked (by decide +kernel)
private theorem s11933x0_2 : Sum (candidate 11933) 1 380 (-1884) := join (a:=1) (n:=192) (m:=188) (z:=(-508)) (w:=(-1376)) s11933x0_1 s11933x1_2
private theorem p11933x0_1 : Sum (page 11933) 0 32 77133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11933x1_2 : Sum (page 11933) 32 32 (-62218) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11933x2_3 : Sum (page 11933) 64 32 (-79471) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11933x1_3 : Sum (page 11933) 32 64 (-141689) := join (a:=32) (n:=32) (m:=32) (z:=(-62218)) (w:=(-79471)) p11933x1_2 p11933x2_3
private theorem p11933x0_3 : Sum (page 11933) 0 96 (-64556) := join (a:=0) (n:=32) (m:=64) (z:=77133) (w:=(-141689)) p11933x0_1 p11933x1_3
private theorem p11933x3_4 : Sum (page 11933) 96 32 56321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11933x4_5 : Sum (page 11933) 128 32 8356 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11933x3_5 : Sum (page 11933) 96 64 64677 := join (a:=96) (n:=32) (m:=32) (z:=56321) (w:=8356) p11933x3_4 p11933x4_5
private theorem p11933x5_6 : Sum (page 11933) 160 32 2761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11933x6_7 : Sum (page 11933) 192 23 (-7837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11933x5_7 : Sum (page 11933) 160 55 (-5076) := join (a:=160) (n:=32) (m:=23) (z:=2761) (w:=(-7837)) p11933x5_6 p11933x6_7
private theorem p11933x3_7 : Sum (page 11933) 96 119 59601 := join (a:=96) (n:=64) (m:=55) (z:=64677) (w:=(-5076)) p11933x3_5 p11933x5_7
private theorem p11933x0_7 : Sum (page 11933) 0 215 (-4955) := join (a:=0) (n:=96) (m:=119) (z:=(-64556)) (w:=59601) p11933x0_3 p11933x3_7
private theorem r11933 : Mixed 11933 11934 := rect_one (certify (K:=380) (blocks:=215) (s:=(-1884)) (t:=(-4955)) (by decide +kernel) s11933x0_2 p11933x0_7 (by decide +kernel))
private theorem g11933 : Mixed 11934 11939 := from_sparse (skip_interval (n:=5) (w:=0x2018800a02) (by decide +kernel))
private theorem s11939x0_1 : Sum (candidate 11939) 1 192 (-629) := checked (by decide +kernel)
private theorem s11939x1_2 : Sum (candidate 11939) 193 188 (-1416) := checked (by decide +kernel)
private theorem s11939x0_2 : Sum (candidate 11939) 1 380 (-2045) := join (a:=1) (n:=192) (m:=188) (z:=(-629)) (w:=(-1416)) s11939x0_1 s11939x1_2
private theorem p11939x0_1 : Sum (page 11939) 0 32 77202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11939x1_2 : Sum (page 11939) 32 32 (-62251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11939x2_3 : Sum (page 11939) 64 32 (-79459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11939x1_3 : Sum (page 11939) 32 64 (-141710) := join (a:=32) (n:=32) (m:=32) (z:=(-62251)) (w:=(-79459)) p11939x1_2 p11939x2_3
private theorem p11939x0_3 : Sum (page 11939) 0 96 (-64508) := join (a:=0) (n:=32) (m:=64) (z:=77202) (w:=(-141710)) p11939x0_1 p11939x1_3
private theorem p11939x3_4 : Sum (page 11939) 96 32 56388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11939x4_5 : Sum (page 11939) 128 32 8365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11939x3_5 : Sum (page 11939) 96 64 64753 := join (a:=96) (n:=32) (m:=32) (z:=56388) (w:=8365) p11939x3_4 p11939x4_5
private theorem p11939x5_6 : Sum (page 11939) 160 32 2798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11939x6_7 : Sum (page 11939) 192 23 (-7837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11939x5_7 : Sum (page 11939) 160 55 (-5039) := join (a:=160) (n:=32) (m:=23) (z:=2798) (w:=(-7837)) p11939x5_6 p11939x6_7
private theorem p11939x3_7 : Sum (page 11939) 96 119 59714 := join (a:=96) (n:=64) (m:=55) (z:=64753) (w:=(-5039)) p11939x3_5 p11939x5_7
private theorem p11939x0_7 : Sum (page 11939) 0 215 (-4794) := join (a:=0) (n:=96) (m:=119) (z:=(-64508)) (w:=59714) p11939x0_3 p11939x3_7
private theorem r11939 : Mixed 11939 11940 := rect_one (certify (K:=380) (blocks:=215) (s:=(-2045)) (t:=(-4794)) (by decide +kernel) s11939x0_2 p11939x0_7 (by decide +kernel))
private theorem g11939 : Mixed 11940 11941 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s11941x0_1 : Sum (candidate 11941) 1 192 (-583) := checked (by decide +kernel)
private theorem s11941x1_2 : Sum (candidate 11941) 193 188 (-1456) := checked (by decide +kernel)
private theorem s11941x0_2 : Sum (candidate 11941) 1 380 (-2039) := join (a:=1) (n:=192) (m:=188) (z:=(-583)) (w:=(-1456)) s11941x0_1 s11941x1_2
private theorem p11941x0_1 : Sum (page 11941) 0 32 77116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11941x1_2 : Sum (page 11941) 32 32 (-62150) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11941x2_3 : Sum (page 11941) 64 32 (-79357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11941x1_3 : Sum (page 11941) 32 64 (-141507) := join (a:=32) (n:=32) (m:=32) (z:=(-62150)) (w:=(-79357)) p11941x1_2 p11941x2_3
private theorem p11941x0_3 : Sum (page 11941) 0 96 (-64391) := join (a:=0) (n:=32) (m:=64) (z:=77116) (w:=(-141507)) p11941x0_1 p11941x1_3
private theorem p11941x3_4 : Sum (page 11941) 96 32 56334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11941x4_5 : Sum (page 11941) 128 32 8345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11941x3_5 : Sum (page 11941) 96 64 64679 := join (a:=96) (n:=32) (m:=32) (z:=56334) (w:=8345) p11941x3_4 p11941x4_5
private theorem p11941x5_6 : Sum (page 11941) 160 32 2714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11941x6_7 : Sum (page 11941) 192 23 (-7802) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11941x5_7 : Sum (page 11941) 160 55 (-5088) := join (a:=160) (n:=32) (m:=23) (z:=2714) (w:=(-7802)) p11941x5_6 p11941x6_7
private theorem p11941x3_7 : Sum (page 11941) 96 119 59591 := join (a:=96) (n:=64) (m:=55) (z:=64679) (w:=(-5088)) p11941x3_5 p11941x5_7
private theorem p11941x0_7 : Sum (page 11941) 0 215 (-4800) := join (a:=0) (n:=96) (m:=119) (z:=(-64391)) (w:=59591) p11941x0_3 p11941x3_7
private theorem r11941 : Mixed 11941 11942 := rect_one (certify (K:=380) (blocks:=215) (s:=(-2039)) (t:=(-4800)) (by decide +kernel) s11941x0_2 p11941x0_7 (by decide +kernel))
private theorem g11941 : Mixed 11942 11953 := from_sparse (skip_interval (n:=11) (w:=0x402202018101a02028201202) (by decide +kernel))
private theorem s11953x0_1 : Sum (candidate 11953) 1 192 (-227) := checked (by decide +kernel)
private theorem s11953x1_2 : Sum (candidate 11953) 193 188 (-1649) := checked (by decide +kernel)
private theorem s11953x0_2 : Sum (candidate 11953) 1 380 (-1876) := join (a:=1) (n:=192) (m:=188) (z:=(-227)) (w:=(-1649)) s11953x0_1 s11953x1_2
private theorem p11953x0_1 : Sum (page 11953) 0 32 77095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11953x1_2 : Sum (page 11953) 32 32 (-62142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11953x2_3 : Sum (page 11953) 64 32 (-79352) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11953x1_3 : Sum (page 11953) 32 64 (-141494) := join (a:=32) (n:=32) (m:=32) (z:=(-62142)) (w:=(-79352)) p11953x1_2 p11953x2_3
private theorem p11953x0_3 : Sum (page 11953) 0 96 (-64399) := join (a:=0) (n:=32) (m:=64) (z:=77095) (w:=(-141494)) p11953x0_1 p11953x1_3
private theorem p11953x3_4 : Sum (page 11953) 96 32 56269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11953x4_5 : Sum (page 11953) 128 32 8348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11953x3_5 : Sum (page 11953) 96 64 64617 := join (a:=96) (n:=32) (m:=32) (z:=56269) (w:=8348) p11953x3_4 p11953x4_5
private theorem p11953x5_6 : Sum (page 11953) 160 32 2652 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11953x6_7 : Sum (page 11953) 192 23 (-7833) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11953x5_7 : Sum (page 11953) 160 55 (-5181) := join (a:=160) (n:=32) (m:=23) (z:=2652) (w:=(-7833)) p11953x5_6 p11953x6_7
private theorem p11953x3_7 : Sum (page 11953) 96 119 59436 := join (a:=96) (n:=64) (m:=55) (z:=64617) (w:=(-5181)) p11953x3_5 p11953x5_7
private theorem p11953x0_7 : Sum (page 11953) 0 215 (-4963) := join (a:=0) (n:=96) (m:=119) (z:=(-64399)) (w:=59436) p11953x0_3 p11953x3_7
private theorem r11953 : Mixed 11953 11954 := rect_one (certify (K:=380) (blocks:=215) (s:=(-1876)) (t:=(-4963)) (by decide +kernel) s11953x0_2 p11953x0_7 (by decide +kernel))
private theorem g11953 : Mixed 11954 11959 := from_sparse (skip_interval (n:=5) (w:=0x2058100602) (by decide +kernel))
private theorem h0_1 : Mixed 11497 11498 := r11497
private theorem h1_2 : Mixed 11498 11503 := g11497
private theorem h2_3 : Mixed 11503 11504 := r11503
private theorem h1_3 : Mixed 11498 11504 := mixed_join (b:=11503) h1_2 h2_3
private theorem h0_3 : Mixed 11497 11504 := mixed_join (b:=11498) h0_1 h1_3
private theorem h3_4 : Mixed 11504 11519 := g11503
private theorem h4_5 : Mixed 11519 11520 := r11519
private theorem h5_6 : Mixed 11520 11527 := g11519
private theorem h4_6 : Mixed 11519 11527 := mixed_join (b:=11520) h4_5 h5_6
private theorem h3_6 : Mixed 11504 11527 := mixed_join (b:=11519) h3_4 h4_6
private theorem h0_6 : Mixed 11497 11527 := mixed_join (b:=11504) h0_3 h3_6
private theorem h6_7 : Mixed 11527 11528 := r11527
private theorem h7_8 : Mixed 11528 11549 := g11527
private theorem h8_9 : Mixed 11549 11550 := r11549
private theorem h7_9 : Mixed 11528 11550 := mixed_join (b:=11549) h7_8 h8_9
private theorem h6_9 : Mixed 11527 11550 := mixed_join (b:=11528) h6_7 h7_9
private theorem h9_10 : Mixed 11550 11551 := g11549
private theorem h10_11 : Mixed 11551 11552 := r11551
private theorem h11_12 : Mixed 11552 11579 := g11551
private theorem h10_12 : Mixed 11551 11579 := mixed_join (b:=11552) h10_11 h11_12
private theorem h9_12 : Mixed 11550 11579 := mixed_join (b:=11551) h9_10 h10_12
private theorem h6_12 : Mixed 11527 11579 := mixed_join (b:=11550) h6_9 h9_12
private theorem h0_12 : Mixed 11497 11579 := mixed_join (b:=11527) h0_6 h6_12
private theorem h12_13 : Mixed 11579 11580 := r11579
private theorem h13_14 : Mixed 11580 11587 := g11579
private theorem h14_15 : Mixed 11587 11588 := r11587
private theorem h13_15 : Mixed 11580 11588 := mixed_join (b:=11587) h13_14 h14_15
private theorem h12_15 : Mixed 11579 11588 := mixed_join (b:=11580) h12_13 h13_15
private theorem h15_16 : Mixed 11588 11593 := g11587
private theorem h16_17 : Mixed 11593 11594 := r11593
private theorem h17_18 : Mixed 11594 11597 := g11593
private theorem h16_18 : Mixed 11593 11597 := mixed_join (b:=11594) h16_17 h17_18
private theorem h15_18 : Mixed 11588 11597 := mixed_join (b:=11593) h15_16 h16_18
private theorem h12_18 : Mixed 11579 11597 := mixed_join (b:=11588) h12_15 h15_18
private theorem h18_19 : Mixed 11597 11598 := r11597
private theorem h19_20 : Mixed 11598 11617 := g11597
private theorem h20_21 : Mixed 11617 11618 := r11617
private theorem h19_21 : Mixed 11598 11618 := mixed_join (b:=11617) h19_20 h20_21
private theorem h18_21 : Mixed 11597 11618 := mixed_join (b:=11598) h18_19 h19_21
private theorem h21_22 : Mixed 11618 11621 := g11617
private theorem h22_23 : Mixed 11621 11622 := r11621
private theorem h23_24 : Mixed 11622 11633 := g11621
private theorem h22_24 : Mixed 11621 11633 := mixed_join (b:=11622) h22_23 h23_24
private theorem h21_24 : Mixed 11618 11633 := mixed_join (b:=11621) h21_22 h22_24
private theorem h18_24 : Mixed 11597 11633 := mixed_join (b:=11618) h18_21 h21_24
private theorem h12_24 : Mixed 11579 11633 := mixed_join (b:=11597) h12_18 h18_24
private theorem h0_24 : Mixed 11497 11633 := mixed_join (b:=11579) h0_12 h12_24
private theorem h24_25 : Mixed 11633 11634 := r11633
private theorem h25_26 : Mixed 11634 11657 := g11633
private theorem h26_27 : Mixed 11657 11658 := r11657
private theorem h25_27 : Mixed 11634 11658 := mixed_join (b:=11657) h25_26 h26_27
private theorem h24_27 : Mixed 11633 11658 := mixed_join (b:=11634) h24_25 h25_27
private theorem h27_28 : Mixed 11658 11677 := g11657
private theorem h28_29 : Mixed 11677 11678 := r11677
private theorem h29_30 : Mixed 11678 11681 := g11677
private theorem h28_30 : Mixed 11677 11681 := mixed_join (b:=11678) h28_29 h29_30
private theorem h27_30 : Mixed 11658 11681 := mixed_join (b:=11677) h27_28 h28_30
private theorem h24_30 : Mixed 11633 11681 := mixed_join (b:=11658) h24_27 h27_30
private theorem h30_31 : Mixed 11681 11682 := r11681
private theorem h31_32 : Mixed 11682 11689 := g11681
private theorem h32_33 : Mixed 11689 11690 := r11689
private theorem h31_33 : Mixed 11682 11690 := mixed_join (b:=11689) h31_32 h32_33
private theorem h30_33 : Mixed 11681 11690 := mixed_join (b:=11682) h30_31 h31_33
private theorem h33_34 : Mixed 11690 11699 := g11689
private theorem h34_35 : Mixed 11699 11700 := r11699
private theorem h35_36 : Mixed 11700 11701 := g11699
private theorem h34_36 : Mixed 11699 11701 := mixed_join (b:=11700) h34_35 h35_36
private theorem h33_36 : Mixed 11690 11701 := mixed_join (b:=11699) h33_34 h34_36
private theorem h30_36 : Mixed 11681 11701 := mixed_join (b:=11690) h30_33 h33_36
private theorem h24_36 : Mixed 11633 11701 := mixed_join (b:=11681) h24_30 h30_36
private theorem h36_37 : Mixed 11701 11702 := r11701
private theorem h37_38 : Mixed 11702 11717 := g11701
private theorem h38_39 : Mixed 11717 11718 := r11717
private theorem h37_39 : Mixed 11702 11718 := mixed_join (b:=11717) h37_38 h38_39
private theorem h36_39 : Mixed 11701 11718 := mixed_join (b:=11702) h36_37 h37_39
private theorem h39_40 : Mixed 11718 11719 := g11717
private theorem h40_41 : Mixed 11719 11720 := r11719
private theorem h41_42 : Mixed 11720 11731 := g11719
private theorem h40_42 : Mixed 11719 11731 := mixed_join (b:=11720) h40_41 h41_42
private theorem h39_42 : Mixed 11718 11731 := mixed_join (b:=11719) h39_40 h40_42
private theorem h36_42 : Mixed 11701 11731 := mixed_join (b:=11718) h36_39 h39_42
private theorem h42_43 : Mixed 11731 11732 := r11731
private theorem h43_44 : Mixed 11732 11743 := g11731
private theorem h44_45 : Mixed 11743 11744 := r11743
private theorem h43_45 : Mixed 11732 11744 := mixed_join (b:=11743) h43_44 h44_45
private theorem h42_45 : Mixed 11731 11744 := mixed_join (b:=11732) h42_43 h43_45
private theorem h45_46 : Mixed 11744 11777 := g11743
private theorem h46_47 : Mixed 11777 11778 := r11777
private theorem h47_48 : Mixed 11778 11779 := g11777
private theorem h46_48 : Mixed 11777 11779 := mixed_join (b:=11778) h46_47 h47_48
private theorem h45_48 : Mixed 11744 11779 := mixed_join (b:=11777) h45_46 h46_48
private theorem h42_48 : Mixed 11731 11779 := mixed_join (b:=11744) h42_45 h45_48
private theorem h36_48 : Mixed 11701 11779 := mixed_join (b:=11731) h36_42 h42_48
private theorem h24_48 : Mixed 11633 11779 := mixed_join (b:=11701) h24_36 h36_48
private theorem h0_48 : Mixed 11497 11779 := mixed_join (b:=11633) h0_24 h24_48
private theorem h48_49 : Mixed 11779 11780 := r11779
private theorem h49_50 : Mixed 11780 11783 := g11779
private theorem h50_51 : Mixed 11783 11784 := r11783
private theorem h49_51 : Mixed 11780 11784 := mixed_join (b:=11783) h49_50 h50_51
private theorem h48_51 : Mixed 11779 11784 := mixed_join (b:=11780) h48_49 h49_51
private theorem h51_52 : Mixed 11784 11789 := g11783
private theorem h52_53 : Mixed 11789 11790 := r11789
private theorem h53_54 : Mixed 11790 11801 := g11789
private theorem h52_54 : Mixed 11789 11801 := mixed_join (b:=11790) h52_53 h53_54
private theorem h51_54 : Mixed 11784 11801 := mixed_join (b:=11789) h51_52 h52_54
private theorem h48_54 : Mixed 11779 11801 := mixed_join (b:=11784) h48_51 h51_54
private theorem h54_55 : Mixed 11801 11802 := r11801
private theorem h55_56 : Mixed 11802 11807 := g11801
private theorem h56_57 : Mixed 11807 11808 := r11807
private theorem h55_57 : Mixed 11802 11808 := mixed_join (b:=11807) h55_56 h56_57
private theorem h54_57 : Mixed 11801 11808 := mixed_join (b:=11802) h54_55 h55_57
private theorem h57_58 : Mixed 11808 11813 := g11807
private theorem h58_59 : Mixed 11813 11814 := r11813
private theorem h59_60 : Mixed 11814 11821 := g11813
private theorem h58_60 : Mixed 11813 11821 := mixed_join (b:=11814) h58_59 h59_60
private theorem h57_60 : Mixed 11808 11821 := mixed_join (b:=11813) h57_58 h58_60
private theorem h54_60 : Mixed 11801 11821 := mixed_join (b:=11808) h54_57 h57_60
private theorem h48_60 : Mixed 11779 11821 := mixed_join (b:=11801) h48_54 h54_60
private theorem h60_61 : Mixed 11821 11822 := r11821
private theorem h61_62 : Mixed 11822 11827 := g11821
private theorem h62_63 : Mixed 11827 11828 := r11827
private theorem h61_63 : Mixed 11822 11828 := mixed_join (b:=11827) h61_62 h62_63
private theorem h60_63 : Mixed 11821 11828 := mixed_join (b:=11822) h60_61 h61_63
private theorem h63_64 : Mixed 11828 11831 := g11827
private theorem h64_65 : Mixed 11831 11832 := r11831
private theorem h65_66 : Mixed 11832 11833 := g11831
private theorem h64_66 : Mixed 11831 11833 := mixed_join (b:=11832) h64_65 h65_66
private theorem h63_66 : Mixed 11828 11833 := mixed_join (b:=11831) h63_64 h64_66
private theorem h60_66 : Mixed 11821 11833 := mixed_join (b:=11828) h60_63 h63_66
private theorem h66_67 : Mixed 11833 11834 := r11833
private theorem h67_68 : Mixed 11834 11839 := g11833
private theorem h68_69 : Mixed 11839 11840 := r11839
private theorem h67_69 : Mixed 11834 11840 := mixed_join (b:=11839) h67_68 h68_69
private theorem h66_69 : Mixed 11833 11840 := mixed_join (b:=11834) h66_67 h67_69
private theorem h69_70 : Mixed 11840 11863 := g11839
private theorem h70_71 : Mixed 11863 11864 := r11863
private theorem h71_72 : Mixed 11864 11867 := g11863
private theorem h70_72 : Mixed 11863 11867 := mixed_join (b:=11864) h70_71 h71_72
private theorem h69_72 : Mixed 11840 11867 := mixed_join (b:=11863) h69_70 h70_72
private theorem h66_72 : Mixed 11833 11867 := mixed_join (b:=11840) h66_69 h69_72
private theorem h60_72 : Mixed 11821 11867 := mixed_join (b:=11833) h60_66 h66_72
private theorem h48_72 : Mixed 11779 11867 := mixed_join (b:=11821) h48_60 h60_72
private theorem h72_73 : Mixed 11867 11868 := r11867
private theorem h73_74 : Mixed 11868 11881 := g11867
private theorem h74_75 : Mixed 11881 11882 := r11881
private theorem h73_75 : Mixed 11868 11882 := mixed_join (b:=11881) h73_74 h74_75
private theorem h72_75 : Mixed 11867 11882 := mixed_join (b:=11868) h72_73 h73_75
private theorem h75_76 : Mixed 11882 11887 := g11881
private theorem h76_77 : Mixed 11887 11888 := r11887
private theorem h77_78 : Mixed 11888 11897 := g11887
private theorem h76_78 : Mixed 11887 11897 := mixed_join (b:=11888) h76_77 h77_78
private theorem h75_78 : Mixed 11882 11897 := mixed_join (b:=11887) h75_76 h76_78
private theorem h72_78 : Mixed 11867 11897 := mixed_join (b:=11882) h72_75 h75_78
private theorem h78_79 : Mixed 11897 11898 := r11897
private theorem h79_80 : Mixed 11898 11903 := g11897
private theorem h80_81 : Mixed 11903 11904 := r11903
private theorem h79_81 : Mixed 11898 11904 := mixed_join (b:=11903) h79_80 h80_81
private theorem h78_81 : Mixed 11897 11904 := mixed_join (b:=11898) h78_79 h79_81
private theorem h81_82 : Mixed 11904 11909 := g11903
private theorem h82_83 : Mixed 11909 11910 := r11909
private theorem h83_84 : Mixed 11910 11923 := g11909
private theorem h82_84 : Mixed 11909 11923 := mixed_join (b:=11910) h82_83 h83_84
private theorem h81_84 : Mixed 11904 11923 := mixed_join (b:=11909) h81_82 h82_84
private theorem h78_84 : Mixed 11897 11923 := mixed_join (b:=11904) h78_81 h81_84
private theorem h72_84 : Mixed 11867 11923 := mixed_join (b:=11897) h72_78 h78_84
private theorem h84_85 : Mixed 11923 11924 := r11923
private theorem h85_86 : Mixed 11924 11927 := g11923
private theorem h86_87 : Mixed 11927 11928 := r11927
private theorem h85_87 : Mixed 11924 11928 := mixed_join (b:=11927) h85_86 h86_87
private theorem h84_87 : Mixed 11923 11928 := mixed_join (b:=11924) h84_85 h85_87
private theorem h87_88 : Mixed 11928 11933 := g11927
private theorem h88_89 : Mixed 11933 11934 := r11933
private theorem h89_90 : Mixed 11934 11939 := g11933
private theorem h88_90 : Mixed 11933 11939 := mixed_join (b:=11934) h88_89 h89_90
private theorem h87_90 : Mixed 11928 11939 := mixed_join (b:=11933) h87_88 h88_90
private theorem h84_90 : Mixed 11923 11939 := mixed_join (b:=11928) h84_87 h87_90
private theorem h90_91 : Mixed 11939 11940 := r11939
private theorem h91_92 : Mixed 11940 11941 := g11939
private theorem h92_93 : Mixed 11941 11942 := r11941
private theorem h91_93 : Mixed 11940 11942 := mixed_join (b:=11941) h91_92 h92_93
private theorem h90_93 : Mixed 11939 11942 := mixed_join (b:=11940) h90_91 h91_93
private theorem h93_94 : Mixed 11942 11953 := g11941
private theorem h94_95 : Mixed 11953 11954 := r11953
private theorem h95_96 : Mixed 11954 11959 := g11953
private theorem h94_96 : Mixed 11953 11959 := mixed_join (b:=11954) h94_95 h95_96
private theorem h93_96 : Mixed 11942 11959 := mixed_join (b:=11953) h93_94 h94_96
private theorem h90_96 : Mixed 11939 11959 := mixed_join (b:=11942) h90_93 h93_96
private theorem h84_96 : Mixed 11923 11959 := mixed_join (b:=11939) h84_90 h90_96
private theorem h72_96 : Mixed 11867 11959 := mixed_join (b:=11923) h72_84 h84_96
private theorem h48_96 : Mixed 11779 11959 := mixed_join (b:=11867) h48_72 h72_96
private theorem h0_96 : Mixed 11497 11959 := mixed_join (b:=11779) h0_48 h48_96
public theorem rows : Mixed 11497 11959 := h0_96
end ButheNumeric.Rect.RectGroup030
