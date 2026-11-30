module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup098
private theorem s44491x0_1 : Sum (candidate 44491) 1 192 (-62) := checked (by decide +kernel)
private theorem s44491x1_2 : Sum (candidate 44491) 193 3 262 := checked (by decide +kernel)
private theorem s44491x0_2 : Sum (candidate 44491) 1 195 200 := join (a:=1) (n:=192) (m:=3) (z:=(-62)) (w:=262) s44491x0_1 s44491x1_2
private theorem p44491x0_1 : Sum (page 44491) 0 32 20683 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44491x1_2 : Sum (page 44491) 32 32 (-16648) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44491x0_2 : Sum (page 44491) 0 64 4035 := join (a:=0) (n:=32) (m:=32) (z:=20683) (w:=(-16648)) p44491x0_1 p44491x1_2
private theorem p44491x2_3 : Sum (page 44491) 64 32 (-21336) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44491x3_4 : Sum (page 44491) 96 16 34847 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44491x2_4 : Sum (page 44491) 64 48 13511 := join (a:=64) (n:=32) (m:=16) (z:=(-21336)) (w:=34847) p44491x2_3 p44491x3_4
private theorem p44491x0_4 : Sum (page 44491) 0 112 17546 := join (a:=0) (n:=64) (m:=48) (z:=4035) (w:=13511) p44491x0_2 p44491x2_4
private theorem r44491 : Mixed 44491 44492 := rect_one (certify (K:=195) (blocks:=112) (s:=200) (t:=17546) (by decide +kernel) s44491x0_2 p44491x0_4 (by decide +kernel))
private theorem g44491 : Mixed 44492 44497 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s44497x0_1 : Sum (candidate 44497) 1 192 (-71) := checked (by decide +kernel)
private theorem s44497x1_2 : Sum (candidate 44497) 193 3 265 := checked (by decide +kernel)
private theorem s44497x0_2 : Sum (candidate 44497) 1 195 194 := join (a:=1) (n:=192) (m:=3) (z:=(-71)) (w:=265) s44497x0_1 s44497x1_2
private theorem p44497x0_1 : Sum (page 44497) 0 32 20717 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44497x1_2 : Sum (page 44497) 32 32 (-16652) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44497x0_2 : Sum (page 44497) 0 64 4065 := join (a:=0) (n:=32) (m:=32) (z:=20717) (w:=(-16652)) p44497x0_1 p44497x1_2
private theorem p44497x2_3 : Sum (page 44497) 64 32 (-21334) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44497x3_4 : Sum (page 44497) 96 16 34821 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44497x2_4 : Sum (page 44497) 64 48 13487 := join (a:=64) (n:=32) (m:=16) (z:=(-21334)) (w:=34821) p44497x2_3 p44497x3_4
private theorem p44497x0_4 : Sum (page 44497) 0 112 17552 := join (a:=0) (n:=64) (m:=48) (z:=4065) (w:=13487) p44497x0_2 p44497x2_4
private theorem r44497 : Mixed 44497 44498 := rect_one (certify (K:=195) (blocks:=112) (s:=194) (t:=17552) (by decide +kernel) s44497x0_2 p44497x0_4 (by decide +kernel))
private theorem g44497 : Mixed 44498 44501 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s44501x0_1 : Sum (candidate 44501) 1 192 (-58) := checked (by decide +kernel)
private theorem s44501x1_2 : Sum (candidate 44501) 193 3 266 := checked (by decide +kernel)
private theorem s44501x0_2 : Sum (candidate 44501) 1 195 208 := join (a:=1) (n:=192) (m:=3) (z:=(-58)) (w:=266) s44501x0_1 s44501x1_2
private theorem p44501x0_1 : Sum (page 44501) 0 32 20689 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44501x1_2 : Sum (page 44501) 32 32 (-16635) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44501x0_2 : Sum (page 44501) 0 64 4054 := join (a:=0) (n:=32) (m:=32) (z:=20689) (w:=(-16635)) p44501x0_1 p44501x1_2
private theorem p44501x2_3 : Sum (page 44501) 64 32 (-21332) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44501x3_4 : Sum (page 44501) 96 16 34816 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44501x2_4 : Sum (page 44501) 64 48 13484 := join (a:=64) (n:=32) (m:=16) (z:=(-21332)) (w:=34816) p44501x2_3 p44501x3_4
private theorem p44501x0_4 : Sum (page 44501) 0 112 17538 := join (a:=0) (n:=64) (m:=48) (z:=4054) (w:=13484) p44501x0_2 p44501x2_4
private theorem r44501 : Mixed 44501 44502 := rect_one (certify (K:=195) (blocks:=112) (s:=208) (t:=17538) (by decide +kernel) s44501x0_2 p44501x0_4 (by decide +kernel))
private theorem g44501 : Mixed 44502 44507 := from_sparse (skip_interval (n:=5) (w:=0x2048217e02) (by decide +kernel))
private theorem s44507x0_1 : Sum (candidate 44507) 1 192 (-45) := checked (by decide +kernel)
private theorem s44507x1_2 : Sum (candidate 44507) 193 3 270 := checked (by decide +kernel)
private theorem s44507x0_2 : Sum (candidate 44507) 1 195 225 := join (a:=1) (n:=192) (m:=3) (z:=(-45)) (w:=270) s44507x0_1 s44507x1_2
private theorem p44507x0_1 : Sum (page 44507) 0 32 20712 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44507x1_2 : Sum (page 44507) 32 32 (-16629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44507x0_2 : Sum (page 44507) 0 64 4083 := join (a:=0) (n:=32) (m:=32) (z:=20712) (w:=(-16629)) p44507x0_1 p44507x1_2
private theorem p44507x2_3 : Sum (page 44507) 64 32 (-21348) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44507x3_4 : Sum (page 44507) 96 16 34786 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44507x2_4 : Sum (page 44507) 64 48 13438 := join (a:=64) (n:=32) (m:=16) (z:=(-21348)) (w:=34786) p44507x2_3 p44507x3_4
private theorem p44507x0_4 : Sum (page 44507) 0 112 17521 := join (a:=0) (n:=64) (m:=48) (z:=4083) (w:=13438) p44507x0_2 p44507x2_4
private theorem r44507 : Mixed 44507 44508 := rect_one (certify (K:=195) (blocks:=112) (s:=225) (t:=17521) (by decide +kernel) s44507x0_2 p44507x0_4 (by decide +kernel))
private theorem g44507 : Mixed 44508 44519 := from_sparse (skip_interval (n:=11) (w:=0x80604028080e20018085e04) (by decide +kernel))
private theorem s44519x0_1 : Sum (candidate 44519) 1 192 (-16) := checked (by decide +kernel)
private theorem s44519x1_2 : Sum (candidate 44519) 193 3 263 := checked (by decide +kernel)
private theorem s44519x0_2 : Sum (candidate 44519) 1 195 247 := join (a:=1) (n:=192) (m:=3) (z:=(-16)) (w:=263) s44519x0_1 s44519x1_2
private theorem p44519x0_1 : Sum (page 44519) 0 32 20663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44519x1_2 : Sum (page 44519) 32 32 (-16629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44519x0_2 : Sum (page 44519) 0 64 4034 := join (a:=0) (n:=32) (m:=32) (z:=20663) (w:=(-16629)) p44519x0_1 p44519x1_2
private theorem p44519x2_3 : Sum (page 44519) 64 32 (-21304) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44519x3_4 : Sum (page 44519) 96 16 34769 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44519x2_4 : Sum (page 44519) 64 48 13465 := join (a:=64) (n:=32) (m:=16) (z:=(-21304)) (w:=34769) p44519x2_3 p44519x3_4
private theorem p44519x0_4 : Sum (page 44519) 0 112 17499 := join (a:=0) (n:=64) (m:=48) (z:=4034) (w:=13465) p44519x0_2 p44519x2_4
private theorem r44519 : Mixed 44519 44520 := rect_one (certify (K:=195) (blocks:=112) (s:=247) (t:=17499) (by decide +kernel) s44519x0_2 p44519x0_4 (by decide +kernel))
private theorem g44519 : Mixed 44520 44521 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s44521x0_1 : Sum (candidate 44521) 1 192 (-14) := checked (by decide +kernel)
private theorem s44521x1_2 : Sum (candidate 44521) 193 3 265 := checked (by decide +kernel)
private theorem s44521x0_2 : Sum (candidate 44521) 1 195 251 := join (a:=1) (n:=192) (m:=3) (z:=(-14)) (w:=265) s44521x0_1 s44521x1_2
private theorem p44521x0_1 : Sum (page 44521) 0 32 20660 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44521x1_2 : Sum (page 44521) 32 32 (-16635) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44521x0_2 : Sum (page 44521) 0 64 4025 := join (a:=0) (n:=32) (m:=32) (z:=20660) (w:=(-16635)) p44521x0_1 p44521x1_2
private theorem p44521x2_3 : Sum (page 44521) 64 32 (-21299) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44521x3_4 : Sum (page 44521) 96 16 34769 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44521x2_4 : Sum (page 44521) 64 48 13470 := join (a:=64) (n:=32) (m:=16) (z:=(-21299)) (w:=34769) p44521x2_3 p44521x3_4
private theorem p44521x0_4 : Sum (page 44521) 0 112 17495 := join (a:=0) (n:=64) (m:=48) (z:=4025) (w:=13470) p44521x0_2 p44521x2_4
private theorem r44521 : Mixed 44521 44522 := rect_one (certify (K:=195) (blocks:=112) (s:=251) (t:=17495) (by decide +kernel) s44521x0_2 p44521x0_4 (by decide +kernel))
private theorem g44521 : Mixed 44522 44531 := from_sparse (skip_interval (n:=9) (w:=0x2018400e020c8103602) (by decide +kernel))
private theorem s44531x0_1 : Sum (candidate 44531) 1 192 10 := checked (by decide +kernel)
private theorem s44531x1_2 : Sum (candidate 44531) 193 3 280 := checked (by decide +kernel)
private theorem s44531x0_2 : Sum (candidate 44531) 1 195 290 := join (a:=1) (n:=192) (m:=3) (z:=10) (w:=280) s44531x0_1 s44531x1_2
private theorem p44531x0_1 : Sum (page 44531) 0 32 20712 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44531x1_2 : Sum (page 44531) 32 32 (-16705) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44531x0_2 : Sum (page 44531) 0 64 4007 := join (a:=0) (n:=32) (m:=32) (z:=20712) (w:=(-16705)) p44531x0_1 p44531x1_2
private theorem p44531x2_3 : Sum (page 44531) 64 32 (-21307) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44531x3_4 : Sum (page 44531) 96 16 34756 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44531x2_4 : Sum (page 44531) 64 48 13449 := join (a:=64) (n:=32) (m:=16) (z:=(-21307)) (w:=34756) p44531x2_3 p44531x3_4
private theorem p44531x0_4 : Sum (page 44531) 0 112 17456 := join (a:=0) (n:=64) (m:=48) (z:=4007) (w:=13449) p44531x0_2 p44531x2_4
private theorem r44531 : Mixed 44531 44532 := rect_one (certify (K:=195) (blocks:=112) (s:=290) (t:=17456) (by decide +kernel) s44531x0_2 p44531x0_4 (by decide +kernel))
private theorem g44531 : Mixed 44532 44533 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s44533x0_1 : Sum (candidate 44533) 1 192 5 := checked (by decide +kernel)
private theorem s44533x1_2 : Sum (candidate 44533) 193 3 279 := checked (by decide +kernel)
private theorem s44533x0_2 : Sum (candidate 44533) 1 195 284 := join (a:=1) (n:=192) (m:=3) (z:=5) (w:=279) s44533x0_1 s44533x1_2
private theorem p44533x0_1 : Sum (page 44533) 0 32 20675 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44533x1_2 : Sum (page 44533) 32 32 (-16680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44533x0_2 : Sum (page 44533) 0 64 3995 := join (a:=0) (n:=32) (m:=32) (z:=20675) (w:=(-16680)) p44533x0_1 p44533x1_2
private theorem p44533x2_3 : Sum (page 44533) 64 32 (-21297) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44533x3_4 : Sum (page 44533) 96 16 34764 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44533x2_4 : Sum (page 44533) 64 48 13467 := join (a:=64) (n:=32) (m:=16) (z:=(-21297)) (w:=34764) p44533x2_3 p44533x3_4
private theorem p44533x0_4 : Sum (page 44533) 0 112 17462 := join (a:=0) (n:=64) (m:=48) (z:=3995) (w:=13467) p44533x0_2 p44533x2_4
private theorem r44533 : Mixed 44533 44534 := rect_one (certify (K:=195) (blocks:=112) (s:=284) (t:=17462) (by decide +kernel) s44533x0_2 p44533x0_4 (by decide +kernel))
private theorem g44533 : Mixed 44534 44537 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s44537x0_1 : Sum (candidate 44537) 1 192 3 := checked (by decide +kernel)
private theorem s44537x1_2 : Sum (candidate 44537) 193 3 282 := checked (by decide +kernel)
private theorem s44537x0_2 : Sum (candidate 44537) 1 195 285 := join (a:=1) (n:=192) (m:=3) (z:=3) (w:=282) s44537x0_1 s44537x1_2
private theorem p44537x0_1 : Sum (page 44537) 0 32 20679 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44537x1_2 : Sum (page 44537) 32 32 (-16646) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44537x0_2 : Sum (page 44537) 0 64 4033 := join (a:=0) (n:=32) (m:=32) (z:=20679) (w:=(-16646)) p44537x0_1 p44537x1_2
private theorem p44537x2_3 : Sum (page 44537) 64 32 (-21319) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44537x3_4 : Sum (page 44537) 96 16 34747 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44537x2_4 : Sum (page 44537) 64 48 13428 := join (a:=64) (n:=32) (m:=16) (z:=(-21319)) (w:=34747) p44537x2_3 p44537x3_4
private theorem p44537x0_4 : Sum (page 44537) 0 112 17461 := join (a:=0) (n:=64) (m:=48) (z:=4033) (w:=13428) p44537x0_2 p44537x2_4
private theorem r44537 : Mixed 44537 44538 := rect_one (certify (K:=195) (blocks:=112) (s:=285) (t:=17461) (by decide +kernel) s44537x0_2 p44537x0_4 (by decide +kernel))
private theorem g44537 : Mixed 44538 44543 := from_sparse (skip_interval (n:=5) (w:=0x2048101602) (by decide +kernel))
private theorem s44543x0_1 : Sum (candidate 44543) 1 192 31 := checked (by decide +kernel)
private theorem s44543x1_2 : Sum (candidate 44543) 193 3 282 := checked (by decide +kernel)
private theorem s44543x0_2 : Sum (candidate 44543) 1 195 313 := join (a:=1) (n:=192) (m:=3) (z:=31) (w:=282) s44543x0_1 s44543x1_2
private theorem p44543x0_1 : Sum (page 44543) 0 32 20655 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44543x1_2 : Sum (page 44543) 32 32 (-16671) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44543x0_2 : Sum (page 44543) 0 64 3984 := join (a:=0) (n:=32) (m:=32) (z:=20655) (w:=(-16671)) p44543x0_1 p44543x1_2
private theorem p44543x2_3 : Sum (page 44543) 64 32 (-21305) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44543x3_4 : Sum (page 44543) 96 16 34754 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44543x2_4 : Sum (page 44543) 64 48 13449 := join (a:=64) (n:=32) (m:=16) (z:=(-21305)) (w:=34754) p44543x2_3 p44543x3_4
private theorem p44543x0_4 : Sum (page 44543) 0 112 17433 := join (a:=0) (n:=64) (m:=48) (z:=3984) (w:=13449) p44543x0_2 p44543x2_4
private theorem r44543 : Mixed 44543 44544 := rect_one (certify (K:=195) (blocks:=112) (s:=313) (t:=17433) (by decide +kernel) s44543x0_2 p44543x0_4 (by decide +kernel))
private theorem g44543 : Mixed 44544 44549 := from_sparse (skip_interval (n:=5) (w:=0x4018080a57) (by decide +kernel))
private theorem s44549x0_1 : Sum (candidate 44549) 1 192 (-23) := checked (by decide +kernel)
private theorem s44549x1_2 : Sum (candidate 44549) 193 3 282 := checked (by decide +kernel)
private theorem s44549x0_2 : Sum (candidate 44549) 1 195 259 := join (a:=1) (n:=192) (m:=3) (z:=(-23)) (w:=282) s44549x0_1 s44549x1_2
private theorem p44549x0_1 : Sum (page 44549) 0 32 20686 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44549x1_2 : Sum (page 44549) 32 32 (-16697) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44549x0_2 : Sum (page 44549) 0 64 3989 := join (a:=0) (n:=32) (m:=32) (z:=20686) (w:=(-16697)) p44549x0_1 p44549x1_2
private theorem p44549x2_3 : Sum (page 44549) 64 32 (-21255) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44549x3_4 : Sum (page 44549) 96 16 34753 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44549x2_4 : Sum (page 44549) 64 48 13498 := join (a:=64) (n:=32) (m:=16) (z:=(-21255)) (w:=34753) p44549x2_3 p44549x3_4
private theorem p44549x0_4 : Sum (page 44549) 0 112 17487 := join (a:=0) (n:=64) (m:=48) (z:=3989) (w:=13498) p44549x0_2 p44549x2_4
private theorem r44549 : Mixed 44549 44550 := rect_one (certify (K:=195) (blocks:=112) (s:=259) (t:=17487) (by decide +kernel) s44549x0_2 p44549x0_4 (by decide +kernel))
private theorem g44549 : Mixed 44550 44563 := from_sparse (skip_interval (n:=13) (w:=0x2058401202088100a02018201a02) (by decide +kernel))
private theorem s44563x0_1 : Sum (candidate 44563) 1 192 (-27) := checked (by decide +kernel)
private theorem s44563x1_2 : Sum (candidate 44563) 193 3 277 := checked (by decide +kernel)
private theorem s44563x0_2 : Sum (candidate 44563) 1 195 250 := join (a:=1) (n:=192) (m:=3) (z:=(-27)) (w:=277) s44563x0_1 s44563x1_2
private theorem p44563x0_1 : Sum (page 44563) 0 32 20664 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44563x1_2 : Sum (page 44563) 32 32 (-16718) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44563x0_2 : Sum (page 44563) 0 64 3946 := join (a:=0) (n:=32) (m:=32) (z:=20664) (w:=(-16718)) p44563x0_1 p44563x1_2
private theorem p44563x2_3 : Sum (page 44563) 64 32 (-21199) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44563x3_4 : Sum (page 44563) 96 16 34749 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44563x2_4 : Sum (page 44563) 64 48 13550 := join (a:=64) (n:=32) (m:=16) (z:=(-21199)) (w:=34749) p44563x2_3 p44563x3_4
private theorem p44563x0_4 : Sum (page 44563) 0 112 17496 := join (a:=0) (n:=64) (m:=48) (z:=3946) (w:=13550) p44563x0_2 p44563x2_4
private theorem r44563 : Mixed 44563 44564 := rect_one (certify (K:=195) (blocks:=112) (s:=250) (t:=17496) (by decide +kernel) s44563x0_2 p44563x0_4 (by decide +kernel))
private theorem g44563 : Mixed 44564 44579 := from_sparse (skip_interval (n:=15) (w:=0x836200c8086a04018080e08148080604) (by decide +kernel))
private theorem s44579x0_1 : Sum (candidate 44579) 1 192 (-125) := checked (by decide +kernel)
private theorem s44579x1_2 : Sum (candidate 44579) 193 5 428 := checked (by decide +kernel)
private theorem s44579x0_2 : Sum (candidate 44579) 1 197 303 := join (a:=1) (n:=192) (m:=5) (z:=(-125)) (w:=428) s44579x0_1 s44579x1_2
private theorem p44579x0_1 : Sum (page 44579) 0 32 20691 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44579x1_2 : Sum (page 44579) 32 32 (-16677) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44579x0_2 : Sum (page 44579) 0 64 4014 := join (a:=0) (n:=32) (m:=32) (z:=20691) (w:=(-16677)) p44579x0_1 p44579x1_2
private theorem p44579x2_3 : Sum (page 44579) 64 32 (-21164) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44579x3_4 : Sum (page 44579) 96 15 31623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44579x2_4 : Sum (page 44579) 64 47 10459 := join (a:=64) (n:=32) (m:=15) (z:=(-21164)) (w:=31623) p44579x2_3 p44579x3_4
private theorem p44579x0_4 : Sum (page 44579) 0 111 14473 := join (a:=0) (n:=64) (m:=47) (z:=4014) (w:=10459) p44579x0_2 p44579x2_4
private theorem r44579 : Mixed 44579 44580 := rect_one (certify (K:=197) (blocks:=111) (s:=303) (t:=14473) (by decide +kernel) s44579x0_2 p44579x0_4 (by decide +kernel))
private theorem g44579 : Mixed 44580 44587 := from_sparse (skip_interval (n:=7) (w:=0x80a0801808da04) (by decide +kernel))
private theorem s44587x0_1 : Sum (candidate 44587) 1 192 (-184) := checked (by decide +kernel)
private theorem s44587x1_2 : Sum (candidate 44587) 193 5 426 := checked (by decide +kernel)
private theorem s44587x0_2 : Sum (candidate 44587) 1 197 242 := join (a:=1) (n:=192) (m:=5) (z:=(-184)) (w:=426) s44587x0_1 s44587x1_2
private theorem p44587x0_1 : Sum (page 44587) 0 32 20677 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44587x1_2 : Sum (page 44587) 32 32 (-16622) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44587x0_2 : Sum (page 44587) 0 64 4055 := join (a:=0) (n:=32) (m:=32) (z:=20677) (w:=(-16622)) p44587x0_1 p44587x1_2
private theorem p44587x2_3 : Sum (page 44587) 64 32 (-21135) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44587x3_4 : Sum (page 44587) 96 15 31614 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44587x2_4 : Sum (page 44587) 64 47 10479 := join (a:=64) (n:=32) (m:=15) (z:=(-21135)) (w:=31614) p44587x2_3 p44587x3_4
private theorem p44587x0_4 : Sum (page 44587) 0 111 14534 := join (a:=0) (n:=64) (m:=47) (z:=4055) (w:=10479) p44587x0_2 p44587x2_4
private theorem r44587 : Mixed 44587 44588 := rect_one (certify (K:=197) (blocks:=111) (s:=242) (t:=14534) (by decide +kernel) s44587x0_2 p44587x0_4 (by decide +kernel))
private theorem g44587 : Mixed 44588 44617 := from_sparse (skip_interval (n:=29) (w:=0x8028081204038083e40018080a04068080608338080e04048082610088080604) (by decide +kernel))
private theorem s44617x0_1 : Sum (candidate 44617) 1 192 (-79) := checked (by decide +kernel)
private theorem s44617x1_2 : Sum (candidate 44617) 193 5 424 := checked (by decide +kernel)
private theorem s44617x0_2 : Sum (candidate 44617) 1 197 345 := join (a:=1) (n:=192) (m:=5) (z:=(-79)) (w:=424) s44617x0_1 s44617x1_2
private theorem p44617x0_1 : Sum (page 44617) 0 32 20671 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44617x1_2 : Sum (page 44617) 32 32 (-16572) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44617x0_2 : Sum (page 44617) 0 64 4099 := join (a:=0) (n:=32) (m:=32) (z:=20671) (w:=(-16572)) p44617x0_1 p44617x1_2
private theorem p44617x2_3 : Sum (page 44617) 64 32 (-21274) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44617x3_4 : Sum (page 44617) 96 15 31606 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44617x2_4 : Sum (page 44617) 64 47 10332 := join (a:=64) (n:=32) (m:=15) (z:=(-21274)) (w:=31606) p44617x2_3 p44617x3_4
private theorem p44617x0_4 : Sum (page 44617) 0 111 14431 := join (a:=0) (n:=64) (m:=47) (z:=4099) (w:=10332) p44617x0_2 p44617x2_4
private theorem r44617 : Mixed 44617 44618 := rect_one (certify (K:=197) (blocks:=111) (s:=345) (t:=14431) (by decide +kernel) s44617x0_2 p44617x0_4 (by decide +kernel))
private theorem g44617 : Mixed 44618 44621 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s44621x0_1 : Sum (candidate 44621) 1 192 (-108) := checked (by decide +kernel)
private theorem s44621x1_2 : Sum (candidate 44621) 193 5 422 := checked (by decide +kernel)
private theorem s44621x0_2 : Sum (candidate 44621) 1 197 314 := join (a:=1) (n:=192) (m:=5) (z:=(-108)) (w:=422) s44621x0_1 s44621x1_2
private theorem p44621x0_1 : Sum (page 44621) 0 32 20692 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44621x1_2 : Sum (page 44621) 32 32 (-16634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44621x0_2 : Sum (page 44621) 0 64 4058 := join (a:=0) (n:=32) (m:=32) (z:=20692) (w:=(-16634)) p44621x0_1 p44621x1_2
private theorem p44621x2_3 : Sum (page 44621) 64 32 (-21223) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44621x3_4 : Sum (page 44621) 96 15 31627 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44621x2_4 : Sum (page 44621) 64 47 10404 := join (a:=64) (n:=32) (m:=15) (z:=(-21223)) (w:=31627) p44621x2_3 p44621x3_4
private theorem p44621x0_4 : Sum (page 44621) 0 111 14462 := join (a:=0) (n:=64) (m:=47) (z:=4058) (w:=10404) p44621x0_2 p44621x2_4
private theorem r44621 : Mixed 44621 44622 := rect_one (certify (K:=197) (blocks:=111) (s:=314) (t:=14462) (by decide +kernel) s44621x0_2 p44621x0_4 (by decide +kernel))
private theorem g44621 : Mixed 44622 44623 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s44623x0_1 : Sum (candidate 44623) 1 192 (-78) := checked (by decide +kernel)
private theorem s44623x1_2 : Sum (candidate 44623) 193 5 420 := checked (by decide +kernel)
private theorem s44623x0_2 : Sum (candidate 44623) 1 197 342 := join (a:=1) (n:=192) (m:=5) (z:=(-78)) (w:=420) s44623x0_1 s44623x1_2
private theorem p44623x0_1 : Sum (page 44623) 0 32 20701 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44623x1_2 : Sum (page 44623) 32 32 (-16671) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44623x0_2 : Sum (page 44623) 0 64 4030 := join (a:=0) (n:=32) (m:=32) (z:=20701) (w:=(-16671)) p44623x0_1 p44623x1_2
private theorem p44623x2_3 : Sum (page 44623) 64 32 (-21232) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44623x3_4 : Sum (page 44623) 96 15 31636 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44623x2_4 : Sum (page 44623) 64 47 10404 := join (a:=64) (n:=32) (m:=15) (z:=(-21232)) (w:=31636) p44623x2_3 p44623x3_4
private theorem p44623x0_4 : Sum (page 44623) 0 111 14434 := join (a:=0) (n:=64) (m:=47) (z:=4030) (w:=10404) p44623x0_2 p44623x2_4
private theorem r44623 : Mixed 44623 44624 := rect_one (certify (K:=197) (blocks:=111) (s:=342) (t:=14434) (by decide +kernel) s44623x0_2 p44623x0_4 (by decide +kernel))
private theorem g44623 : Mixed 44624 44633 := from_sparse (skip_interval (n:=9) (w:=0x8288081a04058080610) (by decide +kernel))
private theorem s44633x0_1 : Sum (candidate 44633) 1 192 (-119) := checked (by decide +kernel)
private theorem s44633x1_2 : Sum (candidate 44633) 193 5 424 := checked (by decide +kernel)
private theorem s44633x0_2 : Sum (candidate 44633) 1 197 305 := join (a:=1) (n:=192) (m:=5) (z:=(-119)) (w:=424) s44633x0_1 s44633x1_2
private theorem p44633x0_1 : Sum (page 44633) 0 32 20602 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44633x1_2 : Sum (page 44633) 32 32 (-16672) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44633x0_2 : Sum (page 44633) 0 64 3930 := join (a:=0) (n:=32) (m:=32) (z:=20602) (w:=(-16672)) p44633x0_1 p44633x1_2
private theorem p44633x2_3 : Sum (page 44633) 64 32 (-21154) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44633x3_4 : Sum (page 44633) 96 15 31695 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44633x2_4 : Sum (page 44633) 64 47 10541 := join (a:=64) (n:=32) (m:=15) (z:=(-21154)) (w:=31695) p44633x2_3 p44633x3_4
private theorem p44633x0_4 : Sum (page 44633) 0 111 14471 := join (a:=0) (n:=64) (m:=47) (z:=3930) (w:=10541) p44633x0_2 p44633x2_4
private theorem r44633 : Mixed 44633 44634 := rect_one (certify (K:=197) (blocks:=111) (s:=305) (t:=14471) (by decide +kernel) s44633x0_2 p44633x0_4 (by decide +kernel))
private theorem g44633 : Mixed 44634 44641 := from_sparse (skip_interval (n:=7) (w:=0x806202018100a02) (by decide +kernel))
private theorem s44641x0_1 : Sum (candidate 44641) 1 192 (-128) := checked (by decide +kernel)
private theorem s44641x1_2 : Sum (candidate 44641) 193 5 419 := checked (by decide +kernel)
private theorem s44641x0_2 : Sum (candidate 44641) 1 197 291 := join (a:=1) (n:=192) (m:=5) (z:=(-128)) (w:=419) s44641x0_1 s44641x1_2
private theorem p44641x0_1 : Sum (page 44641) 0 32 20638 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44641x1_2 : Sum (page 44641) 32 32 (-16642) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44641x0_2 : Sum (page 44641) 0 64 3996 := join (a:=0) (n:=32) (m:=32) (z:=20638) (w:=(-16642)) p44641x0_1 p44641x1_2
private theorem p44641x2_3 : Sum (page 44641) 64 32 (-21199) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44641x3_4 : Sum (page 44641) 96 15 31688 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44641x2_4 : Sum (page 44641) 64 47 10489 := join (a:=64) (n:=32) (m:=15) (z:=(-21199)) (w:=31688) p44641x2_3 p44641x3_4
private theorem p44641x0_4 : Sum (page 44641) 0 111 14485 := join (a:=0) (n:=64) (m:=47) (z:=3996) (w:=10489) p44641x0_2 p44641x2_4
private theorem r44641 : Mixed 44641 44642 := rect_one (certify (K:=197) (blocks:=111) (s:=291) (t:=14485) (by decide +kernel) s44641x0_2 p44641x0_4 (by decide +kernel))
private theorem g44641 : Mixed 44642 44647 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s44647x0_1 : Sum (candidate 44647) 1 192 (-107) := checked (by decide +kernel)
private theorem s44647x1_2 : Sum (candidate 44647) 193 5 422 := checked (by decide +kernel)
private theorem s44647x0_2 : Sum (candidate 44647) 1 197 315 := join (a:=1) (n:=192) (m:=5) (z:=(-107)) (w:=422) s44647x0_1 s44647x1_2
private theorem p44647x0_1 : Sum (page 44647) 0 32 20633 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44647x1_2 : Sum (page 44647) 32 32 (-16693) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44647x0_2 : Sum (page 44647) 0 64 3940 := join (a:=0) (n:=32) (m:=32) (z:=20633) (w:=(-16693)) p44647x0_1 p44647x1_2
private theorem p44647x2_3 : Sum (page 44647) 64 32 (-21176) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44647x3_4 : Sum (page 44647) 96 15 31697 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44647x2_4 : Sum (page 44647) 64 47 10521 := join (a:=64) (n:=32) (m:=15) (z:=(-21176)) (w:=31697) p44647x2_3 p44647x3_4
private theorem p44647x0_4 : Sum (page 44647) 0 111 14461 := join (a:=0) (n:=64) (m:=47) (z:=3940) (w:=10521) p44647x0_2 p44647x2_4
private theorem r44647 : Mixed 44647 44648 := rect_one (certify (K:=197) (blocks:=111) (s:=315) (t:=14461) (by decide +kernel) s44647x0_2 p44647x0_4 (by decide +kernel))
private theorem g44647 : Mixed 44648 44651 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s44651x0_1 : Sum (candidate 44651) 1 192 (-100) := checked (by decide +kernel)
private theorem s44651x1_2 : Sum (candidate 44651) 193 5 425 := checked (by decide +kernel)
private theorem s44651x0_2 : Sum (candidate 44651) 1 197 325 := join (a:=1) (n:=192) (m:=5) (z:=(-100)) (w:=425) s44651x0_1 s44651x1_2
private theorem p44651x0_1 : Sum (page 44651) 0 32 20617 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44651x1_2 : Sum (page 44651) 32 32 (-16668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44651x0_2 : Sum (page 44651) 0 64 3949 := join (a:=0) (n:=32) (m:=32) (z:=20617) (w:=(-16668)) p44651x0_1 p44651x1_2
private theorem p44651x2_3 : Sum (page 44651) 64 32 (-21187) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44651x3_4 : Sum (page 44651) 96 15 31689 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44651x2_4 : Sum (page 44651) 64 47 10502 := join (a:=64) (n:=32) (m:=15) (z:=(-21187)) (w:=31689) p44651x2_3 p44651x3_4
private theorem p44651x0_4 : Sum (page 44651) 0 111 14451 := join (a:=0) (n:=64) (m:=47) (z:=3949) (w:=10502) p44651x0_2 p44651x2_4
private theorem r44651 : Mixed 44651 44652 := rect_one (certify (K:=197) (blocks:=111) (s:=325) (t:=14451) (by decide +kernel) s44651x0_2 p44651x0_4 (by decide +kernel))
private theorem g44651 : Mixed 44652 44657 := from_sparse (skip_interval (n:=5) (w:=0x10018080e04) (by decide +kernel))
private theorem s44657x0_1 : Sum (candidate 44657) 1 192 (-68) := checked (by decide +kernel)
private theorem s44657x1_2 : Sum (candidate 44657) 193 5 425 := checked (by decide +kernel)
private theorem s44657x0_2 : Sum (candidate 44657) 1 197 357 := join (a:=1) (n:=192) (m:=5) (z:=(-68)) (w:=425) s44657x0_1 s44657x1_2
private theorem p44657x0_1 : Sum (page 44657) 0 32 20579 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44657x1_2 : Sum (page 44657) 32 32 (-16652) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44657x0_2 : Sum (page 44657) 0 64 3927 := join (a:=0) (n:=32) (m:=32) (z:=20579) (w:=(-16652)) p44657x0_1 p44657x1_2
private theorem p44657x2_3 : Sum (page 44657) 64 32 (-21164) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44657x3_4 : Sum (page 44657) 96 15 31656 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44657x2_4 : Sum (page 44657) 64 47 10492 := join (a:=64) (n:=32) (m:=15) (z:=(-21164)) (w:=31656) p44657x2_3 p44657x3_4
private theorem p44657x0_4 : Sum (page 44657) 0 111 14419 := join (a:=0) (n:=64) (m:=47) (z:=3927) (w:=10492) p44657x0_2 p44657x2_4
private theorem r44657 : Mixed 44657 44658 := rect_one (certify (K:=197) (blocks:=111) (s:=357) (t:=14419) (by decide +kernel) s44657x0_2 p44657x0_4 (by decide +kernel))
private theorem g44657 : Mixed 44658 44683 := from_sparse (skip_interval (n:=25) (w:=0x203820060215810320201a001602098101202028207602018102202) (by decide +kernel))
private theorem s44683x0_1 : Sum (candidate 44683) 1 192 (-16) := checked (by decide +kernel)
private theorem s44683x1_2 : Sum (candidate 44683) 193 4 343 := checked (by decide +kernel)
private theorem s44683x0_2 : Sum (candidate 44683) 1 196 327 := join (a:=1) (n:=192) (m:=4) (z:=(-16)) (w:=343) s44683x0_1 s44683x1_2
private theorem p44683x0_1 : Sum (page 44683) 0 32 20578 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44683x1_2 : Sum (page 44683) 32 32 (-16550) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44683x0_2 : Sum (page 44683) 0 64 4028 := join (a:=0) (n:=32) (m:=32) (z:=20578) (w:=(-16550)) p44683x0_1 p44683x1_2
private theorem p44683x2_3 : Sum (page 44683) 64 32 (-21266) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44683x3_4 : Sum (page 44683) 96 15 31612 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44683x2_4 : Sum (page 44683) 64 47 10346 := join (a:=64) (n:=32) (m:=15) (z:=(-21266)) (w:=31612) p44683x2_3 p44683x3_4
private theorem p44683x0_4 : Sum (page 44683) 0 111 14374 := join (a:=0) (n:=64) (m:=47) (z:=4028) (w:=10346) p44683x0_2 p44683x2_4
private theorem r44683 : Mixed 44683 44684 := rect_one (certify (K:=196) (blocks:=111) (s:=327) (t:=14374) (by decide +kernel) s44683x0_2 p44683x0_4 (by decide +kernel))
private theorem g44683 : Mixed 44684 44687 := from_sparse (skip_interval (n:=3) (w:=0x83604) (by decide +kernel))
private theorem s44687x0_1 : Sum (candidate 44687) 1 192 18 := checked (by decide +kernel)
private theorem s44687x1_2 : Sum (candidate 44687) 193 4 338 := checked (by decide +kernel)
private theorem s44687x0_2 : Sum (candidate 44687) 1 196 356 := join (a:=1) (n:=192) (m:=4) (z:=18) (w:=338) s44687x0_1 s44687x1_2
private theorem p44687x0_1 : Sum (page 44687) 0 32 20535 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44687x1_2 : Sum (page 44687) 32 32 (-16534) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44687x0_2 : Sum (page 44687) 0 64 4001 := join (a:=0) (n:=32) (m:=32) (z:=20535) (w:=(-16534)) p44687x0_1 p44687x1_2
private theorem p44687x2_3 : Sum (page 44687) 64 32 (-21251) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44687x3_4 : Sum (page 44687) 96 15 31595 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44687x2_4 : Sum (page 44687) 64 47 10344 := join (a:=64) (n:=32) (m:=15) (z:=(-21251)) (w:=31595) p44687x2_3 p44687x3_4
private theorem p44687x0_4 : Sum (page 44687) 0 111 14345 := join (a:=0) (n:=64) (m:=47) (z:=4001) (w:=10344) p44687x0_2 p44687x2_4
private theorem r44687 : Mixed 44687 44688 := rect_one (certify (K:=196) (blocks:=111) (s:=356) (t:=14345) (by decide +kernel) s44687x0_2 p44687x0_4 (by decide +kernel))
private theorem g44687 : Mixed 44688 44699 := from_sparse (skip_interval (n:=11) (w:=0x80608028081604018082e10) (by decide +kernel))
private theorem s44699x0_1 : Sum (candidate 44699) 1 192 2 := checked (by decide +kernel)
private theorem s44699x1_2 : Sum (candidate 44699) 193 4 357 := checked (by decide +kernel)
private theorem s44699x0_2 : Sum (candidate 44699) 1 196 359 := join (a:=1) (n:=192) (m:=4) (z:=2) (w:=357) s44699x0_1 s44699x1_2
private theorem p44699x0_1 : Sum (page 44699) 0 32 20606 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44699x1_2 : Sum (page 44699) 32 32 (-16587) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44699x0_2 : Sum (page 44699) 0 64 4019 := join (a:=0) (n:=32) (m:=32) (z:=20606) (w:=(-16587)) p44699x0_1 p44699x1_2
private theorem p44699x2_3 : Sum (page 44699) 64 32 (-21249) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44699x3_4 : Sum (page 44699) 96 15 31572 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44699x2_4 : Sum (page 44699) 64 47 10323 := join (a:=64) (n:=32) (m:=15) (z:=(-21249)) (w:=31572) p44699x2_3 p44699x3_4
private theorem p44699x0_4 : Sum (page 44699) 0 111 14342 := join (a:=0) (n:=64) (m:=47) (z:=4019) (w:=10323) p44699x0_2 p44699x2_4
private theorem r44699 : Mixed 44699 44700 := rect_one (certify (K:=196) (blocks:=111) (s:=359) (t:=14342) (by decide +kernel) s44699x0_2 p44699x0_4 (by decide +kernel))
private theorem g44699 : Mixed 44700 44701 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s44701x0_1 : Sum (candidate 44701) 1 192 12 := checked (by decide +kernel)
private theorem s44701x1_2 : Sum (candidate 44701) 193 4 358 := checked (by decide +kernel)
private theorem s44701x0_2 : Sum (candidate 44701) 1 196 370 := join (a:=1) (n:=192) (m:=4) (z:=12) (w:=358) s44701x0_1 s44701x1_2
private theorem p44701x0_1 : Sum (page 44701) 0 32 20630 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44701x1_2 : Sum (page 44701) 32 32 (-16597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44701x0_2 : Sum (page 44701) 0 64 4033 := join (a:=0) (n:=32) (m:=32) (z:=20630) (w:=(-16597)) p44701x0_1 p44701x1_2
private theorem p44701x2_3 : Sum (page 44701) 64 32 (-21260) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44701x3_4 : Sum (page 44701) 96 15 31558 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44701x2_4 : Sum (page 44701) 64 47 10298 := join (a:=64) (n:=32) (m:=15) (z:=(-21260)) (w:=31558) p44701x2_3 p44701x3_4
private theorem p44701x0_4 : Sum (page 44701) 0 111 14331 := join (a:=0) (n:=64) (m:=47) (z:=4033) (w:=10298) p44701x0_2 p44701x2_4
private theorem r44701 : Mixed 44701 44702 := rect_one (certify (K:=196) (blocks:=111) (s:=370) (t:=14331) (by decide +kernel) s44701x0_2 p44701x0_4 (by decide +kernel))
private theorem g44701 : Mixed 44702 44711 := from_sparse (skip_interval (n:=9) (w:=0x2018101a02028801202) (by decide +kernel))
private theorem s44711x0_1 : Sum (candidate 44711) 1 192 (-9) := checked (by decide +kernel)
private theorem s44711x1_2 : Sum (candidate 44711) 193 4 343 := checked (by decide +kernel)
private theorem s44711x0_2 : Sum (candidate 44711) 1 196 334 := join (a:=1) (n:=192) (m:=4) (z:=(-9)) (w:=343) s44711x0_1 s44711x1_2
private theorem p44711x0_1 : Sum (page 44711) 0 32 20582 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44711x1_2 : Sum (page 44711) 32 32 (-16536) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44711x0_2 : Sum (page 44711) 0 64 4046 := join (a:=0) (n:=32) (m:=32) (z:=20582) (w:=(-16536)) p44711x0_1 p44711x1_2
private theorem p44711x2_3 : Sum (page 44711) 64 32 (-21195) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44711x3_4 : Sum (page 44711) 96 15 31516 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44711x2_4 : Sum (page 44711) 64 47 10321 := join (a:=64) (n:=32) (m:=15) (z:=(-21195)) (w:=31516) p44711x2_3 p44711x3_4
private theorem p44711x0_4 : Sum (page 44711) 0 111 14367 := join (a:=0) (n:=64) (m:=47) (z:=4046) (w:=10321) p44711x0_2 p44711x2_4
private theorem r44711 : Mixed 44711 44712 := rect_one (certify (K:=196) (blocks:=111) (s:=334) (t:=14367) (by decide +kernel) s44711x0_2 p44711x0_4 (by decide +kernel))
private theorem g44711 : Mixed 44712 44729 := from_sparse (skip_interval (n:=17) (w:=0x801808320403808121062808c204018087a08) (by decide +kernel))
private theorem s44729x0_1 : Sum (candidate 44729) 1 192 58 := checked (by decide +kernel)
private theorem s44729x1_2 : Sum (candidate 44729) 193 4 354 := checked (by decide +kernel)
private theorem s44729x0_2 : Sum (candidate 44729) 1 196 412 := join (a:=1) (n:=192) (m:=4) (z:=58) (w:=354) s44729x0_1 s44729x1_2
private theorem p44729x0_1 : Sum (page 44729) 0 32 20569 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44729x1_2 : Sum (page 44729) 32 32 (-16587) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44729x0_2 : Sum (page 44729) 0 64 3982 := join (a:=0) (n:=32) (m:=32) (z:=20569) (w:=(-16587)) p44729x0_1 p44729x1_2
private theorem p44729x2_3 : Sum (page 44729) 64 32 (-21166) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44729x3_4 : Sum (page 44729) 96 15 31473 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44729x2_4 : Sum (page 44729) 64 47 10307 := join (a:=64) (n:=32) (m:=15) (z:=(-21166)) (w:=31473) p44729x2_3 p44729x3_4
private theorem p44729x0_4 : Sum (page 44729) 0 111 14289 := join (a:=0) (n:=64) (m:=47) (z:=3982) (w:=10307) p44729x0_2 p44729x2_4
private theorem r44729 : Mixed 44729 44730 := rect_one (certify (K:=196) (blocks:=111) (s:=412) (t:=14289) (by decide +kernel) s44729x0_2 p44729x0_4 (by decide +kernel))
private theorem g44729 : Mixed 44730 44741 := from_sparse (skip_interval (n:=11) (w:=0x103602189000a02018105202) (by decide +kernel))
private theorem s44741x0_1 : Sum (candidate 44741) 1 192 32 := checked (by decide +kernel)
private theorem s44741x1_2 : Sum (candidate 44741) 193 4 376 := checked (by decide +kernel)
private theorem s44741x0_2 : Sum (candidate 44741) 1 196 408 := join (a:=1) (n:=192) (m:=4) (z:=32) (w:=376) s44741x0_1 s44741x1_2
private theorem p44741x0_1 : Sum (page 44741) 0 32 20546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44741x1_2 : Sum (page 44741) 32 32 (-16666) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44741x0_2 : Sum (page 44741) 0 64 3880 := join (a:=0) (n:=32) (m:=32) (z:=20546) (w:=(-16666)) p44741x0_1 p44741x1_2
private theorem p44741x2_3 : Sum (page 44741) 64 32 (-21076) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44741x3_4 : Sum (page 44741) 96 15 31489 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44741x2_4 : Sum (page 44741) 64 47 10413 := join (a:=64) (n:=32) (m:=15) (z:=(-21076)) (w:=31489) p44741x2_3 p44741x3_4
private theorem p44741x0_4 : Sum (page 44741) 0 111 14293 := join (a:=0) (n:=64) (m:=47) (z:=3880) (w:=10413) p44741x0_2 p44741x2_4
private theorem r44741 : Mixed 44741 44742 := rect_one (certify (K:=196) (blocks:=111) (s:=408) (t:=14293) (by decide +kernel) s44741x0_2 p44741x0_4 (by decide +kernel))
private theorem g44741 : Mixed 44742 44753 := from_sparse (skip_interval (n:=11) (w:=0x400602248103a0201820ca02) (by decide +kernel))
private theorem s44753x0_1 : Sum (candidate 44753) 1 192 (-21) := checked (by decide +kernel)
private theorem s44753x1_2 : Sum (candidate 44753) 193 4 360 := checked (by decide +kernel)
private theorem s44753x0_2 : Sum (candidate 44753) 1 196 339 := join (a:=1) (n:=192) (m:=4) (z:=(-21)) (w:=360) s44753x0_1 s44753x1_2
private theorem p44753x0_1 : Sum (page 44753) 0 32 20570 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44753x1_2 : Sum (page 44753) 32 32 (-16608) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44753x0_2 : Sum (page 44753) 0 64 3962 := join (a:=0) (n:=32) (m:=32) (z:=20570) (w:=(-16608)) p44753x0_1 p44753x1_2
private theorem p44753x2_3 : Sum (page 44753) 64 32 (-21059) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44753x3_4 : Sum (page 44753) 96 15 31459 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44753x2_4 : Sum (page 44753) 64 47 10400 := join (a:=64) (n:=32) (m:=15) (z:=(-21059)) (w:=31459) p44753x2_3 p44753x3_4
private theorem p44753x0_4 : Sum (page 44753) 0 111 14362 := join (a:=0) (n:=64) (m:=47) (z:=3962) (w:=10400) p44753x0_2 p44753x2_4
private theorem r44753 : Mixed 44753 44754 := rect_one (certify (K:=196) (blocks:=111) (s:=339) (t:=14362) (by decide +kernel) s44753x0_2 p44753x0_4 (by decide +kernel))
private theorem g44753 : Mixed 44754 44771 := from_sparse (skip_interval (n:=17) (w:=0x201880b202028100602088201602048100a02) (by decide +kernel))
private theorem s44771x0_1 : Sum (candidate 44771) 1 192 (-56) := checked (by decide +kernel)
private theorem s44771x1_2 : Sum (candidate 44771) 193 4 373 := checked (by decide +kernel)
private theorem s44771x0_2 : Sum (candidate 44771) 1 196 317 := join (a:=1) (n:=192) (m:=4) (z:=(-56)) (w:=373) s44771x0_1 s44771x1_2
private theorem p44771x0_1 : Sum (page 44771) 0 32 20549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44771x1_2 : Sum (page 44771) 32 32 (-16576) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44771x0_2 : Sum (page 44771) 0 64 3973 := join (a:=0) (n:=32) (m:=32) (z:=20549) (w:=(-16576)) p44771x0_1 p44771x1_2
private theorem p44771x2_3 : Sum (page 44771) 64 32 (-21055) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44771x3_4 : Sum (page 44771) 96 15 31466 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44771x2_4 : Sum (page 44771) 64 47 10411 := join (a:=64) (n:=32) (m:=15) (z:=(-21055)) (w:=31466) p44771x2_3 p44771x3_4
private theorem p44771x0_4 : Sum (page 44771) 0 111 14384 := join (a:=0) (n:=64) (m:=47) (z:=3973) (w:=10411) p44771x0_2 p44771x2_4
private theorem r44771 : Mixed 44771 44772 := rect_one (certify (K:=196) (blocks:=111) (s:=317) (t:=14384) (by decide +kernel) s44771x0_2 p44771x0_4 (by decide +kernel))
private theorem g44771 : Mixed 44772 44773 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s44773x0_1 : Sum (candidate 44773) 1 192 (-22) := checked (by decide +kernel)
private theorem s44773x1_2 : Sum (candidate 44773) 193 4 369 := checked (by decide +kernel)
private theorem s44773x0_2 : Sum (candidate 44773) 1 196 347 := join (a:=1) (n:=192) (m:=4) (z:=(-22)) (w:=369) s44773x0_1 s44773x1_2
private theorem p44773x0_1 : Sum (page 44773) 0 32 20568 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44773x1_2 : Sum (page 44773) 32 32 (-16593) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44773x0_2 : Sum (page 44773) 0 64 3975 := join (a:=0) (n:=32) (m:=32) (z:=20568) (w:=(-16593)) p44773x0_1 p44773x1_2
private theorem p44773x2_3 : Sum (page 44773) 64 32 (-21099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44773x3_4 : Sum (page 44773) 96 15 31478 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44773x2_4 : Sum (page 44773) 64 47 10379 := join (a:=64) (n:=32) (m:=15) (z:=(-21099)) (w:=31478) p44773x2_3 p44773x3_4
private theorem p44773x0_4 : Sum (page 44773) 0 111 14354 := join (a:=0) (n:=64) (m:=47) (z:=3975) (w:=10379) p44773x0_2 p44773x2_4
private theorem r44773 : Mixed 44773 44774 := rect_one (certify (K:=196) (blocks:=111) (s:=347) (t:=14354) (by decide +kernel) s44773x0_2 p44773x0_4 (by decide +kernel))
private theorem g44773 : Mixed 44774 44777 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s44777x0_1 : Sum (candidate 44777) 1 192 (-79) := checked (by decide +kernel)
private theorem s44777x1_2 : Sum (candidate 44777) 193 4 367 := checked (by decide +kernel)
private theorem s44777x0_2 : Sum (candidate 44777) 1 196 288 := join (a:=1) (n:=192) (m:=4) (z:=(-79)) (w:=367) s44777x0_1 s44777x1_2
private theorem p44777x0_1 : Sum (page 44777) 0 32 20584 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44777x1_2 : Sum (page 44777) 32 32 (-16518) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44777x0_2 : Sum (page 44777) 0 64 4066 := join (a:=0) (n:=32) (m:=32) (z:=20584) (w:=(-16518)) p44777x0_1 p44777x1_2
private theorem p44777x2_3 : Sum (page 44777) 64 32 (-21117) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44777x3_4 : Sum (page 44777) 96 15 31464 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44777x2_4 : Sum (page 44777) 64 47 10347 := join (a:=64) (n:=32) (m:=15) (z:=(-21117)) (w:=31464) p44777x2_3 p44777x3_4
private theorem p44777x0_4 : Sum (page 44777) 0 111 14413 := join (a:=0) (n:=64) (m:=47) (z:=4066) (w:=10347) p44777x0_2 p44777x2_4
private theorem r44777 : Mixed 44777 44778 := rect_one (certify (K:=196) (blocks:=111) (s:=288) (t:=14413) (by decide +kernel) s44777x0_2 p44777x0_4 (by decide +kernel))
private theorem g44777 : Mixed 44778 44789 := from_sparse (skip_interval (n:=11) (w:=0x100602028402602018100e02) (by decide +kernel))
private theorem s44789x0_1 : Sum (candidate 44789) 1 192 (-17) := checked (by decide +kernel)
private theorem s44789x1_2 : Sum (candidate 44789) 193 4 354 := checked (by decide +kernel)
private theorem s44789x0_2 : Sum (candidate 44789) 1 196 337 := join (a:=1) (n:=192) (m:=4) (z:=(-17)) (w:=354) s44789x0_1 s44789x1_2
private theorem p44789x0_1 : Sum (page 44789) 0 32 20504 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44789x1_2 : Sum (page 44789) 32 32 (-16454) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44789x0_2 : Sum (page 44789) 0 64 4050 := join (a:=0) (n:=32) (m:=32) (z:=20504) (w:=(-16454)) p44789x0_1 p44789x1_2
private theorem p44789x2_3 : Sum (page 44789) 64 32 (-21142) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44789x3_4 : Sum (page 44789) 96 15 31456 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44789x2_4 : Sum (page 44789) 64 47 10314 := join (a:=64) (n:=32) (m:=15) (z:=(-21142)) (w:=31456) p44789x2_3 p44789x3_4
private theorem p44789x0_4 : Sum (page 44789) 0 111 14364 := join (a:=0) (n:=64) (m:=47) (z:=4050) (w:=10314) p44789x0_2 p44789x2_4
private theorem r44789 : Mixed 44789 44790 := rect_one (certify (K:=196) (blocks:=111) (s:=337) (t:=14364) (by decide +kernel) s44789x0_2 p44789x0_4 (by decide +kernel))
private theorem g44789 : Mixed 44790 44797 := from_sparse (skip_interval (n:=7) (w:=0x100a02288205e02) (by decide +kernel))
private theorem s44797x0_1 : Sum (candidate 44797) 1 192 (-53) := checked (by decide +kernel)
private theorem s44797x1_2 : Sum (candidate 44797) 193 4 354 := checked (by decide +kernel)
private theorem s44797x0_2 : Sum (candidate 44797) 1 196 301 := join (a:=1) (n:=192) (m:=4) (z:=(-53)) (w:=354) s44797x0_1 s44797x1_2
private theorem p44797x0_1 : Sum (page 44797) 0 32 20559 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44797x1_2 : Sum (page 44797) 32 32 (-16506) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44797x0_2 : Sum (page 44797) 0 64 4053 := join (a:=0) (n:=32) (m:=32) (z:=20559) (w:=(-16506)) p44797x0_1 p44797x1_2
private theorem p44797x2_3 : Sum (page 44797) 64 32 (-21099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44797x3_4 : Sum (page 44797) 96 15 31446 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44797x2_4 : Sum (page 44797) 64 47 10347 := join (a:=64) (n:=32) (m:=15) (z:=(-21099)) (w:=31446) p44797x2_3 p44797x3_4
private theorem p44797x0_4 : Sum (page 44797) 0 111 14400 := join (a:=0) (n:=64) (m:=47) (z:=4053) (w:=10347) p44797x0_2 p44797x2_4
private theorem r44797 : Mixed 44797 44798 := rect_one (certify (K:=196) (blocks:=111) (s:=301) (t:=14400) (by decide +kernel) s44797x0_2 p44797x0_4 (by decide +kernel))
private theorem g44797 : Mixed 44798 44809 := from_sparse (skip_interval (n:=11) (w:=0x200e0201810160223abc0602) (by decide +kernel))
private theorem s44809x0_1 : Sum (candidate 44809) 1 192 4 := checked (by decide +kernel)
private theorem s44809x1_2 : Sum (candidate 44809) 193 4 341 := checked (by decide +kernel)
private theorem s44809x0_2 : Sum (candidate 44809) 1 196 345 := join (a:=1) (n:=192) (m:=4) (z:=4) (w:=341) s44809x0_1 s44809x1_2
private theorem p44809x0_1 : Sum (page 44809) 0 32 20572 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44809x1_2 : Sum (page 44809) 32 32 (-16582) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44809x0_2 : Sum (page 44809) 0 64 3990 := join (a:=0) (n:=32) (m:=32) (z:=20572) (w:=(-16582)) p44809x0_1 p44809x1_2
private theorem p44809x2_3 : Sum (page 44809) 64 32 (-21113) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44809x3_4 : Sum (page 44809) 96 15 31479 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44809x2_4 : Sum (page 44809) 64 47 10366 := join (a:=64) (n:=32) (m:=15) (z:=(-21113)) (w:=31479) p44809x2_3 p44809x3_4
private theorem p44809x0_4 : Sum (page 44809) 0 111 14356 := join (a:=0) (n:=64) (m:=47) (z:=3990) (w:=10366) p44809x0_2 p44809x2_4
private theorem r44809 : Mixed 44809 44810 := rect_one (certify (K:=196) (blocks:=111) (s:=345) (t:=14356) (by decide +kernel) s44809x0_2 p44809x0_4 (by decide +kernel))
private theorem g44809 : Mixed 44810 44819 := from_sparse (skip_interval (n:=9) (w:=0x2018400a02148101202) (by decide +kernel))
private theorem s44819x0_1 : Sum (candidate 44819) 1 192 94 := checked (by decide +kernel)
private theorem s44819x1_2 : Sum (candidate 44819) 193 4 346 := checked (by decide +kernel)
private theorem s44819x0_2 : Sum (candidate 44819) 1 196 440 := join (a:=1) (n:=192) (m:=4) (z:=94) (w:=346) s44819x0_1 s44819x1_2
private theorem p44819x0_1 : Sum (page 44819) 0 32 20508 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44819x1_2 : Sum (page 44819) 32 32 (-16568) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44819x0_2 : Sum (page 44819) 0 64 3940 := join (a:=0) (n:=32) (m:=32) (z:=20508) (w:=(-16568)) p44819x0_1 p44819x1_2
private theorem p44819x2_3 : Sum (page 44819) 64 32 (-21130) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44819x3_4 : Sum (page 44819) 96 15 31451 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44819x2_4 : Sum (page 44819) 64 47 10321 := join (a:=64) (n:=32) (m:=15) (z:=(-21130)) (w:=31451) p44819x2_3 p44819x3_4
private theorem p44819x0_4 : Sum (page 44819) 0 111 14261 := join (a:=0) (n:=64) (m:=47) (z:=3940) (w:=10321) p44819x0_2 p44819x2_4
private theorem r44819 : Mixed 44819 44820 := rect_one (certify (K:=196) (blocks:=111) (s:=440) (t:=14261) (by decide +kernel) s44819x0_2 p44819x0_4 (by decide +kernel))
private theorem g44819 : Mixed 44820 44839 := from_sparse (skip_interval (n:=19) (w:=0x81a0401808d6203f80812040b8083208018080e04) (by decide +kernel))
private theorem s44839x0_1 : Sum (candidate 44839) 1 192 33 := checked (by decide +kernel)
private theorem s44839x1_2 : Sum (candidate 44839) 193 4 337 := checked (by decide +kernel)
private theorem s44839x0_2 : Sum (candidate 44839) 1 196 370 := join (a:=1) (n:=192) (m:=4) (z:=33) (w:=337) s44839x0_1 s44839x1_2
private theorem p44839x0_1 : Sum (page 44839) 0 32 20568 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44839x1_2 : Sum (page 44839) 32 32 (-16630) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44839x0_2 : Sum (page 44839) 0 64 3938 := join (a:=0) (n:=32) (m:=32) (z:=20568) (w:=(-16630)) p44839x0_1 p44839x1_2
private theorem p44839x2_3 : Sum (page 44839) 64 32 (-21101) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44839x3_4 : Sum (page 44839) 96 15 31494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44839x2_4 : Sum (page 44839) 64 47 10393 := join (a:=64) (n:=32) (m:=15) (z:=(-21101)) (w:=31494) p44839x2_3 p44839x3_4
private theorem p44839x0_4 : Sum (page 44839) 0 111 14331 := join (a:=0) (n:=64) (m:=47) (z:=3938) (w:=10393) p44839x0_2 p44839x2_4
private theorem r44839 : Mixed 44839 44840 := rect_one (certify (K:=196) (blocks:=111) (s:=370) (t:=14331) (by decide +kernel) s44839x0_2 p44839x0_4 (by decide +kernel))
private theorem g44839 : Mixed 44840 44843 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s44843x0_1 : Sum (candidate 44843) 1 192 74 := checked (by decide +kernel)
private theorem s44843x1_2 : Sum (candidate 44843) 193 4 347 := checked (by decide +kernel)
private theorem s44843x0_2 : Sum (candidate 44843) 1 196 421 := join (a:=1) (n:=192) (m:=4) (z:=74) (w:=347) s44843x0_1 s44843x1_2
private theorem p44843x0_1 : Sum (page 44843) 0 32 20526 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44843x1_2 : Sum (page 44843) 32 32 (-16611) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44843x0_2 : Sum (page 44843) 0 64 3915 := join (a:=0) (n:=32) (m:=32) (z:=20526) (w:=(-16611)) p44843x0_1 p44843x1_2
private theorem p44843x2_3 : Sum (page 44843) 64 32 (-21133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44843x3_4 : Sum (page 44843) 96 15 31498 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44843x2_4 : Sum (page 44843) 64 47 10365 := join (a:=64) (n:=32) (m:=15) (z:=(-21133)) (w:=31498) p44843x2_3 p44843x3_4
private theorem p44843x0_4 : Sum (page 44843) 0 111 14280 := join (a:=0) (n:=64) (m:=47) (z:=3915) (w:=10365) p44843x0_2 p44843x2_4
private theorem r44843 : Mixed 44843 44844 := rect_one (certify (K:=196) (blocks:=111) (s:=421) (t:=14280) (by decide +kernel) s44843x0_2 p44843x0_4 (by decide +kernel))
private theorem g44843 : Mixed 44844 44851 := from_sparse (skip_interval (n:=7) (w:=0x80e100d8080a04) (by decide +kernel))
private theorem s44851x0_1 : Sum (candidate 44851) 1 192 68 := checked (by decide +kernel)
private theorem s44851x1_2 : Sum (candidate 44851) 193 4 343 := checked (by decide +kernel)
private theorem s44851x0_2 : Sum (candidate 44851) 1 196 411 := join (a:=1) (n:=192) (m:=4) (z:=68) (w:=343) s44851x0_1 s44851x1_2
private theorem p44851x0_1 : Sum (page 44851) 0 32 20507 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44851x1_2 : Sum (page 44851) 32 32 (-16581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44851x0_2 : Sum (page 44851) 0 64 3926 := join (a:=0) (n:=32) (m:=32) (z:=20507) (w:=(-16581)) p44851x0_1 p44851x1_2
private theorem p44851x2_3 : Sum (page 44851) 64 32 (-21151) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44851x3_4 : Sum (page 44851) 96 15 31515 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44851x2_4 : Sum (page 44851) 64 47 10364 := join (a:=64) (n:=32) (m:=15) (z:=(-21151)) (w:=31515) p44851x2_3 p44851x3_4
private theorem p44851x0_4 : Sum (page 44851) 0 111 14290 := join (a:=0) (n:=64) (m:=47) (z:=3926) (w:=10364) p44851x0_2 p44851x2_4
private theorem r44851 : Mixed 44851 44852 := rect_one (certify (K:=196) (blocks:=111) (s:=411) (t:=14290) (by decide +kernel) s44851x0_2 p44851x0_4 (by decide +kernel))
private theorem g44851 : Mixed 44852 44867 := from_sparse (skip_interval (n:=15) (w:=0x8124003808e204018083e08028080604) (by decide +kernel))
private theorem s44867x0_1 : Sum (candidate 44867) 1 192 (-3) := checked (by decide +kernel)
private theorem s44867x1_2 : Sum (candidate 44867) 193 4 351 := checked (by decide +kernel)
private theorem s44867x0_2 : Sum (candidate 44867) 1 196 348 := join (a:=1) (n:=192) (m:=4) (z:=(-3)) (w:=351) s44867x0_1 s44867x1_2
private theorem p44867x0_1 : Sum (page 44867) 0 32 20472 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44867x1_2 : Sum (page 44867) 32 32 (-16465) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44867x0_2 : Sum (page 44867) 0 64 4007 := join (a:=0) (n:=32) (m:=32) (z:=20472) (w:=(-16465)) p44867x0_1 p44867x1_2
private theorem p44867x2_3 : Sum (page 44867) 64 32 (-21156) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44867x3_4 : Sum (page 44867) 96 15 31502 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44867x2_4 : Sum (page 44867) 64 47 10346 := join (a:=64) (n:=32) (m:=15) (z:=(-21156)) (w:=31502) p44867x2_3 p44867x3_4
private theorem p44867x0_4 : Sum (page 44867) 0 111 14353 := join (a:=0) (n:=64) (m:=47) (z:=4007) (w:=10346) p44867x0_2 p44867x2_4
private theorem r44867 : Mixed 44867 44868 := rect_one (certify (K:=196) (blocks:=111) (s:=348) (t:=14353) (by decide +kernel) s44867x0_2 p44867x0_4 (by decide +kernel))
private theorem g44867 : Mixed 44868 44879 := from_sparse (skip_interval (n:=11) (w:=0x806043e8082e08018081604) (by decide +kernel))
private theorem s44879x0_1 : Sum (candidate 44879) 1 192 (-51) := checked (by decide +kernel)
private theorem s44879x1_2 : Sum (candidate 44879) 193 4 346 := checked (by decide +kernel)
private theorem s44879x0_2 : Sum (candidate 44879) 1 196 295 := join (a:=1) (n:=192) (m:=4) (z:=(-51)) (w:=346) s44879x0_1 s44879x1_2
private theorem p44879x0_1 : Sum (page 44879) 0 32 20586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44879x1_2 : Sum (page 44879) 32 32 (-16524) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44879x0_2 : Sum (page 44879) 0 64 4062 := join (a:=0) (n:=32) (m:=32) (z:=20586) (w:=(-16524)) p44879x0_1 p44879x1_2
private theorem p44879x2_3 : Sum (page 44879) 64 32 (-21153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44879x3_4 : Sum (page 44879) 96 15 31497 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44879x2_4 : Sum (page 44879) 64 47 10344 := join (a:=64) (n:=32) (m:=15) (z:=(-21153)) (w:=31497) p44879x2_3 p44879x3_4
private theorem p44879x0_4 : Sum (page 44879) 0 111 14406 := join (a:=0) (n:=64) (m:=47) (z:=4062) (w:=10344) p44879x0_2 p44879x2_4
private theorem r44879 : Mixed 44879 44880 := rect_one (certify (K:=196) (blocks:=111) (s:=295) (t:=14406) (by decide +kernel) s44879x0_2 p44879x0_4 (by decide +kernel))
private theorem g44879 : Mixed 44880 44887 := from_sparse (skip_interval (n:=7) (w:=0x80a04048084a10) (by decide +kernel))
private theorem s44887x0_1 : Sum (candidate 44887) 1 192 16 := checked (by decide +kernel)
private theorem s44887x1_2 : Sum (candidate 44887) 193 4 339 := checked (by decide +kernel)
private theorem s44887x0_2 : Sum (candidate 44887) 1 196 355 := join (a:=1) (n:=192) (m:=4) (z:=16) (w:=339) s44887x0_1 s44887x1_2
private theorem p44887x0_1 : Sum (page 44887) 0 32 20524 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44887x1_2 : Sum (page 44887) 32 32 (-16536) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44887x0_2 : Sum (page 44887) 0 64 3988 := join (a:=0) (n:=32) (m:=32) (z:=20524) (w:=(-16536)) p44887x0_1 p44887x1_2
private theorem p44887x2_3 : Sum (page 44887) 64 32 (-21103) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44887x3_4 : Sum (page 44887) 96 15 31461 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44887x2_4 : Sum (page 44887) 64 47 10358 := join (a:=64) (n:=32) (m:=15) (z:=(-21103)) (w:=31461) p44887x2_3 p44887x3_4
private theorem p44887x0_4 : Sum (page 44887) 0 111 14346 := join (a:=0) (n:=64) (m:=47) (z:=3988) (w:=10358) p44887x0_2 p44887x2_4
private theorem r44887 : Mixed 44887 44888 := rect_one (certify (K:=196) (blocks:=111) (s:=355) (t:=14346) (by decide +kernel) s44887x0_2 p44887x0_4 (by decide +kernel))
private theorem g44887 : Mixed 44888 44893 := from_sparse (skip_interval (n:=5) (w:=0x4038080608) (by decide +kernel))
private theorem s44893x0_1 : Sum (candidate 44893) 1 192 22 := checked (by decide +kernel)
private theorem s44893x1_2 : Sum (candidate 44893) 193 3 266 := checked (by decide +kernel)
private theorem s44893x0_2 : Sum (candidate 44893) 1 195 288 := join (a:=1) (n:=192) (m:=3) (z:=22) (w:=266) s44893x0_1 s44893x1_2
private theorem p44893x0_1 : Sum (page 44893) 0 32 20506 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44893x1_2 : Sum (page 44893) 32 32 (-16565) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44893x0_2 : Sum (page 44893) 0 64 3941 := join (a:=0) (n:=32) (m:=32) (z:=20506) (w:=(-16565)) p44893x0_1 p44893x1_2
private theorem p44893x2_3 : Sum (page 44893) 64 32 (-21051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44893x3_4 : Sum (page 44893) 96 15 31448 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44893x2_4 : Sum (page 44893) 64 47 10397 := join (a:=64) (n:=32) (m:=15) (z:=(-21051)) (w:=31448) p44893x2_3 p44893x3_4
private theorem p44893x0_4 : Sum (page 44893) 0 111 14338 := join (a:=0) (n:=64) (m:=47) (z:=3941) (w:=10397) p44893x0_2 p44893x2_4
private theorem r44893 : Mixed 44893 44894 := rect_one (certify (K:=195) (blocks:=111) (s:=288) (t:=14338) (by decide +kernel) s44893x0_2 p44893x0_4 (by decide +kernel))
private theorem g44893 : Mixed 44894 44909 := from_sparse (skip_interval (n:=15) (w:=0x10060202820a6020d8107602088800602) (by decide +kernel))
private theorem s44909x0_1 : Sum (candidate 44909) 1 192 58 := checked (by decide +kernel)
private theorem s44909x1_2 : Sum (candidate 44909) 193 3 258 := checked (by decide +kernel)
private theorem s44909x0_2 : Sum (candidate 44909) 1 195 316 := join (a:=1) (n:=192) (m:=3) (z:=58) (w:=258) s44909x0_1 s44909x1_2
private theorem p44909x0_1 : Sum (page 44909) 0 32 20485 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44909x1_2 : Sum (page 44909) 32 32 (-16530) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44909x0_2 : Sum (page 44909) 0 64 3955 := join (a:=0) (n:=32) (m:=32) (z:=20485) (w:=(-16530)) p44909x0_1 p44909x1_2
private theorem p44909x2_3 : Sum (page 44909) 64 32 (-21066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44909x3_4 : Sum (page 44909) 96 15 31421 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44909x2_4 : Sum (page 44909) 64 47 10355 := join (a:=64) (n:=32) (m:=15) (z:=(-21066)) (w:=31421) p44909x2_3 p44909x3_4
private theorem p44909x0_4 : Sum (page 44909) 0 111 14310 := join (a:=0) (n:=64) (m:=47) (z:=3955) (w:=10355) p44909x0_2 p44909x2_4
private theorem r44909 : Mixed 44909 44910 := rect_one (certify (K:=195) (blocks:=111) (s:=316) (t:=14310) (by decide +kernel) s44909x0_2 p44909x0_4 (by decide +kernel))
private theorem g44909 : Mixed 44910 44917 := from_sparse (skip_interval (n:=7) (w:=0x100a0201840c202) (by decide +kernel))
private theorem s44917x0_1 : Sum (candidate 44917) 1 192 17 := checked (by decide +kernel)
private theorem s44917x1_2 : Sum (candidate 44917) 193 3 260 := checked (by decide +kernel)
private theorem s44917x0_2 : Sum (candidate 44917) 1 195 277 := join (a:=1) (n:=192) (m:=3) (z:=17) (w:=260) s44917x0_1 s44917x1_2
private theorem p44917x0_1 : Sum (page 44917) 0 32 20444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44917x1_2 : Sum (page 44917) 32 32 (-16483) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44917x0_2 : Sum (page 44917) 0 64 3961 := join (a:=0) (n:=32) (m:=32) (z:=20444) (w:=(-16483)) p44917x0_1 p44917x1_2
private theorem p44917x2_3 : Sum (page 44917) 64 32 (-21031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44917x3_4 : Sum (page 44917) 96 15 31419 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44917x2_4 : Sum (page 44917) 64 47 10388 := join (a:=64) (n:=32) (m:=15) (z:=(-21031)) (w:=31419) p44917x2_3 p44917x3_4
private theorem p44917x0_4 : Sum (page 44917) 0 111 14349 := join (a:=0) (n:=64) (m:=47) (z:=3961) (w:=10388) p44917x0_2 p44917x2_4
private theorem r44917 : Mixed 44917 44918 := rect_one (certify (K:=195) (blocks:=111) (s:=277) (t:=14349) (by decide +kernel) s44917x0_2 p44917x0_4 (by decide +kernel))
private theorem g44917 : Mixed 44918 44927 := from_sparse (skip_interval (n:=9) (w:=0x2018114e020e8201202) (by decide +kernel))
private theorem s44927x0_1 : Sum (candidate 44927) 1 192 43 := checked (by decide +kernel)
private theorem s44927x1_2 : Sum (candidate 44927) 193 3 271 := checked (by decide +kernel)
private theorem s44927x0_2 : Sum (candidate 44927) 1 195 314 := join (a:=1) (n:=192) (m:=3) (z:=43) (w:=271) s44927x0_1 s44927x1_2
private theorem p44927x0_1 : Sum (page 44927) 0 32 20485 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44927x1_2 : Sum (page 44927) 32 32 (-16466) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44927x0_2 : Sum (page 44927) 0 64 4019 := join (a:=0) (n:=32) (m:=32) (z:=20485) (w:=(-16466)) p44927x0_1 p44927x1_2
private theorem p44927x2_3 : Sum (page 44927) 64 32 (-21092) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44927x3_4 : Sum (page 44927) 96 15 31385 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44927x2_4 : Sum (page 44927) 64 47 10293 := join (a:=64) (n:=32) (m:=15) (z:=(-21092)) (w:=31385) p44927x2_3 p44927x3_4
private theorem p44927x0_4 : Sum (page 44927) 0 111 14312 := join (a:=0) (n:=64) (m:=47) (z:=4019) (w:=10293) p44927x0_2 p44927x2_4
private theorem r44927 : Mixed 44927 44928 := rect_one (certify (K:=195) (blocks:=111) (s:=314) (t:=14312) (by decide +kernel) s44927x0_2 p44927x0_4 (by decide +kernel))
private theorem g44927 : Mixed 44928 44939 := from_sparse (skip_interval (n:=11) (w:=0x81208028090604018096680) (by decide +kernel))
private theorem s44939x0_1 : Sum (candidate 44939) 1 192 1 := checked (by decide +kernel)
private theorem s44939x1_2 : Sum (candidate 44939) 193 3 268 := checked (by decide +kernel)
private theorem s44939x0_2 : Sum (candidate 44939) 1 195 269 := join (a:=1) (n:=192) (m:=3) (z:=1) (w:=268) s44939x0_1 s44939x1_2
private theorem p44939x0_1 : Sum (page 44939) 0 32 20554 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44939x1_2 : Sum (page 44939) 32 32 (-16538) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44939x0_2 : Sum (page 44939) 0 64 4016 := join (a:=0) (n:=32) (m:=32) (z:=20554) (w:=(-16538)) p44939x0_1 p44939x1_2
private theorem p44939x2_3 : Sum (page 44939) 64 32 (-21017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44939x3_4 : Sum (page 44939) 96 15 31358 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44939x2_4 : Sum (page 44939) 64 47 10341 := join (a:=64) (n:=32) (m:=15) (z:=(-21017)) (w:=31358) p44939x2_3 p44939x3_4
private theorem p44939x0_4 : Sum (page 44939) 0 111 14357 := join (a:=0) (n:=64) (m:=47) (z:=4016) (w:=10341) p44939x0_2 p44939x2_4
private theorem r44939 : Mixed 44939 44940 := rect_one (certify (K:=195) (blocks:=111) (s:=269) (t:=14357) (by decide +kernel) s44939x0_2 p44939x0_4 (by decide +kernel))
private theorem g44939 : Mixed 44940 44953 := from_sparse (skip_interval (n:=13) (w:=0x8278080604038080a10018081a04) (by decide +kernel))
private theorem h0_1 : Mixed 44491 44492 := r44491
private theorem h1_2 : Mixed 44492 44497 := g44491
private theorem h2_3 : Mixed 44497 44498 := r44497
private theorem h1_3 : Mixed 44492 44498 := mixed_join (b:=44497) h1_2 h2_3
private theorem h0_3 : Mixed 44491 44498 := mixed_join (b:=44492) h0_1 h1_3
private theorem h3_4 : Mixed 44498 44501 := g44497
private theorem h4_5 : Mixed 44501 44502 := r44501
private theorem h5_6 : Mixed 44502 44507 := g44501
private theorem h4_6 : Mixed 44501 44507 := mixed_join (b:=44502) h4_5 h5_6
private theorem h3_6 : Mixed 44498 44507 := mixed_join (b:=44501) h3_4 h4_6
private theorem h0_6 : Mixed 44491 44507 := mixed_join (b:=44498) h0_3 h3_6
private theorem h6_7 : Mixed 44507 44508 := r44507
private theorem h7_8 : Mixed 44508 44519 := g44507
private theorem h8_9 : Mixed 44519 44520 := r44519
private theorem h7_9 : Mixed 44508 44520 := mixed_join (b:=44519) h7_8 h8_9
private theorem h6_9 : Mixed 44507 44520 := mixed_join (b:=44508) h6_7 h7_9
private theorem h9_10 : Mixed 44520 44521 := g44519
private theorem h10_11 : Mixed 44521 44522 := r44521
private theorem h11_12 : Mixed 44522 44531 := g44521
private theorem h10_12 : Mixed 44521 44531 := mixed_join (b:=44522) h10_11 h11_12
private theorem h9_12 : Mixed 44520 44531 := mixed_join (b:=44521) h9_10 h10_12
private theorem h6_12 : Mixed 44507 44531 := mixed_join (b:=44520) h6_9 h9_12
private theorem h0_12 : Mixed 44491 44531 := mixed_join (b:=44507) h0_6 h6_12
private theorem h12_13 : Mixed 44531 44532 := r44531
private theorem h13_14 : Mixed 44532 44533 := g44531
private theorem h14_15 : Mixed 44533 44534 := r44533
private theorem h13_15 : Mixed 44532 44534 := mixed_join (b:=44533) h13_14 h14_15
private theorem h12_15 : Mixed 44531 44534 := mixed_join (b:=44532) h12_13 h13_15
private theorem h15_16 : Mixed 44534 44537 := g44533
private theorem h16_17 : Mixed 44537 44538 := r44537
private theorem h17_18 : Mixed 44538 44543 := g44537
private theorem h16_18 : Mixed 44537 44543 := mixed_join (b:=44538) h16_17 h17_18
private theorem h15_18 : Mixed 44534 44543 := mixed_join (b:=44537) h15_16 h16_18
private theorem h12_18 : Mixed 44531 44543 := mixed_join (b:=44534) h12_15 h15_18
private theorem h18_19 : Mixed 44543 44544 := r44543
private theorem h19_20 : Mixed 44544 44549 := g44543
private theorem h20_21 : Mixed 44549 44550 := r44549
private theorem h19_21 : Mixed 44544 44550 := mixed_join (b:=44549) h19_20 h20_21
private theorem h18_21 : Mixed 44543 44550 := mixed_join (b:=44544) h18_19 h19_21
private theorem h21_22 : Mixed 44550 44563 := g44549
private theorem h22_23 : Mixed 44563 44564 := r44563
private theorem h23_24 : Mixed 44564 44579 := g44563
private theorem h22_24 : Mixed 44563 44579 := mixed_join (b:=44564) h22_23 h23_24
private theorem h21_24 : Mixed 44550 44579 := mixed_join (b:=44563) h21_22 h22_24
private theorem h18_24 : Mixed 44543 44579 := mixed_join (b:=44550) h18_21 h21_24
private theorem h12_24 : Mixed 44531 44579 := mixed_join (b:=44543) h12_18 h18_24
private theorem h0_24 : Mixed 44491 44579 := mixed_join (b:=44531) h0_12 h12_24
private theorem h24_25 : Mixed 44579 44580 := r44579
private theorem h25_26 : Mixed 44580 44587 := g44579
private theorem h26_27 : Mixed 44587 44588 := r44587
private theorem h25_27 : Mixed 44580 44588 := mixed_join (b:=44587) h25_26 h26_27
private theorem h24_27 : Mixed 44579 44588 := mixed_join (b:=44580) h24_25 h25_27
private theorem h27_28 : Mixed 44588 44617 := g44587
private theorem h28_29 : Mixed 44617 44618 := r44617
private theorem h29_30 : Mixed 44618 44621 := g44617
private theorem h28_30 : Mixed 44617 44621 := mixed_join (b:=44618) h28_29 h29_30
private theorem h27_30 : Mixed 44588 44621 := mixed_join (b:=44617) h27_28 h28_30
private theorem h24_30 : Mixed 44579 44621 := mixed_join (b:=44588) h24_27 h27_30
private theorem h30_31 : Mixed 44621 44622 := r44621
private theorem h31_32 : Mixed 44622 44623 := g44621
private theorem h32_33 : Mixed 44623 44624 := r44623
private theorem h31_33 : Mixed 44622 44624 := mixed_join (b:=44623) h31_32 h32_33
private theorem h30_33 : Mixed 44621 44624 := mixed_join (b:=44622) h30_31 h31_33
private theorem h33_34 : Mixed 44624 44633 := g44623
private theorem h34_35 : Mixed 44633 44634 := r44633
private theorem h35_36 : Mixed 44634 44641 := g44633
private theorem h34_36 : Mixed 44633 44641 := mixed_join (b:=44634) h34_35 h35_36
private theorem h33_36 : Mixed 44624 44641 := mixed_join (b:=44633) h33_34 h34_36
private theorem h30_36 : Mixed 44621 44641 := mixed_join (b:=44624) h30_33 h33_36
private theorem h24_36 : Mixed 44579 44641 := mixed_join (b:=44621) h24_30 h30_36
private theorem h36_37 : Mixed 44641 44642 := r44641
private theorem h37_38 : Mixed 44642 44647 := g44641
private theorem h38_39 : Mixed 44647 44648 := r44647
private theorem h37_39 : Mixed 44642 44648 := mixed_join (b:=44647) h37_38 h38_39
private theorem h36_39 : Mixed 44641 44648 := mixed_join (b:=44642) h36_37 h37_39
private theorem h39_40 : Mixed 44648 44651 := g44647
private theorem h40_41 : Mixed 44651 44652 := r44651
private theorem h41_42 : Mixed 44652 44657 := g44651
private theorem h40_42 : Mixed 44651 44657 := mixed_join (b:=44652) h40_41 h41_42
private theorem h39_42 : Mixed 44648 44657 := mixed_join (b:=44651) h39_40 h40_42
private theorem h36_42 : Mixed 44641 44657 := mixed_join (b:=44648) h36_39 h39_42
private theorem h42_43 : Mixed 44657 44658 := r44657
private theorem h43_44 : Mixed 44658 44683 := g44657
private theorem h44_45 : Mixed 44683 44684 := r44683
private theorem h43_45 : Mixed 44658 44684 := mixed_join (b:=44683) h43_44 h44_45
private theorem h42_45 : Mixed 44657 44684 := mixed_join (b:=44658) h42_43 h43_45
private theorem h45_46 : Mixed 44684 44687 := g44683
private theorem h46_47 : Mixed 44687 44688 := r44687
private theorem h47_48 : Mixed 44688 44699 := g44687
private theorem h46_48 : Mixed 44687 44699 := mixed_join (b:=44688) h46_47 h47_48
private theorem h45_48 : Mixed 44684 44699 := mixed_join (b:=44687) h45_46 h46_48
private theorem h42_48 : Mixed 44657 44699 := mixed_join (b:=44684) h42_45 h45_48
private theorem h36_48 : Mixed 44641 44699 := mixed_join (b:=44657) h36_42 h42_48
private theorem h24_48 : Mixed 44579 44699 := mixed_join (b:=44641) h24_36 h36_48
private theorem h0_48 : Mixed 44491 44699 := mixed_join (b:=44579) h0_24 h24_48
private theorem h48_49 : Mixed 44699 44700 := r44699
private theorem h49_50 : Mixed 44700 44701 := g44699
private theorem h50_51 : Mixed 44701 44702 := r44701
private theorem h49_51 : Mixed 44700 44702 := mixed_join (b:=44701) h49_50 h50_51
private theorem h48_51 : Mixed 44699 44702 := mixed_join (b:=44700) h48_49 h49_51
private theorem h51_52 : Mixed 44702 44711 := g44701
private theorem h52_53 : Mixed 44711 44712 := r44711
private theorem h53_54 : Mixed 44712 44729 := g44711
private theorem h52_54 : Mixed 44711 44729 := mixed_join (b:=44712) h52_53 h53_54
private theorem h51_54 : Mixed 44702 44729 := mixed_join (b:=44711) h51_52 h52_54
private theorem h48_54 : Mixed 44699 44729 := mixed_join (b:=44702) h48_51 h51_54
private theorem h54_55 : Mixed 44729 44730 := r44729
private theorem h55_56 : Mixed 44730 44741 := g44729
private theorem h56_57 : Mixed 44741 44742 := r44741
private theorem h55_57 : Mixed 44730 44742 := mixed_join (b:=44741) h55_56 h56_57
private theorem h54_57 : Mixed 44729 44742 := mixed_join (b:=44730) h54_55 h55_57
private theorem h57_58 : Mixed 44742 44753 := g44741
private theorem h58_59 : Mixed 44753 44754 := r44753
private theorem h59_60 : Mixed 44754 44771 := g44753
private theorem h58_60 : Mixed 44753 44771 := mixed_join (b:=44754) h58_59 h59_60
private theorem h57_60 : Mixed 44742 44771 := mixed_join (b:=44753) h57_58 h58_60
private theorem h54_60 : Mixed 44729 44771 := mixed_join (b:=44742) h54_57 h57_60
private theorem h48_60 : Mixed 44699 44771 := mixed_join (b:=44729) h48_54 h54_60
private theorem h60_61 : Mixed 44771 44772 := r44771
private theorem h61_62 : Mixed 44772 44773 := g44771
private theorem h62_63 : Mixed 44773 44774 := r44773
private theorem h61_63 : Mixed 44772 44774 := mixed_join (b:=44773) h61_62 h62_63
private theorem h60_63 : Mixed 44771 44774 := mixed_join (b:=44772) h60_61 h61_63
private theorem h63_64 : Mixed 44774 44777 := g44773
private theorem h64_65 : Mixed 44777 44778 := r44777
private theorem h65_66 : Mixed 44778 44789 := g44777
private theorem h64_66 : Mixed 44777 44789 := mixed_join (b:=44778) h64_65 h65_66
private theorem h63_66 : Mixed 44774 44789 := mixed_join (b:=44777) h63_64 h64_66
private theorem h60_66 : Mixed 44771 44789 := mixed_join (b:=44774) h60_63 h63_66
private theorem h66_67 : Mixed 44789 44790 := r44789
private theorem h67_68 : Mixed 44790 44797 := g44789
private theorem h68_69 : Mixed 44797 44798 := r44797
private theorem h67_69 : Mixed 44790 44798 := mixed_join (b:=44797) h67_68 h68_69
private theorem h66_69 : Mixed 44789 44798 := mixed_join (b:=44790) h66_67 h67_69
private theorem h69_70 : Mixed 44798 44809 := g44797
private theorem h70_71 : Mixed 44809 44810 := r44809
private theorem h71_72 : Mixed 44810 44819 := g44809
private theorem h70_72 : Mixed 44809 44819 := mixed_join (b:=44810) h70_71 h71_72
private theorem h69_72 : Mixed 44798 44819 := mixed_join (b:=44809) h69_70 h70_72
private theorem h66_72 : Mixed 44789 44819 := mixed_join (b:=44798) h66_69 h69_72
private theorem h60_72 : Mixed 44771 44819 := mixed_join (b:=44789) h60_66 h66_72
private theorem h48_72 : Mixed 44699 44819 := mixed_join (b:=44771) h48_60 h60_72
private theorem h72_73 : Mixed 44819 44820 := r44819
private theorem h73_74 : Mixed 44820 44839 := g44819
private theorem h74_75 : Mixed 44839 44840 := r44839
private theorem h73_75 : Mixed 44820 44840 := mixed_join (b:=44839) h73_74 h74_75
private theorem h72_75 : Mixed 44819 44840 := mixed_join (b:=44820) h72_73 h73_75
private theorem h75_76 : Mixed 44840 44843 := g44839
private theorem h76_77 : Mixed 44843 44844 := r44843
private theorem h77_78 : Mixed 44844 44851 := g44843
private theorem h76_78 : Mixed 44843 44851 := mixed_join (b:=44844) h76_77 h77_78
private theorem h75_78 : Mixed 44840 44851 := mixed_join (b:=44843) h75_76 h76_78
private theorem h72_78 : Mixed 44819 44851 := mixed_join (b:=44840) h72_75 h75_78
private theorem h78_79 : Mixed 44851 44852 := r44851
private theorem h79_80 : Mixed 44852 44867 := g44851
private theorem h80_81 : Mixed 44867 44868 := r44867
private theorem h79_81 : Mixed 44852 44868 := mixed_join (b:=44867) h79_80 h80_81
private theorem h78_81 : Mixed 44851 44868 := mixed_join (b:=44852) h78_79 h79_81
private theorem h81_82 : Mixed 44868 44879 := g44867
private theorem h82_83 : Mixed 44879 44880 := r44879
private theorem h83_84 : Mixed 44880 44887 := g44879
private theorem h82_84 : Mixed 44879 44887 := mixed_join (b:=44880) h82_83 h83_84
private theorem h81_84 : Mixed 44868 44887 := mixed_join (b:=44879) h81_82 h82_84
private theorem h78_84 : Mixed 44851 44887 := mixed_join (b:=44868) h78_81 h81_84
private theorem h72_84 : Mixed 44819 44887 := mixed_join (b:=44851) h72_78 h78_84
private theorem h84_85 : Mixed 44887 44888 := r44887
private theorem h85_86 : Mixed 44888 44893 := g44887
private theorem h86_87 : Mixed 44893 44894 := r44893
private theorem h85_87 : Mixed 44888 44894 := mixed_join (b:=44893) h85_86 h86_87
private theorem h84_87 : Mixed 44887 44894 := mixed_join (b:=44888) h84_85 h85_87
private theorem h87_88 : Mixed 44894 44909 := g44893
private theorem h88_89 : Mixed 44909 44910 := r44909
private theorem h89_90 : Mixed 44910 44917 := g44909
private theorem h88_90 : Mixed 44909 44917 := mixed_join (b:=44910) h88_89 h89_90
private theorem h87_90 : Mixed 44894 44917 := mixed_join (b:=44909) h87_88 h88_90
private theorem h84_90 : Mixed 44887 44917 := mixed_join (b:=44894) h84_87 h87_90
private theorem h90_91 : Mixed 44917 44918 := r44917
private theorem h91_92 : Mixed 44918 44927 := g44917
private theorem h92_93 : Mixed 44927 44928 := r44927
private theorem h91_93 : Mixed 44918 44928 := mixed_join (b:=44927) h91_92 h92_93
private theorem h90_93 : Mixed 44917 44928 := mixed_join (b:=44918) h90_91 h91_93
private theorem h93_94 : Mixed 44928 44939 := g44927
private theorem h94_95 : Mixed 44939 44940 := r44939
private theorem h95_96 : Mixed 44940 44953 := g44939
private theorem h94_96 : Mixed 44939 44953 := mixed_join (b:=44940) h94_95 h95_96
private theorem h93_96 : Mixed 44928 44953 := mixed_join (b:=44939) h93_94 h94_96
private theorem h90_96 : Mixed 44917 44953 := mixed_join (b:=44928) h90_93 h93_96
private theorem h84_96 : Mixed 44887 44953 := mixed_join (b:=44917) h84_90 h90_96
private theorem h72_96 : Mixed 44819 44953 := mixed_join (b:=44887) h72_84 h84_96
private theorem h48_96 : Mixed 44699 44953 := mixed_join (b:=44819) h48_72 h72_96
private theorem h0_96 : Mixed 44491 44953 := mixed_join (b:=44699) h0_48 h48_96
public theorem rows : Mixed 44491 44953 := h0_96
end ButheNumeric.Rect.RectGroup098
