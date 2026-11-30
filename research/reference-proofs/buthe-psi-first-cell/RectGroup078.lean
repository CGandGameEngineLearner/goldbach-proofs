module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup078
private theorem s34313x0_1 : Sum (candidate 34313) 1 192 6 := checked (by decide +kernel)
private theorem s34313x1_2 : Sum (candidate 34313) 193 32 (-1663) := checked (by decide +kernel)
private theorem s34313x0_2 : Sum (candidate 34313) 1 224 (-1657) := join (a:=1) (n:=192) (m:=32) (z:=6) (w:=(-1663)) s34313x0_1 s34313x1_2
private theorem p34313x0_1 : Sum (page 34313) 0 32 26796 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34313x1_2 : Sum (page 34313) 32 32 (-21567) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34313x0_2 : Sum (page 34313) 0 64 5229 := join (a:=0) (n:=32) (m:=32) (z:=26796) (w:=(-21567)) p34313x0_1 p34313x1_2
private theorem p34313x2_3 : Sum (page 34313) 64 32 (-27606) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34313x3_4 : Sum (page 34313) 96 31 22467 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34313x2_4 : Sum (page 34313) 64 63 (-5139) := join (a:=64) (n:=32) (m:=31) (z:=(-27606)) (w:=22467) p34313x2_3 p34313x3_4
private theorem p34313x0_4 : Sum (page 34313) 0 127 90 := join (a:=0) (n:=64) (m:=63) (z:=5229) (w:=(-5139)) p34313x0_2 p34313x2_4
private theorem r34313 : Mixed 34313 34314 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1657)) (t:=90) (by decide +kernel) s34313x0_2 p34313x0_4 (by decide +kernel))
private theorem g34313 : Mixed 34314 34319 := from_sparse (skip_interval (n:=5) (w:=0x20d8100a02) (by decide +kernel))
private theorem s34319x0_1 : Sum (candidate 34319) 1 192 (-42) := checked (by decide +kernel)
private theorem s34319x1_2 : Sum (candidate 34319) 193 32 (-1653) := checked (by decide +kernel)
private theorem s34319x0_2 : Sum (candidate 34319) 1 224 (-1695) := join (a:=1) (n:=192) (m:=32) (z:=(-42)) (w:=(-1653)) s34319x0_1 s34319x1_2
private theorem p34319x0_1 : Sum (page 34319) 0 32 26832 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34319x1_2 : Sum (page 34319) 32 32 (-21629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34319x0_2 : Sum (page 34319) 0 64 5203 := join (a:=0) (n:=32) (m:=32) (z:=26832) (w:=(-21629)) p34319x0_1 p34319x1_2
private theorem p34319x2_3 : Sum (page 34319) 64 32 (-27591) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34319x3_4 : Sum (page 34319) 96 31 22516 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34319x2_4 : Sum (page 34319) 64 63 (-5075) := join (a:=64) (n:=32) (m:=31) (z:=(-27591)) (w:=22516) p34319x2_3 p34319x3_4
private theorem p34319x0_4 : Sum (page 34319) 0 127 128 := join (a:=0) (n:=64) (m:=63) (z:=5203) (w:=(-5075)) p34319x0_2 p34319x2_4
private theorem r34319 : Mixed 34319 34320 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1695)) (t:=128) (by decide +kernel) s34319x0_2 p34319x0_4 (by decide +kernel))
private theorem g34319 : Mixed 34320 34327 := from_sparse (skip_interval (n:=7) (w:=0x83204018080e10) (by decide +kernel))
private theorem s34327x0_1 : Sum (candidate 34327) 1 192 (-129) := checked (by decide +kernel)
private theorem s34327x1_2 : Sum (candidate 34327) 193 32 (-1638) := checked (by decide +kernel)
private theorem s34327x0_2 : Sum (candidate 34327) 1 224 (-1767) := join (a:=1) (n:=192) (m:=32) (z:=(-129)) (w:=(-1638)) s34327x0_1 s34327x1_2
private theorem p34327x0_1 : Sum (page 34327) 0 32 26861 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34327x1_2 : Sum (page 34327) 32 32 (-21595) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34327x0_2 : Sum (page 34327) 0 64 5266 := join (a:=0) (n:=32) (m:=32) (z:=26861) (w:=(-21595)) p34327x0_1 p34327x1_2
private theorem p34327x2_3 : Sum (page 34327) 64 32 (-27590) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34327x3_4 : Sum (page 34327) 96 31 22524 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34327x2_4 : Sum (page 34327) 64 63 (-5066) := join (a:=64) (n:=32) (m:=31) (z:=(-27590)) (w:=22524) p34327x2_3 p34327x3_4
private theorem p34327x0_4 : Sum (page 34327) 0 127 200 := join (a:=0) (n:=64) (m:=63) (z:=5266) (w:=(-5066)) p34327x0_2 p34327x2_4
private theorem r34327 : Mixed 34327 34328 := rect_one (certify (K:=224) (blocks:=127) (s:=(-1767)) (t:=200) (by decide +kernel) s34327x0_2 p34327x0_4 (by decide +kernel))
private theorem g34327 : Mixed 34328 34337 := from_sparse (skip_interval (n:=9) (w:=0x20048081a04058080608) (by decide +kernel))
private theorem s34337x0_1 : Sum (candidate 34337) 1 192 (-87) := checked (by decide +kernel)
private theorem s34337x1_2 : Sum (candidate 34337) 193 31 (-1610) := checked (by decide +kernel)
private theorem s34337x0_2 : Sum (candidate 34337) 1 223 (-1697) := join (a:=1) (n:=192) (m:=31) (z:=(-87)) (w:=(-1610)) s34337x0_1 s34337x1_2
private theorem p34337x0_1 : Sum (page 34337) 0 32 26797 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34337x1_2 : Sum (page 34337) 32 32 (-21657) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34337x0_2 : Sum (page 34337) 0 64 5140 := join (a:=0) (n:=32) (m:=32) (z:=26797) (w:=(-21657)) p34337x0_1 p34337x1_2
private theorem p34337x2_3 : Sum (page 34337) 64 32 (-27527) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34337x3_4 : Sum (page 34337) 96 31 22524 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34337x2_4 : Sum (page 34337) 64 63 (-5003) := join (a:=64) (n:=32) (m:=31) (z:=(-27527)) (w:=22524) p34337x2_3 p34337x3_4
private theorem p34337x0_4 : Sum (page 34337) 0 127 137 := join (a:=0) (n:=64) (m:=63) (z:=5140) (w:=(-5003)) p34337x0_2 p34337x2_4
private theorem r34337 : Mixed 34337 34338 := rect_one (certify (K:=223) (blocks:=127) (s:=(-1697)) (t:=137) (by decide +kernel) s34337x0_2 p34337x0_4 (by decide +kernel))
private theorem g34337 : Mixed 34338 34351 := from_sparse (skip_interval (n:=13) (w:=0x2188100602028207a02018102e02) (by decide +kernel))
private theorem s34351x0_1 : Sum (candidate 34351) 1 192 (-175) := checked (by decide +kernel)
private theorem s34351x1_2 : Sum (candidate 34351) 193 31 (-1550) := checked (by decide +kernel)
private theorem s34351x0_2 : Sum (candidate 34351) 1 223 (-1725) := join (a:=1) (n:=192) (m:=31) (z:=(-175)) (w:=(-1550)) s34351x0_1 s34351x1_2
private theorem p34351x0_1 : Sum (page 34351) 0 32 26786 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34351x1_2 : Sum (page 34351) 32 32 (-21670) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34351x0_2 : Sum (page 34351) 0 64 5116 := join (a:=0) (n:=32) (m:=32) (z:=26786) (w:=(-21670)) p34351x0_1 p34351x1_2
private theorem p34351x2_3 : Sum (page 34351) 64 32 (-27501) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34351x3_4 : Sum (page 34351) 96 31 22550 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34351x2_4 : Sum (page 34351) 64 63 (-4951) := join (a:=64) (n:=32) (m:=31) (z:=(-27501)) (w:=22550) p34351x2_3 p34351x3_4
private theorem p34351x0_4 : Sum (page 34351) 0 127 165 := join (a:=0) (n:=64) (m:=63) (z:=5116) (w:=(-4951)) p34351x0_2 p34351x2_4
private theorem r34351 : Mixed 34351 34352 := rect_one (certify (K:=223) (blocks:=127) (s:=(-1725)) (t:=165) (by decide +kernel) s34351x0_2 p34351x0_4 (by decide +kernel))
private theorem g34351 : Mixed 34352 34361 := from_sparse (skip_interval (n:=9) (w:=0x8018082204028081210) (by decide +kernel))
private theorem s34361x0_1 : Sum (candidate 34361) 1 192 (-106) := checked (by decide +kernel)
private theorem s34361x1_2 : Sum (candidate 34361) 193 31 (-1564) := checked (by decide +kernel)
private theorem s34361x0_2 : Sum (candidate 34361) 1 223 (-1670) := join (a:=1) (n:=192) (m:=31) (z:=(-106)) (w:=(-1564)) s34361x0_1 s34361x1_2
private theorem p34361x0_1 : Sum (page 34361) 0 32 26814 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34361x1_2 : Sum (page 34361) 32 32 (-21555) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34361x0_2 : Sum (page 34361) 0 64 5259 := join (a:=0) (n:=32) (m:=32) (z:=26814) (w:=(-21555)) p34361x0_1 p34361x1_2
private theorem p34361x2_3 : Sum (page 34361) 64 32 (-27567) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34361x3_4 : Sum (page 34361) 96 31 22418 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34361x2_4 : Sum (page 34361) 64 63 (-5149) := join (a:=64) (n:=32) (m:=31) (z:=(-27567)) (w:=22418) p34361x2_3 p34361x3_4
private theorem p34361x0_4 : Sum (page 34361) 0 127 110 := join (a:=0) (n:=64) (m:=63) (z:=5259) (w:=(-5149)) p34361x0_2 p34361x2_4
private theorem r34361 : Mixed 34361 34362 := rect_one (certify (K:=223) (blocks:=127) (s:=(-1670)) (t:=110) (by decide +kernel) s34361x0_2 p34361x0_4 (by decide +kernel))
private theorem g34361 : Mixed 34362 34367 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s34367x0_1 : Sum (candidate 34367) 1 192 (-122) := checked (by decide +kernel)
private theorem s34367x1_2 : Sum (candidate 34367) 193 31 (-1561) := checked (by decide +kernel)
private theorem s34367x0_2 : Sum (candidate 34367) 1 223 (-1683) := join (a:=1) (n:=192) (m:=31) (z:=(-122)) (w:=(-1561)) s34367x0_1 s34367x1_2
private theorem p34367x0_1 : Sum (page 34367) 0 32 26755 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34367x1_2 : Sum (page 34367) 32 32 (-21504) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34367x0_2 : Sum (page 34367) 0 64 5251 := join (a:=0) (n:=32) (m:=32) (z:=26755) (w:=(-21504)) p34367x0_1 p34367x1_2
private theorem p34367x2_3 : Sum (page 34367) 64 32 (-27546) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34367x3_4 : Sum (page 34367) 96 31 22418 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34367x2_4 : Sum (page 34367) 64 63 (-5128) := join (a:=64) (n:=32) (m:=31) (z:=(-27546)) (w:=22418) p34367x2_3 p34367x3_4
private theorem p34367x0_4 : Sum (page 34367) 0 127 123 := join (a:=0) (n:=64) (m:=63) (z:=5251) (w:=(-5128)) p34367x0_2 p34367x2_4
private theorem r34367 : Mixed 34367 34368 := rect_one (certify (K:=223) (blocks:=127) (s:=(-1683)) (t:=123) (by decide +kernel) s34367x0_2 p34367x0_4 (by decide +kernel))
private theorem g34367 : Mixed 34368 34369 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s34369x0_1 : Sum (candidate 34369) 1 192 (-120) := checked (by decide +kernel)
private theorem s34369x1_2 : Sum (candidate 34369) 193 31 (-1564) := checked (by decide +kernel)
private theorem s34369x0_2 : Sum (candidate 34369) 1 223 (-1684) := join (a:=1) (n:=192) (m:=31) (z:=(-120)) (w:=(-1564)) s34369x0_1 s34369x1_2
private theorem p34369x0_1 : Sum (page 34369) 0 32 26765 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34369x1_2 : Sum (page 34369) 32 32 (-21493) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34369x0_2 : Sum (page 34369) 0 64 5272 := join (a:=0) (n:=32) (m:=32) (z:=26765) (w:=(-21493)) p34369x0_1 p34369x1_2
private theorem p34369x2_3 : Sum (page 34369) 64 32 (-27543) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34369x3_4 : Sum (page 34369) 96 31 22395 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34369x2_4 : Sum (page 34369) 64 63 (-5148) := join (a:=64) (n:=32) (m:=31) (z:=(-27543)) (w:=22395) p34369x2_3 p34369x3_4
private theorem p34369x0_4 : Sum (page 34369) 0 127 124 := join (a:=0) (n:=64) (m:=63) (z:=5272) (w:=(-5148)) p34369x0_2 p34369x2_4
private theorem r34369 : Mixed 34369 34370 := rect_one (certify (K:=223) (blocks:=127) (s:=(-1684)) (t:=124) (by decide +kernel) s34369x0_2 p34369x0_4 (by decide +kernel))
private theorem g34369 : Mixed 34370 34381 := from_sparse (skip_interval (n:=11) (w:=0x103e02018201602128103602) (by decide +kernel))
private theorem s34381x0_1 : Sum (candidate 34381) 1 192 (-161) := checked (by decide +kernel)
private theorem s34381x1_2 : Sum (candidate 34381) 193 31 (-1520) := checked (by decide +kernel)
private theorem s34381x0_2 : Sum (candidate 34381) 1 223 (-1681) := join (a:=1) (n:=192) (m:=31) (z:=(-161)) (w:=(-1520)) s34381x0_1 s34381x1_2
private theorem p34381x0_1 : Sum (page 34381) 0 32 26774 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34381x1_2 : Sum (page 34381) 32 32 (-21594) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34381x0_2 : Sum (page 34381) 0 64 5180 := join (a:=0) (n:=32) (m:=32) (z:=26774) (w:=(-21594)) p34381x0_1 p34381x1_2
private theorem p34381x2_3 : Sum (page 34381) 64 32 (-27493) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34381x3_4 : Sum (page 34381) 96 31 22434 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34381x2_4 : Sum (page 34381) 64 63 (-5059) := join (a:=64) (n:=32) (m:=31) (z:=(-27493)) (w:=22434) p34381x2_3 p34381x3_4
private theorem p34381x0_4 : Sum (page 34381) 0 127 121 := join (a:=0) (n:=64) (m:=63) (z:=5180) (w:=(-5059)) p34381x0_2 p34381x2_4
private theorem r34381 : Mixed 34381 34382 := rect_one (certify (K:=223) (blocks:=127) (s:=(-1681)) (t:=121) (by decide +kernel) s34381x0_2 p34381x0_4 (by decide +kernel))
private theorem g34381 : Mixed 34382 34403 := from_sparse (skip_interval (n:=21) (w:=0x2018805202058100602518200e02048111202028400602) (by decide +kernel))
private theorem s34403x0_1 : Sum (candidate 34403) 1 192 (-10) := checked (by decide +kernel)
private theorem s34403x1_2 : Sum (candidate 34403) 193 31 (-1478) := checked (by decide +kernel)
private theorem s34403x0_2 : Sum (candidate 34403) 1 223 (-1488) := join (a:=1) (n:=192) (m:=31) (z:=(-10)) (w:=(-1478)) s34403x0_1 s34403x1_2
private theorem p34403x0_1 : Sum (page 34403) 0 32 26756 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34403x1_2 : Sum (page 34403) 32 32 (-21601) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34403x0_2 : Sum (page 34403) 0 64 5155 := join (a:=0) (n:=32) (m:=32) (z:=26756) (w:=(-21601)) p34403x0_1 p34403x1_2
private theorem p34403x2_3 : Sum (page 34403) 64 32 (-27609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34403x3_4 : Sum (page 34403) 96 31 22382 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34403x2_4 : Sum (page 34403) 64 63 (-5227) := join (a:=64) (n:=32) (m:=31) (z:=(-27609)) (w:=22382) p34403x2_3 p34403x3_4
private theorem p34403x0_4 : Sum (page 34403) 0 127 (-72) := join (a:=0) (n:=64) (m:=63) (z:=5155) (w:=(-5227)) p34403x0_2 p34403x2_4
private theorem r34403 : Mixed 34403 34404 := rect_one (certify (K:=223) (blocks:=127) (s:=(-1488)) (t:=(-72)) (by decide +kernel) s34403x0_2 p34403x0_4 (by decide +kernel))
private theorem g34403 : Mixed 34404 34421 := from_sparse (skip_interval (n:=17) (w:=0x401808fe10028080604068082608048080a04) (by decide +kernel))
private theorem s34421x0_1 : Sum (candidate 34421) 1 192 (-98) := checked (by decide +kernel)
private theorem s34421x1_2 : Sum (candidate 34421) 193 31 (-1522) := checked (by decide +kernel)
private theorem s34421x0_2 : Sum (candidate 34421) 1 223 (-1620) := join (a:=1) (n:=192) (m:=31) (z:=(-98)) (w:=(-1522)) s34421x0_1 s34421x1_2
private theorem p34421x0_1 : Sum (page 34421) 0 32 26788 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34421x1_2 : Sum (page 34421) 32 32 (-21556) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34421x0_2 : Sum (page 34421) 0 64 5232 := join (a:=0) (n:=32) (m:=32) (z:=26788) (w:=(-21556)) p34421x0_1 p34421x1_2
private theorem p34421x2_3 : Sum (page 34421) 64 32 (-27520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34421x3_4 : Sum (page 34421) 96 31 22348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34421x2_4 : Sum (page 34421) 64 63 (-5172) := join (a:=64) (n:=32) (m:=31) (z:=(-27520)) (w:=22348) p34421x2_3 p34421x3_4
private theorem p34421x0_4 : Sum (page 34421) 0 127 60 := join (a:=0) (n:=64) (m:=63) (z:=5232) (w:=(-5172)) p34421x0_2 p34421x2_4
private theorem r34421 : Mixed 34421 34422 := rect_one (certify (K:=223) (blocks:=127) (s:=(-1620)) (t:=60) (by decide +kernel) s34421x0_2 p34421x0_4 (by decide +kernel))
private theorem g34421 : Mixed 34422 34429 := from_sparse (skip_interval (n:=7) (w:=0x115a02288203a02) (by decide +kernel))
private theorem s34429x0_1 : Sum (candidate 34429) 1 192 (-125) := checked (by decide +kernel)
private theorem s34429x1_2 : Sum (candidate 34429) 193 31 (-1506) := checked (by decide +kernel)
private theorem s34429x0_2 : Sum (candidate 34429) 1 223 (-1631) := join (a:=1) (n:=192) (m:=31) (z:=(-125)) (w:=(-1506)) s34429x0_1 s34429x1_2
private theorem p34429x0_1 : Sum (page 34429) 0 32 26734 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34429x1_2 : Sum (page 34429) 32 32 (-21520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34429x0_2 : Sum (page 34429) 0 64 5214 := join (a:=0) (n:=32) (m:=32) (z:=26734) (w:=(-21520)) p34429x0_1 p34429x1_2
private theorem p34429x2_3 : Sum (page 34429) 64 32 (-27534) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34429x3_4 : Sum (page 34429) 96 31 22391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34429x2_4 : Sum (page 34429) 64 63 (-5143) := join (a:=64) (n:=32) (m:=31) (z:=(-27534)) (w:=22391) p34429x2_3 p34429x3_4
private theorem p34429x0_4 : Sum (page 34429) 0 127 71 := join (a:=0) (n:=64) (m:=63) (z:=5214) (w:=(-5143)) p34429x0_2 p34429x2_4
private theorem r34429 : Mixed 34429 34430 := rect_one (certify (K:=223) (blocks:=127) (s:=(-1631)) (t:=71) (by decide +kernel) s34429x0_2 p34429x0_4 (by decide +kernel))
private theorem g34429 : Mixed 34430 34439 := from_sparse (skip_interval (n:=9) (w:=0x2018100a0203a000602) (by decide +kernel))
private theorem s34439x0_1 : Sum (candidate 34439) 1 192 (-137) := checked (by decide +kernel)
private theorem s34439x1_2 : Sum (candidate 34439) 193 31 (-1549) := checked (by decide +kernel)
private theorem s34439x0_2 : Sum (candidate 34439) 1 223 (-1686) := join (a:=1) (n:=192) (m:=31) (z:=(-137)) (w:=(-1549)) s34439x0_1 s34439x1_2
private theorem p34439x0_1 : Sum (page 34439) 0 32 26726 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34439x1_2 : Sum (page 34439) 32 32 (-21560) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34439x0_2 : Sum (page 34439) 0 64 5166 := join (a:=0) (n:=32) (m:=32) (z:=26726) (w:=(-21560)) p34439x0_1 p34439x1_2
private theorem p34439x2_3 : Sum (page 34439) 64 32 (-27415) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34439x3_4 : Sum (page 34439) 96 31 22375 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34439x2_4 : Sum (page 34439) 64 63 (-5040) := join (a:=64) (n:=32) (m:=31) (z:=(-27415)) (w:=22375) p34439x2_3 p34439x3_4
private theorem p34439x0_4 : Sum (page 34439) 0 127 126 := join (a:=0) (n:=64) (m:=63) (z:=5166) (w:=(-5040)) p34439x0_2 p34439x2_4
private theorem r34439 : Mixed 34439 34440 := rect_one (certify (K:=223) (blocks:=127) (s:=(-1686)) (t:=126) (by decide +kernel) s34439x0_2 p34439x0_4 (by decide +kernel))
private theorem g34439 : Mixed 34440 34457 := from_sparse (skip_interval (n:=17) (w:=0x8018090604178080610188080a04048081608) (by decide +kernel))
private theorem s34457x0_1 : Sum (candidate 34457) 1 192 (-36) := checked (by decide +kernel)
private theorem s34457x1_2 : Sum (candidate 34457) 193 31 (-1603) := checked (by decide +kernel)
private theorem s34457x0_2 : Sum (candidate 34457) 1 223 (-1639) := join (a:=1) (n:=192) (m:=31) (z:=(-36)) (w:=(-1603)) s34457x0_1 s34457x1_2
private theorem p34457x0_1 : Sum (page 34457) 0 32 26742 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34457x1_2 : Sum (page 34457) 32 32 (-21552) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34457x0_2 : Sum (page 34457) 0 64 5190 := join (a:=0) (n:=32) (m:=32) (z:=26742) (w:=(-21552)) p34457x0_1 p34457x1_2
private theorem p34457x2_3 : Sum (page 34457) 64 32 (-27484) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34457x3_4 : Sum (page 34457) 96 31 22373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34457x2_4 : Sum (page 34457) 64 63 (-5111) := join (a:=64) (n:=32) (m:=31) (z:=(-27484)) (w:=22373) p34457x2_3 p34457x3_4
private theorem p34457x0_4 : Sum (page 34457) 0 127 79 := join (a:=0) (n:=64) (m:=63) (z:=5190) (w:=(-5111)) p34457x0_2 p34457x2_4
private theorem r34457 : Mixed 34457 34458 := rect_one (certify (K:=223) (blocks:=127) (s:=(-1639)) (t:=79) (by decide +kernel) s34457x0_2 p34457x0_4 (by decide +kernel))
private theorem g34457 : Mixed 34458 34469 := from_sparse (skip_interval (n:=11) (w:=0x100602028801602048102202) (by decide +kernel))
private theorem s34469x0_1 : Sum (candidate 34469) 1 192 (-77) := checked (by decide +kernel)
private theorem s34469x1_2 : Sum (candidate 34469) 193 31 (-1617) := checked (by decide +kernel)
private theorem s34469x0_2 : Sum (candidate 34469) 1 223 (-1694) := join (a:=1) (n:=192) (m:=31) (z:=(-77)) (w:=(-1617)) s34469x0_1 s34469x1_2
private theorem p34469x0_1 : Sum (page 34469) 0 32 26695 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34469x1_2 : Sum (page 34469) 32 32 (-21559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34469x0_2 : Sum (page 34469) 0 64 5136 := join (a:=0) (n:=32) (m:=32) (z:=26695) (w:=(-21559)) p34469x0_1 p34469x1_2
private theorem p34469x2_3 : Sum (page 34469) 64 32 (-27442) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34469x3_4 : Sum (page 34469) 96 31 22440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34469x2_4 : Sum (page 34469) 64 63 (-5002) := join (a:=64) (n:=32) (m:=31) (z:=(-27442)) (w:=22440) p34469x2_3 p34469x3_4
private theorem p34469x0_4 : Sum (page 34469) 0 127 134 := join (a:=0) (n:=64) (m:=63) (z:=5136) (w:=(-5002)) p34469x0_2 p34469x2_4
private theorem r34469 : Mixed 34469 34470 := rect_one (certify (K:=223) (blocks:=127) (s:=(-1694)) (t:=134) (by decide +kernel) s34469x0_2 p34469x0_4 (by decide +kernel))
private theorem g34469 : Mixed 34470 34471 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s34471x0_1 : Sum (candidate 34471) 1 192 (-98) := checked (by decide +kernel)
private theorem s34471x1_2 : Sum (candidate 34471) 193 31 (-1628) := checked (by decide +kernel)
private theorem s34471x0_2 : Sum (candidate 34471) 1 223 (-1726) := join (a:=1) (n:=192) (m:=31) (z:=(-98)) (w:=(-1628)) s34471x0_1 s34471x1_2
private theorem p34471x0_1 : Sum (page 34471) 0 32 26668 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34471x1_2 : Sum (page 34471) 32 32 (-21516) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34471x0_2 : Sum (page 34471) 0 64 5152 := join (a:=0) (n:=32) (m:=32) (z:=26668) (w:=(-21516)) p34471x0_1 p34471x1_2
private theorem p34471x2_3 : Sum (page 34471) 64 32 (-27427) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34471x3_4 : Sum (page 34471) 96 31 22441 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34471x2_4 : Sum (page 34471) 64 63 (-4986) := join (a:=64) (n:=32) (m:=31) (z:=(-27427)) (w:=22441) p34471x2_3 p34471x3_4
private theorem p34471x0_4 : Sum (page 34471) 0 127 166 := join (a:=0) (n:=64) (m:=63) (z:=5152) (w:=(-4986)) p34471x0_2 p34471x2_4
private theorem r34471 : Mixed 34471 34472 := rect_one (certify (K:=223) (blocks:=127) (s:=(-1726)) (t:=166) (by decide +kernel) s34471x0_2 p34471x0_4 (by decide +kernel))
private theorem g34471 : Mixed 34472 34483 := from_sparse (skip_interval (n:=11) (w:=0x852100d8082e040c8080608) (by decide +kernel))
private theorem s34483x0_1 : Sum (candidate 34483) 1 192 (-74) := checked (by decide +kernel)
private theorem s34483x1_2 : Sum (candidate 34483) 193 30 (-1598) := checked (by decide +kernel)
private theorem s34483x0_2 : Sum (candidate 34483) 1 222 (-1672) := join (a:=1) (n:=192) (m:=30) (z:=(-74)) (w:=(-1598)) s34483x0_1 s34483x1_2
private theorem p34483x0_1 : Sum (page 34483) 0 32 26732 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34483x1_2 : Sum (page 34483) 32 32 (-21597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34483x0_2 : Sum (page 34483) 0 64 5135 := join (a:=0) (n:=32) (m:=32) (z:=26732) (w:=(-21597)) p34483x0_1 p34483x1_2
private theorem p34483x2_3 : Sum (page 34483) 64 32 (-27445) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34483x3_4 : Sum (page 34483) 96 31 22429 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34483x2_4 : Sum (page 34483) 64 63 (-5016) := join (a:=64) (n:=32) (m:=31) (z:=(-27445)) (w:=22429) p34483x2_3 p34483x3_4
private theorem p34483x0_4 : Sum (page 34483) 0 127 119 := join (a:=0) (n:=64) (m:=63) (z:=5135) (w:=(-5016)) p34483x0_2 p34483x2_4
private theorem r34483 : Mixed 34483 34484 := rect_one (certify (K:=222) (blocks:=127) (s:=(-1672)) (t:=119) (by decide +kernel) s34483x0_2 p34483x0_4 (by decide +kernel))
private theorem g34483 : Mixed 34484 34487 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s34487x0_1 : Sum (candidate 34487) 1 192 (-73) := checked (by decide +kernel)
private theorem s34487x1_2 : Sum (candidate 34487) 193 30 (-1580) := checked (by decide +kernel)
private theorem s34487x0_2 : Sum (candidate 34487) 1 222 (-1653) := join (a:=1) (n:=192) (m:=30) (z:=(-73)) (w:=(-1580)) s34487x0_1 s34487x1_2
private theorem p34487x0_1 : Sum (page 34487) 0 32 26688 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34487x1_2 : Sum (page 34487) 32 32 (-21504) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34487x0_2 : Sum (page 34487) 0 64 5184 := join (a:=0) (n:=32) (m:=32) (z:=26688) (w:=(-21504)) p34487x0_1 p34487x1_2
private theorem p34487x2_3 : Sum (page 34487) 64 32 (-27486) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34487x3_4 : Sum (page 34487) 96 31 22402 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34487x2_4 : Sum (page 34487) 64 63 (-5084) := join (a:=64) (n:=32) (m:=31) (z:=(-27486)) (w:=22402) p34487x2_3 p34487x3_4
private theorem p34487x0_4 : Sum (page 34487) 0 127 100 := join (a:=0) (n:=64) (m:=63) (z:=5184) (w:=(-5084)) p34487x0_2 p34487x2_4
private theorem r34487 : Mixed 34487 34488 := rect_one (certify (K:=222) (blocks:=127) (s:=(-1653)) (t:=100) (by decide +kernel) s34487x0_2 p34487x0_4 (by decide +kernel))
private theorem g34487 : Mixed 34488 34499 := from_sparse (skip_interval (n:=11) (w:=0x81240028082204018080e08) (by decide +kernel))
private theorem s34499x0_1 : Sum (candidate 34499) 1 192 (-76) := checked (by decide +kernel)
private theorem s34499x1_2 : Sum (candidate 34499) 193 30 (-1555) := checked (by decide +kernel)
private theorem s34499x0_2 : Sum (candidate 34499) 1 222 (-1631) := join (a:=1) (n:=192) (m:=30) (z:=(-76)) (w:=(-1555)) s34499x0_1 s34499x1_2
private theorem p34499x0_1 : Sum (page 34499) 0 32 26688 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34499x1_2 : Sum (page 34499) 32 32 (-21497) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34499x0_2 : Sum (page 34499) 0 64 5191 := join (a:=0) (n:=32) (m:=32) (z:=26688) (w:=(-21497)) p34499x0_1 p34499x1_2
private theorem p34499x2_3 : Sum (page 34499) 64 32 (-27498) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34499x3_4 : Sum (page 34499) 96 31 22385 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34499x2_4 : Sum (page 34499) 64 63 (-5113) := join (a:=64) (n:=32) (m:=31) (z:=(-27498)) (w:=22385) p34499x2_3 p34499x3_4
private theorem p34499x0_4 : Sum (page 34499) 0 127 78 := join (a:=0) (n:=64) (m:=63) (z:=5191) (w:=(-5113)) p34499x0_2 p34499x2_4
private theorem r34499 : Mixed 34499 34500 := rect_one (certify (K:=222) (blocks:=127) (s:=(-1631)) (t:=78) (by decide +kernel) s34499x0_2 p34499x0_4 (by decide +kernel))
private theorem g34499 : Mixed 34500 34501 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s34501x0_1 : Sum (candidate 34501) 1 192 (-78) := checked (by decide +kernel)
private theorem s34501x1_2 : Sum (candidate 34501) 193 30 (-1555) := checked (by decide +kernel)
private theorem s34501x0_2 : Sum (candidate 34501) 1 222 (-1633) := join (a:=1) (n:=192) (m:=30) (z:=(-78)) (w:=(-1555)) s34501x0_1 s34501x1_2
private theorem p34501x0_1 : Sum (page 34501) 0 32 26697 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34501x1_2 : Sum (page 34501) 32 32 (-21467) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34501x0_2 : Sum (page 34501) 0 64 5230 := join (a:=0) (n:=32) (m:=32) (z:=26697) (w:=(-21467)) p34501x0_1 p34501x1_2
private theorem p34501x2_3 : Sum (page 34501) 64 32 (-27511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34501x3_4 : Sum (page 34501) 96 31 22361 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34501x2_4 : Sum (page 34501) 64 63 (-5150) := join (a:=64) (n:=32) (m:=31) (z:=(-27511)) (w:=22361) p34501x2_3 p34501x3_4
private theorem p34501x0_4 : Sum (page 34501) 0 127 80 := join (a:=0) (n:=64) (m:=63) (z:=5230) (w:=(-5150)) p34501x0_2 p34501x2_4
private theorem r34501 : Mixed 34501 34502 := rect_one (certify (K:=222) (blocks:=127) (s:=(-1633)) (t:=80) (by decide +kernel) s34501x0_2 p34501x0_4 (by decide +kernel))
private theorem g34501 : Mixed 34502 34511 := from_sparse (skip_interval (n:=9) (w:=0x2018101602028200602) (by decide +kernel))
private theorem s34511x0_1 : Sum (candidate 34511) 1 192 (-53) := checked (by decide +kernel)
private theorem s34511x1_2 : Sum (candidate 34511) 193 30 (-1534) := checked (by decide +kernel)
private theorem s34511x0_2 : Sum (candidate 34511) 1 222 (-1587) := join (a:=1) (n:=192) (m:=30) (z:=(-53)) (w:=(-1534)) s34511x0_1 s34511x1_2
private theorem p34511x0_1 : Sum (page 34511) 0 32 26735 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34511x1_2 : Sum (page 34511) 32 32 (-21506) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34511x0_2 : Sum (page 34511) 0 64 5229 := join (a:=0) (n:=32) (m:=32) (z:=26735) (w:=(-21506)) p34511x0_1 p34511x1_2
private theorem p34511x2_3 : Sum (page 34511) 64 32 (-27546) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34511x3_4 : Sum (page 34511) 96 31 22351 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34511x2_4 : Sum (page 34511) 64 63 (-5195) := join (a:=64) (n:=32) (m:=31) (z:=(-27546)) (w:=22351) p34511x2_3 p34511x3_4
private theorem p34511x0_4 : Sum (page 34511) 0 127 34 := join (a:=0) (n:=64) (m:=63) (z:=5229) (w:=(-5195)) p34511x0_2 p34511x2_4
private theorem r34511 : Mixed 34511 34512 := rect_one (certify (K:=222) (blocks:=127) (s:=(-1587)) (t:=34) (by decide +kernel) s34511x0_2 p34511x0_4 (by decide +kernel))
private theorem g34511 : Mixed 34512 34513 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s34513x0_1 : Sum (candidate 34513) 1 192 (-66) := checked (by decide +kernel)
private theorem s34513x1_2 : Sum (candidate 34513) 193 30 (-1514) := checked (by decide +kernel)
private theorem s34513x0_2 : Sum (candidate 34513) 1 222 (-1580) := join (a:=1) (n:=192) (m:=30) (z:=(-66)) (w:=(-1514)) s34513x0_1 s34513x1_2
private theorem p34513x0_1 : Sum (page 34513) 0 32 26708 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34513x1_2 : Sum (page 34513) 32 32 (-21483) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34513x0_2 : Sum (page 34513) 0 64 5225 := join (a:=0) (n:=32) (m:=32) (z:=26708) (w:=(-21483)) p34513x0_1 p34513x1_2
private theorem p34513x2_3 : Sum (page 34513) 64 32 (-27525) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34513x3_4 : Sum (page 34513) 96 31 22327 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34513x2_4 : Sum (page 34513) 64 63 (-5198) := join (a:=64) (n:=32) (m:=31) (z:=(-27525)) (w:=22327) p34513x2_3 p34513x3_4
private theorem p34513x0_4 : Sum (page 34513) 0 127 27 := join (a:=0) (n:=64) (m:=63) (z:=5225) (w:=(-5198)) p34513x0_2 p34513x2_4
private theorem r34513 : Mixed 34513 34514 := rect_one (certify (K:=222) (blocks:=127) (s:=(-1580)) (t:=27) (by decide +kernel) s34513x0_2 p34513x0_4 (by decide +kernel))
private theorem g34513 : Mixed 34514 34519 := from_sparse (skip_interval (n:=5) (w:=0x2038101202) (by decide +kernel))
private theorem s34519x0_1 : Sum (candidate 34519) 1 192 (-68) := checked (by decide +kernel)
private theorem s34519x1_2 : Sum (candidate 34519) 193 30 (-1505) := checked (by decide +kernel)
private theorem s34519x0_2 : Sum (candidate 34519) 1 222 (-1573) := join (a:=1) (n:=192) (m:=30) (z:=(-68)) (w:=(-1505)) s34519x0_1 s34519x1_2
private theorem p34519x0_1 : Sum (page 34519) 0 32 26682 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34519x1_2 : Sum (page 34519) 32 32 (-21520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34519x0_2 : Sum (page 34519) 0 64 5162 := join (a:=0) (n:=32) (m:=32) (z:=26682) (w:=(-21520)) p34519x0_1 p34519x1_2
private theorem p34519x2_3 : Sum (page 34519) 64 32 (-27483) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34519x3_4 : Sum (page 34519) 96 31 22341 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34519x2_4 : Sum (page 34519) 64 63 (-5142) := join (a:=64) (n:=32) (m:=31) (z:=(-27483)) (w:=22341) p34519x2_3 p34519x3_4
private theorem p34519x0_4 : Sum (page 34519) 0 127 20 := join (a:=0) (n:=64) (m:=63) (z:=5162) (w:=(-5142)) p34519x0_2 p34519x2_4
private theorem r34519 : Mixed 34519 34520 := rect_one (certify (K:=222) (blocks:=127) (s:=(-1573)) (t:=20) (by decide +kernel) s34519x0_2 p34519x0_4 (by decide +kernel))
private theorem g34519 : Mixed 34520 34537 := from_sparse (skip_interval (n:=17) (w:=0x8028083604038081620018083204098080608) (by decide +kernel))
private theorem s34537x0_1 : Sum (candidate 34537) 1 192 (-114) := checked (by decide +kernel)
private theorem s34537x1_2 : Sum (candidate 34537) 193 30 (-1495) := checked (by decide +kernel)
private theorem s34537x0_2 : Sum (candidate 34537) 1 222 (-1609) := join (a:=1) (n:=192) (m:=30) (z:=(-114)) (w:=(-1495)) s34537x0_1 s34537x1_2
private theorem p34537x0_1 : Sum (page 34537) 0 32 26716 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34537x1_2 : Sum (page 34537) 32 32 (-21559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34537x0_2 : Sum (page 34537) 0 64 5157 := join (a:=0) (n:=32) (m:=32) (z:=26716) (w:=(-21559)) p34537x0_1 p34537x1_2
private theorem p34537x2_3 : Sum (page 34537) 64 32 (-27397) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34537x3_4 : Sum (page 34537) 96 31 22296 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34537x2_4 : Sum (page 34537) 64 63 (-5101) := join (a:=64) (n:=32) (m:=31) (z:=(-27397)) (w:=22296) p34537x2_3 p34537x3_4
private theorem p34537x0_4 : Sum (page 34537) 0 127 56 := join (a:=0) (n:=64) (m:=63) (z:=5157) (w:=(-5101)) p34537x0_2 p34537x2_4
private theorem r34537 : Mixed 34537 34538 := rect_one (certify (K:=222) (blocks:=127) (s:=(-1609)) (t:=56) (by decide +kernel) s34537x0_2 p34537x0_4 (by decide +kernel))
private theorem g34537 : Mixed 34538 34543 := from_sparse (skip_interval (n:=5) (w:=0x2068100602) (by decide +kernel))
private theorem s34543x0_1 : Sum (candidate 34543) 1 192 (-123) := checked (by decide +kernel)
private theorem s34543x1_2 : Sum (candidate 34543) 193 30 (-1501) := checked (by decide +kernel)
private theorem s34543x0_2 : Sum (candidate 34543) 1 222 (-1624) := join (a:=1) (n:=192) (m:=30) (z:=(-123)) (w:=(-1501)) s34543x0_1 s34543x1_2
private theorem p34543x0_1 : Sum (page 34543) 0 32 26667 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34543x1_2 : Sum (page 34543) 32 32 (-21473) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34543x0_2 : Sum (page 34543) 0 64 5194 := join (a:=0) (n:=32) (m:=32) (z:=26667) (w:=(-21473)) p34543x0_1 p34543x1_2
private theorem p34543x2_3 : Sum (page 34543) 64 32 (-27387) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34543x3_4 : Sum (page 34543) 96 31 22264 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34543x2_4 : Sum (page 34543) 64 63 (-5123) := join (a:=64) (n:=32) (m:=31) (z:=(-27387)) (w:=22264) p34543x2_3 p34543x3_4
private theorem p34543x0_4 : Sum (page 34543) 0 127 71 := join (a:=0) (n:=64) (m:=63) (z:=5194) (w:=(-5123)) p34543x0_2 p34543x2_4
private theorem r34543 : Mixed 34543 34544 := rect_one (certify (K:=222) (blocks:=127) (s:=(-1624)) (t:=71) (by decide +kernel) s34543x0_2 p34543x0_4 (by decide +kernel))
private theorem g34543 : Mixed 34544 34549 := from_sparse (skip_interval (n:=5) (w:=0x4598080610) (by decide +kernel))
private theorem s34549x0_1 : Sum (candidate 34549) 1 192 (-138) := checked (by decide +kernel)
private theorem s34549x1_2 : Sum (candidate 34549) 193 30 (-1456) := checked (by decide +kernel)
private theorem s34549x0_2 : Sum (candidate 34549) 1 222 (-1594) := join (a:=1) (n:=192) (m:=30) (z:=(-138)) (w:=(-1456)) s34549x0_1 s34549x1_2
private theorem p34549x0_1 : Sum (page 34549) 0 32 26626 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34549x1_2 : Sum (page 34549) 32 32 (-21539) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34549x0_2 : Sum (page 34549) 0 64 5087 := join (a:=0) (n:=32) (m:=32) (z:=26626) (w:=(-21539)) p34549x0_1 p34549x1_2
private theorem p34549x2_3 : Sum (page 34549) 64 32 (-27358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34549x3_4 : Sum (page 34549) 96 31 22312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34549x2_4 : Sum (page 34549) 64 63 (-5046) := join (a:=64) (n:=32) (m:=31) (z:=(-27358)) (w:=22312) p34549x2_3 p34549x3_4
private theorem p34549x0_4 : Sum (page 34549) 0 127 41 := join (a:=0) (n:=64) (m:=63) (z:=5087) (w:=(-5046)) p34549x0_2 p34549x2_4
private theorem r34549 : Mixed 34549 34550 := rect_one (certify (K:=222) (blocks:=127) (s:=(-1594)) (t:=41) (by decide +kernel) s34549x0_2 p34549x0_4 (by decide +kernel))
private theorem g34549 : Mixed 34550 34583 := from_sparse (skip_interval (n:=33) (w:=0x2018112e02238400602038116a02048201a0202810060208a1c0e02018100a02368201202) (by decide +kernel))
private theorem s34583x0_1 : Sum (candidate 34583) 1 192 (-219) := checked (by decide +kernel)
private theorem s34583x1_2 : Sum (candidate 34583) 193 30 (-1401) := checked (by decide +kernel)
private theorem s34583x0_2 : Sum (candidate 34583) 1 222 (-1620) := join (a:=1) (n:=192) (m:=30) (z:=(-219)) (w:=(-1401)) s34583x0_1 s34583x1_2
private theorem p34583x0_1 : Sum (page 34583) 0 32 26570 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34583x1_2 : Sum (page 34583) 32 32 (-21394) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34583x0_2 : Sum (page 34583) 0 64 5176 := join (a:=0) (n:=32) (m:=32) (z:=26570) (w:=(-21394)) p34583x0_1 p34583x1_2
private theorem p34583x2_3 : Sum (page 34583) 64 32 (-27395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34583x3_4 : Sum (page 34583) 96 31 22286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34583x2_4 : Sum (page 34583) 64 63 (-5109) := join (a:=64) (n:=32) (m:=31) (z:=(-27395)) (w:=22286) p34583x2_3 p34583x3_4
private theorem p34583x0_4 : Sum (page 34583) 0 127 67 := join (a:=0) (n:=64) (m:=63) (z:=5176) (w:=(-5109)) p34583x0_2 p34583x2_4
private theorem r34583 : Mixed 34583 34584 := rect_one (certify (K:=222) (blocks:=127) (s:=(-1620)) (t:=67) (by decide +kernel) s34583x0_2 p34583x0_4 (by decide +kernel))
private theorem g34583 : Mixed 34584 34589 := from_sparse (skip_interval (n:=5) (w:=0x4288080a08) (by decide +kernel))
private theorem s34589x0_1 : Sum (candidate 34589) 1 192 (-171) := checked (by decide +kernel)
private theorem s34589x1_2 : Sum (candidate 34589) 193 32 (-1405) := checked (by decide +kernel)
private theorem s34589x0_2 : Sum (candidate 34589) 1 224 (-1576) := join (a:=1) (n:=192) (m:=32) (z:=(-171)) (w:=(-1405)) s34589x0_1 s34589x1_2
private theorem p34589x0_1 : Sum (page 34589) 0 32 26626 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34589x1_2 : Sum (page 34589) 32 32 (-21474) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34589x0_2 : Sum (page 34589) 0 64 5152 := join (a:=0) (n:=32) (m:=32) (z:=26626) (w:=(-21474)) p34589x0_1 p34589x1_2
private theorem p34589x2_3 : Sum (page 34589) 64 32 (-27378) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34589x3_4 : Sum (page 34589) 96 30 33435 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34589x2_4 : Sum (page 34589) 64 62 6057 := join (a:=64) (n:=32) (m:=30) (z:=(-27378)) (w:=33435) p34589x2_3 p34589x3_4
private theorem p34589x0_4 : Sum (page 34589) 0 126 11209 := join (a:=0) (n:=64) (m:=62) (z:=5152) (w:=6057) p34589x0_2 p34589x2_4
private theorem r34589 : Mixed 34589 34590 := rect_one (certify (K:=224) (blocks:=126) (s:=(-1576)) (t:=11209) (by decide +kernel) s34589x0_2 p34589x0_4 (by decide +kernel))
private theorem g34589 : Mixed 34590 34591 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s34591x0_1 : Sum (candidate 34591) 1 192 (-178) := checked (by decide +kernel)
private theorem s34591x1_2 : Sum (candidate 34591) 193 32 (-1385) := checked (by decide +kernel)
private theorem s34591x0_2 : Sum (candidate 34591) 1 224 (-1563) := join (a:=1) (n:=192) (m:=32) (z:=(-178)) (w:=(-1385)) s34591x0_1 s34591x1_2
private theorem p34591x0_1 : Sum (page 34591) 0 32 26571 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34591x1_2 : Sum (page 34591) 32 32 (-21440) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34591x0_2 : Sum (page 34591) 0 64 5131 := join (a:=0) (n:=32) (m:=32) (z:=26571) (w:=(-21440)) p34591x0_1 p34591x1_2
private theorem p34591x2_3 : Sum (page 34591) 64 32 (-27375) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34591x3_4 : Sum (page 34591) 96 30 33440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34591x2_4 : Sum (page 34591) 64 62 6065 := join (a:=64) (n:=32) (m:=30) (z:=(-27375)) (w:=33440) p34591x2_3 p34591x3_4
private theorem p34591x0_4 : Sum (page 34591) 0 126 11196 := join (a:=0) (n:=64) (m:=62) (z:=5131) (w:=6065) p34591x0_2 p34591x2_4
private theorem r34591 : Mixed 34591 34592 := rect_one (certify (K:=224) (blocks:=126) (s:=(-1563)) (t:=11196) (by decide +kernel) s34591x0_2 p34591x0_4 (by decide +kernel))
private theorem g34591 : Mixed 34592 34603 := from_sparse (skip_interval (n:=11) (w:=0x80e08018083a04028080620) (by decide +kernel))
private theorem s34603x0_1 : Sum (candidate 34603) 1 192 (-103) := checked (by decide +kernel)
private theorem s34603x1_2 : Sum (candidate 34603) 193 31 (-1523) := checked (by decide +kernel)
private theorem s34603x0_2 : Sum (candidate 34603) 1 223 (-1626) := join (a:=1) (n:=192) (m:=31) (z:=(-103)) (w:=(-1523)) s34603x0_1 s34603x1_2
private theorem p34603x0_1 : Sum (page 34603) 0 32 26665 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34603x1_2 : Sum (page 34603) 32 32 (-21477) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34603x0_2 : Sum (page 34603) 0 64 5188 := join (a:=0) (n:=32) (m:=32) (z:=26665) (w:=(-21477)) p34603x0_1 p34603x1_2
private theorem p34603x2_3 : Sum (page 34603) 64 32 (-27383) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34603x3_4 : Sum (page 34603) 96 30 33411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34603x2_4 : Sum (page 34603) 64 62 6028 := join (a:=64) (n:=32) (m:=30) (z:=(-27383)) (w:=33411) p34603x2_3 p34603x3_4
private theorem p34603x0_4 : Sum (page 34603) 0 126 11216 := join (a:=0) (n:=64) (m:=62) (z:=5188) (w:=6028) p34603x0_2 p34603x2_4
private theorem r34603 : Mixed 34603 34604 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1626)) (t:=11216) (by decide +kernel) s34603x0_2 p34603x0_4 (by decide +kernel))
private theorem g34603 : Mixed 34604 34607 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s34607x0_1 : Sum (candidate 34607) 1 192 (-107) := checked (by decide +kernel)
private theorem s34607x1_2 : Sum (candidate 34607) 193 31 (-1505) := checked (by decide +kernel)
private theorem s34607x0_2 : Sum (candidate 34607) 1 223 (-1612) := join (a:=1) (n:=192) (m:=31) (z:=(-107)) (w:=(-1505)) s34607x0_1 s34607x1_2
private theorem p34607x0_1 : Sum (page 34607) 0 32 26598 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34607x1_2 : Sum (page 34607) 32 32 (-21425) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34607x0_2 : Sum (page 34607) 0 64 5173 := join (a:=0) (n:=32) (m:=32) (z:=26598) (w:=(-21425)) p34607x0_1 p34607x1_2
private theorem p34607x2_3 : Sum (page 34607) 64 32 (-27395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34607x3_4 : Sum (page 34607) 96 30 33424 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34607x2_4 : Sum (page 34607) 64 62 6029 := join (a:=64) (n:=32) (m:=30) (z:=(-27395)) (w:=33424) p34607x2_3 p34607x3_4
private theorem p34607x0_4 : Sum (page 34607) 0 126 11202 := join (a:=0) (n:=64) (m:=62) (z:=5173) (w:=6029) p34607x0_2 p34607x2_4
private theorem r34607 : Mixed 34607 34608 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1612)) (t:=11202) (by decide +kernel) s34607x0_2 p34607x0_4 (by decide +kernel))
private theorem g34607 : Mixed 34608 34613 := from_sparse (skip_interval (n:=5) (w:=0x4018086a10) (by decide +kernel))
private theorem s34613x0_1 : Sum (candidate 34613) 1 192 (-27) := checked (by decide +kernel)
private theorem s34613x1_2 : Sum (candidate 34613) 193 31 (-1520) := checked (by decide +kernel)
private theorem s34613x0_2 : Sum (candidate 34613) 1 223 (-1547) := join (a:=1) (n:=192) (m:=31) (z:=(-27)) (w:=(-1520)) s34613x0_1 s34613x1_2
private theorem p34613x0_1 : Sum (page 34613) 0 32 26615 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34613x1_2 : Sum (page 34613) 32 32 (-21438) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34613x0_2 : Sum (page 34613) 0 64 5177 := join (a:=0) (n:=32) (m:=32) (z:=26615) (w:=(-21438)) p34613x0_1 p34613x1_2
private theorem p34613x2_3 : Sum (page 34613) 64 32 (-27448) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34613x3_4 : Sum (page 34613) 96 30 33408 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34613x2_4 : Sum (page 34613) 64 62 5960 := join (a:=64) (n:=32) (m:=30) (z:=(-27448)) (w:=33408) p34613x2_3 p34613x3_4
private theorem p34613x0_4 : Sum (page 34613) 0 126 11137 := join (a:=0) (n:=64) (m:=62) (z:=5177) (w:=5960) p34613x0_2 p34613x2_4
private theorem r34613 : Mixed 34613 34614 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1547)) (t:=11137) (by decide +kernel) s34613x0_2 p34613x0_4 (by decide +kernel))
private theorem g34613 : Mixed 34614 34631 := from_sparse (skip_interval (n:=17) (w:=0x2018103e023e90012022c8101a02018200a02) (by decide +kernel))
private theorem s34631x0_1 : Sum (candidate 34631) 1 192 (-173) := checked (by decide +kernel)
private theorem s34631x1_2 : Sum (candidate 34631) 193 31 (-1522) := checked (by decide +kernel)
private theorem s34631x0_2 : Sum (candidate 34631) 1 223 (-1695) := join (a:=1) (n:=192) (m:=31) (z:=(-173)) (w:=(-1522)) s34631x0_1 s34631x1_2
private theorem p34631x0_1 : Sum (page 34631) 0 32 26568 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34631x1_2 : Sum (page 34631) 32 32 (-21393) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34631x0_2 : Sum (page 34631) 0 64 5175 := join (a:=0) (n:=32) (m:=32) (z:=26568) (w:=(-21393)) p34631x0_1 p34631x1_2
private theorem p34631x2_3 : Sum (page 34631) 64 32 (-27365) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34631x3_4 : Sum (page 34631) 96 30 33475 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34631x2_4 : Sum (page 34631) 64 62 6110 := join (a:=64) (n:=32) (m:=30) (z:=(-27365)) (w:=33475) p34631x2_3 p34631x3_4
private theorem p34631x0_4 : Sum (page 34631) 0 126 11285 := join (a:=0) (n:=64) (m:=62) (z:=5175) (w:=6110) p34631x0_2 p34631x2_4
private theorem r34631 : Mixed 34631 34632 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1695)) (t:=11285) (by decide +kernel) s34631x0_2 p34631x0_4 (by decide +kernel))
private theorem g34631 : Mixed 34632 34649 := from_sparse (skip_interval (n:=17) (w:=0x8018080a04328083610058082604018087608) (by decide +kernel))
private theorem s34649x0_1 : Sum (candidate 34649) 1 192 (-145) := checked (by decide +kernel)
private theorem s34649x1_2 : Sum (candidate 34649) 193 31 (-1513) := checked (by decide +kernel)
private theorem s34649x0_2 : Sum (candidate 34649) 1 223 (-1658) := join (a:=1) (n:=192) (m:=31) (z:=(-145)) (w:=(-1513)) s34649x0_1 s34649x1_2
private theorem p34649x0_1 : Sum (page 34649) 0 32 26555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34649x1_2 : Sum (page 34649) 32 32 (-21345) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34649x0_2 : Sum (page 34649) 0 64 5210 := join (a:=0) (n:=32) (m:=32) (z:=26555) (w:=(-21345)) p34649x0_1 p34649x1_2
private theorem p34649x2_3 : Sum (page 34649) 64 32 (-27331) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34649x3_4 : Sum (page 34649) 96 30 33369 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34649x2_4 : Sum (page 34649) 64 62 6038 := join (a:=64) (n:=32) (m:=30) (z:=(-27331)) (w:=33369) p34649x2_3 p34649x3_4
private theorem p34649x0_4 : Sum (page 34649) 0 126 11248 := join (a:=0) (n:=64) (m:=62) (z:=5210) (w:=6038) p34649x0_2 p34649x2_4
private theorem r34649 : Mixed 34649 34650 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1658)) (t:=11248) (by decide +kernel) s34649x0_2 p34649x0_4 (by decide +kernel))
private theorem g34649 : Mixed 34650 34651 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s34651x0_1 : Sum (candidate 34651) 1 192 (-133) := checked (by decide +kernel)
private theorem s34651x1_2 : Sum (candidate 34651) 193 31 (-1528) := checked (by decide +kernel)
private theorem s34651x0_2 : Sum (candidate 34651) 1 223 (-1661) := join (a:=1) (n:=192) (m:=31) (z:=(-133)) (w:=(-1528)) s34651x0_1 s34651x1_2
private theorem p34651x0_1 : Sum (page 34651) 0 32 26564 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34651x1_2 : Sum (page 34651) 32 32 (-21366) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34651x0_2 : Sum (page 34651) 0 64 5198 := join (a:=0) (n:=32) (m:=32) (z:=26564) (w:=(-21366)) p34651x0_1 p34651x1_2
private theorem p34651x2_3 : Sum (page 34651) 64 32 (-27313) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34651x3_4 : Sum (page 34651) 96 30 33366 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34651x2_4 : Sum (page 34651) 64 62 6053 := join (a:=64) (n:=32) (m:=30) (z:=(-27313)) (w:=33366) p34651x2_3 p34651x3_4
private theorem p34651x0_4 : Sum (page 34651) 0 126 11251 := join (a:=0) (n:=64) (m:=62) (z:=5198) (w:=6053) p34651x0_2 p34651x2_4
private theorem r34651 : Mixed 34651 34652 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1661)) (t:=11251) (by decide +kernel) s34651x0_2 p34651x0_4 (by decide +kernel))
private theorem g34651 : Mixed 34652 34667 := from_sparse (skip_interval (n:=15) (w:=0x80608088081604048080e20028080604) (by decide +kernel))
private theorem s34667x0_1 : Sum (candidate 34667) 1 192 (-112) := checked (by decide +kernel)
private theorem s34667x1_2 : Sum (candidate 34667) 193 31 (-1467) := checked (by decide +kernel)
private theorem s34667x0_2 : Sum (candidate 34667) 1 223 (-1579) := join (a:=1) (n:=192) (m:=31) (z:=(-112)) (w:=(-1467)) s34667x0_1 s34667x1_2
private theorem p34667x0_1 : Sum (page 34667) 0 32 26593 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34667x1_2 : Sum (page 34667) 32 32 (-21470) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34667x0_2 : Sum (page 34667) 0 64 5123 := join (a:=0) (n:=32) (m:=32) (z:=26593) (w:=(-21470)) p34667x0_1 p34667x1_2
private theorem p34667x2_3 : Sum (page 34667) 64 32 (-27328) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34667x3_4 : Sum (page 34667) 96 30 33374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34667x2_4 : Sum (page 34667) 64 62 6046 := join (a:=64) (n:=32) (m:=30) (z:=(-27328)) (w:=33374) p34667x2_3 p34667x3_4
private theorem p34667x0_4 : Sum (page 34667) 0 126 11169 := join (a:=0) (n:=64) (m:=62) (z:=5123) (w:=6046) p34667x0_2 p34667x2_4
private theorem r34667 : Mixed 34667 34668 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1579)) (t:=11169) (by decide +kernel) s34667x0_2 p34667x0_4 (by decide +kernel))
private theorem g34667 : Mixed 34668 34673 := from_sparse (skip_interval (n:=5) (w:=0x10018084a04) (by decide +kernel))
private theorem s34673x0_1 : Sum (candidate 34673) 1 192 (-82) := checked (by decide +kernel)
private theorem s34673x1_2 : Sum (candidate 34673) 193 31 (-1435) := checked (by decide +kernel)
private theorem s34673x0_2 : Sum (candidate 34673) 1 223 (-1517) := join (a:=1) (n:=192) (m:=31) (z:=(-82)) (w:=(-1435)) s34673x0_1 s34673x1_2
private theorem p34673x0_1 : Sum (page 34673) 0 32 26542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34673x1_2 : Sum (page 34673) 32 32 (-21406) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34673x0_2 : Sum (page 34673) 0 64 5136 := join (a:=0) (n:=32) (m:=32) (z:=26542) (w:=(-21406)) p34673x0_1 p34673x1_2
private theorem p34673x2_3 : Sum (page 34673) 64 32 (-27358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34673x3_4 : Sum (page 34673) 96 30 33329 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34673x2_4 : Sum (page 34673) 64 62 5971 := join (a:=64) (n:=32) (m:=30) (z:=(-27358)) (w:=33329) p34673x2_3 p34673x3_4
private theorem p34673x0_4 : Sum (page 34673) 0 126 11107 := join (a:=0) (n:=64) (m:=62) (z:=5136) (w:=5971) p34673x0_2 p34673x2_4
private theorem r34673 : Mixed 34673 34674 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1517)) (t:=11107) (by decide +kernel) s34673x0_2 p34673x0_4 (by decide +kernel))
private theorem g34673 : Mixed 34674 34679 := from_sparse (skip_interval (n:=5) (w:=0x2048103202) (by decide +kernel))
private theorem s34679x0_1 : Sum (candidate 34679) 1 192 (-100) := checked (by decide +kernel)
private theorem s34679x1_2 : Sum (candidate 34679) 193 31 (-1459) := checked (by decide +kernel)
private theorem s34679x0_2 : Sum (candidate 34679) 1 223 (-1559) := join (a:=1) (n:=192) (m:=31) (z:=(-100)) (w:=(-1459)) s34679x0_1 s34679x1_2
private theorem p34679x0_1 : Sum (page 34679) 0 32 26538 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34679x1_2 : Sum (page 34679) 32 32 (-21364) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34679x0_2 : Sum (page 34679) 0 64 5174 := join (a:=0) (n:=32) (m:=32) (z:=26538) (w:=(-21364)) p34679x0_1 p34679x1_2
private theorem p34679x2_3 : Sum (page 34679) 64 32 (-27337) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34679x3_4 : Sum (page 34679) 96 30 33312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34679x2_4 : Sum (page 34679) 64 62 5975 := join (a:=64) (n:=32) (m:=30) (z:=(-27337)) (w:=33312) p34679x2_3 p34679x3_4
private theorem p34679x0_4 : Sum (page 34679) 0 126 11149 := join (a:=0) (n:=64) (m:=62) (z:=5174) (w:=5975) p34679x0_2 p34679x2_4
private theorem r34679 : Mixed 34679 34680 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1559)) (t:=11149) (by decide +kernel) s34679x0_2 p34679x0_4 (by decide +kernel))
private theorem g34679 : Mixed 34680 34687 := from_sparse (skip_interval (n:=7) (w:=0x80a04018089e08) (by decide +kernel))
private theorem s34687x0_1 : Sum (candidate 34687) 1 192 (-221) := checked (by decide +kernel)
private theorem s34687x1_2 : Sum (candidate 34687) 193 31 (-1437) := checked (by decide +kernel)
private theorem s34687x0_2 : Sum (candidate 34687) 1 223 (-1658) := join (a:=1) (n:=192) (m:=31) (z:=(-221)) (w:=(-1437)) s34687x0_1 s34687x1_2
private theorem p34687x0_1 : Sum (page 34687) 0 32 26550 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34687x1_2 : Sum (page 34687) 32 32 (-21373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34687x0_2 : Sum (page 34687) 0 64 5177 := join (a:=0) (n:=32) (m:=32) (z:=26550) (w:=(-21373)) p34687x0_1 p34687x1_2
private theorem p34687x2_3 : Sum (page 34687) 64 32 (-27242) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34687x3_4 : Sum (page 34687) 96 30 33313 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34687x2_4 : Sum (page 34687) 64 62 6071 := join (a:=64) (n:=32) (m:=30) (z:=(-27242)) (w:=33313) p34687x2_3 p34687x3_4
private theorem p34687x0_4 : Sum (page 34687) 0 126 11248 := join (a:=0) (n:=64) (m:=62) (z:=5177) (w:=6071) p34687x0_2 p34687x2_4
private theorem r34687 : Mixed 34687 34688 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1658)) (t:=11248) (by decide +kernel) s34687x0_2 p34687x0_4 (by decide +kernel))
private theorem g34687 : Mixed 34688 34693 := from_sparse (skip_interval (n:=5) (w:=0x4388080680) (by decide +kernel))
private theorem s34693x0_1 : Sum (candidate 34693) 1 192 (-229) := checked (by decide +kernel)
private theorem s34693x1_2 : Sum (candidate 34693) 193 31 (-1408) := checked (by decide +kernel)
private theorem s34693x0_2 : Sum (candidate 34693) 1 223 (-1637) := join (a:=1) (n:=192) (m:=31) (z:=(-229)) (w:=(-1408)) s34693x0_1 s34693x1_2
private theorem p34693x0_1 : Sum (page 34693) 0 32 26580 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34693x1_2 : Sum (page 34693) 32 32 (-21400) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34693x0_2 : Sum (page 34693) 0 64 5180 := join (a:=0) (n:=32) (m:=32) (z:=26580) (w:=(-21400)) p34693x0_1 p34693x1_2
private theorem p34693x2_3 : Sum (page 34693) 64 32 (-27282) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34693x3_4 : Sum (page 34693) 96 30 33329 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34693x2_4 : Sum (page 34693) 64 62 6047 := join (a:=64) (n:=32) (m:=30) (z:=(-27282)) (w:=33329) p34693x2_3 p34693x3_4
private theorem p34693x0_4 : Sum (page 34693) 0 126 11227 := join (a:=0) (n:=64) (m:=62) (z:=5180) (w:=6047) p34693x0_2 p34693x2_4
private theorem r34693 : Mixed 34693 34694 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1637)) (t:=11227) (by decide +kernel) s34693x0_2 p34693x0_4 (by decide +kernel))
private theorem g34693 : Mixed 34694 34703 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02068203602) (by decide +kernel))
private theorem s34703x0_1 : Sum (candidate 34703) 1 192 (-104) := checked (by decide +kernel)
private theorem s34703x1_2 : Sum (candidate 34703) 193 31 (-1424) := checked (by decide +kernel)
private theorem s34703x0_2 : Sum (candidate 34703) 1 223 (-1528) := join (a:=1) (n:=192) (m:=31) (z:=(-104)) (w:=(-1424)) s34703x0_1 s34703x1_2
private theorem p34703x0_1 : Sum (page 34703) 0 32 26493 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34703x1_2 : Sum (page 34703) 32 32 (-21373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34703x0_2 : Sum (page 34703) 0 64 5120 := join (a:=0) (n:=32) (m:=32) (z:=26493) (w:=(-21373)) p34703x0_1 p34703x1_2
private theorem p34703x2_3 : Sum (page 34703) 64 32 (-27310) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34703x3_4 : Sum (page 34703) 96 30 33308 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34703x2_4 : Sum (page 34703) 64 62 5998 := join (a:=64) (n:=32) (m:=30) (z:=(-27310)) (w:=33308) p34703x2_3 p34703x3_4
private theorem p34703x0_4 : Sum (page 34703) 0 126 11118 := join (a:=0) (n:=64) (m:=62) (z:=5120) (w:=5998) p34703x0_2 p34703x2_4
private theorem r34703 : Mixed 34703 34704 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1528)) (t:=11118) (by decide +kernel) s34703x0_2 p34703x0_4 (by decide +kernel))
private theorem g34703 : Mixed 34704 34721 := from_sparse (skip_interval (n:=17) (w:=0x20018092a04028081208338087a04018080a10) (by decide +kernel))
private theorem s34721x0_1 : Sum (candidate 34721) 1 192 (-256) := checked (by decide +kernel)
private theorem s34721x1_2 : Sum (candidate 34721) 193 31 (-1398) := checked (by decide +kernel)
private theorem s34721x0_2 : Sum (candidate 34721) 1 223 (-1654) := join (a:=1) (n:=192) (m:=31) (z:=(-256)) (w:=(-1398)) s34721x0_1 s34721x1_2
private theorem p34721x0_1 : Sum (page 34721) 0 32 26568 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34721x1_2 : Sum (page 34721) 32 32 (-21358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34721x0_2 : Sum (page 34721) 0 64 5210 := join (a:=0) (n:=32) (m:=32) (z:=26568) (w:=(-21358)) p34721x0_1 p34721x1_2
private theorem p34721x2_3 : Sum (page 34721) 64 32 (-27282) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34721x3_4 : Sum (page 34721) 96 30 33316 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34721x2_4 : Sum (page 34721) 64 62 6034 := join (a:=64) (n:=32) (m:=30) (z:=(-27282)) (w:=33316) p34721x2_3 p34721x3_4
private theorem p34721x0_4 : Sum (page 34721) 0 126 11244 := join (a:=0) (n:=64) (m:=62) (z:=5210) (w:=6034) p34721x0_2 p34721x2_4
private theorem r34721 : Mixed 34721 34722 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1654)) (t:=11244) (by decide +kernel) s34721x0_2 p34721x0_4 (by decide +kernel))
private theorem g34721 : Mixed 34722 34729 := from_sparse (skip_interval (n:=7) (w:=0x200e02018101a02) (by decide +kernel))
private theorem s34729x0_1 : Sum (candidate 34729) 1 192 (-223) := checked (by decide +kernel)
private theorem s34729x1_2 : Sum (candidate 34729) 193 31 (-1373) := checked (by decide +kernel)
private theorem s34729x0_2 : Sum (candidate 34729) 1 223 (-1596) := join (a:=1) (n:=192) (m:=31) (z:=(-223)) (w:=(-1373)) s34729x0_1 s34729x1_2
private theorem p34729x0_1 : Sum (page 34729) 0 32 26488 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34729x1_2 : Sum (page 34729) 32 32 (-21343) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34729x0_2 : Sum (page 34729) 0 64 5145 := join (a:=0) (n:=32) (m:=32) (z:=26488) (w:=(-21343)) p34729x0_1 p34729x1_2
private theorem p34729x2_3 : Sum (page 34729) 64 32 (-27269) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34729x3_4 : Sum (page 34729) 96 30 33310 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34729x2_4 : Sum (page 34729) 64 62 6041 := join (a:=64) (n:=32) (m:=30) (z:=(-27269)) (w:=33310) p34729x2_3 p34729x3_4
private theorem p34729x0_4 : Sum (page 34729) 0 126 11186 := join (a:=0) (n:=64) (m:=62) (z:=5145) (w:=6041) p34729x0_2 p34729x2_4
private theorem r34729 : Mixed 34729 34730 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1596)) (t:=11186) (by decide +kernel) s34729x0_2 p34729x0_4 (by decide +kernel))
private theorem g34729 : Mixed 34730 34739 := from_sparse (skip_interval (n:=9) (w:=0x2018400a02178101202) (by decide +kernel))
private theorem s34739x0_1 : Sum (candidate 34739) 1 192 (-212) := checked (by decide +kernel)
private theorem s34739x1_2 : Sum (candidate 34739) 193 31 (-1364) := checked (by decide +kernel)
private theorem s34739x0_2 : Sum (candidate 34739) 1 223 (-1576) := join (a:=1) (n:=192) (m:=31) (z:=(-212)) (w:=(-1364)) s34739x0_1 s34739x1_2
private theorem p34739x0_1 : Sum (page 34739) 0 32 26517 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34739x1_2 : Sum (page 34739) 32 32 (-21366) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34739x0_2 : Sum (page 34739) 0 64 5151 := join (a:=0) (n:=32) (m:=32) (z:=26517) (w:=(-21366)) p34739x0_1 p34739x1_2
private theorem p34739x2_3 : Sum (page 34739) 64 32 (-27254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34739x3_4 : Sum (page 34739) 96 30 33269 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34739x2_4 : Sum (page 34739) 64 62 6015 := join (a:=64) (n:=32) (m:=30) (z:=(-27254)) (w:=33269) p34739x2_3 p34739x3_4
private theorem p34739x0_4 : Sum (page 34739) 0 126 11166 := join (a:=0) (n:=64) (m:=62) (z:=5151) (w:=6015) p34739x0_2 p34739x2_4
private theorem r34739 : Mixed 34739 34740 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1576)) (t:=11166) (by decide +kernel) s34739x0_2 p34739x0_4 (by decide +kernel))
private theorem g34739 : Mixed 34740 34747 := from_sparse (skip_interval (n:=7) (w:=0x80a08018086204) (by decide +kernel))
private theorem s34747x0_1 : Sum (candidate 34747) 1 192 (-228) := checked (by decide +kernel)
private theorem s34747x1_2 : Sum (candidate 34747) 193 31 (-1338) := checked (by decide +kernel)
private theorem s34747x0_2 : Sum (candidate 34747) 1 223 (-1566) := join (a:=1) (n:=192) (m:=31) (z:=(-228)) (w:=(-1338)) s34747x0_1 s34747x1_2
private theorem p34747x0_1 : Sum (page 34747) 0 32 26494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34747x1_2 : Sum (page 34747) 32 32 (-21356) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34747x0_2 : Sum (page 34747) 0 64 5138 := join (a:=0) (n:=32) (m:=32) (z:=26494) (w:=(-21356)) p34747x0_1 p34747x1_2
private theorem p34747x2_3 : Sum (page 34747) 64 32 (-27245) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34747x3_4 : Sum (page 34747) 96 30 33263 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34747x2_4 : Sum (page 34747) 64 62 6018 := join (a:=64) (n:=32) (m:=30) (z:=(-27245)) (w:=33263) p34747x2_3 p34747x3_4
private theorem p34747x0_4 : Sum (page 34747) 0 126 11156 := join (a:=0) (n:=64) (m:=62) (z:=5138) (w:=6018) p34747x0_2 p34747x2_4
private theorem r34747 : Mixed 34747 34748 := rect_one (certify (K:=223) (blocks:=126) (s:=(-1566)) (t:=11156) (by decide +kernel) s34747x0_2 p34747x0_4 (by decide +kernel))
private theorem g34747 : Mixed 34748 34757 := from_sparse (skip_interval (n:=9) (w:=0x4018082e40098091e04) (by decide +kernel))
private theorem s34757x0_1 : Sum (candidate 34757) 1 192 (-156) := checked (by decide +kernel)
private theorem s34757x1_2 : Sum (candidate 34757) 193 30 (-1371) := checked (by decide +kernel)
private theorem s34757x0_2 : Sum (candidate 34757) 1 222 (-1527) := join (a:=1) (n:=192) (m:=30) (z:=(-156)) (w:=(-1371)) s34757x0_1 s34757x1_2
private theorem p34757x0_1 : Sum (page 34757) 0 32 26490 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34757x1_2 : Sum (page 34757) 32 32 (-21355) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34757x0_2 : Sum (page 34757) 0 64 5135 := join (a:=0) (n:=32) (m:=32) (z:=26490) (w:=(-21355)) p34757x0_1 p34757x1_2
private theorem p34757x2_3 : Sum (page 34757) 64 32 (-27330) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34757x3_4 : Sum (page 34757) 96 30 33269 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34757x2_4 : Sum (page 34757) 64 62 5939 := join (a:=64) (n:=32) (m:=30) (z:=(-27330)) (w:=33269) p34757x2_3 p34757x3_4
private theorem p34757x0_4 : Sum (page 34757) 0 126 11074 := join (a:=0) (n:=64) (m:=62) (z:=5135) (w:=5939) p34757x0_2 p34757x2_4
private theorem r34757 : Mixed 34757 34758 := rect_one (certify (K:=222) (blocks:=126) (s:=(-1527)) (t:=11074) (by decide +kernel) s34757x0_2 p34757x0_4 (by decide +kernel))
private theorem g34757 : Mixed 34758 34759 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s34759x0_1 : Sum (candidate 34759) 1 192 (-169) := checked (by decide +kernel)
private theorem s34759x1_2 : Sum (candidate 34759) 193 30 (-1392) := checked (by decide +kernel)
private theorem s34759x0_2 : Sum (candidate 34759) 1 222 (-1561) := join (a:=1) (n:=192) (m:=30) (z:=(-169)) (w:=(-1392)) s34759x0_1 s34759x1_2
private theorem p34759x0_1 : Sum (page 34759) 0 32 26460 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34759x1_2 : Sum (page 34759) 32 32 (-21348) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34759x0_2 : Sum (page 34759) 0 64 5112 := join (a:=0) (n:=32) (m:=32) (z:=26460) (w:=(-21348)) p34759x0_1 p34759x1_2
private theorem p34759x2_3 : Sum (page 34759) 64 32 (-27275) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34759x3_4 : Sum (page 34759) 96 30 33271 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34759x2_4 : Sum (page 34759) 64 62 5996 := join (a:=64) (n:=32) (m:=30) (z:=(-27275)) (w:=33271) p34759x2_3 p34759x3_4
private theorem p34759x0_4 : Sum (page 34759) 0 126 11108 := join (a:=0) (n:=64) (m:=62) (z:=5112) (w:=5996) p34759x0_2 p34759x2_4
private theorem r34759 : Mixed 34759 34760 := rect_one (certify (K:=222) (blocks:=126) (s:=(-1561)) (t:=11108) (by decide +kernel) s34759x0_2 p34759x0_4 (by decide +kernel))
private theorem g34759 : Mixed 34760 34763 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s34763x0_1 : Sum (candidate 34763) 1 192 (-127) := checked (by decide +kernel)
private theorem s34763x1_2 : Sum (candidate 34763) 193 30 (-1438) := checked (by decide +kernel)
private theorem s34763x0_2 : Sum (candidate 34763) 1 222 (-1565) := join (a:=1) (n:=192) (m:=30) (z:=(-127)) (w:=(-1438)) s34763x0_1 s34763x1_2
private theorem p34763x0_1 : Sum (page 34763) 0 32 26509 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34763x1_2 : Sum (page 34763) 32 32 (-21436) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34763x0_2 : Sum (page 34763) 0 64 5073 := join (a:=0) (n:=32) (m:=32) (z:=26509) (w:=(-21436)) p34763x0_1 p34763x1_2
private theorem p34763x2_3 : Sum (page 34763) 64 32 (-27273) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34763x3_4 : Sum (page 34763) 96 30 33312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34763x2_4 : Sum (page 34763) 64 62 6039 := join (a:=64) (n:=32) (m:=30) (z:=(-27273)) (w:=33312) p34763x2_3 p34763x3_4
private theorem p34763x0_4 : Sum (page 34763) 0 126 11112 := join (a:=0) (n:=64) (m:=62) (z:=5073) (w:=6039) p34763x0_2 p34763x2_4
private theorem r34763 : Mixed 34763 34764 := rect_one (certify (K:=222) (blocks:=126) (s:=(-1565)) (t:=11112) (by decide +kernel) s34763x0_2 p34763x0_4 (by decide +kernel))
private theorem g34763 : Mixed 34764 34781 := from_sparse (skip_interval (n:=17) (w:=0x401808a6080c8080604058080e10048080a04) (by decide +kernel))
private theorem h0_1 : Mixed 34313 34314 := r34313
private theorem h1_2 : Mixed 34314 34319 := g34313
private theorem h2_3 : Mixed 34319 34320 := r34319
private theorem h1_3 : Mixed 34314 34320 := mixed_join (b:=34319) h1_2 h2_3
private theorem h0_3 : Mixed 34313 34320 := mixed_join (b:=34314) h0_1 h1_3
private theorem h3_4 : Mixed 34320 34327 := g34319
private theorem h4_5 : Mixed 34327 34328 := r34327
private theorem h5_6 : Mixed 34328 34337 := g34327
private theorem h4_6 : Mixed 34327 34337 := mixed_join (b:=34328) h4_5 h5_6
private theorem h3_6 : Mixed 34320 34337 := mixed_join (b:=34327) h3_4 h4_6
private theorem h0_6 : Mixed 34313 34337 := mixed_join (b:=34320) h0_3 h3_6
private theorem h6_7 : Mixed 34337 34338 := r34337
private theorem h7_8 : Mixed 34338 34351 := g34337
private theorem h8_9 : Mixed 34351 34352 := r34351
private theorem h7_9 : Mixed 34338 34352 := mixed_join (b:=34351) h7_8 h8_9
private theorem h6_9 : Mixed 34337 34352 := mixed_join (b:=34338) h6_7 h7_9
private theorem h9_10 : Mixed 34352 34361 := g34351
private theorem h10_11 : Mixed 34361 34362 := r34361
private theorem h11_12 : Mixed 34362 34367 := g34361
private theorem h10_12 : Mixed 34361 34367 := mixed_join (b:=34362) h10_11 h11_12
private theorem h9_12 : Mixed 34352 34367 := mixed_join (b:=34361) h9_10 h10_12
private theorem h6_12 : Mixed 34337 34367 := mixed_join (b:=34352) h6_9 h9_12
private theorem h0_12 : Mixed 34313 34367 := mixed_join (b:=34337) h0_6 h6_12
private theorem h12_13 : Mixed 34367 34368 := r34367
private theorem h13_14 : Mixed 34368 34369 := g34367
private theorem h14_15 : Mixed 34369 34370 := r34369
private theorem h13_15 : Mixed 34368 34370 := mixed_join (b:=34369) h13_14 h14_15
private theorem h12_15 : Mixed 34367 34370 := mixed_join (b:=34368) h12_13 h13_15
private theorem h15_16 : Mixed 34370 34381 := g34369
private theorem h16_17 : Mixed 34381 34382 := r34381
private theorem h17_18 : Mixed 34382 34403 := g34381
private theorem h16_18 : Mixed 34381 34403 := mixed_join (b:=34382) h16_17 h17_18
private theorem h15_18 : Mixed 34370 34403 := mixed_join (b:=34381) h15_16 h16_18
private theorem h12_18 : Mixed 34367 34403 := mixed_join (b:=34370) h12_15 h15_18
private theorem h18_19 : Mixed 34403 34404 := r34403
private theorem h19_20 : Mixed 34404 34421 := g34403
private theorem h20_21 : Mixed 34421 34422 := r34421
private theorem h19_21 : Mixed 34404 34422 := mixed_join (b:=34421) h19_20 h20_21
private theorem h18_21 : Mixed 34403 34422 := mixed_join (b:=34404) h18_19 h19_21
private theorem h21_22 : Mixed 34422 34429 := g34421
private theorem h22_23 : Mixed 34429 34430 := r34429
private theorem h23_24 : Mixed 34430 34439 := g34429
private theorem h22_24 : Mixed 34429 34439 := mixed_join (b:=34430) h22_23 h23_24
private theorem h21_24 : Mixed 34422 34439 := mixed_join (b:=34429) h21_22 h22_24
private theorem h18_24 : Mixed 34403 34439 := mixed_join (b:=34422) h18_21 h21_24
private theorem h12_24 : Mixed 34367 34439 := mixed_join (b:=34403) h12_18 h18_24
private theorem h0_24 : Mixed 34313 34439 := mixed_join (b:=34367) h0_12 h12_24
private theorem h24_25 : Mixed 34439 34440 := r34439
private theorem h25_26 : Mixed 34440 34457 := g34439
private theorem h26_27 : Mixed 34457 34458 := r34457
private theorem h25_27 : Mixed 34440 34458 := mixed_join (b:=34457) h25_26 h26_27
private theorem h24_27 : Mixed 34439 34458 := mixed_join (b:=34440) h24_25 h25_27
private theorem h27_28 : Mixed 34458 34469 := g34457
private theorem h28_29 : Mixed 34469 34470 := r34469
private theorem h29_30 : Mixed 34470 34471 := g34469
private theorem h28_30 : Mixed 34469 34471 := mixed_join (b:=34470) h28_29 h29_30
private theorem h27_30 : Mixed 34458 34471 := mixed_join (b:=34469) h27_28 h28_30
private theorem h24_30 : Mixed 34439 34471 := mixed_join (b:=34458) h24_27 h27_30
private theorem h30_31 : Mixed 34471 34472 := r34471
private theorem h31_32 : Mixed 34472 34483 := g34471
private theorem h32_33 : Mixed 34483 34484 := r34483
private theorem h31_33 : Mixed 34472 34484 := mixed_join (b:=34483) h31_32 h32_33
private theorem h30_33 : Mixed 34471 34484 := mixed_join (b:=34472) h30_31 h31_33
private theorem h33_34 : Mixed 34484 34487 := g34483
private theorem h34_35 : Mixed 34487 34488 := r34487
private theorem h35_36 : Mixed 34488 34499 := g34487
private theorem h34_36 : Mixed 34487 34499 := mixed_join (b:=34488) h34_35 h35_36
private theorem h33_36 : Mixed 34484 34499 := mixed_join (b:=34487) h33_34 h34_36
private theorem h30_36 : Mixed 34471 34499 := mixed_join (b:=34484) h30_33 h33_36
private theorem h24_36 : Mixed 34439 34499 := mixed_join (b:=34471) h24_30 h30_36
private theorem h36_37 : Mixed 34499 34500 := r34499
private theorem h37_38 : Mixed 34500 34501 := g34499
private theorem h38_39 : Mixed 34501 34502 := r34501
private theorem h37_39 : Mixed 34500 34502 := mixed_join (b:=34501) h37_38 h38_39
private theorem h36_39 : Mixed 34499 34502 := mixed_join (b:=34500) h36_37 h37_39
private theorem h39_40 : Mixed 34502 34511 := g34501
private theorem h40_41 : Mixed 34511 34512 := r34511
private theorem h41_42 : Mixed 34512 34513 := g34511
private theorem h40_42 : Mixed 34511 34513 := mixed_join (b:=34512) h40_41 h41_42
private theorem h39_42 : Mixed 34502 34513 := mixed_join (b:=34511) h39_40 h40_42
private theorem h36_42 : Mixed 34499 34513 := mixed_join (b:=34502) h36_39 h39_42
private theorem h42_43 : Mixed 34513 34514 := r34513
private theorem h43_44 : Mixed 34514 34519 := g34513
private theorem h44_45 : Mixed 34519 34520 := r34519
private theorem h43_45 : Mixed 34514 34520 := mixed_join (b:=34519) h43_44 h44_45
private theorem h42_45 : Mixed 34513 34520 := mixed_join (b:=34514) h42_43 h43_45
private theorem h45_46 : Mixed 34520 34537 := g34519
private theorem h46_47 : Mixed 34537 34538 := r34537
private theorem h47_48 : Mixed 34538 34543 := g34537
private theorem h46_48 : Mixed 34537 34543 := mixed_join (b:=34538) h46_47 h47_48
private theorem h45_48 : Mixed 34520 34543 := mixed_join (b:=34537) h45_46 h46_48
private theorem h42_48 : Mixed 34513 34543 := mixed_join (b:=34520) h42_45 h45_48
private theorem h36_48 : Mixed 34499 34543 := mixed_join (b:=34513) h36_42 h42_48
private theorem h24_48 : Mixed 34439 34543 := mixed_join (b:=34499) h24_36 h36_48
private theorem h0_48 : Mixed 34313 34543 := mixed_join (b:=34439) h0_24 h24_48
private theorem h48_49 : Mixed 34543 34544 := r34543
private theorem h49_50 : Mixed 34544 34549 := g34543
private theorem h50_51 : Mixed 34549 34550 := r34549
private theorem h49_51 : Mixed 34544 34550 := mixed_join (b:=34549) h49_50 h50_51
private theorem h48_51 : Mixed 34543 34550 := mixed_join (b:=34544) h48_49 h49_51
private theorem h51_52 : Mixed 34550 34583 := g34549
private theorem h52_53 : Mixed 34583 34584 := r34583
private theorem h53_54 : Mixed 34584 34589 := g34583
private theorem h52_54 : Mixed 34583 34589 := mixed_join (b:=34584) h52_53 h53_54
private theorem h51_54 : Mixed 34550 34589 := mixed_join (b:=34583) h51_52 h52_54
private theorem h48_54 : Mixed 34543 34589 := mixed_join (b:=34550) h48_51 h51_54
private theorem h54_55 : Mixed 34589 34590 := r34589
private theorem h55_56 : Mixed 34590 34591 := g34589
private theorem h56_57 : Mixed 34591 34592 := r34591
private theorem h55_57 : Mixed 34590 34592 := mixed_join (b:=34591) h55_56 h56_57
private theorem h54_57 : Mixed 34589 34592 := mixed_join (b:=34590) h54_55 h55_57
private theorem h57_58 : Mixed 34592 34603 := g34591
private theorem h58_59 : Mixed 34603 34604 := r34603
private theorem h59_60 : Mixed 34604 34607 := g34603
private theorem h58_60 : Mixed 34603 34607 := mixed_join (b:=34604) h58_59 h59_60
private theorem h57_60 : Mixed 34592 34607 := mixed_join (b:=34603) h57_58 h58_60
private theorem h54_60 : Mixed 34589 34607 := mixed_join (b:=34592) h54_57 h57_60
private theorem h48_60 : Mixed 34543 34607 := mixed_join (b:=34589) h48_54 h54_60
private theorem h60_61 : Mixed 34607 34608 := r34607
private theorem h61_62 : Mixed 34608 34613 := g34607
private theorem h62_63 : Mixed 34613 34614 := r34613
private theorem h61_63 : Mixed 34608 34614 := mixed_join (b:=34613) h61_62 h62_63
private theorem h60_63 : Mixed 34607 34614 := mixed_join (b:=34608) h60_61 h61_63
private theorem h63_64 : Mixed 34614 34631 := g34613
private theorem h64_65 : Mixed 34631 34632 := r34631
private theorem h65_66 : Mixed 34632 34649 := g34631
private theorem h64_66 : Mixed 34631 34649 := mixed_join (b:=34632) h64_65 h65_66
private theorem h63_66 : Mixed 34614 34649 := mixed_join (b:=34631) h63_64 h64_66
private theorem h60_66 : Mixed 34607 34649 := mixed_join (b:=34614) h60_63 h63_66
private theorem h66_67 : Mixed 34649 34650 := r34649
private theorem h67_68 : Mixed 34650 34651 := g34649
private theorem h68_69 : Mixed 34651 34652 := r34651
private theorem h67_69 : Mixed 34650 34652 := mixed_join (b:=34651) h67_68 h68_69
private theorem h66_69 : Mixed 34649 34652 := mixed_join (b:=34650) h66_67 h67_69
private theorem h69_70 : Mixed 34652 34667 := g34651
private theorem h70_71 : Mixed 34667 34668 := r34667
private theorem h71_72 : Mixed 34668 34673 := g34667
private theorem h70_72 : Mixed 34667 34673 := mixed_join (b:=34668) h70_71 h71_72
private theorem h69_72 : Mixed 34652 34673 := mixed_join (b:=34667) h69_70 h70_72
private theorem h66_72 : Mixed 34649 34673 := mixed_join (b:=34652) h66_69 h69_72
private theorem h60_72 : Mixed 34607 34673 := mixed_join (b:=34649) h60_66 h66_72
private theorem h48_72 : Mixed 34543 34673 := mixed_join (b:=34607) h48_60 h60_72
private theorem h72_73 : Mixed 34673 34674 := r34673
private theorem h73_74 : Mixed 34674 34679 := g34673
private theorem h74_75 : Mixed 34679 34680 := r34679
private theorem h73_75 : Mixed 34674 34680 := mixed_join (b:=34679) h73_74 h74_75
private theorem h72_75 : Mixed 34673 34680 := mixed_join (b:=34674) h72_73 h73_75
private theorem h75_76 : Mixed 34680 34687 := g34679
private theorem h76_77 : Mixed 34687 34688 := r34687
private theorem h77_78 : Mixed 34688 34693 := g34687
private theorem h76_78 : Mixed 34687 34693 := mixed_join (b:=34688) h76_77 h77_78
private theorem h75_78 : Mixed 34680 34693 := mixed_join (b:=34687) h75_76 h76_78
private theorem h72_78 : Mixed 34673 34693 := mixed_join (b:=34680) h72_75 h75_78
private theorem h78_79 : Mixed 34693 34694 := r34693
private theorem h79_80 : Mixed 34694 34703 := g34693
private theorem h80_81 : Mixed 34703 34704 := r34703
private theorem h79_81 : Mixed 34694 34704 := mixed_join (b:=34703) h79_80 h80_81
private theorem h78_81 : Mixed 34693 34704 := mixed_join (b:=34694) h78_79 h79_81
private theorem h81_82 : Mixed 34704 34721 := g34703
private theorem h82_83 : Mixed 34721 34722 := r34721
private theorem h83_84 : Mixed 34722 34729 := g34721
private theorem h82_84 : Mixed 34721 34729 := mixed_join (b:=34722) h82_83 h83_84
private theorem h81_84 : Mixed 34704 34729 := mixed_join (b:=34721) h81_82 h82_84
private theorem h78_84 : Mixed 34693 34729 := mixed_join (b:=34704) h78_81 h81_84
private theorem h72_84 : Mixed 34673 34729 := mixed_join (b:=34693) h72_78 h78_84
private theorem h84_85 : Mixed 34729 34730 := r34729
private theorem h85_86 : Mixed 34730 34739 := g34729
private theorem h86_87 : Mixed 34739 34740 := r34739
private theorem h85_87 : Mixed 34730 34740 := mixed_join (b:=34739) h85_86 h86_87
private theorem h84_87 : Mixed 34729 34740 := mixed_join (b:=34730) h84_85 h85_87
private theorem h87_88 : Mixed 34740 34747 := g34739
private theorem h88_89 : Mixed 34747 34748 := r34747
private theorem h89_90 : Mixed 34748 34757 := g34747
private theorem h88_90 : Mixed 34747 34757 := mixed_join (b:=34748) h88_89 h89_90
private theorem h87_90 : Mixed 34740 34757 := mixed_join (b:=34747) h87_88 h88_90
private theorem h84_90 : Mixed 34729 34757 := mixed_join (b:=34740) h84_87 h87_90
private theorem h90_91 : Mixed 34757 34758 := r34757
private theorem h91_92 : Mixed 34758 34759 := g34757
private theorem h92_93 : Mixed 34759 34760 := r34759
private theorem h91_93 : Mixed 34758 34760 := mixed_join (b:=34759) h91_92 h92_93
private theorem h90_93 : Mixed 34757 34760 := mixed_join (b:=34758) h90_91 h91_93
private theorem h93_94 : Mixed 34760 34763 := g34759
private theorem h94_95 : Mixed 34763 34764 := r34763
private theorem h95_96 : Mixed 34764 34781 := g34763
private theorem h94_96 : Mixed 34763 34781 := mixed_join (b:=34764) h94_95 h95_96
private theorem h93_96 : Mixed 34760 34781 := mixed_join (b:=34763) h93_94 h94_96
private theorem h90_96 : Mixed 34757 34781 := mixed_join (b:=34760) h90_93 h93_96
private theorem h84_96 : Mixed 34729 34781 := mixed_join (b:=34757) h84_90 h90_96
private theorem h72_96 : Mixed 34673 34781 := mixed_join (b:=34729) h72_84 h84_96
private theorem h48_96 : Mixed 34543 34781 := mixed_join (b:=34673) h48_72 h72_96
private theorem h0_96 : Mixed 34313 34781 := mixed_join (b:=34543) h0_48 h48_96
public theorem rows : Mixed 34313 34781 := h0_96
end ButheNumeric.Rect.RectGroup078
