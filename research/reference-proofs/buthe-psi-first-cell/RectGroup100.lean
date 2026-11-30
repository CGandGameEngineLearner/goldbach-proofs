module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup100
private theorem s45503x0_1 : Sum (candidate 45503) 1 192 263 := checked (by decide +kernel)
private theorem s45503x1_2 : Sum (candidate 45503) 193 3 170 := checked (by decide +kernel)
private theorem s45503x0_2 : Sum (candidate 45503) 1 195 433 := join (a:=1) (n:=192) (m:=3) (z:=263) (w:=170) s45503x0_1 s45503x1_2
private theorem p45503x0_1 : Sum (page 45503) 0 32 20195 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45503x1_2 : Sum (page 45503) 32 32 (-16302) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45503x0_2 : Sum (page 45503) 0 64 3893 := join (a:=0) (n:=32) (m:=32) (z:=20195) (w:=(-16302)) p45503x0_1 p45503x1_2
private theorem p45503x2_3 : Sum (page 45503) 64 32 (-20780) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45503x3_4 : Sum (page 45503) 96 14 23085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45503x2_4 : Sum (page 45503) 64 46 2305 := join (a:=64) (n:=32) (m:=14) (z:=(-20780)) (w:=23085) p45503x2_3 p45503x3_4
private theorem p45503x0_4 : Sum (page 45503) 0 110 6198 := join (a:=0) (n:=64) (m:=46) (z:=3893) (w:=2305) p45503x0_2 p45503x2_4
private theorem r45503 : Mixed 45503 45504 := rect_one (certify (K:=195) (blocks:=110) (s:=433) (t:=6198) (by decide +kernel) s45503x0_2 p45503x0_4 (by decide +kernel))
private theorem g45503 : Mixed 45504 45523 := from_sparse (skip_interval (n:=19) (w:=0x86210018082e04028081208238082204018080a40) (by decide +kernel))
private theorem s45523x0_1 : Sum (candidate 45523) 1 192 292 := checked (by decide +kernel)
private theorem s45523x1_2 : Sum (candidate 45523) 193 3 154 := checked (by decide +kernel)
private theorem s45523x0_2 : Sum (candidate 45523) 1 195 446 := join (a:=1) (n:=192) (m:=3) (z:=292) (w:=154) s45523x0_1 s45523x1_2
private theorem p45523x0_1 : Sum (page 45523) 0 32 20249 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45523x1_2 : Sum (page 45523) 32 32 (-16327) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45523x0_2 : Sum (page 45523) 0 64 3922 := join (a:=0) (n:=32) (m:=32) (z:=20249) (w:=(-16327)) p45523x0_1 p45523x1_2
private theorem p45523x2_3 : Sum (page 45523) 64 32 (-20781) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45523x3_4 : Sum (page 45523) 96 14 23044 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45523x2_4 : Sum (page 45523) 64 46 2263 := join (a:=64) (n:=32) (m:=14) (z:=(-20781)) (w:=23044) p45523x2_3 p45523x3_4
private theorem p45523x0_4 : Sum (page 45523) 0 110 6185 := join (a:=0) (n:=64) (m:=46) (z:=3922) (w:=2263) p45523x0_2 p45523x2_4
private theorem r45523 : Mixed 45523 45524 := rect_one (certify (K:=195) (blocks:=110) (s:=446) (t:=6185) (by decide +kernel) s45523x0_2 p45523x0_4 (by decide +kernel))
private theorem g45523 : Mixed 45524 45533 := from_sparse (skip_interval (n:=9) (w:=0x40480816081a8080604) (by decide +kernel))
private theorem s45533x0_1 : Sum (candidate 45533) 1 192 202 := checked (by decide +kernel)
private theorem s45533x1_2 : Sum (candidate 45533) 193 2 121 := checked (by decide +kernel)
private theorem s45533x0_2 : Sum (candidate 45533) 1 194 323 := join (a:=1) (n:=192) (m:=2) (z:=202) (w:=121) s45533x0_1 s45533x1_2
private theorem p45533x0_1 : Sum (page 45533) 0 32 20189 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45533x1_2 : Sum (page 45533) 32 32 (-16225) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45533x0_2 : Sum (page 45533) 0 64 3964 := join (a:=0) (n:=32) (m:=32) (z:=20189) (w:=(-16225)) p45533x0_1 p45533x1_2
private theorem p45533x2_3 : Sum (page 45533) 64 32 (-20758) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45533x3_4 : Sum (page 45533) 96 14 23068 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45533x2_4 : Sum (page 45533) 64 46 2310 := join (a:=64) (n:=32) (m:=14) (z:=(-20758)) (w:=23068) p45533x2_3 p45533x3_4
private theorem p45533x0_4 : Sum (page 45533) 0 110 6274 := join (a:=0) (n:=64) (m:=46) (z:=3964) (w:=2310) p45533x0_2 p45533x2_4
private theorem r45533 : Mixed 45533 45534 := rect_one (certify (K:=194) (blocks:=110) (s:=323) (t:=6274) (by decide +kernel) s45533x0_2 p45533x0_4 (by decide +kernel))
private theorem g45533 : Mixed 45534 45541 := from_sparse (skip_interval (n:=7) (w:=0x101a02018800a02) (by decide +kernel))
private theorem s45541x0_1 : Sum (candidate 45541) 1 192 166 := checked (by decide +kernel)
private theorem s45541x1_2 : Sum (candidate 45541) 193 2 124 := checked (by decide +kernel)
private theorem s45541x0_2 : Sum (candidate 45541) 1 194 290 := join (a:=1) (n:=192) (m:=2) (z:=166) (w:=124) s45541x0_1 s45541x1_2
private theorem p45541x0_1 : Sum (page 45541) 0 32 20163 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45541x1_2 : Sum (page 45541) 32 32 (-16174) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45541x0_2 : Sum (page 45541) 0 64 3989 := join (a:=0) (n:=32) (m:=32) (z:=20163) (w:=(-16174)) p45541x0_1 p45541x1_2
private theorem p45541x2_3 : Sum (page 45541) 64 32 (-20724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45541x3_4 : Sum (page 45541) 96 14 23042 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45541x2_4 : Sum (page 45541) 64 46 2318 := join (a:=64) (n:=32) (m:=14) (z:=(-20724)) (w:=23042) p45541x2_3 p45541x3_4
private theorem p45541x0_4 : Sum (page 45541) 0 110 6307 := join (a:=0) (n:=64) (m:=46) (z:=3989) (w:=2318) p45541x0_2 p45541x2_4
private theorem r45541 : Mixed 45541 45542 := rect_one (certify (K:=194) (blocks:=110) (s:=290) (t:=6307) (by decide +kernel) s45541x0_2 p45541x0_4 (by decide +kernel))
private theorem g45541 : Mixed 45542 45553 := from_sparse (skip_interval (n:=11) (w:=0x4016020d8104a02028200602) (by decide +kernel))
private theorem s45553x0_1 : Sum (candidate 45553) 1 192 158 := checked (by decide +kernel)
private theorem s45553x1_2 : Sum (candidate 45553) 193 2 131 := checked (by decide +kernel)
private theorem s45553x0_2 : Sum (candidate 45553) 1 194 289 := join (a:=1) (n:=192) (m:=2) (z:=158) (w:=131) s45553x0_1 s45553x1_2
private theorem p45553x0_1 : Sum (page 45553) 0 32 20238 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45553x1_2 : Sum (page 45553) 32 32 (-16277) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45553x0_2 : Sum (page 45553) 0 64 3961 := join (a:=0) (n:=32) (m:=32) (z:=20238) (w:=(-16277)) p45553x0_1 p45553x1_2
private theorem p45553x2_3 : Sum (page 45553) 64 32 (-20718) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45553x3_4 : Sum (page 45553) 96 14 23065 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45553x2_4 : Sum (page 45553) 64 46 2347 := join (a:=64) (n:=32) (m:=14) (z:=(-20718)) (w:=23065) p45553x2_3 p45553x3_4
private theorem p45553x0_4 : Sum (page 45553) 0 110 6308 := join (a:=0) (n:=64) (m:=46) (z:=3961) (w:=2347) p45553x0_2 p45553x2_4
private theorem r45553 : Mixed 45553 45554 := rect_one (certify (K:=194) (blocks:=110) (s:=289) (t:=6308) (by decide +kernel) s45553x0_2 p45553x0_4 (by decide +kernel))
private theorem g45553 : Mixed 45554 45557 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s45557x0_1 : Sum (candidate 45557) 1 192 164 := checked (by decide +kernel)
private theorem s45557x1_2 : Sum (candidate 45557) 193 2 129 := checked (by decide +kernel)
private theorem s45557x0_2 : Sum (candidate 45557) 1 194 293 := join (a:=1) (n:=192) (m:=2) (z:=164) (w:=129) s45557x0_1 s45557x1_2
private theorem p45557x0_1 : Sum (page 45557) 0 32 20234 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45557x1_2 : Sum (page 45557) 32 32 (-16297) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45557x0_2 : Sum (page 45557) 0 64 3937 := join (a:=0) (n:=32) (m:=32) (z:=20234) (w:=(-16297)) p45557x0_1 p45557x1_2
private theorem p45557x2_3 : Sum (page 45557) 64 32 (-20690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45557x3_4 : Sum (page 45557) 96 14 23057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45557x2_4 : Sum (page 45557) 64 46 2367 := join (a:=64) (n:=32) (m:=14) (z:=(-20690)) (w:=23057) p45557x2_3 p45557x3_4
private theorem p45557x0_4 : Sum (page 45557) 0 110 6304 := join (a:=0) (n:=64) (m:=46) (z:=3937) (w:=2367) p45557x0_2 p45557x2_4
private theorem r45557 : Mixed 45557 45558 := rect_one (certify (K:=194) (blocks:=110) (s:=293) (t:=6304) (by decide +kernel) s45557x0_2 p45557x0_4 (by decide +kernel))
private theorem g45557 : Mixed 45558 45569 := from_sparse (skip_interval (n:=11) (w:=0x1641202028100e02018203a02) (by decide +kernel))
private theorem s45569x0_1 : Sum (candidate 45569) 1 192 232 := checked (by decide +kernel)
private theorem s45569x1_2 : Sum (candidate 45569) 193 2 133 := checked (by decide +kernel)
private theorem s45569x0_2 : Sum (candidate 45569) 1 194 365 := join (a:=1) (n:=192) (m:=2) (z:=232) (w:=133) s45569x0_1 s45569x1_2
private theorem p45569x0_1 : Sum (page 45569) 0 32 20193 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45569x1_2 : Sum (page 45569) 32 32 (-16331) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45569x0_2 : Sum (page 45569) 0 64 3862 := join (a:=0) (n:=32) (m:=32) (z:=20193) (w:=(-16331)) p45569x0_1 p45569x1_2
private theorem p45569x2_3 : Sum (page 45569) 64 32 (-20696) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45569x3_4 : Sum (page 45569) 96 14 23066 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45569x2_4 : Sum (page 45569) 64 46 2370 := join (a:=64) (n:=32) (m:=14) (z:=(-20696)) (w:=23066) p45569x2_3 p45569x3_4
private theorem p45569x0_4 : Sum (page 45569) 0 110 6232 := join (a:=0) (n:=64) (m:=46) (z:=3862) (w:=2370) p45569x0_2 p45569x2_4
private theorem r45569 : Mixed 45569 45570 := rect_one (certify (K:=194) (blocks:=110) (s:=365) (t:=6232) (by decide +kernel) s45569x0_2 p45569x0_4 (by decide +kernel))
private theorem g45569 : Mixed 45570 45587 := from_sparse (skip_interval (n:=17) (w:=0x2048409e02098100602038203202018118e02) (by decide +kernel))
private theorem s45587x0_1 : Sum (candidate 45587) 1 192 338 := checked (by decide +kernel)
private theorem s45587x1_2 : Sum (candidate 45587) 193 2 134 := checked (by decide +kernel)
private theorem s45587x0_2 : Sum (candidate 45587) 1 194 472 := join (a:=1) (n:=192) (m:=2) (z:=338) (w:=134) s45587x0_1 s45587x1_2
private theorem p45587x0_1 : Sum (page 45587) 0 32 20141 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45587x1_2 : Sum (page 45587) 32 32 (-16263) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45587x0_2 : Sum (page 45587) 0 64 3878 := join (a:=0) (n:=32) (m:=32) (z:=20141) (w:=(-16263)) p45587x0_1 p45587x1_2
private theorem p45587x2_3 : Sum (page 45587) 64 32 (-20800) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45587x3_4 : Sum (page 45587) 96 14 23047 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45587x2_4 : Sum (page 45587) 64 46 2247 := join (a:=64) (n:=32) (m:=14) (z:=(-20800)) (w:=23047) p45587x2_3 p45587x3_4
private theorem p45587x0_4 : Sum (page 45587) 0 110 6125 := join (a:=0) (n:=64) (m:=46) (z:=3878) (w:=2247) p45587x0_2 p45587x2_4
private theorem r45587 : Mixed 45587 45588 := rect_one (certify (K:=194) (blocks:=110) (s:=472) (t:=6125) (by decide +kernel) s45587x0_2 p45587x0_4 (by decide +kernel))
private theorem g45587 : Mixed 45588 45589 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s45589x0_1 : Sum (candidate 45589) 1 192 348 := checked (by decide +kernel)
private theorem s45589x1_2 : Sum (candidate 45589) 193 2 135 := checked (by decide +kernel)
private theorem s45589x0_2 : Sum (candidate 45589) 1 194 483 := join (a:=1) (n:=192) (m:=2) (z:=348) (w:=135) s45589x0_1 s45589x1_2
private theorem p45589x0_1 : Sum (page 45589) 0 32 20157 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45589x1_2 : Sum (page 45589) 32 32 (-16287) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45589x0_2 : Sum (page 45589) 0 64 3870 := join (a:=0) (n:=32) (m:=32) (z:=20157) (w:=(-16287)) p45589x0_1 p45589x1_2
private theorem p45589x2_3 : Sum (page 45589) 64 32 (-20808) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45589x3_4 : Sum (page 45589) 96 14 23052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45589x2_4 : Sum (page 45589) 64 46 2244 := join (a:=64) (n:=32) (m:=14) (z:=(-20808)) (w:=23052) p45589x2_3 p45589x3_4
private theorem p45589x0_4 : Sum (page 45589) 0 110 6114 := join (a:=0) (n:=64) (m:=46) (z:=3870) (w:=2244) p45589x0_2 p45589x2_4
private theorem r45589 : Mixed 45589 45590 := rect_one (certify (K:=194) (blocks:=110) (s:=483) (t:=6114) (by decide +kernel) s45589x0_2 p45589x0_4 (by decide +kernel))
private theorem g45589 : Mixed 45590 45599 := from_sparse (skip_interval (n:=9) (w:=0x2018100a023f8200602) (by decide +kernel))
private theorem s45599x0_1 : Sum (candidate 45599) 1 192 385 := checked (by decide +kernel)
private theorem s45599x1_2 : Sum (candidate 45599) 193 2 127 := checked (by decide +kernel)
private theorem s45599x0_2 : Sum (candidate 45599) 1 194 512 := join (a:=1) (n:=192) (m:=2) (z:=385) (w:=127) s45599x0_1 s45599x1_2
private theorem p45599x0_1 : Sum (page 45599) 0 32 20204 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45599x1_2 : Sum (page 45599) 32 32 (-16307) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45599x0_2 : Sum (page 45599) 0 64 3897 := join (a:=0) (n:=32) (m:=32) (z:=20204) (w:=(-16307)) p45599x0_1 p45599x1_2
private theorem p45599x2_3 : Sum (page 45599) 64 32 (-20804) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45599x3_4 : Sum (page 45599) 96 14 22992 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45599x2_4 : Sum (page 45599) 64 46 2188 := join (a:=64) (n:=32) (m:=14) (z:=(-20804)) (w:=22992) p45599x2_3 p45599x3_4
private theorem p45599x0_4 : Sum (page 45599) 0 110 6085 := join (a:=0) (n:=64) (m:=46) (z:=3897) (w:=2188) p45599x0_2 p45599x2_4
private theorem r45599 : Mixed 45599 45600 := rect_one (certify (K:=194) (blocks:=110) (s:=512) (t:=6085) (by decide +kernel) s45599x0_2 p45599x0_4 (by decide +kernel))
private theorem g45599 : Mixed 45600 45613 := from_sparse (skip_interval (n:=13) (w:=0x40880806081d8080a04288083e20) (by decide +kernel))
private theorem s45613x0_1 : Sum (candidate 45613) 1 192 367 := checked (by decide +kernel)
private theorem s45613x1_2 : Sum (candidate 45613) 193 2 135 := checked (by decide +kernel)
private theorem s45613x0_2 : Sum (candidate 45613) 1 194 502 := join (a:=1) (n:=192) (m:=2) (z:=367) (w:=135) s45613x0_1 s45613x1_2
private theorem p45613x0_1 : Sum (page 45613) 0 32 20216 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45613x1_2 : Sum (page 45613) 32 32 (-16313) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45613x0_2 : Sum (page 45613) 0 64 3903 := join (a:=0) (n:=32) (m:=32) (z:=20216) (w:=(-16313)) p45613x0_1 p45613x1_2
private theorem p45613x2_3 : Sum (page 45613) 64 32 (-20772) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45613x3_4 : Sum (page 45613) 96 14 22964 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45613x2_4 : Sum (page 45613) 64 46 2192 := join (a:=64) (n:=32) (m:=14) (z:=(-20772)) (w:=22964) p45613x2_3 p45613x3_4
private theorem p45613x0_4 : Sum (page 45613) 0 110 6095 := join (a:=0) (n:=64) (m:=46) (z:=3903) (w:=2192) p45613x0_2 p45613x2_4
private theorem r45613 : Mixed 45613 45614 := rect_one (certify (K:=194) (blocks:=110) (s:=502) (t:=6095) (by decide +kernel) s45613x0_2 p45613x0_4 (by decide +kernel))
private theorem g45613 : Mixed 45614 45631 := from_sparse (skip_interval (n:=17) (w:=0x23381006022482056020481026023c8400602) (by decide +kernel))
private theorem s45631x0_1 : Sum (candidate 45631) 1 192 446 := checked (by decide +kernel)
private theorem s45631x1_2 : Sum (candidate 45631) 193 2 122 := checked (by decide +kernel)
private theorem s45631x0_2 : Sum (candidate 45631) 1 194 568 := join (a:=1) (n:=192) (m:=2) (z:=446) (w:=122) s45631x0_1 s45631x1_2
private theorem p45631x0_1 : Sum (page 45631) 0 32 20153 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45631x1_2 : Sum (page 45631) 32 32 (-16221) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45631x0_2 : Sum (page 45631) 0 64 3932 := join (a:=0) (n:=32) (m:=32) (z:=20153) (w:=(-16221)) p45631x0_1 p45631x1_2
private theorem p45631x2_3 : Sum (page 45631) 64 32 (-20839) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45631x3_4 : Sum (page 45631) 96 14 22936 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45631x2_4 : Sum (page 45631) 64 46 2097 := join (a:=64) (n:=32) (m:=14) (z:=(-20839)) (w:=22936) p45631x2_3 p45631x3_4
private theorem p45631x0_4 : Sum (page 45631) 0 110 6029 := join (a:=0) (n:=64) (m:=46) (z:=3932) (w:=2097) p45631x0_2 p45631x2_4
private theorem r45631 : Mixed 45631 45632 := rect_one (certify (K:=194) (blocks:=110) (s:=568) (t:=6029) (by decide +kernel) s45631x0_2 p45631x0_4 (by decide +kernel))
private theorem g45631 : Mixed 45632 45641 := from_sparse (skip_interval (n:=9) (w:=0x8048085e04028080640) (by decide +kernel))
private theorem s45641x0_1 : Sum (candidate 45641) 1 192 426 := checked (by decide +kernel)
private theorem s45641x1_2 : Sum (candidate 45641) 193 2 111 := checked (by decide +kernel)
private theorem s45641x0_2 : Sum (candidate 45641) 1 194 537 := join (a:=1) (n:=192) (m:=2) (z:=426) (w:=111) s45641x0_1 s45641x1_2
private theorem p45641x0_1 : Sum (page 45641) 0 32 20181 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45641x1_2 : Sum (page 45641) 32 32 (-16260) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45641x0_2 : Sum (page 45641) 0 64 3921 := join (a:=0) (n:=32) (m:=32) (z:=20181) (w:=(-16260)) p45641x0_1 p45641x1_2
private theorem p45641x2_3 : Sum (page 45641) 64 32 (-20781) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45641x3_4 : Sum (page 45641) 96 14 22920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45641x2_4 : Sum (page 45641) 64 46 2139 := join (a:=64) (n:=32) (m:=14) (z:=(-20781)) (w:=22920) p45641x2_3 p45641x3_4
private theorem p45641x0_4 : Sum (page 45641) 0 110 6060 := join (a:=0) (n:=64) (m:=46) (z:=3921) (w:=2139) p45641x0_2 p45641x2_4
private theorem r45641 : Mixed 45641 45642 := rect_one (certify (K:=194) (blocks:=110) (s:=537) (t:=6060) (by decide +kernel) s45641x0_2 p45641x0_4 (by decide +kernel))
private theorem g45641 : Mixed 45642 45659 := from_sparse (skip_interval (n:=17) (w:=0x20d8200a022381006025f8400e02018101a02) (by decide +kernel))
private theorem s45659x0_1 : Sum (candidate 45659) 1 192 362 := checked (by decide +kernel)
private theorem s45659x1_2 : Sum (candidate 45659) 193 2 117 := checked (by decide +kernel)
private theorem s45659x0_2 : Sum (candidate 45659) 1 194 479 := join (a:=1) (n:=192) (m:=2) (z:=362) (w:=117) s45659x0_1 s45659x1_2
private theorem p45659x0_1 : Sum (page 45659) 0 32 20132 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45659x1_2 : Sum (page 45659) 32 32 (-16218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45659x0_2 : Sum (page 45659) 0 64 3914 := join (a:=0) (n:=32) (m:=32) (z:=20132) (w:=(-16218)) p45659x0_1 p45659x1_2
private theorem p45659x2_3 : Sum (page 45659) 64 32 (-20737) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45659x3_4 : Sum (page 45659) 96 14 22941 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45659x2_4 : Sum (page 45659) 64 46 2204 := join (a:=64) (n:=32) (m:=14) (z:=(-20737)) (w:=22941) p45659x2_3 p45659x3_4
private theorem p45659x0_4 : Sum (page 45659) 0 110 6118 := join (a:=0) (n:=64) (m:=46) (z:=3914) (w:=2204) p45659x0_2 p45659x2_4
private theorem r45659 : Mixed 45659 45660 := rect_one (certify (K:=194) (blocks:=110) (s:=479) (t:=6118) (by decide +kernel) s45659x0_2 p45659x0_4 (by decide +kernel))
private theorem g45659 : Mixed 45660 45667 := from_sparse (skip_interval (n:=7) (w:=0x80a20018080e04) (by decide +kernel))
private theorem s45667x0_1 : Sum (candidate 45667) 1 192 381 := checked (by decide +kernel)
private theorem s45667x1_2 : Sum (candidate 45667) 193 2 115 := checked (by decide +kernel)
private theorem s45667x0_2 : Sum (candidate 45667) 1 194 496 := join (a:=1) (n:=192) (m:=2) (z:=381) (w:=115) s45667x0_1 s45667x1_2
private theorem p45667x0_1 : Sum (page 45667) 0 32 20149 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45667x1_2 : Sum (page 45667) 32 32 (-16209) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45667x0_2 : Sum (page 45667) 0 64 3940 := join (a:=0) (n:=32) (m:=32) (z:=20149) (w:=(-16209)) p45667x0_1 p45667x1_2
private theorem p45667x2_3 : Sum (page 45667) 64 32 (-20777) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45667x3_4 : Sum (page 45667) 96 14 22938 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45667x2_4 : Sum (page 45667) 64 46 2161 := join (a:=64) (n:=32) (m:=14) (z:=(-20777)) (w:=22938) p45667x2_3 p45667x3_4
private theorem p45667x0_4 : Sum (page 45667) 0 110 6101 := join (a:=0) (n:=64) (m:=46) (z:=3940) (w:=2161) p45667x0_2 p45667x2_4
private theorem r45667 : Mixed 45667 45668 := rect_one (certify (K:=194) (blocks:=110) (s:=496) (t:=6101) (by decide +kernel) s45667x0_2 p45667x0_4 (by decide +kernel))
private theorem g45667 : Mixed 45668 45673 := from_sparse (skip_interval (n:=5) (w:=0x8368080604) (by decide +kernel))
private theorem s45673x0_1 : Sum (candidate 45673) 1 192 322 := checked (by decide +kernel)
private theorem s45673x1_2 : Sum (candidate 45673) 193 2 114 := checked (by decide +kernel)
private theorem s45673x0_2 : Sum (candidate 45673) 1 194 436 := join (a:=1) (n:=192) (m:=2) (z:=322) (w:=114) s45673x0_1 s45673x1_2
private theorem p45673x0_1 : Sum (page 45673) 0 32 20156 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45673x1_2 : Sum (page 45673) 32 32 (-16210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45673x0_2 : Sum (page 45673) 0 64 3946 := join (a:=0) (n:=32) (m:=32) (z:=20156) (w:=(-16210)) p45673x0_1 p45673x1_2
private theorem p45673x2_3 : Sum (page 45673) 64 32 (-20742) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45673x3_4 : Sum (page 45673) 96 14 22957 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45673x2_4 : Sum (page 45673) 64 46 2215 := join (a:=64) (n:=32) (m:=14) (z:=(-20742)) (w:=22957) p45673x2_3 p45673x3_4
private theorem p45673x0_4 : Sum (page 45673) 0 110 6161 := join (a:=0) (n:=64) (m:=46) (z:=3946) (w:=2215) p45673x0_2 p45673x2_4
private theorem r45673 : Mixed 45673 45674 := rect_one (certify (K:=194) (blocks:=110) (s:=436) (t:=6161) (by decide +kernel) s45673x0_2 p45673x0_4 (by decide +kernel))
private theorem g45673 : Mixed 45674 45677 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s45677x0_1 : Sum (candidate 45677) 1 192 322 := checked (by decide +kernel)
private theorem s45677x1_2 : Sum (candidate 45677) 193 2 112 := checked (by decide +kernel)
private theorem s45677x0_2 : Sum (candidate 45677) 1 194 434 := join (a:=1) (n:=192) (m:=2) (z:=322) (w:=112) s45677x0_1 s45677x1_2
private theorem p45677x0_1 : Sum (page 45677) 0 32 20150 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45677x1_2 : Sum (page 45677) 32 32 (-16225) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45677x0_2 : Sum (page 45677) 0 64 3925 := join (a:=0) (n:=32) (m:=32) (z:=20150) (w:=(-16225)) p45677x0_1 p45677x1_2
private theorem p45677x2_3 : Sum (page 45677) 64 32 (-20716) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45677x3_4 : Sum (page 45677) 96 14 22954 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45677x2_4 : Sum (page 45677) 64 46 2238 := join (a:=64) (n:=32) (m:=14) (z:=(-20716)) (w:=22954) p45677x2_3 p45677x3_4
private theorem p45677x0_4 : Sum (page 45677) 0 110 6163 := join (a:=0) (n:=64) (m:=46) (z:=3925) (w:=2238) p45677x0_2 p45677x2_4
private theorem r45677 : Mixed 45677 45678 := rect_one (certify (K:=194) (blocks:=110) (s:=434) (t:=6163) (by decide +kernel) s45677x0_2 p45677x0_4 (by decide +kernel))
private theorem g45677 : Mixed 45678 45691 := from_sparse (skip_interval (n:=13) (w:=0x2038200602028101602018402202) (by decide +kernel))
private theorem s45691x0_1 : Sum (candidate 45691) 1 192 295 := checked (by decide +kernel)
private theorem s45691x1_2 : Sum (candidate 45691) 193 2 105 := checked (by decide +kernel)
private theorem s45691x0_2 : Sum (candidate 45691) 1 194 400 := join (a:=1) (n:=192) (m:=2) (z:=295) (w:=105) s45691x0_1 s45691x1_2
private theorem p45691x0_1 : Sum (page 45691) 0 32 20142 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45691x1_2 : Sum (page 45691) 32 32 (-16286) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45691x0_2 : Sum (page 45691) 0 64 3856 := join (a:=0) (n:=32) (m:=32) (z:=20142) (w:=(-16286)) p45691x0_1 p45691x1_2
private theorem p45691x2_3 : Sum (page 45691) 64 32 (-20641) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45691x3_4 : Sum (page 45691) 96 14 22982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45691x2_4 : Sum (page 45691) 64 46 2341 := join (a:=64) (n:=32) (m:=14) (z:=(-20641)) (w:=22982) p45691x2_3 p45691x3_4
private theorem p45691x0_4 : Sum (page 45691) 0 110 6197 := join (a:=0) (n:=64) (m:=46) (z:=3856) (w:=2341) p45691x0_2 p45691x2_4
private theorem r45691 : Mixed 45691 45692 := rect_one (certify (K:=194) (blocks:=110) (s:=400) (t:=6197) (by decide +kernel) s45691x0_2 p45691x0_4 (by decide +kernel))
private theorem g45691 : Mixed 45692 45697 := from_sparse (skip_interval (n:=5) (w:=0x80028081204) (by decide +kernel))
private theorem s45697x0_1 : Sum (candidate 45697) 1 192 314 := checked (by decide +kernel)
private theorem s45697x1_2 : Sum (candidate 45697) 193 2 103 := checked (by decide +kernel)
private theorem s45697x0_2 : Sum (candidate 45697) 1 194 417 := join (a:=1) (n:=192) (m:=2) (z:=314) (w:=103) s45697x0_1 s45697x1_2
private theorem p45697x0_1 : Sum (page 45697) 0 32 20125 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45697x1_2 : Sum (page 45697) 32 32 (-16298) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45697x0_2 : Sum (page 45697) 0 64 3827 := join (a:=0) (n:=32) (m:=32) (z:=20125) (w:=(-16298)) p45697x0_1 p45697x1_2
private theorem p45697x2_3 : Sum (page 45697) 64 32 (-20626) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45697x3_4 : Sum (page 45697) 96 14 22979 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45697x2_4 : Sum (page 45697) 64 46 2353 := join (a:=64) (n:=32) (m:=14) (z:=(-20626)) (w:=22979) p45697x2_3 p45697x3_4
private theorem p45697x0_4 : Sum (page 45697) 0 110 6180 := join (a:=0) (n:=64) (m:=46) (z:=3827) (w:=2353) p45697x0_2 p45697x2_4
private theorem r45697 : Mixed 45697 45698 := rect_one (certify (K:=194) (blocks:=110) (s:=417) (t:=6180) (by decide +kernel) s45697x0_2 p45697x0_4 (by decide +kernel))
private theorem g45697 : Mixed 45698 45707 := from_sparse (skip_interval (n:=9) (w:=0x2018200e020b8100602) (by decide +kernel))
private theorem s45707x0_1 : Sum (candidate 45707) 1 192 308 := checked (by decide +kernel)
private theorem s45707x1_2 : Sum (candidate 45707) 193 2 101 := checked (by decide +kernel)
private theorem s45707x0_2 : Sum (candidate 45707) 1 194 409 := join (a:=1) (n:=192) (m:=2) (z:=308) (w:=101) s45707x0_1 s45707x1_2
private theorem p45707x0_1 : Sum (page 45707) 0 32 20132 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45707x1_2 : Sum (page 45707) 32 32 (-16292) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45707x0_2 : Sum (page 45707) 0 64 3840 := join (a:=0) (n:=32) (m:=32) (z:=20132) (w:=(-16292)) p45707x0_1 p45707x1_2
private theorem p45707x2_3 : Sum (page 45707) 64 32 (-20613) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45707x3_4 : Sum (page 45707) 96 14 22961 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45707x2_4 : Sum (page 45707) 64 46 2348 := join (a:=64) (n:=32) (m:=14) (z:=(-20613)) (w:=22961) p45707x2_3 p45707x3_4
private theorem p45707x0_4 : Sum (page 45707) 0 110 6188 := join (a:=0) (n:=64) (m:=46) (z:=3840) (w:=2348) p45707x0_2 p45707x2_4
private theorem r45707 : Mixed 45707 45708 := rect_one (certify (K:=194) (blocks:=110) (s:=409) (t:=6188) (by decide +kernel) s45707x0_2 p45707x0_4 (by decide +kernel))
private theorem g45707 : Mixed 45708 45737 := from_sparse (skip_interval (n:=29) (w:=0x8018082604038081220058083204018081a084180806040280822100d8085604) (by decide +kernel))
private theorem s45737x0_1 : Sum (candidate 45737) 1 192 327 := checked (by decide +kernel)
private theorem s45737x1_2 : Sum (candidate 45737) 193 2 95 := checked (by decide +kernel)
private theorem s45737x0_2 : Sum (candidate 45737) 1 194 422 := join (a:=1) (n:=192) (m:=2) (z:=327) (w:=95) s45737x0_1 s45737x1_2
private theorem p45737x0_1 : Sum (page 45737) 0 32 20147 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45737x1_2 : Sum (page 45737) 32 32 (-16211) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45737x0_2 : Sum (page 45737) 0 64 3936 := join (a:=0) (n:=32) (m:=32) (z:=20147) (w:=(-16211)) p45737x0_1 p45737x1_2
private theorem p45737x2_3 : Sum (page 45737) 64 32 (-20694) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45737x3_4 : Sum (page 45737) 96 14 22933 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45737x2_4 : Sum (page 45737) 64 46 2239 := join (a:=64) (n:=32) (m:=14) (z:=(-20694)) (w:=22933) p45737x2_3 p45737x3_4
private theorem p45737x0_4 : Sum (page 45737) 0 110 6175 := join (a:=0) (n:=64) (m:=46) (z:=3936) (w:=2239) p45737x0_2 p45737x2_4
private theorem r45737 : Mixed 45737 45738 := rect_one (certify (K:=194) (blocks:=110) (s:=422) (t:=6175) (by decide +kernel) s45737x0_2 p45737x0_4 (by decide +kernel))
private theorem g45737 : Mixed 45738 45751 := from_sparse (skip_interval (n:=13) (w:=0x2058101202028412a02018106a02) (by decide +kernel))
private theorem s45751x0_1 : Sum (candidate 45751) 1 192 302 := checked (by decide +kernel)
private theorem s45751x1_2 : Sum (candidate 45751) 193 2 85 := checked (by decide +kernel)
private theorem s45751x0_2 : Sum (candidate 45751) 1 194 387 := join (a:=1) (n:=192) (m:=2) (z:=302) (w:=85) s45751x0_1 s45751x1_2
private theorem p45751x0_1 : Sum (page 45751) 0 32 20089 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45751x1_2 : Sum (page 45751) 32 32 (-16163) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45751x0_2 : Sum (page 45751) 0 64 3926 := join (a:=0) (n:=32) (m:=32) (z:=20089) (w:=(-16163)) p45751x0_1 p45751x1_2
private theorem p45751x2_3 : Sum (page 45751) 64 32 (-20638) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45751x3_4 : Sum (page 45751) 96 14 22922 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45751x2_4 : Sum (page 45751) 64 46 2284 := join (a:=64) (n:=32) (m:=14) (z:=(-20638)) (w:=22922) p45751x2_3 p45751x3_4
private theorem p45751x0_4 : Sum (page 45751) 0 110 6210 := join (a:=0) (n:=64) (m:=46) (z:=3926) (w:=2284) p45751x0_2 p45751x2_4
private theorem r45751 : Mixed 45751 45752 := rect_one (certify (K:=194) (blocks:=110) (s:=387) (t:=6210) (by decide +kernel) s45751x0_2 p45751x0_4 (by decide +kernel))
private theorem g45751 : Mixed 45752 45757 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s45757x0_1 : Sum (candidate 45757) 1 192 304 := checked (by decide +kernel)
private theorem s45757x1_2 : Sum (candidate 45757) 193 2 80 := checked (by decide +kernel)
private theorem s45757x0_2 : Sum (candidate 45757) 1 194 384 := join (a:=1) (n:=192) (m:=2) (z:=304) (w:=80) s45757x0_1 s45757x1_2
private theorem p45757x0_1 : Sum (page 45757) 0 32 20126 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45757x1_2 : Sum (page 45757) 32 32 (-16162) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45757x0_2 : Sum (page 45757) 0 64 3964 := join (a:=0) (n:=32) (m:=32) (z:=20126) (w:=(-16162)) p45757x0_1 p45757x1_2
private theorem p45757x2_3 : Sum (page 45757) 64 32 (-20678) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45757x3_4 : Sum (page 45757) 96 14 22927 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45757x2_4 : Sum (page 45757) 64 46 2249 := join (a:=64) (n:=32) (m:=14) (z:=(-20678)) (w:=22927) p45757x2_3 p45757x3_4
private theorem p45757x0_4 : Sum (page 45757) 0 110 6213 := join (a:=0) (n:=64) (m:=46) (z:=3964) (w:=2249) p45757x0_2 p45757x2_4
private theorem r45757 : Mixed 45757 45758 := rect_one (certify (K:=194) (blocks:=110) (s:=384) (t:=6213) (by decide +kernel) s45757x0_2 p45757x0_4 (by decide +kernel))
private theorem g45757 : Mixed 45758 45763 := from_sparse (skip_interval (n:=5) (w:=0x2219000602) (by decide +kernel))
private theorem s45763x0_1 : Sum (candidate 45763) 1 192 315 := checked (by decide +kernel)
private theorem s45763x1_2 : Sum (candidate 45763) 193 1 47 := checked (by decide +kernel)
private theorem s45763x0_2 : Sum (candidate 45763) 1 193 362 := join (a:=1) (n:=192) (m:=1) (z:=315) (w:=47) s45763x0_1 s45763x1_2
private theorem p45763x0_1 : Sum (page 45763) 0 32 20087 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45763x1_2 : Sum (page 45763) 32 32 (-16158) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45763x0_2 : Sum (page 45763) 0 64 3929 := join (a:=0) (n:=32) (m:=32) (z:=20087) (w:=(-16158)) p45763x0_1 p45763x1_2
private theorem p45763x2_3 : Sum (page 45763) 64 32 (-20670) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45763x3_4 : Sum (page 45763) 96 14 22942 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45763x2_4 : Sum (page 45763) 64 46 2272 := join (a:=64) (n:=32) (m:=14) (z:=(-20670)) (w:=22942) p45763x2_3 p45763x3_4
private theorem p45763x0_4 : Sum (page 45763) 0 110 6201 := join (a:=0) (n:=64) (m:=46) (z:=3929) (w:=2272) p45763x0_2 p45763x2_4
private theorem r45763 : Mixed 45763 45764 := rect_one (certify (K:=193) (blocks:=110) (s:=362) (t:=6201) (by decide +kernel) s45763x0_2 p45763x0_4 (by decide +kernel))
private theorem g45763 : Mixed 45764 45767 := from_sparse (skip_interval (n:=3) (w:=0x8a204) (by decide +kernel))
private theorem s45767x0_1 : Sum (candidate 45767) 1 192 322 := checked (by decide +kernel)
private theorem s45767x1_2 : Sum (candidate 45767) 193 1 50 := checked (by decide +kernel)
private theorem s45767x0_2 : Sum (candidate 45767) 1 193 372 := join (a:=1) (n:=192) (m:=1) (z:=322) (w:=50) s45767x0_1 s45767x1_2
private theorem p45767x0_1 : Sum (page 45767) 0 32 20100 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45767x1_2 : Sum (page 45767) 32 32 (-16175) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45767x0_2 : Sum (page 45767) 0 64 3925 := join (a:=0) (n:=32) (m:=32) (z:=20100) (w:=(-16175)) p45767x0_1 p45767x1_2
private theorem p45767x2_3 : Sum (page 45767) 64 32 (-20688) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45767x3_4 : Sum (page 45767) 96 14 22954 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45767x2_4 : Sum (page 45767) 64 46 2266 := join (a:=64) (n:=32) (m:=14) (z:=(-20688)) (w:=22954) p45767x2_3 p45767x3_4
private theorem p45767x0_4 : Sum (page 45767) 0 110 6191 := join (a:=0) (n:=64) (m:=46) (z:=3925) (w:=2266) p45767x0_2 p45767x2_4
private theorem r45767 : Mixed 45767 45768 := rect_one (certify (K:=193) (blocks:=110) (s:=372) (t:=6191) (by decide +kernel) s45767x0_2 p45767x0_4 (by decide +kernel))
private theorem g45767 : Mixed 45768 45779 := from_sparse (skip_interval (n:=11) (w:=0x806100c8080e04018084a08) (by decide +kernel))
private theorem s45779x0_1 : Sum (candidate 45779) 1 192 402 := checked (by decide +kernel)
private theorem s45779x1_2 : Sum (candidate 45779) 193 1 50 := checked (by decide +kernel)
private theorem s45779x0_2 : Sum (candidate 45779) 1 193 452 := join (a:=1) (n:=192) (m:=1) (z:=402) (w:=50) s45779x0_1 s45779x1_2
private theorem p45779x0_1 : Sum (page 45779) 0 32 20147 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45779x1_2 : Sum (page 45779) 32 32 (-16250) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45779x0_2 : Sum (page 45779) 0 64 3897 := join (a:=0) (n:=32) (m:=32) (z:=20147) (w:=(-16250)) p45779x0_1 p45779x1_2
private theorem p45779x2_3 : Sum (page 45779) 64 32 (-20740) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45779x3_4 : Sum (page 45779) 96 14 22954 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45779x2_4 : Sum (page 45779) 64 46 2214 := join (a:=64) (n:=32) (m:=14) (z:=(-20740)) (w:=22954) p45779x2_3 p45779x3_4
private theorem p45779x0_4 : Sum (page 45779) 0 110 6111 := join (a:=0) (n:=64) (m:=46) (z:=3897) (w:=2214) p45779x0_2 p45779x2_4
private theorem r45779 : Mixed 45779 45780 := rect_one (certify (K:=193) (blocks:=110) (s:=452) (t:=6111) (by decide +kernel) s45779x0_2 p45779x0_4 (by decide +kernel))
private theorem g45779 : Mixed 45780 45817 := from_sparse (skip_interval (n:=37) (w:=0x80280806041e8082610018080a045180812085480852040180816200e8080604038080a08048082204) (by decide +kernel))
private theorem s45817x0_1 : Sum (candidate 45817) 1 192 470 := checked (by decide +kernel)
private theorem s45817x1_2 : Sum (candidate 45817) 193 1 62 := checked (by decide +kernel)
private theorem s45817x0_2 : Sum (candidate 45817) 1 193 532 := join (a:=1) (n:=192) (m:=1) (z:=470) (w:=62) s45817x0_1 s45817x1_2
private theorem p45817x0_1 : Sum (page 45817) 0 32 20096 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45817x1_2 : Sum (page 45817) 32 32 (-16242) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45817x0_2 : Sum (page 45817) 0 64 3854 := join (a:=0) (n:=32) (m:=32) (z:=20096) (w:=(-16242)) p45817x0_1 p45817x1_2
private theorem p45817x2_3 : Sum (page 45817) 64 32 (-20729) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45817x3_4 : Sum (page 45817) 96 14 22906 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45817x2_4 : Sum (page 45817) 64 46 2177 := join (a:=64) (n:=32) (m:=14) (z:=(-20729)) (w:=22906) p45817x2_3 p45817x3_4
private theorem p45817x0_4 : Sum (page 45817) 0 110 6031 := join (a:=0) (n:=64) (m:=46) (z:=3854) (w:=2177) p45817x0_2 p45817x2_4
private theorem r45817 : Mixed 45817 45818 := rect_one (certify (K:=193) (blocks:=110) (s:=532) (t:=6031) (by decide +kernel) s45817x0_2 p45817x0_4 (by decide +kernel))
private theorem g45817 : Mixed 45818 45821 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s45821x0_1 : Sum (candidate 45821) 1 192 475 := checked (by decide +kernel)
private theorem s45821x1_2 : Sum (candidate 45821) 193 1 60 := checked (by decide +kernel)
private theorem s45821x0_2 : Sum (candidate 45821) 1 193 535 := join (a:=1) (n:=192) (m:=1) (z:=475) (w:=60) s45821x0_1 s45821x1_2
private theorem p45821x0_1 : Sum (page 45821) 0 32 20086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45821x1_2 : Sum (page 45821) 32 32 (-16225) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45821x0_2 : Sum (page 45821) 0 64 3861 := join (a:=0) (n:=32) (m:=32) (z:=20086) (w:=(-16225)) p45821x0_1 p45821x1_2
private theorem p45821x2_3 : Sum (page 45821) 64 32 (-20713) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45821x3_4 : Sum (page 45821) 96 14 22880 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45821x2_4 : Sum (page 45821) 64 46 2167 := join (a:=64) (n:=32) (m:=14) (z:=(-20713)) (w:=22880) p45821x2_3 p45821x3_4
private theorem p45821x0_4 : Sum (page 45821) 0 110 6028 := join (a:=0) (n:=64) (m:=46) (z:=3861) (w:=2167) p45821x0_2 p45821x2_4
private theorem r45821 : Mixed 45821 45822 := rect_one (certify (K:=193) (blocks:=110) (s:=535) (t:=6028) (by decide +kernel) s45821x0_2 p45821x0_4 (by decide +kernel))
private theorem g45821 : Mixed 45822 45823 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s45823x0_1 : Sum (candidate 45823) 1 192 466 := checked (by decide +kernel)
private theorem s45823x1_2 : Sum (candidate 45823) 193 1 59 := checked (by decide +kernel)
private theorem s45823x0_2 : Sum (candidate 45823) 1 193 525 := join (a:=1) (n:=192) (m:=1) (z:=466) (w:=59) s45823x0_1 s45823x1_2
private theorem p45823x0_1 : Sum (page 45823) 0 32 20113 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45823x1_2 : Sum (page 45823) 32 32 (-16208) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45823x0_2 : Sum (page 45823) 0 64 3905 := join (a:=0) (n:=32) (m:=32) (z:=20113) (w:=(-16208)) p45823x0_1 p45823x1_2
private theorem p45823x2_3 : Sum (page 45823) 64 32 (-20732) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45823x3_4 : Sum (page 45823) 96 14 22865 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45823x2_4 : Sum (page 45823) 64 46 2133 := join (a:=64) (n:=32) (m:=14) (z:=(-20732)) (w:=22865) p45823x2_3 p45823x3_4
private theorem p45823x0_4 : Sum (page 45823) 0 110 6038 := join (a:=0) (n:=64) (m:=46) (z:=3905) (w:=2133) p45823x0_2 p45823x2_4
private theorem r45823 : Mixed 45823 45824 := rect_one (certify (K:=193) (blocks:=110) (s:=525) (t:=6038) (by decide +kernel) s45823x0_2 p45823x0_4 (by decide +kernel))
private theorem g45823 : Mixed 45824 45827 := from_sparse (skip_interval (n:=3) (w:=0x806b3) (by decide +kernel))
private theorem s45827x0_1 : Sum (candidate 45827) 1 192 437 := checked (by decide +kernel)
private theorem s45827x1_2 : Sum (candidate 45827) 193 1 57 := checked (by decide +kernel)
private theorem s45827x0_2 : Sum (candidate 45827) 1 193 494 := join (a:=1) (n:=192) (m:=1) (z:=437) (w:=57) s45827x0_1 s45827x1_2
private theorem p45827x0_1 : Sum (page 45827) 0 32 20060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45827x1_2 : Sum (page 45827) 32 32 (-16159) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45827x0_2 : Sum (page 45827) 0 64 3901 := join (a:=0) (n:=32) (m:=32) (z:=20060) (w:=(-16159)) p45827x0_1 p45827x1_2
private theorem p45827x2_3 : Sum (page 45827) 64 32 (-20690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45827x3_4 : Sum (page 45827) 96 14 22858 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45827x2_4 : Sum (page 45827) 64 46 2168 := join (a:=64) (n:=32) (m:=14) (z:=(-20690)) (w:=22858) p45827x2_3 p45827x3_4
private theorem p45827x0_4 : Sum (page 45827) 0 110 6069 := join (a:=0) (n:=64) (m:=46) (z:=3901) (w:=2168) p45827x0_2 p45827x2_4
private theorem r45827 : Mixed 45827 45828 := rect_one (certify (K:=193) (blocks:=110) (s:=494) (t:=6069) (by decide +kernel) s45827x0_2 p45827x0_4 (by decide +kernel))
private theorem g45827 : Mixed 45828 45833 := from_sparse (skip_interval (n:=5) (w:=0x8018080e04) (by decide +kernel))
private theorem s45833x0_1 : Sum (candidate 45833) 1 192 466 := checked (by decide +kernel)
private theorem s45833x1_2 : Sum (candidate 45833) 193 1 57 := checked (by decide +kernel)
private theorem s45833x0_2 : Sum (candidate 45833) 1 193 523 := join (a:=1) (n:=192) (m:=1) (z:=466) (w:=57) s45833x0_1 s45833x1_2
private theorem p45833x0_1 : Sum (page 45833) 0 32 20105 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45833x1_2 : Sum (page 45833) 32 32 (-16251) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45833x0_2 : Sum (page 45833) 0 64 3854 := join (a:=0) (n:=32) (m:=32) (z:=20105) (w:=(-16251)) p45833x0_1 p45833x1_2
private theorem p45833x2_3 : Sum (page 45833) 64 32 (-20657) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45833x3_4 : Sum (page 45833) 96 14 22843 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45833x2_4 : Sum (page 45833) 64 46 2186 := join (a:=64) (n:=32) (m:=14) (z:=(-20657)) (w:=22843) p45833x2_3 p45833x3_4
private theorem p45833x0_4 : Sum (page 45833) 0 110 6040 := join (a:=0) (n:=64) (m:=46) (z:=3854) (w:=2186) p45833x0_2 p45833x2_4
private theorem r45833 : Mixed 45833 45834 := rect_one (certify (K:=193) (blocks:=110) (s:=523) (t:=6040) (by decide +kernel) s45833x0_2 p45833x0_4 (by decide +kernel))
private theorem g45833 : Mixed 45834 45841 := from_sparse (skip_interval (n:=7) (w:=0x402e02048100a02) (by decide +kernel))
private theorem s45841x0_1 : Sum (candidate 45841) 1 192 386 := checked (by decide +kernel)
private theorem s45841x1_2 : Sum (candidate 45841) 193 1 62 := checked (by decide +kernel)
private theorem s45841x0_2 : Sum (candidate 45841) 1 193 448 := join (a:=1) (n:=192) (m:=1) (z:=386) (w:=62) s45841x0_1 s45841x1_2
private theorem p45841x0_1 : Sum (page 45841) 0 32 20126 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45841x1_2 : Sum (page 45841) 32 32 (-16227) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45841x0_2 : Sum (page 45841) 0 64 3899 := join (a:=0) (n:=32) (m:=32) (z:=20126) (w:=(-16227)) p45841x0_1 p45841x1_2
private theorem p45841x2_3 : Sum (page 45841) 64 32 (-20644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45841x3_4 : Sum (page 45841) 96 14 22860 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45841x2_4 : Sum (page 45841) 64 46 2216 := join (a:=64) (n:=32) (m:=14) (z:=(-20644)) (w:=22860) p45841x2_3 p45841x3_4
private theorem p45841x0_4 : Sum (page 45841) 0 110 6115 := join (a:=0) (n:=64) (m:=46) (z:=3899) (w:=2216) p45841x0_2 p45841x2_4
private theorem r45841 : Mixed 45841 45842 := rect_one (certify (K:=193) (blocks:=110) (s:=448) (t:=6115) (by decide +kernel) s45841x0_2 p45841x0_4 (by decide +kernel))
private theorem g45841 : Mixed 45842 45853 := from_sparse (skip_interval (n:=11) (w:=0x101a0201820fe02028100602) (by decide +kernel))
private theorem s45853x0_1 : Sum (candidate 45853) 1 192 365 := checked (by decide +kernel)
private theorem s45853x1_2 : Sum (candidate 45853) 193 1 67 := checked (by decide +kernel)
private theorem s45853x0_2 : Sum (candidate 45853) 1 193 432 := join (a:=1) (n:=192) (m:=1) (z:=365) (w:=67) s45853x0_1 s45853x1_2
private theorem p45853x0_1 : Sum (page 45853) 0 32 20059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45853x1_2 : Sum (page 45853) 32 32 (-16184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45853x0_2 : Sum (page 45853) 0 64 3875 := join (a:=0) (n:=32) (m:=32) (z:=20059) (w:=(-16184)) p45853x0_1 p45853x1_2
private theorem p45853x2_3 : Sum (page 45853) 64 32 (-20602) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45853x3_4 : Sum (page 45853) 96 14 22858 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45853x2_4 : Sum (page 45853) 64 46 2256 := join (a:=64) (n:=32) (m:=14) (z:=(-20602)) (w:=22858) p45853x2_3 p45853x3_4
private theorem p45853x0_4 : Sum (page 45853) 0 110 6131 := join (a:=0) (n:=64) (m:=46) (z:=3875) (w:=2256) p45853x0_2 p45853x2_4
private theorem r45853 : Mixed 45853 45854 := rect_one (certify (K:=193) (blocks:=110) (s:=432) (t:=6131) (by decide +kernel) s45853x0_2 p45853x0_4 (by decide +kernel))
private theorem g45853 : Mixed 45854 45863 := from_sparse (skip_interval (n:=9) (w:=0x201810f202038801202) (by decide +kernel))
private theorem s45863x0_1 : Sum (candidate 45863) 1 192 365 := checked (by decide +kernel)
private theorem s45863x1_2 : Sum (candidate 45863) 193 1 67 := checked (by decide +kernel)
private theorem s45863x0_2 : Sum (candidate 45863) 1 193 432 := join (a:=1) (n:=192) (m:=1) (z:=365) (w:=67) s45863x0_1 s45863x1_2
private theorem p45863x0_1 : Sum (page 45863) 0 32 20044 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45863x1_2 : Sum (page 45863) 32 32 (-16116) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45863x0_2 : Sum (page 45863) 0 64 3928 := join (a:=0) (n:=32) (m:=32) (z:=20044) (w:=(-16116)) p45863x0_1 p45863x1_2
private theorem p45863x2_3 : Sum (page 45863) 64 32 (-20629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45863x3_4 : Sum (page 45863) 96 14 22832 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45863x2_4 : Sum (page 45863) 64 46 2203 := join (a:=64) (n:=32) (m:=14) (z:=(-20629)) (w:=22832) p45863x2_3 p45863x3_4
private theorem p45863x0_4 : Sum (page 45863) 0 110 6131 := join (a:=0) (n:=64) (m:=46) (z:=3928) (w:=2203) p45863x0_2 p45863x2_4
private theorem r45863 : Mixed 45863 45864 := rect_one (certify (K:=193) (blocks:=110) (s:=432) (t:=6131) (by decide +kernel) s45863x0_2 p45863x0_4 (by decide +kernel))
private theorem g45863 : Mixed 45864 45869 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s45869x0_1 : Sum (candidate 45869) 1 192 315 := checked (by decide +kernel)
private theorem s45869x1_2 : Sum (candidate 45869) 193 1 64 := checked (by decide +kernel)
private theorem s45869x0_2 : Sum (candidate 45869) 1 193 379 := join (a:=1) (n:=192) (m:=1) (z:=315) (w:=64) s45869x0_1 s45869x1_2
private theorem p45869x0_1 : Sum (page 45869) 0 32 20069 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45869x1_2 : Sum (page 45869) 32 32 (-16086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45869x0_2 : Sum (page 45869) 0 64 3983 := join (a:=0) (n:=32) (m:=32) (z:=20069) (w:=(-16086)) p45869x0_1 p45869x1_2
private theorem p45869x2_3 : Sum (page 45869) 64 32 (-20617) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45869x3_4 : Sum (page 45869) 96 14 22818 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45869x2_4 : Sum (page 45869) 64 46 2201 := join (a:=64) (n:=32) (m:=14) (z:=(-20617)) (w:=22818) p45869x2_3 p45869x3_4
private theorem p45869x0_4 : Sum (page 45869) 0 110 6184 := join (a:=0) (n:=64) (m:=46) (z:=3983) (w:=2201) p45869x0_2 p45869x2_4
private theorem r45869 : Mixed 45869 45870 := rect_one (certify (K:=193) (blocks:=110) (s:=379) (t:=6184) (by decide +kernel) s45869x0_2 p45869x0_4 (by decide +kernel))
private theorem g45869 : Mixed 45870 45887 := from_sparse (skip_interval (n:=17) (w:=0x201810220205820060206810fa020d8400e02) (by decide +kernel))
private theorem s45887x0_1 : Sum (candidate 45887) 1 192 297 := checked (by decide +kernel)
private theorem s45887x1_2 : Sum (candidate 45887) 193 1 57 := checked (by decide +kernel)
private theorem s45887x0_2 : Sum (candidate 45887) 1 193 354 := join (a:=1) (n:=192) (m:=1) (z:=297) (w:=57) s45887x0_1 s45887x1_2
private theorem p45887x0_1 : Sum (page 45887) 0 32 20113 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45887x1_2 : Sum (page 45887) 32 32 (-16167) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45887x0_2 : Sum (page 45887) 0 64 3946 := join (a:=0) (n:=32) (m:=32) (z:=20113) (w:=(-16167)) p45887x0_1 p45887x1_2
private theorem p45887x2_3 : Sum (page 45887) 64 32 (-20565) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45887x3_4 : Sum (page 45887) 96 14 22828 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45887x2_4 : Sum (page 45887) 64 46 2263 := join (a:=64) (n:=32) (m:=14) (z:=(-20565)) (w:=22828) p45887x2_3 p45887x3_4
private theorem p45887x0_4 : Sum (page 45887) 0 110 6209 := join (a:=0) (n:=64) (m:=46) (z:=3946) (w:=2263) p45887x0_2 p45887x2_4
private theorem r45887 : Mixed 45887 45888 := rect_one (certify (K:=193) (blocks:=110) (s:=354) (t:=6209) (by decide +kernel) s45887x0_2 p45887x0_4 (by decide +kernel))
private theorem g45887 : Mixed 45888 45893 := from_sparse (skip_interval (n:=5) (w:=0x404808da40) (by decide +kernel))
private theorem s45893x0_1 : Sum (candidate 45893) 1 192 310 := checked (by decide +kernel)
private theorem s45893x1_2 : Sum (candidate 45893) 193 1 58 := checked (by decide +kernel)
private theorem s45893x0_2 : Sum (candidate 45893) 1 193 368 := join (a:=1) (n:=192) (m:=1) (z:=310) (w:=58) s45893x0_1 s45893x1_2
private theorem p45893x0_1 : Sum (page 45893) 0 32 20068 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45893x1_2 : Sum (page 45893) 32 32 (-16119) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45893x0_2 : Sum (page 45893) 0 64 3949 := join (a:=0) (n:=32) (m:=32) (z:=20068) (w:=(-16119)) p45893x0_1 p45893x1_2
private theorem p45893x2_3 : Sum (page 45893) 64 32 (-20561) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45893x3_4 : Sum (page 45893) 96 14 22807 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45893x2_4 : Sum (page 45893) 64 46 2246 := join (a:=64) (n:=32) (m:=14) (z:=(-20561)) (w:=22807) p45893x2_3 p45893x3_4
private theorem p45893x0_4 : Sum (page 45893) 0 110 6195 := join (a:=0) (n:=64) (m:=46) (z:=3949) (w:=2246) p45893x0_2 p45893x2_4
private theorem r45893 : Mixed 45893 45894 := rect_one (certify (K:=193) (blocks:=110) (s:=368) (t:=6195) (by decide +kernel) s45893x0_2 p45893x0_4 (by decide +kernel))
private theorem g45893 : Mixed 45894 45943 := from_sparse (skip_interval (n:=49) (w:=0x2038100602238400a02018102e02068200e020c8102602018805e02088100602188203e02048103a02028400602628100e02018200a02) (by decide +kernel))
private theorem s45943x0_1 : Sum (candidate 45943) 1 192 387 := checked (by decide +kernel)
private theorem s45943x1_2 : Sum (candidate 45943) 193 1 49 := checked (by decide +kernel)
private theorem s45943x0_2 : Sum (candidate 45943) 1 193 436 := join (a:=1) (n:=192) (m:=1) (z:=387) (w:=49) s45943x0_1 s45943x1_2
private theorem p45943x0_1 : Sum (page 45943) 0 32 20091 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45943x1_2 : Sum (page 45943) 32 32 (-16165) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45943x0_2 : Sum (page 45943) 0 64 3926 := join (a:=0) (n:=32) (m:=32) (z:=20091) (w:=(-16165)) p45943x0_1 p45943x1_2
private theorem p45943x2_3 : Sum (page 45943) 64 32 (-20631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45943x3_4 : Sum (page 45943) 96 14 22832 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45943x2_4 : Sum (page 45943) 64 46 2201 := join (a:=64) (n:=32) (m:=14) (z:=(-20631)) (w:=22832) p45943x2_3 p45943x3_4
private theorem p45943x0_4 : Sum (page 45943) 0 110 6127 := join (a:=0) (n:=64) (m:=46) (z:=3926) (w:=2201) p45943x0_2 p45943x2_4
private theorem r45943 : Mixed 45943 45944 := rect_one (certify (K:=193) (blocks:=110) (s:=436) (t:=6127) (by decide +kernel) s45943x0_2 p45943x0_4 (by decide +kernel))
private theorem g45943 : Mixed 45944 45949 := from_sparse (skip_interval (n:=5) (w:=0x4058081208) (by decide +kernel))
private theorem s45949x0_1 : Sum (candidate 45949) 1 192 431 := checked (by decide +kernel)
private theorem s45949x1_2 : Sum (candidate 45949) 193 1 47 := checked (by decide +kernel)
private theorem s45949x0_2 : Sum (candidate 45949) 1 193 478 := join (a:=1) (n:=192) (m:=1) (z:=431) (w:=47) s45949x0_1 s45949x1_2
private theorem p45949x0_1 : Sum (page 45949) 0 32 19981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45949x1_2 : Sum (page 45949) 32 32 (-16123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45949x0_2 : Sum (page 45949) 0 64 3858 := join (a:=0) (n:=32) (m:=32) (z:=19981) (w:=(-16123)) p45949x0_1 p45949x1_2
private theorem p45949x2_3 : Sum (page 45949) 64 32 (-20625) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45949x3_4 : Sum (page 45949) 96 14 22852 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45949x2_4 : Sum (page 45949) 64 46 2227 := join (a:=64) (n:=32) (m:=14) (z:=(-20625)) (w:=22852) p45949x2_3 p45949x3_4
private theorem p45949x0_4 : Sum (page 45949) 0 110 6085 := join (a:=0) (n:=64) (m:=46) (z:=3858) (w:=2227) p45949x0_2 p45949x2_4
private theorem r45949 : Mixed 45949 45950 := rect_one (certify (K:=193) (blocks:=110) (s:=478) (t:=6085) (by decide +kernel) s45949x0_2 p45949x0_4 (by decide +kernel))
private theorem g45949 : Mixed 45950 45953 := from_sparse (skip_interval (n:=3) (w:=0x2000602) (by decide +kernel))
private theorem s45953x0_1 : Sum (candidate 45953) 1 192 460 := checked (by decide +kernel)
private theorem s45953x1_2 : Sum (candidate 45953) 193 1 52 := checked (by decide +kernel)
private theorem s45953x0_2 : Sum (candidate 45953) 1 193 512 := join (a:=1) (n:=192) (m:=1) (z:=460) (w:=52) s45953x0_1 s45953x1_2
private theorem p45953x0_1 : Sum (page 45953) 0 32 19951 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45953x1_2 : Sum (page 45953) 32 32 (-16112) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45953x0_2 : Sum (page 45953) 0 64 3839 := join (a:=0) (n:=32) (m:=32) (z:=19951) (w:=(-16112)) p45953x0_1 p45953x1_2
private theorem p45953x2_3 : Sum (page 45953) 64 32 (-20626) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45953x3_4 : Sum (page 45953) 96 14 22838 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45953x2_4 : Sum (page 45953) 64 46 2212 := join (a:=64) (n:=32) (m:=14) (z:=(-20626)) (w:=22838) p45953x2_3 p45953x3_4
private theorem p45953x0_4 : Sum (page 45953) 0 110 6051 := join (a:=0) (n:=64) (m:=46) (z:=3839) (w:=2212) p45953x0_2 p45953x2_4
private theorem r45953 : Mixed 45953 45954 := rect_one (certify (K:=193) (blocks:=110) (s:=512) (t:=6051) (by decide +kernel) s45953x0_2 p45953x0_4 (by decide +kernel))
private theorem g45953 : Mixed 45954 45959 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s45959x0_1 : Sum (candidate 45959) 1 192 393 := checked (by decide +kernel)
private theorem s45959x1_2 : Sum (candidate 45959) 193 1 52 := checked (by decide +kernel)
private theorem s45959x0_2 : Sum (candidate 45959) 1 193 445 := join (a:=1) (n:=192) (m:=1) (z:=393) (w:=52) s45959x0_1 s45959x1_2
private theorem p45959x0_1 : Sum (page 45959) 0 32 19972 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45959x1_2 : Sum (page 45959) 32 32 (-16118) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45959x0_2 : Sum (page 45959) 0 64 3854 := join (a:=0) (n:=32) (m:=32) (z:=19972) (w:=(-16118)) p45959x0_1 p45959x1_2
private theorem p45959x2_3 : Sum (page 45959) 64 32 (-20574) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45959x3_4 : Sum (page 45959) 96 14 22838 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45959x2_4 : Sum (page 45959) 64 46 2264 := join (a:=64) (n:=32) (m:=14) (z:=(-20574)) (w:=22838) p45959x2_3 p45959x3_4
private theorem p45959x0_4 : Sum (page 45959) 0 110 6118 := join (a:=0) (n:=64) (m:=46) (z:=3854) (w:=2264) p45959x0_2 p45959x2_4
private theorem r45959 : Mixed 45959 45960 := rect_one (certify (K:=193) (blocks:=110) (s:=445) (t:=6118) (by decide +kernel) s45959x0_2 p45959x0_4 (by decide +kernel))
private theorem g45959 : Mixed 45960 45971 := from_sparse (skip_interval (n:=11) (w:=0x80610158080a04048082608) (by decide +kernel))
private theorem s45971x0_1 : Sum (candidate 45971) 1 192 314 := checked (by decide +kernel)
private theorem s45971x1_2 : Sum (candidate 45971) 193 1 46 := checked (by decide +kernel)
private theorem s45971x0_2 : Sum (candidate 45971) 1 193 360 := join (a:=1) (n:=192) (m:=1) (z:=314) (w:=46) s45971x0_1 s45971x1_2
private theorem p45971x0_1 : Sum (page 45971) 0 32 20060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45971x1_2 : Sum (page 45971) 32 32 (-16114) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45971x0_2 : Sum (page 45971) 0 64 3946 := join (a:=0) (n:=32) (m:=32) (z:=20060) (w:=(-16114)) p45971x0_1 p45971x1_2
private theorem p45971x2_3 : Sum (page 45971) 64 32 (-20548) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45971x3_4 : Sum (page 45971) 96 14 22805 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45971x2_4 : Sum (page 45971) 64 46 2257 := join (a:=64) (n:=32) (m:=14) (z:=(-20548)) (w:=22805) p45971x2_3 p45971x3_4
private theorem p45971x0_4 : Sum (page 45971) 0 110 6203 := join (a:=0) (n:=64) (m:=46) (z:=3946) (w:=2257) p45971x0_2 p45971x2_4
private theorem r45971 : Mixed 45971 45972 := rect_one (certify (K:=193) (blocks:=110) (s:=360) (t:=6203) (by decide +kernel) s45971x0_2 p45971x0_4 (by decide +kernel))
private theorem g45971 : Mixed 45972 45979 := from_sparse (skip_interval (n:=7) (w:=0x82e08018083e04) (by decide +kernel))
private theorem s45979x0_1 : Sum (candidate 45979) 1 192 350 := checked (by decide +kernel)
private theorem s45979x1_2 : Sum (candidate 45979) 193 1 40 := checked (by decide +kernel)
private theorem s45979x0_2 : Sum (candidate 45979) 1 193 390 := join (a:=1) (n:=192) (m:=1) (z:=350) (w:=40) s45979x0_1 s45979x1_2
private theorem p45979x0_1 : Sum (page 45979) 0 32 20034 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45979x1_2 : Sum (page 45979) 32 32 (-16099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45979x0_2 : Sum (page 45979) 0 64 3935 := join (a:=0) (n:=32) (m:=32) (z:=20034) (w:=(-16099)) p45979x0_1 p45979x1_2
private theorem p45979x2_3 : Sum (page 45979) 64 32 (-20579) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45979x3_4 : Sum (page 45979) 96 14 22817 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45979x2_4 : Sum (page 45979) 64 46 2238 := join (a:=64) (n:=32) (m:=14) (z:=(-20579)) (w:=22817) p45979x2_3 p45979x3_4
private theorem p45979x0_4 : Sum (page 45979) 0 110 6173 := join (a:=0) (n:=64) (m:=46) (z:=3935) (w:=2238) p45979x0_2 p45979x2_4
private theorem r45979 : Mixed 45979 45980 := rect_one (certify (K:=193) (blocks:=110) (s:=390) (t:=6173) (by decide +kernel) s45979x0_2 p45979x0_4 (by decide +kernel))
private theorem g45979 : Mixed 45980 45989 := from_sparse (skip_interval (n:=9) (w:=0x4018080a20038083604) (by decide +kernel))
private theorem s45989x0_1 : Sum (candidate 45989) 1 192 345 := checked (by decide +kernel)
private theorem s45989x1_2 : Sum (candidate 45989) 193 1 35 := checked (by decide +kernel)
private theorem s45989x0_2 : Sum (candidate 45989) 1 193 380 := join (a:=1) (n:=192) (m:=1) (z:=345) (w:=35) s45989x0_1 s45989x1_2
private theorem p45989x0_1 : Sum (page 45989) 0 32 20050 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45989x1_2 : Sum (page 45989) 32 32 (-16092) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45989x0_2 : Sum (page 45989) 0 64 3958 := join (a:=0) (n:=32) (m:=32) (z:=20050) (w:=(-16092)) p45989x0_1 p45989x1_2
private theorem p45989x2_3 : Sum (page 45989) 64 32 (-20592) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45989x3_4 : Sum (page 45989) 96 14 22817 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45989x2_4 : Sum (page 45989) 64 46 2225 := join (a:=64) (n:=32) (m:=14) (z:=(-20592)) (w:=22817) p45989x2_3 p45989x3_4
private theorem p45989x0_4 : Sum (page 45989) 0 110 6183 := join (a:=0) (n:=64) (m:=46) (z:=3958) (w:=2225) p45989x0_2 p45989x2_4
private theorem r45989 : Mixed 45989 45990 := rect_one (certify (K:=193) (blocks:=110) (s:=380) (t:=6183) (by decide +kernel) s45989x0_2 p45989x0_4 (by decide +kernel))
private theorem g45989 : Mixed 45990 46021 := from_sparse (skip_interval (n:=31) (w:=0x102202049000a02058100602458201a020181166024e8401202038100a02018201602) (by decide +kernel))
private theorem s46021x0_1 : Sum (candidate 46021) 1 192 380 := checked (by decide +kernel)
private theorem p46021x0_1 : Sum (page 46021) 0 32 20025 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46021x1_2 : Sum (page 46021) 32 32 (-16122) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46021x0_2 : Sum (page 46021) 0 64 3903 := join (a:=0) (n:=32) (m:=32) (z:=20025) (w:=(-16122)) p46021x0_1 p46021x1_2
private theorem p46021x2_3 : Sum (page 46021) 64 32 (-20594) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46021x3_4 : Sum (page 46021) 96 14 22840 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46021x2_4 : Sum (page 46021) 64 46 2246 := join (a:=64) (n:=32) (m:=14) (z:=(-20594)) (w:=22840) p46021x2_3 p46021x3_4
private theorem p46021x0_4 : Sum (page 46021) 0 110 6149 := join (a:=0) (n:=64) (m:=46) (z:=3903) (w:=2246) p46021x0_2 p46021x2_4
private theorem r46021 : Mixed 46021 46022 := rect_one (certify (K:=192) (blocks:=110) (s:=380) (t:=6149) (by decide +kernel) s46021x0_1 p46021x0_4 (by decide +kernel))
private theorem g46021 : Mixed 46022 46027 := from_sparse (skip_interval (n:=5) (w:=0x20c8200602) (by decide +kernel))
private theorem s46027x0_1 : Sum (candidate 46027) 1 192 375 := checked (by decide +kernel)
private theorem p46027x0_1 : Sum (page 46027) 0 32 20019 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46027x1_2 : Sum (page 46027) 32 32 (-16148) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46027x0_2 : Sum (page 46027) 0 64 3871 := join (a:=0) (n:=32) (m:=32) (z:=20019) (w:=(-16148)) p46027x0_1 p46027x1_2
private theorem p46027x2_3 : Sum (page 46027) 64 32 (-20561) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46027x3_4 : Sum (page 46027) 96 14 22844 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46027x2_4 : Sum (page 46027) 64 46 2283 := join (a:=64) (n:=32) (m:=14) (z:=(-20561)) (w:=22844) p46027x2_3 p46027x3_4
private theorem p46027x0_4 : Sum (page 46027) 0 110 6154 := join (a:=0) (n:=64) (m:=46) (z:=3871) (w:=2283) p46027x0_2 p46027x2_4
private theorem r46027 : Mixed 46027 46028 := rect_one (certify (K:=192) (blocks:=110) (s:=375) (t:=6154) (by decide +kernel) s46027x0_1 p46027x0_4 (by decide +kernel))
private theorem g46027 : Mixed 46028 46049 := from_sparse (skip_interval (n:=21) (w:=0x20018080a041480806080380826040d8081a105f8080604) (by decide +kernel))
private theorem s46049x0_1 : Sum (candidate 46049) 1 192 517 := checked (by decide +kernel)
private theorem p46049x0_1 : Sum (page 46049) 0 32 20017 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46049x1_2 : Sum (page 46049) 32 32 (-16210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46049x0_2 : Sum (page 46049) 0 64 3807 := join (a:=0) (n:=32) (m:=32) (z:=20017) (w:=(-16210)) p46049x0_1 p46049x1_2
private theorem p46049x2_3 : Sum (page 46049) 64 32 (-20571) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46049x3_4 : Sum (page 46049) 96 14 22776 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46049x2_4 : Sum (page 46049) 64 46 2205 := join (a:=64) (n:=32) (m:=14) (z:=(-20571)) (w:=22776) p46049x2_3 p46049x3_4
private theorem p46049x0_4 : Sum (page 46049) 0 110 6012 := join (a:=0) (n:=64) (m:=46) (z:=3807) (w:=2205) p46049x0_2 p46049x2_4
private theorem r46049 : Mixed 46049 46050 := rect_one (certify (K:=192) (blocks:=110) (s:=517) (t:=6012) (by decide +kernel) s46049x0_1 p46049x0_4 (by decide +kernel))
private theorem g46049 : Mixed 46050 46051 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s46051x0_1 : Sum (candidate 46051) 1 192 496 := checked (by decide +kernel)
private theorem p46051x0_1 : Sum (page 46051) 0 32 19981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46051x1_2 : Sum (page 46051) 32 32 (-16172) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46051x0_2 : Sum (page 46051) 0 64 3809 := join (a:=0) (n:=32) (m:=32) (z:=19981) (w:=(-16172)) p46051x0_1 p46051x1_2
private theorem p46051x2_3 : Sum (page 46051) 64 32 (-20558) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46051x3_4 : Sum (page 46051) 96 14 22782 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p46051x2_4 : Sum (page 46051) 64 46 2224 := join (a:=64) (n:=32) (m:=14) (z:=(-20558)) (w:=22782) p46051x2_3 p46051x3_4
private theorem p46051x0_4 : Sum (page 46051) 0 110 6033 := join (a:=0) (n:=64) (m:=46) (z:=3809) (w:=2224) p46051x0_2 p46051x2_4
private theorem r46051 : Mixed 46051 46052 := rect_one (certify (K:=192) (blocks:=110) (s:=496) (t:=6033) (by decide +kernel) s46051x0_1 p46051x0_4 (by decide +kernel))
private theorem g46051 : Mixed 46052 46061 := from_sparse (skip_interval (n:=9) (w:=0x4018081608028081204) (by decide +kernel))
private theorem h0_1 : Mixed 45503 45504 := r45503
private theorem h1_2 : Mixed 45504 45523 := g45503
private theorem h2_3 : Mixed 45523 45524 := r45523
private theorem h1_3 : Mixed 45504 45524 := mixed_join (b:=45523) h1_2 h2_3
private theorem h0_3 : Mixed 45503 45524 := mixed_join (b:=45504) h0_1 h1_3
private theorem h3_4 : Mixed 45524 45533 := g45523
private theorem h4_5 : Mixed 45533 45534 := r45533
private theorem h5_6 : Mixed 45534 45541 := g45533
private theorem h4_6 : Mixed 45533 45541 := mixed_join (b:=45534) h4_5 h5_6
private theorem h3_6 : Mixed 45524 45541 := mixed_join (b:=45533) h3_4 h4_6
private theorem h0_6 : Mixed 45503 45541 := mixed_join (b:=45524) h0_3 h3_6
private theorem h6_7 : Mixed 45541 45542 := r45541
private theorem h7_8 : Mixed 45542 45553 := g45541
private theorem h8_9 : Mixed 45553 45554 := r45553
private theorem h7_9 : Mixed 45542 45554 := mixed_join (b:=45553) h7_8 h8_9
private theorem h6_9 : Mixed 45541 45554 := mixed_join (b:=45542) h6_7 h7_9
private theorem h9_10 : Mixed 45554 45557 := g45553
private theorem h10_11 : Mixed 45557 45558 := r45557
private theorem h11_12 : Mixed 45558 45569 := g45557
private theorem h10_12 : Mixed 45557 45569 := mixed_join (b:=45558) h10_11 h11_12
private theorem h9_12 : Mixed 45554 45569 := mixed_join (b:=45557) h9_10 h10_12
private theorem h6_12 : Mixed 45541 45569 := mixed_join (b:=45554) h6_9 h9_12
private theorem h0_12 : Mixed 45503 45569 := mixed_join (b:=45541) h0_6 h6_12
private theorem h12_13 : Mixed 45569 45570 := r45569
private theorem h13_14 : Mixed 45570 45587 := g45569
private theorem h14_15 : Mixed 45587 45588 := r45587
private theorem h13_15 : Mixed 45570 45588 := mixed_join (b:=45587) h13_14 h14_15
private theorem h12_15 : Mixed 45569 45588 := mixed_join (b:=45570) h12_13 h13_15
private theorem h15_16 : Mixed 45588 45589 := g45587
private theorem h16_17 : Mixed 45589 45590 := r45589
private theorem h17_18 : Mixed 45590 45599 := g45589
private theorem h16_18 : Mixed 45589 45599 := mixed_join (b:=45590) h16_17 h17_18
private theorem h15_18 : Mixed 45588 45599 := mixed_join (b:=45589) h15_16 h16_18
private theorem h12_18 : Mixed 45569 45599 := mixed_join (b:=45588) h12_15 h15_18
private theorem h18_19 : Mixed 45599 45600 := r45599
private theorem h19_20 : Mixed 45600 45613 := g45599
private theorem h20_21 : Mixed 45613 45614 := r45613
private theorem h19_21 : Mixed 45600 45614 := mixed_join (b:=45613) h19_20 h20_21
private theorem h18_21 : Mixed 45599 45614 := mixed_join (b:=45600) h18_19 h19_21
private theorem h21_22 : Mixed 45614 45631 := g45613
private theorem h22_23 : Mixed 45631 45632 := r45631
private theorem h23_24 : Mixed 45632 45641 := g45631
private theorem h22_24 : Mixed 45631 45641 := mixed_join (b:=45632) h22_23 h23_24
private theorem h21_24 : Mixed 45614 45641 := mixed_join (b:=45631) h21_22 h22_24
private theorem h18_24 : Mixed 45599 45641 := mixed_join (b:=45614) h18_21 h21_24
private theorem h12_24 : Mixed 45569 45641 := mixed_join (b:=45599) h12_18 h18_24
private theorem h0_24 : Mixed 45503 45641 := mixed_join (b:=45569) h0_12 h12_24
private theorem h24_25 : Mixed 45641 45642 := r45641
private theorem h25_26 : Mixed 45642 45659 := g45641
private theorem h26_27 : Mixed 45659 45660 := r45659
private theorem h25_27 : Mixed 45642 45660 := mixed_join (b:=45659) h25_26 h26_27
private theorem h24_27 : Mixed 45641 45660 := mixed_join (b:=45642) h24_25 h25_27
private theorem h27_28 : Mixed 45660 45667 := g45659
private theorem h28_29 : Mixed 45667 45668 := r45667
private theorem h29_30 : Mixed 45668 45673 := g45667
private theorem h28_30 : Mixed 45667 45673 := mixed_join (b:=45668) h28_29 h29_30
private theorem h27_30 : Mixed 45660 45673 := mixed_join (b:=45667) h27_28 h28_30
private theorem h24_30 : Mixed 45641 45673 := mixed_join (b:=45660) h24_27 h27_30
private theorem h30_31 : Mixed 45673 45674 := r45673
private theorem h31_32 : Mixed 45674 45677 := g45673
private theorem h32_33 : Mixed 45677 45678 := r45677
private theorem h31_33 : Mixed 45674 45678 := mixed_join (b:=45677) h31_32 h32_33
private theorem h30_33 : Mixed 45673 45678 := mixed_join (b:=45674) h30_31 h31_33
private theorem h33_34 : Mixed 45678 45691 := g45677
private theorem h34_35 : Mixed 45691 45692 := r45691
private theorem h35_36 : Mixed 45692 45697 := g45691
private theorem h34_36 : Mixed 45691 45697 := mixed_join (b:=45692) h34_35 h35_36
private theorem h33_36 : Mixed 45678 45697 := mixed_join (b:=45691) h33_34 h34_36
private theorem h30_36 : Mixed 45673 45697 := mixed_join (b:=45678) h30_33 h33_36
private theorem h24_36 : Mixed 45641 45697 := mixed_join (b:=45673) h24_30 h30_36
private theorem h36_37 : Mixed 45697 45698 := r45697
private theorem h37_38 : Mixed 45698 45707 := g45697
private theorem h38_39 : Mixed 45707 45708 := r45707
private theorem h37_39 : Mixed 45698 45708 := mixed_join (b:=45707) h37_38 h38_39
private theorem h36_39 : Mixed 45697 45708 := mixed_join (b:=45698) h36_37 h37_39
private theorem h39_40 : Mixed 45708 45737 := g45707
private theorem h40_41 : Mixed 45737 45738 := r45737
private theorem h41_42 : Mixed 45738 45751 := g45737
private theorem h40_42 : Mixed 45737 45751 := mixed_join (b:=45738) h40_41 h41_42
private theorem h39_42 : Mixed 45708 45751 := mixed_join (b:=45737) h39_40 h40_42
private theorem h36_42 : Mixed 45697 45751 := mixed_join (b:=45708) h36_39 h39_42
private theorem h42_43 : Mixed 45751 45752 := r45751
private theorem h43_44 : Mixed 45752 45757 := g45751
private theorem h44_45 : Mixed 45757 45758 := r45757
private theorem h43_45 : Mixed 45752 45758 := mixed_join (b:=45757) h43_44 h44_45
private theorem h42_45 : Mixed 45751 45758 := mixed_join (b:=45752) h42_43 h43_45
private theorem h45_46 : Mixed 45758 45763 := g45757
private theorem h46_47 : Mixed 45763 45764 := r45763
private theorem h47_48 : Mixed 45764 45767 := g45763
private theorem h46_48 : Mixed 45763 45767 := mixed_join (b:=45764) h46_47 h47_48
private theorem h45_48 : Mixed 45758 45767 := mixed_join (b:=45763) h45_46 h46_48
private theorem h42_48 : Mixed 45751 45767 := mixed_join (b:=45758) h42_45 h45_48
private theorem h36_48 : Mixed 45697 45767 := mixed_join (b:=45751) h36_42 h42_48
private theorem h24_48 : Mixed 45641 45767 := mixed_join (b:=45697) h24_36 h36_48
private theorem h0_48 : Mixed 45503 45767 := mixed_join (b:=45641) h0_24 h24_48
private theorem h48_49 : Mixed 45767 45768 := r45767
private theorem h49_50 : Mixed 45768 45779 := g45767
private theorem h50_51 : Mixed 45779 45780 := r45779
private theorem h49_51 : Mixed 45768 45780 := mixed_join (b:=45779) h49_50 h50_51
private theorem h48_51 : Mixed 45767 45780 := mixed_join (b:=45768) h48_49 h49_51
private theorem h51_52 : Mixed 45780 45817 := g45779
private theorem h52_53 : Mixed 45817 45818 := r45817
private theorem h53_54 : Mixed 45818 45821 := g45817
private theorem h52_54 : Mixed 45817 45821 := mixed_join (b:=45818) h52_53 h53_54
private theorem h51_54 : Mixed 45780 45821 := mixed_join (b:=45817) h51_52 h52_54
private theorem h48_54 : Mixed 45767 45821 := mixed_join (b:=45780) h48_51 h51_54
private theorem h54_55 : Mixed 45821 45822 := r45821
private theorem h55_56 : Mixed 45822 45823 := g45821
private theorem h56_57 : Mixed 45823 45824 := r45823
private theorem h55_57 : Mixed 45822 45824 := mixed_join (b:=45823) h55_56 h56_57
private theorem h54_57 : Mixed 45821 45824 := mixed_join (b:=45822) h54_55 h55_57
private theorem h57_58 : Mixed 45824 45827 := g45823
private theorem h58_59 : Mixed 45827 45828 := r45827
private theorem h59_60 : Mixed 45828 45833 := g45827
private theorem h58_60 : Mixed 45827 45833 := mixed_join (b:=45828) h58_59 h59_60
private theorem h57_60 : Mixed 45824 45833 := mixed_join (b:=45827) h57_58 h58_60
private theorem h54_60 : Mixed 45821 45833 := mixed_join (b:=45824) h54_57 h57_60
private theorem h48_60 : Mixed 45767 45833 := mixed_join (b:=45821) h48_54 h54_60
private theorem h60_61 : Mixed 45833 45834 := r45833
private theorem h61_62 : Mixed 45834 45841 := g45833
private theorem h62_63 : Mixed 45841 45842 := r45841
private theorem h61_63 : Mixed 45834 45842 := mixed_join (b:=45841) h61_62 h62_63
private theorem h60_63 : Mixed 45833 45842 := mixed_join (b:=45834) h60_61 h61_63
private theorem h63_64 : Mixed 45842 45853 := g45841
private theorem h64_65 : Mixed 45853 45854 := r45853
private theorem h65_66 : Mixed 45854 45863 := g45853
private theorem h64_66 : Mixed 45853 45863 := mixed_join (b:=45854) h64_65 h65_66
private theorem h63_66 : Mixed 45842 45863 := mixed_join (b:=45853) h63_64 h64_66
private theorem h60_66 : Mixed 45833 45863 := mixed_join (b:=45842) h60_63 h63_66
private theorem h66_67 : Mixed 45863 45864 := r45863
private theorem h67_68 : Mixed 45864 45869 := g45863
private theorem h68_69 : Mixed 45869 45870 := r45869
private theorem h67_69 : Mixed 45864 45870 := mixed_join (b:=45869) h67_68 h68_69
private theorem h66_69 : Mixed 45863 45870 := mixed_join (b:=45864) h66_67 h67_69
private theorem h69_70 : Mixed 45870 45887 := g45869
private theorem h70_71 : Mixed 45887 45888 := r45887
private theorem h71_72 : Mixed 45888 45893 := g45887
private theorem h70_72 : Mixed 45887 45893 := mixed_join (b:=45888) h70_71 h71_72
private theorem h69_72 : Mixed 45870 45893 := mixed_join (b:=45887) h69_70 h70_72
private theorem h66_72 : Mixed 45863 45893 := mixed_join (b:=45870) h66_69 h69_72
private theorem h60_72 : Mixed 45833 45893 := mixed_join (b:=45863) h60_66 h66_72
private theorem h48_72 : Mixed 45767 45893 := mixed_join (b:=45833) h48_60 h60_72
private theorem h72_73 : Mixed 45893 45894 := r45893
private theorem h73_74 : Mixed 45894 45943 := g45893
private theorem h74_75 : Mixed 45943 45944 := r45943
private theorem h73_75 : Mixed 45894 45944 := mixed_join (b:=45943) h73_74 h74_75
private theorem h72_75 : Mixed 45893 45944 := mixed_join (b:=45894) h72_73 h73_75
private theorem h75_76 : Mixed 45944 45949 := g45943
private theorem h76_77 : Mixed 45949 45950 := r45949
private theorem h77_78 : Mixed 45950 45953 := g45949
private theorem h76_78 : Mixed 45949 45953 := mixed_join (b:=45950) h76_77 h77_78
private theorem h75_78 : Mixed 45944 45953 := mixed_join (b:=45949) h75_76 h76_78
private theorem h72_78 : Mixed 45893 45953 := mixed_join (b:=45944) h72_75 h75_78
private theorem h78_79 : Mixed 45953 45954 := r45953
private theorem h79_80 : Mixed 45954 45959 := g45953
private theorem h80_81 : Mixed 45959 45960 := r45959
private theorem h79_81 : Mixed 45954 45960 := mixed_join (b:=45959) h79_80 h80_81
private theorem h78_81 : Mixed 45953 45960 := mixed_join (b:=45954) h78_79 h79_81
private theorem h81_82 : Mixed 45960 45971 := g45959
private theorem h82_83 : Mixed 45971 45972 := r45971
private theorem h83_84 : Mixed 45972 45979 := g45971
private theorem h82_84 : Mixed 45971 45979 := mixed_join (b:=45972) h82_83 h83_84
private theorem h81_84 : Mixed 45960 45979 := mixed_join (b:=45971) h81_82 h82_84
private theorem h78_84 : Mixed 45953 45979 := mixed_join (b:=45960) h78_81 h81_84
private theorem h72_84 : Mixed 45893 45979 := mixed_join (b:=45953) h72_78 h78_84
private theorem h84_85 : Mixed 45979 45980 := r45979
private theorem h85_86 : Mixed 45980 45989 := g45979
private theorem h86_87 : Mixed 45989 45990 := r45989
private theorem h85_87 : Mixed 45980 45990 := mixed_join (b:=45989) h85_86 h86_87
private theorem h84_87 : Mixed 45979 45990 := mixed_join (b:=45980) h84_85 h85_87
private theorem h87_88 : Mixed 45990 46021 := g45989
private theorem h88_89 : Mixed 46021 46022 := r46021
private theorem h89_90 : Mixed 46022 46027 := g46021
private theorem h88_90 : Mixed 46021 46027 := mixed_join (b:=46022) h88_89 h89_90
private theorem h87_90 : Mixed 45990 46027 := mixed_join (b:=46021) h87_88 h88_90
private theorem h84_90 : Mixed 45979 46027 := mixed_join (b:=45990) h84_87 h87_90
private theorem h90_91 : Mixed 46027 46028 := r46027
private theorem h91_92 : Mixed 46028 46049 := g46027
private theorem h92_93 : Mixed 46049 46050 := r46049
private theorem h91_93 : Mixed 46028 46050 := mixed_join (b:=46049) h91_92 h92_93
private theorem h90_93 : Mixed 46027 46050 := mixed_join (b:=46028) h90_91 h91_93
private theorem h93_94 : Mixed 46050 46051 := g46049
private theorem h94_95 : Mixed 46051 46052 := r46051
private theorem h95_96 : Mixed 46052 46061 := g46051
private theorem h94_96 : Mixed 46051 46061 := mixed_join (b:=46052) h94_95 h95_96
private theorem h93_96 : Mixed 46050 46061 := mixed_join (b:=46051) h93_94 h94_96
private theorem h90_96 : Mixed 46027 46061 := mixed_join (b:=46050) h90_93 h93_96
private theorem h84_96 : Mixed 45979 46061 := mixed_join (b:=46027) h84_90 h90_96
private theorem h72_96 : Mixed 45893 46061 := mixed_join (b:=45979) h72_84 h84_96
private theorem h48_96 : Mixed 45767 46061 := mixed_join (b:=45893) h48_72 h72_96
private theorem h0_96 : Mixed 45503 46061 := mixed_join (b:=45767) h0_48 h48_96
public theorem rows : Mixed 45503 46061 := h0_96
end ButheNumeric.Rect.RectGroup100
