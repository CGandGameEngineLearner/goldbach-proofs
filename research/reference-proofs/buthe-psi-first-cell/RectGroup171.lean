module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup171
private theorem s82997x0_1 : Sum (candidate 82997) 1 143 (-343) := checked (by decide +kernel)
private theorem p82997x0_1 : Sum (page 82997) 0 32 11084 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82997x1_2 : Sum (page 82997) 32 32 (-9042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82997x2_3 : Sum (page 82997) 64 18 (-2556) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82997x1_3 : Sum (page 82997) 32 50 (-11598) := join (a:=32) (n:=32) (m:=18) (z:=(-9042)) (w:=(-2556)) p82997x1_2 p82997x2_3
private theorem p82997x0_3 : Sum (page 82997) 0 82 (-514) := join (a:=0) (n:=32) (m:=50) (z:=11084) (w:=(-11598)) p82997x0_1 p82997x1_3
private theorem r82997 : Mixed 82997 82998 := rect_one (certify (K:=143) (blocks:=82) (s:=(-343)) (t:=(-514)) (by decide +kernel) s82997x0_1 p82997x0_3 (by decide +kernel))
private theorem g82997 : Mixed 82998 83003 := from_sparse (skip_interval (n:=5) (w:=0x2018200e02) (by decide +kernel))
private theorem s83003x0_1 : Sum (candidate 83003) 1 143 (-359) := checked (by decide +kernel)
private theorem p83003x0_1 : Sum (page 83003) 0 32 11129 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83003x1_2 : Sum (page 83003) 32 32 (-9062) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83003x2_3 : Sum (page 83003) 64 18 (-2565) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83003x1_3 : Sum (page 83003) 32 50 (-11627) := join (a:=32) (n:=32) (m:=18) (z:=(-9062)) (w:=(-2565)) p83003x1_2 p83003x2_3
private theorem p83003x0_3 : Sum (page 83003) 0 82 (-498) := join (a:=0) (n:=32) (m:=50) (z:=11129) (w:=(-11627)) p83003x0_1 p83003x1_3
private theorem r83003 : Mixed 83003 83004 := rect_one (certify (K:=143) (blocks:=82) (s:=(-359)) (t:=(-498)) (by decide +kernel) s83003x0_1 p83003x0_3 (by decide +kernel))
private theorem g83003 : Mixed 83004 83009 := from_sparse (skip_interval (n:=5) (w:=0x40048080a04) (by decide +kernel))
private theorem s83009x0_1 : Sum (candidate 83009) 1 143 (-357) := checked (by decide +kernel)
private theorem p83009x0_1 : Sum (page 83009) 0 32 11085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83009x1_2 : Sum (page 83009) 32 32 (-9031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83009x2_3 : Sum (page 83009) 64 18 (-2554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83009x1_3 : Sum (page 83009) 32 50 (-11585) := join (a:=32) (n:=32) (m:=18) (z:=(-9031)) (w:=(-2554)) p83009x1_2 p83009x2_3
private theorem p83009x0_3 : Sum (page 83009) 0 82 (-500) := join (a:=0) (n:=32) (m:=50) (z:=11085) (w:=(-11585)) p83009x0_1 p83009x1_3
private theorem r83009 : Mixed 83009 83010 := rect_one (certify (K:=143) (blocks:=82) (s:=(-357)) (t:=(-500)) (by decide +kernel) s83009x0_1 p83009x0_3 (by decide +kernel))
private theorem g83009 : Mixed 83010 83023 := from_sparse (skip_interval (n:=13) (w:=0x21e8100602058200a02018102202) (by decide +kernel))
private theorem s83023x0_1 : Sum (candidate 83023) 1 143 (-362) := checked (by decide +kernel)
private theorem p83023x0_1 : Sum (page 83023) 0 32 11102 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83023x1_2 : Sum (page 83023) 32 32 (-9039) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83023x2_3 : Sum (page 83023) 64 18 (-2558) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83023x1_3 : Sum (page 83023) 32 50 (-11597) := join (a:=32) (n:=32) (m:=18) (z:=(-9039)) (w:=(-2558)) p83023x1_2 p83023x2_3
private theorem p83023x0_3 : Sum (page 83023) 0 82 (-495) := join (a:=0) (n:=32) (m:=50) (z:=11102) (w:=(-11597)) p83023x0_1 p83023x1_3
private theorem r83023 : Mixed 83023 83024 := rect_one (certify (K:=143) (blocks:=82) (s:=(-362)) (t:=(-495)) (by decide +kernel) s83023x0_1 p83023x0_3 (by decide +kernel))
private theorem g83023 : Mixed 83024 83047 := from_sparse (skip_interval (n:=23) (w:=0x80a04048080e20058080604028085608018089e0403808a210) (by decide +kernel))
private theorem s83047x0_1 : Sum (candidate 83047) 1 143 (-389) := checked (by decide +kernel)
private theorem p83047x0_1 : Sum (page 83047) 0 32 11114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83047x1_2 : Sum (page 83047) 32 32 (-8995) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83047x2_3 : Sum (page 83047) 64 18 (-2587) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83047x1_3 : Sum (page 83047) 32 50 (-11582) := join (a:=32) (n:=32) (m:=18) (z:=(-8995)) (w:=(-2587)) p83047x1_2 p83047x2_3
private theorem p83047x0_3 : Sum (page 83047) 0 82 (-468) := join (a:=0) (n:=32) (m:=50) (z:=11114) (w:=(-11582)) p83047x0_1 p83047x1_3
private theorem r83047 : Mixed 83047 83048 := rect_one (certify (K:=143) (blocks:=82) (s:=(-389)) (t:=(-468)) (by decide +kernel) s83047x0_1 p83047x0_3 (by decide +kernel))
private theorem g83047 : Mixed 83048 83059 := from_sparse (skip_interval (n:=11) (w:=0x81a10018093a041a8080608) (by decide +kernel))
private theorem s83059x0_1 : Sum (candidate 83059) 1 143 (-391) := checked (by decide +kernel)
private theorem p83059x0_1 : Sum (page 83059) 0 32 11074 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83059x1_2 : Sum (page 83059) 32 32 (-8971) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83059x2_3 : Sum (page 83059) 64 18 (-2569) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83059x1_3 : Sum (page 83059) 32 50 (-11540) := join (a:=32) (n:=32) (m:=18) (z:=(-8971)) (w:=(-2569)) p83059x1_2 p83059x2_3
private theorem p83059x0_3 : Sum (page 83059) 0 82 (-466) := join (a:=0) (n:=32) (m:=50) (z:=11074) (w:=(-11540)) p83059x0_1 p83059x1_3
private theorem r83059 : Mixed 83059 83060 := rect_one (certify (K:=143) (blocks:=82) (s:=(-391)) (t:=(-466)) (by decide +kernel) s83059x0_1 p83059x0_3 (by decide +kernel))
private theorem g83059 : Mixed 83060 83063 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s83063x0_1 : Sum (candidate 83063) 1 143 (-350) := checked (by decide +kernel)
private theorem p83063x0_1 : Sum (page 83063) 0 32 11044 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83063x1_2 : Sum (page 83063) 32 32 (-8981) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83063x2_3 : Sum (page 83063) 64 18 (-2570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83063x1_3 : Sum (page 83063) 32 50 (-11551) := join (a:=32) (n:=32) (m:=18) (z:=(-8981)) (w:=(-2570)) p83063x1_2 p83063x2_3
private theorem p83063x0_3 : Sum (page 83063) 0 82 (-507) := join (a:=0) (n:=32) (m:=50) (z:=11044) (w:=(-11551)) p83063x0_1 p83063x1_3
private theorem r83063 : Mixed 83063 83064 := rect_one (certify (K:=143) (blocks:=82) (s:=(-350)) (t:=(-507)) (by decide +kernel) s83063x0_1 p83063x0_3 (by decide +kernel))
private theorem g83063 : Mixed 83064 83071 := from_sparse (skip_interval (n:=7) (w:=0x80e04018080a08) (by decide +kernel))
private theorem s83071x0_1 : Sum (candidate 83071) 1 143 (-382) := checked (by decide +kernel)
private theorem p83071x0_1 : Sum (page 83071) 0 32 11038 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83071x1_2 : Sum (page 83071) 32 32 (-8946) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83071x2_3 : Sum (page 83071) 64 18 (-2567) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83071x1_3 : Sum (page 83071) 32 50 (-11513) := join (a:=32) (n:=32) (m:=18) (z:=(-8946)) (w:=(-2567)) p83071x1_2 p83071x2_3
private theorem p83071x0_3 : Sum (page 83071) 0 82 (-475) := join (a:=0) (n:=32) (m:=50) (z:=11038) (w:=(-11513)) p83071x0_1 p83071x1_3
private theorem r83071 : Mixed 83071 83072 := rect_one (certify (K:=143) (blocks:=82) (s:=(-382)) (t:=(-475)) (by decide +kernel) s83071x0_1 p83071x0_3 (by decide +kernel))
private theorem g83071 : Mixed 83072 83077 := from_sparse (skip_interval (n:=5) (w:=0x40c8080680) (by decide +kernel))
private theorem s83077x0_1 : Sum (candidate 83077) 1 143 (-383) := checked (by decide +kernel)
private theorem p83077x0_1 : Sum (page 83077) 0 32 11073 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83077x1_2 : Sum (page 83077) 32 32 (-8966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83077x2_3 : Sum (page 83077) 64 18 (-2581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83077x1_3 : Sum (page 83077) 32 50 (-11547) := join (a:=32) (n:=32) (m:=18) (z:=(-8966)) (w:=(-2581)) p83077x1_2 p83077x2_3
private theorem p83077x0_3 : Sum (page 83077) 0 82 (-474) := join (a:=0) (n:=32) (m:=50) (z:=11073) (w:=(-11547)) p83077x0_1 p83077x1_3
private theorem r83077 : Mixed 83077 83078 := rect_one (certify (K:=143) (blocks:=82) (s:=(-383)) (t:=(-474)) (by decide +kernel) s83077x0_1 p83077x0_3 (by decide +kernel))
private theorem g83077 : Mixed 83078 83089 := from_sparse (skip_interval (n:=11) (w:=0x402602018100e027d8203602) (by decide +kernel))
private theorem s83089x0_1 : Sum (candidate 83089) 1 143 (-387) := checked (by decide +kernel)
private theorem p83089x0_1 : Sum (page 83089) 0 32 11082 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83089x1_2 : Sum (page 83089) 32 32 (-8959) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83089x2_3 : Sum (page 83089) 64 18 (-2593) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83089x1_3 : Sum (page 83089) 32 50 (-11552) := join (a:=32) (n:=32) (m:=18) (z:=(-8959)) (w:=(-2593)) p83089x1_2 p83089x2_3
private theorem p83089x0_3 : Sum (page 83089) 0 82 (-470) := join (a:=0) (n:=32) (m:=50) (z:=11082) (w:=(-11552)) p83089x0_1 p83089x1_3
private theorem r83089 : Mixed 83089 83090 := rect_one (certify (K:=143) (blocks:=82) (s:=(-387)) (t:=(-470)) (by decide +kernel) s83089x0_1 p83089x0_3 (by decide +kernel))
private theorem g83089 : Mixed 83090 83093 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s83093x0_1 : Sum (candidate 83093) 1 143 (-386) := checked (by decide +kernel)
private theorem p83093x0_1 : Sum (page 83093) 0 32 11067 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83093x1_2 : Sum (page 83093) 32 32 (-8950) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83093x2_3 : Sum (page 83093) 64 18 (-2588) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83093x1_3 : Sum (page 83093) 32 50 (-11538) := join (a:=32) (n:=32) (m:=18) (z:=(-8950)) (w:=(-2588)) p83093x1_2 p83093x2_3
private theorem p83093x0_3 : Sum (page 83093) 0 82 (-471) := join (a:=0) (n:=32) (m:=50) (z:=11067) (w:=(-11538)) p83093x0_1 p83093x1_3
private theorem r83093 : Mixed 83093 83094 := rect_one (certify (K:=143) (blocks:=82) (s:=(-386)) (t:=(-471)) (by decide +kernel) s83093x0_1 p83093x0_3 (by decide +kernel))
private theorem g83093 : Mixed 83094 83101 := from_sparse (skip_interval (n:=7) (w:=0x102e02048200a02) (by decide +kernel))
private theorem s83101x0_1 : Sum (candidate 83101) 1 143 (-408) := checked (by decide +kernel)
private theorem p83101x0_1 : Sum (page 83101) 0 32 11042 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83101x1_2 : Sum (page 83101) 32 32 (-8920) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83101x2_3 : Sum (page 83101) 64 18 (-2571) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83101x1_3 : Sum (page 83101) 32 50 (-11491) := join (a:=32) (n:=32) (m:=18) (z:=(-8920)) (w:=(-2571)) p83101x1_2 p83101x2_3
private theorem p83101x0_3 : Sum (page 83101) 0 82 (-449) := join (a:=0) (n:=32) (m:=50) (z:=11042) (w:=(-11491)) p83101x0_1 p83101x1_3
private theorem r83101 : Mixed 83101 83102 := rect_one (certify (K:=143) (blocks:=82) (s:=(-408)) (t:=(-449)) (by decide +kernel) s83101x0_1 p83101x0_3 (by decide +kernel))
private theorem g83101 : Mixed 83102 83117 := from_sparse (skip_interval (n:=15) (w:=0x101202088200e02018105202028800602) (by decide +kernel))
private theorem s83117x0_1 : Sum (candidate 83117) 1 143 (-468) := checked (by decide +kernel)
private theorem p83117x0_1 : Sum (page 83117) 0 32 11087 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83117x1_2 : Sum (page 83117) 32 32 (-8909) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83117x2_3 : Sum (page 83117) 64 18 (-2567) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83117x1_3 : Sum (page 83117) 32 50 (-11476) := join (a:=32) (n:=32) (m:=18) (z:=(-8909)) (w:=(-2567)) p83117x1_2 p83117x2_3
private theorem p83117x0_3 : Sum (page 83117) 0 82 (-389) := join (a:=0) (n:=32) (m:=50) (z:=11087) (w:=(-11476)) p83117x0_1 p83117x1_3
private theorem r83117 : Mixed 83117 83118 := rect_one (certify (K:=143) (blocks:=82) (s:=(-468)) (t:=(-389)) (by decide +kernel) s83117x0_1 p83117x0_3 (by decide +kernel))
private theorem g83117 : Mixed 83118 83137 := from_sparse (skip_interval (n:=19) (w:=0x1000a020d810760230820060242810ca02018405602) (by decide +kernel))
private theorem s83137x0_1 : Sum (candidate 83137) 1 143 (-524) := checked (by decide +kernel)
private theorem p83137x0_1 : Sum (page 83137) 0 32 11071 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83137x1_2 : Sum (page 83137) 32 32 (-8844) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83137x2_3 : Sum (page 83137) 64 18 (-2560) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83137x1_3 : Sum (page 83137) 32 50 (-11404) := join (a:=32) (n:=32) (m:=18) (z:=(-8844)) (w:=(-2560)) p83137x1_2 p83137x2_3
private theorem p83137x0_3 : Sum (page 83137) 0 82 (-333) := join (a:=0) (n:=32) (m:=50) (z:=11071) (w:=(-11404)) p83137x0_1 p83137x1_3
private theorem r83137 : Mixed 83137 83138 := rect_one (certify (K:=143) (blocks:=82) (s:=(-524)) (t:=(-333)) (by decide +kernel) s83137x0_1 p83137x0_3 (by decide +kernel))
private theorem g83137 : Mixed 83138 83177 := from_sparse (skip_interval (n:=39) (w:=0x2006020f8101602048800e02028100602068211202018100a02188401202058102202018203a02238100602) (by decide +kernel))
private theorem s83177x0_1 : Sum (candidate 83177) 1 143 (-454) := checked (by decide +kernel)
private theorem p83177x0_1 : Sum (page 83177) 0 32 11073 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83177x1_2 : Sum (page 83177) 32 32 (-8885) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83177x2_3 : Sum (page 83177) 64 18 (-2591) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83177x1_3 : Sum (page 83177) 32 50 (-11476) := join (a:=32) (n:=32) (m:=18) (z:=(-8885)) (w:=(-2591)) p83177x1_2 p83177x2_3
private theorem p83177x0_3 : Sum (page 83177) 0 82 (-403) := join (a:=0) (n:=32) (m:=50) (z:=11073) (w:=(-11476)) p83177x0_1 p83177x1_3
private theorem r83177 : Mixed 83177 83178 := rect_one (certify (K:=143) (blocks:=82) (s:=(-454)) (t:=(-403)) (by decide +kernel) s83177x0_1 p83177x0_3 (by decide +kernel))
private theorem g83177 : Mixed 83178 83203 := from_sparse (skip_interval (n:=25) (w:=0x209c000602878100a02018202e0214810a20202841820201811be02) (by decide +kernel))
private theorem s83203x0_1 : Sum (candidate 83203) 1 143 (-462) := checked (by decide +kernel)
private theorem p83203x0_1 : Sum (page 83203) 0 32 11081 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83203x1_2 : Sum (page 83203) 32 32 (-8876) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83203x2_3 : Sum (page 83203) 64 18 (-2600) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83203x1_3 : Sum (page 83203) 32 50 (-11476) := join (a:=32) (n:=32) (m:=18) (z:=(-8876)) (w:=(-2600)) p83203x1_2 p83203x2_3
private theorem p83203x0_3 : Sum (page 83203) 0 82 (-395) := join (a:=0) (n:=32) (m:=50) (z:=11081) (w:=(-11476)) p83203x0_1 p83203x1_3
private theorem r83203 : Mixed 83203 83204 := rect_one (certify (K:=143) (blocks:=82) (s:=(-462)) (t:=(-395)) (by decide +kernel) s83203x0_1 p83203x0_3 (by decide +kernel))
private theorem g83203 : Mixed 83204 83207 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s83207x0_1 : Sum (candidate 83207) 1 143 (-459) := checked (by decide +kernel)
private theorem p83207x0_1 : Sum (page 83207) 0 32 11076 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83207x1_2 : Sum (page 83207) 32 32 (-8874) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83207x2_3 : Sum (page 83207) 64 18 (-2600) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83207x1_3 : Sum (page 83207) 32 50 (-11474) := join (a:=32) (n:=32) (m:=18) (z:=(-8874)) (w:=(-2600)) p83207x1_2 p83207x2_3
private theorem p83207x0_3 : Sum (page 83207) 0 82 (-398) := join (a:=0) (n:=32) (m:=50) (z:=11076) (w:=(-11474)) p83207x0_1 p83207x1_3
private theorem r83207 : Mixed 83207 83208 := rect_one (certify (K:=143) (blocks:=82) (s:=(-459)) (t:=(-398)) (by decide +kernel) s83207x0_1 p83207x0_3 (by decide +kernel))
private theorem g83207 : Mixed 83208 83219 := from_sparse (skip_interval (n:=11) (w:=0x80610028081a04018080e08) (by decide +kernel))
private theorem s83219x0_1 : Sum (candidate 83219) 1 143 (-467) := checked (by decide +kernel)
private theorem p83219x0_1 : Sum (page 83219) 0 32 11078 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83219x1_2 : Sum (page 83219) 32 32 (-8880) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83219x2_3 : Sum (page 83219) 64 18 (-2588) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83219x1_3 : Sum (page 83219) 32 50 (-11468) := join (a:=32) (n:=32) (m:=18) (z:=(-8880)) (w:=(-2588)) p83219x1_2 p83219x2_3
private theorem p83219x0_3 : Sum (page 83219) 0 82 (-390) := join (a:=0) (n:=32) (m:=50) (z:=11078) (w:=(-11468)) p83219x0_1 p83219x1_3
private theorem r83219 : Mixed 83219 83220 := rect_one (certify (K:=143) (blocks:=82) (s:=(-467)) (t:=(-390)) (by decide +kernel) s83219x0_1 p83219x0_3 (by decide +kernel))
private theorem g83219 : Mixed 83220 83221 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s83221x0_1 : Sum (candidate 83221) 1 143 (-458) := checked (by decide +kernel)
private theorem p83221x0_1 : Sum (page 83221) 0 32 11065 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83221x1_2 : Sum (page 83221) 32 32 (-8883) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83221x2_3 : Sum (page 83221) 64 18 (-2581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83221x1_3 : Sum (page 83221) 32 50 (-11464) := join (a:=32) (n:=32) (m:=18) (z:=(-8883)) (w:=(-2581)) p83221x1_2 p83221x2_3
private theorem p83221x0_3 : Sum (page 83221) 0 82 (-399) := join (a:=0) (n:=32) (m:=50) (z:=11065) (w:=(-11464)) p83221x0_1 p83221x1_3
private theorem r83221 : Mixed 83221 83222 := rect_one (certify (K:=143) (blocks:=82) (s:=(-458)) (t:=(-399)) (by decide +kernel) s83221x0_1 p83221x0_3 (by decide +kernel))
private theorem g83221 : Mixed 83222 83227 := from_sparse (skip_interval (n:=5) (w:=0x20c8201202) (by decide +kernel))
private theorem s83227x0_1 : Sum (candidate 83227) 1 143 (-454) := checked (by decide +kernel)
private theorem p83227x0_1 : Sum (page 83227) 0 32 11041 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83227x1_2 : Sum (page 83227) 32 32 (-8876) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83227x2_3 : Sum (page 83227) 64 18 (-2568) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83227x1_3 : Sum (page 83227) 32 50 (-11444) := join (a:=32) (n:=32) (m:=18) (z:=(-8876)) (w:=(-2568)) p83227x1_2 p83227x2_3
private theorem p83227x0_3 : Sum (page 83227) 0 82 (-403) := join (a:=0) (n:=32) (m:=50) (z:=11041) (w:=(-11444)) p83227x0_1 p83227x1_3
private theorem r83227 : Mixed 83227 83228 := rect_one (certify (K:=143) (blocks:=82) (s:=(-454)) (t:=(-403)) (by decide +kernel) s83227x0_1 p83227x0_3 (by decide +kernel))
private theorem g83227 : Mixed 83228 83231 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s83231x0_1 : Sum (candidate 83231) 1 143 (-439) := checked (by decide +kernel)
private theorem p83231x0_1 : Sum (page 83231) 0 32 11036 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83231x1_2 : Sum (page 83231) 32 32 (-8880) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83231x2_3 : Sum (page 83231) 64 18 (-2574) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83231x1_3 : Sum (page 83231) 32 50 (-11454) := join (a:=32) (n:=32) (m:=18) (z:=(-8880)) (w:=(-2574)) p83231x1_2 p83231x2_3
private theorem p83231x0_3 : Sum (page 83231) 0 82 (-418) := join (a:=0) (n:=32) (m:=50) (z:=11036) (w:=(-11454)) p83231x0_1 p83231x1_3
private theorem r83231 : Mixed 83231 83232 := rect_one (certify (K:=143) (blocks:=82) (s:=(-439)) (t:=(-418)) (by decide +kernel) s83231x0_1 p83231x0_3 (by decide +kernel))
private theorem g83231 : Mixed 83232 83233 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s83233x0_1 : Sum (candidate 83233) 1 143 (-423) := checked (by decide +kernel)
private theorem p83233x0_1 : Sum (page 83233) 0 32 11048 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83233x1_2 : Sum (page 83233) 32 32 (-8905) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83233x2_3 : Sum (page 83233) 64 18 (-2577) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83233x1_3 : Sum (page 83233) 32 50 (-11482) := join (a:=32) (n:=32) (m:=18) (z:=(-8905)) (w:=(-2577)) p83233x1_2 p83233x2_3
private theorem p83233x0_3 : Sum (page 83233) 0 82 (-434) := join (a:=0) (n:=32) (m:=50) (z:=11048) (w:=(-11482)) p83233x0_1 p83233x1_3
private theorem r83233 : Mixed 83233 83234 := rect_one (certify (K:=143) (blocks:=82) (s:=(-423)) (t:=(-434)) (by decide +kernel) s83233x0_1 p83233x0_3 (by decide +kernel))
private theorem g83233 : Mixed 83234 83243 := from_sparse (skip_interval (n:=9) (w:=0x20d8201a02038100602) (by decide +kernel))
private theorem s83243x0_1 : Sum (candidate 83243) 1 143 (-386) := checked (by decide +kernel)
private theorem p83243x0_1 : Sum (page 83243) 0 32 11051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83243x1_2 : Sum (page 83243) 32 32 (-8944) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83243x2_3 : Sum (page 83243) 64 18 (-2578) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83243x1_3 : Sum (page 83243) 32 50 (-11522) := join (a:=32) (n:=32) (m:=18) (z:=(-8944)) (w:=(-2578)) p83243x1_2 p83243x2_3
private theorem p83243x0_3 : Sum (page 83243) 0 82 (-471) := join (a:=0) (n:=32) (m:=50) (z:=11051) (w:=(-11522)) p83243x0_1 p83243x1_3
private theorem r83243 : Mixed 83243 83244 := rect_one (certify (K:=143) (blocks:=82) (s:=(-386)) (t:=(-471)) (by decide +kernel) s83243x0_1 p83243x0_3 (by decide +kernel))
private theorem g83243 : Mixed 83244 83257 := from_sparse (skip_interval (n:=13) (w:=0x8028080604188082210018080a04) (by decide +kernel))
private theorem s83257x0_1 : Sum (candidate 83257) 1 143 (-380) := checked (by decide +kernel)
private theorem p83257x0_1 : Sum (page 83257) 0 32 11046 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83257x1_2 : Sum (page 83257) 32 32 (-8945) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83257x2_3 : Sum (page 83257) 64 18 (-2578) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83257x1_3 : Sum (page 83257) 32 50 (-11523) := join (a:=32) (n:=32) (m:=18) (z:=(-8945)) (w:=(-2578)) p83257x1_2 p83257x2_3
private theorem p83257x0_3 : Sum (page 83257) 0 82 (-477) := join (a:=0) (n:=32) (m:=50) (z:=11046) (w:=(-11523)) p83257x0_1 p83257x1_3
private theorem r83257 : Mixed 83257 83258 := rect_one (certify (K:=143) (blocks:=82) (s:=(-380)) (t:=(-477)) (by decide +kernel) s83257x0_1 p83257x0_3 (by decide +kernel))
private theorem g83257 : Mixed 83258 83267 := from_sparse (skip_interval (n:=9) (w:=0x2019006a02458101202) (by decide +kernel))
private theorem s83267x0_1 : Sum (candidate 83267) 1 143 (-372) := checked (by decide +kernel)
private theorem p83267x0_1 : Sum (page 83267) 0 32 11034 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83267x1_2 : Sum (page 83267) 32 32 (-8961) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83267x2_3 : Sum (page 83267) 64 18 (-2558) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83267x1_3 : Sum (page 83267) 32 50 (-11519) := join (a:=32) (n:=32) (m:=18) (z:=(-8961)) (w:=(-2558)) p83267x1_2 p83267x2_3
private theorem p83267x0_3 : Sum (page 83267) 0 82 (-485) := join (a:=0) (n:=32) (m:=50) (z:=11034) (w:=(-11519)) p83267x0_1 p83267x1_3
private theorem r83267 : Mixed 83267 83268 := rect_one (certify (K:=143) (blocks:=82) (s:=(-372)) (t:=(-485)) (by decide +kernel) s83267x0_1 p83267x0_3 (by decide +kernel))
private theorem g83267 : Mixed 83268 83269 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s83269x0_1 : Sum (candidate 83269) 1 143 (-357) := checked (by decide +kernel)
private theorem p83269x0_1 : Sum (page 83269) 0 32 11018 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83269x1_2 : Sum (page 83269) 32 32 (-8961) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83269x2_3 : Sum (page 83269) 64 18 (-2557) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83269x1_3 : Sum (page 83269) 32 50 (-11518) := join (a:=32) (n:=32) (m:=18) (z:=(-8961)) (w:=(-2557)) p83269x1_2 p83269x2_3
private theorem p83269x0_3 : Sum (page 83269) 0 82 (-500) := join (a:=0) (n:=32) (m:=50) (z:=11018) (w:=(-11518)) p83269x0_1 p83269x1_3
private theorem r83269 : Mixed 83269 83270 := rect_one (certify (K:=143) (blocks:=82) (s:=(-357)) (t:=(-500)) (by decide +kernel) s83269x0_1 p83269x0_3 (by decide +kernel))
private theorem g83269 : Mixed 83270 83273 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s83273x0_1 : Sum (candidate 83273) 1 143 (-368) := checked (by decide +kernel)
private theorem p83273x0_1 : Sum (page 83273) 0 32 11047 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83273x1_2 : Sum (page 83273) 32 32 (-8977) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83273x2_3 : Sum (page 83273) 64 18 (-2559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83273x1_3 : Sum (page 83273) 32 50 (-11536) := join (a:=32) (n:=32) (m:=18) (z:=(-8977)) (w:=(-2559)) p83273x1_2 p83273x2_3
private theorem p83273x0_3 : Sum (page 83273) 0 82 (-489) := join (a:=0) (n:=32) (m:=50) (z:=11047) (w:=(-11536)) p83273x0_1 p83273x1_3
private theorem r83273 : Mixed 83273 83274 := rect_one (certify (K:=143) (blocks:=82) (s:=(-368)) (t:=(-489)) (by decide +kernel) s83273x0_1 p83273x0_3 (by decide +kernel))
private theorem g83273 : Mixed 83274 83299 := from_sparse (skip_interval (n:=25) (w:=0x20f8803602038101a02018204a02028100602058400e02048103202) (by decide +kernel))
private theorem s83299x0_1 : Sum (candidate 83299) 1 142 (-419) := checked (by decide +kernel)
private theorem p83299x0_1 : Sum (page 83299) 0 32 11029 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83299x1_2 : Sum (page 83299) 32 32 (-8909) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83299x2_3 : Sum (page 83299) 64 18 (-2552) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83299x1_3 : Sum (page 83299) 32 50 (-11461) := join (a:=32) (n:=32) (m:=18) (z:=(-8909)) (w:=(-2552)) p83299x1_2 p83299x2_3
private theorem p83299x0_3 : Sum (page 83299) 0 82 (-432) := join (a:=0) (n:=32) (m:=50) (z:=11029) (w:=(-11461)) p83299x0_1 p83299x1_3
private theorem r83299 : Mixed 83299 83300 := rect_one (certify (K:=142) (blocks:=82) (s:=(-419)) (t:=(-432)) (by decide +kernel) s83299x0_1 p83299x0_3 (by decide +kernel))
private theorem g83299 : Mixed 83300 83311 := from_sparse (skip_interval (n:=11) (w:=0x9c604018080a08058080604) (by decide +kernel))
private theorem s83311x0_1 : Sum (candidate 83311) 1 142 (-410) := checked (by decide +kernel)
private theorem p83311x0_1 : Sum (page 83311) 0 32 11056 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83311x1_2 : Sum (page 83311) 32 32 (-8905) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83311x2_3 : Sum (page 83311) 64 18 (-2592) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83311x1_3 : Sum (page 83311) 32 50 (-11497) := join (a:=32) (n:=32) (m:=18) (z:=(-8905)) (w:=(-2592)) p83311x1_2 p83311x2_3
private theorem p83311x0_3 : Sum (page 83311) 0 82 (-441) := join (a:=0) (n:=32) (m:=50) (z:=11056) (w:=(-11497)) p83311x0_1 p83311x1_3
private theorem r83311 : Mixed 83311 83312 := rect_one (certify (K:=142) (blocks:=82) (s:=(-410)) (t:=(-441)) (by decide +kernel) s83311x0_1 p83311x0_3 (by decide +kernel))
private theorem g83311 : Mixed 83312 83339 := from_sparse (skip_interval (n:=27) (w:=0x80608028094e04048082e80338080604308080e08018095204028081210) (by decide +kernel))
private theorem s83339x0_1 : Sum (candidate 83339) 1 142 (-432) := checked (by decide +kernel)
private theorem p83339x0_1 : Sum (page 83339) 0 32 11027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83339x1_2 : Sum (page 83339) 32 32 (-8858) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83339x2_3 : Sum (page 83339) 64 18 (-2588) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83339x1_3 : Sum (page 83339) 32 50 (-11446) := join (a:=32) (n:=32) (m:=18) (z:=(-8858)) (w:=(-2588)) p83339x1_2 p83339x2_3
private theorem p83339x0_3 : Sum (page 83339) 0 82 (-419) := join (a:=0) (n:=32) (m:=50) (z:=11027) (w:=(-11446)) p83339x0_1 p83339x1_3
private theorem r83339 : Mixed 83339 83340 := rect_one (certify (K:=142) (blocks:=82) (s:=(-432)) (t:=(-419)) (by decide +kernel) s83339x0_1 p83339x0_3 (by decide +kernel))
private theorem g83339 : Mixed 83340 83341 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s83341x0_1 : Sum (candidate 83341) 1 142 (-435) := checked (by decide +kernel)
private theorem p83341x0_1 : Sum (page 83341) 0 32 11027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83341x1_2 : Sum (page 83341) 32 32 (-8846) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83341x2_3 : Sum (page 83341) 64 18 (-2597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83341x1_3 : Sum (page 83341) 32 50 (-11443) := join (a:=32) (n:=32) (m:=18) (z:=(-8846)) (w:=(-2597)) p83341x1_2 p83341x2_3
private theorem p83341x0_3 : Sum (page 83341) 0 82 (-416) := join (a:=0) (n:=32) (m:=50) (z:=11027) (w:=(-11443)) p83341x0_1 p83341x1_3
private theorem r83341 : Mixed 83341 83342 := rect_one (certify (K:=142) (blocks:=82) (s:=(-435)) (t:=(-416)) (by decide +kernel) s83341x0_1 p83341x0_3 (by decide +kernel))
private theorem g83341 : Mixed 83342 83357 := from_sparse (skip_interval (n:=15) (w:=0x100602098202202798101602028400602) (by decide +kernel))
private theorem s83357x0_1 : Sum (candidate 83357) 1 142 (-450) := checked (by decide +kernel)
private theorem p83357x0_1 : Sum (page 83357) 0 32 11050 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83357x1_2 : Sum (page 83357) 32 32 (-8850) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83357x2_3 : Sum (page 83357) 64 18 (-2601) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83357x1_3 : Sum (page 83357) 32 50 (-11451) := join (a:=32) (n:=32) (m:=18) (z:=(-8850)) (w:=(-2601)) p83357x1_2 p83357x2_3
private theorem p83357x0_3 : Sum (page 83357) 0 82 (-401) := join (a:=0) (n:=32) (m:=50) (z:=11050) (w:=(-11451)) p83357x0_1 p83357x1_3
private theorem r83357 : Mixed 83357 83358 := rect_one (certify (K:=142) (blocks:=82) (s:=(-450)) (t:=(-401)) (by decide +kernel) s83357x0_1 p83357x0_3 (by decide +kernel))
private theorem g83357 : Mixed 83358 83383 := from_sparse (skip_interval (n:=25) (w:=0x263810060203840fa02018120e023c8201202028100e02018803e02) (by decide +kernel))
private theorem s83383x0_1 : Sum (candidate 83383) 1 142 (-438) := checked (by decide +kernel)
private theorem p83383x0_1 : Sum (page 83383) 0 32 11037 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83383x1_2 : Sum (page 83383) 32 32 (-8857) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83383x2_3 : Sum (page 83383) 64 18 (-2593) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83383x1_3 : Sum (page 83383) 32 50 (-11450) := join (a:=32) (n:=32) (m:=18) (z:=(-8857)) (w:=(-2593)) p83383x1_2 p83383x2_3
private theorem p83383x0_3 : Sum (page 83383) 0 82 (-413) := join (a:=0) (n:=32) (m:=50) (z:=11037) (w:=(-11450)) p83383x0_1 p83383x1_3
private theorem r83383 : Mixed 83383 83384 := rect_one (certify (K:=142) (blocks:=82) (s:=(-438)) (t:=(-413)) (by decide +kernel) s83383x0_1 p83383x0_3 (by decide +kernel))
private theorem g83383 : Mixed 83384 83389 := from_sparse (skip_interval (n:=5) (w:=0x41e8081208) (by decide +kernel))
private theorem s83389x0_1 : Sum (candidate 83389) 1 142 (-448) := checked (by decide +kernel)
private theorem p83389x0_1 : Sum (page 83389) 0 32 11035 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83389x1_2 : Sum (page 83389) 32 32 (-8846) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83389x2_3 : Sum (page 83389) 64 18 (-2592) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83389x1_3 : Sum (page 83389) 32 50 (-11438) := join (a:=32) (n:=32) (m:=18) (z:=(-8846)) (w:=(-2592)) p83389x1_2 p83389x2_3
private theorem p83389x0_3 : Sum (page 83389) 0 82 (-403) := join (a:=0) (n:=32) (m:=50) (z:=11035) (w:=(-11438)) p83389x0_1 p83389x1_3
private theorem r83389 : Mixed 83389 83390 := rect_one (certify (K:=142) (blocks:=82) (s:=(-448)) (t:=(-403)) (by decide +kernel) s83389x0_1 p83389x0_3 (by decide +kernel))
private theorem g83389 : Mixed 83390 83399 := from_sparse (skip_interval (n:=9) (w:=0x2018100a022c9000602) (by decide +kernel))
private theorem s83399x0_1 : Sum (candidate 83399) 1 142 (-429) := checked (by decide +kernel)
private theorem p83399x0_1 : Sum (page 83399) 0 32 11005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83399x1_2 : Sum (page 83399) 32 32 (-8857) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83399x2_3 : Sum (page 83399) 64 18 (-2570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83399x1_3 : Sum (page 83399) 32 50 (-11427) := join (a:=32) (n:=32) (m:=18) (z:=(-8857)) (w:=(-2570)) p83399x1_2 p83399x2_3
private theorem p83399x0_3 : Sum (page 83399) 0 82 (-422) := join (a:=0) (n:=32) (m:=50) (z:=11005) (w:=(-11427)) p83399x0_1 p83399x1_3
private theorem r83399 : Mixed 83399 83400 := rect_one (certify (K:=142) (blocks:=82) (s:=(-429)) (t:=(-422)) (by decide +kernel) s83399x0_1 p83399x0_3 (by decide +kernel))
private theorem g83399 : Mixed 83400 83401 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s83401x0_1 : Sum (candidate 83401) 1 142 (-436) := checked (by decide +kernel)
private theorem p83401x0_1 : Sum (page 83401) 0 32 11010 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83401x1_2 : Sum (page 83401) 32 32 (-8844) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83401x2_3 : Sum (page 83401) 64 18 (-2581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83401x1_3 : Sum (page 83401) 32 50 (-11425) := join (a:=32) (n:=32) (m:=18) (z:=(-8844)) (w:=(-2581)) p83401x1_2 p83401x2_3
private theorem p83401x0_3 : Sum (page 83401) 0 82 (-415) := join (a:=0) (n:=32) (m:=50) (z:=11010) (w:=(-11425)) p83401x0_1 p83401x1_3
private theorem r83401 : Mixed 83401 83402 := rect_one (certify (K:=142) (blocks:=82) (s:=(-436)) (t:=(-415)) (by decide +kernel) s83401x0_1 p83401x0_3 (by decide +kernel))
private theorem g83401 : Mixed 83402 83407 := from_sparse (skip_interval (n:=5) (w:=0x2028103602) (by decide +kernel))
private theorem s83407x0_1 : Sum (candidate 83407) 1 142 (-429) := checked (by decide +kernel)
private theorem p83407x0_1 : Sum (page 83407) 0 32 11027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83407x1_2 : Sum (page 83407) 32 32 (-8887) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83407x2_3 : Sum (page 83407) 64 18 (-2562) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83407x1_3 : Sum (page 83407) 32 50 (-11449) := join (a:=32) (n:=32) (m:=18) (z:=(-8887)) (w:=(-2562)) p83407x1_2 p83407x2_3
private theorem p83407x0_3 : Sum (page 83407) 0 82 (-422) := join (a:=0) (n:=32) (m:=50) (z:=11027) (w:=(-11449)) p83407x0_1 p83407x1_3
private theorem r83407 : Mixed 83407 83408 := rect_one (certify (K:=142) (blocks:=82) (s:=(-429)) (t:=(-422)) (by decide +kernel) s83407x0_1 p83407x0_3 (by decide +kernel))
private theorem g83407 : Mixed 83408 83417 := from_sparse (skip_interval (n:=9) (w:=0x8018081604778080610) (by decide +kernel))
private theorem s83417x0_1 : Sum (candidate 83417) 1 142 (-426) := checked (by decide +kernel)
private theorem p83417x0_1 : Sum (page 83417) 0 32 11060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83417x1_2 : Sum (page 83417) 32 32 (-8908) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83417x2_3 : Sum (page 83417) 64 18 (-2577) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83417x1_3 : Sum (page 83417) 32 50 (-11485) := join (a:=32) (n:=32) (m:=18) (z:=(-8908)) (w:=(-2577)) p83417x1_2 p83417x2_3
private theorem p83417x0_3 : Sum (page 83417) 0 82 (-425) := join (a:=0) (n:=32) (m:=50) (z:=11060) (w:=(-11485)) p83417x0_1 p83417x1_3
private theorem r83417 : Mixed 83417 83418 := rect_one (certify (K:=142) (blocks:=82) (s:=(-426)) (t:=(-425)) (by decide +kernel) s83417x0_1 p83417x0_3 (by decide +kernel))
private theorem g83417 : Mixed 83418 83423 := from_sparse (skip_interval (n:=5) (w:=0x2048100e02) (by decide +kernel))
private theorem s83423x0_1 : Sum (candidate 83423) 1 142 (-435) := checked (by decide +kernel)
private theorem p83423x0_1 : Sum (page 83423) 0 32 11066 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83423x1_2 : Sum (page 83423) 32 32 (-8903) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83423x2_3 : Sum (page 83423) 64 18 (-2579) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83423x1_3 : Sum (page 83423) 32 50 (-11482) := join (a:=32) (n:=32) (m:=18) (z:=(-8903)) (w:=(-2579)) p83423x1_2 p83423x2_3
private theorem p83423x0_3 : Sum (page 83423) 0 82 (-416) := join (a:=0) (n:=32) (m:=50) (z:=11066) (w:=(-11482)) p83423x0_1 p83423x1_3
private theorem r83423 : Mixed 83423 83424 := rect_one (certify (K:=142) (blocks:=82) (s:=(-435)) (t:=(-416)) (by decide +kernel) s83423x0_1 p83423x0_3 (by decide +kernel))
private theorem g83423 : Mixed 83424 83431 := from_sparse (skip_interval (n:=7) (w:=0x82604018083220) (by decide +kernel))
private theorem s83431x0_1 : Sum (candidate 83431) 1 142 (-438) := checked (by decide +kernel)
private theorem p83431x0_1 : Sum (page 83431) 0 32 11076 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83431x1_2 : Sum (page 83431) 32 32 (-8915) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83431x2_3 : Sum (page 83431) 64 18 (-2574) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83431x1_3 : Sum (page 83431) 32 50 (-11489) := join (a:=32) (n:=32) (m:=18) (z:=(-8915)) (w:=(-2574)) p83431x1_2 p83431x2_3
private theorem p83431x0_3 : Sum (page 83431) 0 82 (-413) := join (a:=0) (n:=32) (m:=50) (z:=11076) (w:=(-11489)) p83431x0_1 p83431x1_3
private theorem r83431 : Mixed 83431 83432 := rect_one (certify (K:=142) (blocks:=82) (s:=(-438)) (t:=(-413)) (by decide +kernel) s83431x0_1 p83431x0_3 (by decide +kernel))
private theorem g83431 : Mixed 83432 83437 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s83437x0_1 : Sum (candidate 83437) 1 142 (-442) := checked (by decide +kernel)
private theorem p83437x0_1 : Sum (page 83437) 0 32 11071 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83437x1_2 : Sum (page 83437) 32 32 (-8893) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83437x2_3 : Sum (page 83437) 64 18 (-2587) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83437x1_3 : Sum (page 83437) 32 50 (-11480) := join (a:=32) (n:=32) (m:=18) (z:=(-8893)) (w:=(-2587)) p83437x1_2 p83437x2_3
private theorem p83437x0_3 : Sum (page 83437) 0 82 (-409) := join (a:=0) (n:=32) (m:=50) (z:=11071) (w:=(-11480)) p83437x0_1 p83437x1_3
private theorem r83437 : Mixed 83437 83438 := rect_one (certify (K:=142) (blocks:=82) (s:=(-442)) (t:=(-409)) (by decide +kernel) s83437x0_1 p83437x0_3 (by decide +kernel))
private theorem g83437 : Mixed 83438 83443 := from_sparse (skip_interval (n:=5) (w:=0x25a8401202) (by decide +kernel))
private theorem s83443x0_1 : Sum (candidate 83443) 1 142 (-439) := checked (by decide +kernel)
private theorem p83443x0_1 : Sum (page 83443) 0 32 11067 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83443x1_2 : Sum (page 83443) 32 32 (-8903) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83443x2_3 : Sum (page 83443) 64 18 (-2576) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83443x1_3 : Sum (page 83443) 32 50 (-11479) := join (a:=32) (n:=32) (m:=18) (z:=(-8903)) (w:=(-2576)) p83443x1_2 p83443x2_3
private theorem p83443x0_3 : Sum (page 83443) 0 82 (-412) := join (a:=0) (n:=32) (m:=50) (z:=11067) (w:=(-11479)) p83443x0_1 p83443x1_3
private theorem r83443 : Mixed 83443 83444 := rect_one (certify (K:=142) (blocks:=82) (s:=(-439)) (t:=(-412)) (by decide +kernel) s83443x0_1 p83443x0_3 (by decide +kernel))
private theorem g83443 : Mixed 83444 83449 := from_sparse (skip_interval (n:=5) (w:=0x8188080604) (by decide +kernel))
private theorem s83449x0_1 : Sum (candidate 83449) 1 142 (-424) := checked (by decide +kernel)
private theorem p83449x0_1 : Sum (page 83449) 0 32 11038 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83449x1_2 : Sum (page 83449) 32 32 (-8874) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83449x2_3 : Sum (page 83449) 64 18 (-2591) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83449x1_3 : Sum (page 83449) 32 50 (-11465) := join (a:=32) (n:=32) (m:=18) (z:=(-8874)) (w:=(-2591)) p83449x1_2 p83449x2_3
private theorem p83449x0_3 : Sum (page 83449) 0 82 (-427) := join (a:=0) (n:=32) (m:=50) (z:=11038) (w:=(-11465)) p83449x0_1 p83449x1_3
private theorem r83449 : Mixed 83449 83450 := rect_one (certify (K:=142) (blocks:=82) (s:=(-424)) (t:=(-427)) (by decide +kernel) s83449x0_1 p83449x0_3 (by decide +kernel))
private theorem g83449 : Mixed 83450 83459 := from_sparse (skip_interval (n:=9) (w:=0x20da8c0a02088100602) (by decide +kernel))
private theorem s83459x0_1 : Sum (candidate 83459) 1 142 (-404) := checked (by decide +kernel)
private theorem p83459x0_1 : Sum (page 83459) 0 32 10991 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83459x1_2 : Sum (page 83459) 32 32 (-8852) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83459x2_3 : Sum (page 83459) 64 18 (-2586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83459x1_3 : Sum (page 83459) 32 50 (-11438) := join (a:=32) (n:=32) (m:=18) (z:=(-8852)) (w:=(-2586)) p83459x1_2 p83459x2_3
private theorem p83459x0_3 : Sum (page 83459) 0 82 (-447) := join (a:=0) (n:=32) (m:=50) (z:=10991) (w:=(-11438)) p83459x0_1 p83459x1_3
private theorem r83459 : Mixed 83459 83460 := rect_one (certify (K:=142) (blocks:=82) (s:=(-404)) (t:=(-447)) (by decide +kernel) s83459x0_1 p83459x0_3 (by decide +kernel))
private theorem g83459 : Mixed 83460 83471 := from_sparse (skip_interval (n:=11) (w:=0x80604098080a08018080e04) (by decide +kernel))
private theorem s83471x0_1 : Sum (candidate 83471) 1 142 (-377) := checked (by decide +kernel)
private theorem p83471x0_1 : Sum (page 83471) 0 32 11012 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83471x1_2 : Sum (page 83471) 32 32 (-8914) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83471x2_3 : Sum (page 83471) 64 18 (-2572) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83471x1_3 : Sum (page 83471) 32 50 (-11486) := join (a:=32) (n:=32) (m:=18) (z:=(-8914)) (w:=(-2572)) p83471x1_2 p83471x2_3
private theorem p83471x0_3 : Sum (page 83471) 0 82 (-474) := join (a:=0) (n:=32) (m:=50) (z:=11012) (w:=(-11486)) p83471x0_1 p83471x1_3
private theorem r83471 : Mixed 83471 83472 := rect_one (certify (K:=142) (blocks:=82) (s:=(-377)) (t:=(-474)) (by decide +kernel) s83471x0_1 p83471x0_3 (by decide +kernel))
private theorem g83471 : Mixed 83472 83477 := from_sparse (skip_interval (n:=5) (w:=0x4048081a10) (by decide +kernel))
private theorem s83477x0_1 : Sum (candidate 83477) 1 142 (-367) := checked (by decide +kernel)
private theorem p83477x0_1 : Sum (page 83477) 0 32 10985 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83477x1_2 : Sum (page 83477) 32 32 (-8900) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83477x2_3 : Sum (page 83477) 64 18 (-2569) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83477x1_3 : Sum (page 83477) 32 50 (-11469) := join (a:=32) (n:=32) (m:=18) (z:=(-8900)) (w:=(-2569)) p83477x1_2 p83477x2_3
private theorem p83477x0_3 : Sum (page 83477) 0 82 (-484) := join (a:=0) (n:=32) (m:=50) (z:=10985) (w:=(-11469)) p83477x0_1 p83477x1_3
private theorem r83477 : Mixed 83477 83478 := rect_one (certify (K:=142) (blocks:=82) (s:=(-367)) (t:=(-484)) (by decide +kernel) s83477x0_1 p83477x0_3 (by decide +kernel))
private theorem g83477 : Mixed 83478 83497 := from_sparse (skip_interval (n:=19) (w:=0x200a02048103a02038800602028103e02018201602) (by decide +kernel))
private theorem s83497x0_1 : Sum (candidate 83497) 1 142 (-367) := checked (by decide +kernel)
private theorem p83497x0_1 : Sum (page 83497) 0 32 11035 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83497x1_2 : Sum (page 83497) 32 32 (-8962) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83497x2_3 : Sum (page 83497) 64 18 (-2557) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83497x1_3 : Sum (page 83497) 32 50 (-11519) := join (a:=32) (n:=32) (m:=18) (z:=(-8962)) (w:=(-2557)) p83497x1_2 p83497x2_3
private theorem p83497x0_3 : Sum (page 83497) 0 82 (-484) := join (a:=0) (n:=32) (m:=50) (z:=11035) (w:=(-11519)) p83497x0_1 p83497x1_3
private theorem r83497 : Mixed 83497 83498 := rect_one (certify (K:=142) (blocks:=82) (s:=(-367)) (t:=(-484)) (by decide +kernel) s83497x0_1 p83497x0_3 (by decide +kernel))
private theorem g83497 : Mixed 83498 83521 := from_sparse (skip_interval (n:=23) (w:=0x1005e02018100a020b820a2021e810e202018400e02058100602) (by decide +kernel))
private theorem s83521x0_1 : Sum (candidate 83521) 1 142 (-345) := checked (by decide +kernel)
private theorem p83521x0_1 : Sum (page 83521) 0 32 10981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83521x1_2 : Sum (page 83521) 32 32 (-8964) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83521x2_3 : Sum (page 83521) 64 18 (-2523) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p83521x1_3 : Sum (page 83521) 32 50 (-11487) := join (a:=32) (n:=32) (m:=18) (z:=(-8964)) (w:=(-2523)) p83521x1_2 p83521x2_3
private theorem p83521x0_3 : Sum (page 83521) 0 82 (-506) := join (a:=0) (n:=32) (m:=50) (z:=10981) (w:=(-11487)) p83521x0_1 p83521x1_3
private theorem r83521 : Mixed 83521 83522 := rect_one (certify (K:=142) (blocks:=82) (s:=(-345)) (t:=(-506)) (by decide +kernel) s83521x0_1 p83521x0_3 (by decide +kernel))
private theorem g83521 : Mixed 83522 83537 := from_sparse (skip_interval (n:=15) (w:=0x400602338100e0204820ca020c8100602) (by decide +kernel))
private theorem h0_1 : Mixed 82997 82998 := r82997
private theorem h1_2 : Mixed 82998 83003 := g82997
private theorem h2_3 : Mixed 83003 83004 := r83003
private theorem h1_3 : Mixed 82998 83004 := mixed_join (b:=83003) h1_2 h2_3
private theorem h0_3 : Mixed 82997 83004 := mixed_join (b:=82998) h0_1 h1_3
private theorem h3_4 : Mixed 83004 83009 := g83003
private theorem h4_5 : Mixed 83009 83010 := r83009
private theorem h5_6 : Mixed 83010 83023 := g83009
private theorem h4_6 : Mixed 83009 83023 := mixed_join (b:=83010) h4_5 h5_6
private theorem h3_6 : Mixed 83004 83023 := mixed_join (b:=83009) h3_4 h4_6
private theorem h0_6 : Mixed 82997 83023 := mixed_join (b:=83004) h0_3 h3_6
private theorem h6_7 : Mixed 83023 83024 := r83023
private theorem h7_8 : Mixed 83024 83047 := g83023
private theorem h8_9 : Mixed 83047 83048 := r83047
private theorem h7_9 : Mixed 83024 83048 := mixed_join (b:=83047) h7_8 h8_9
private theorem h6_9 : Mixed 83023 83048 := mixed_join (b:=83024) h6_7 h7_9
private theorem h9_10 : Mixed 83048 83059 := g83047
private theorem h10_11 : Mixed 83059 83060 := r83059
private theorem h11_12 : Mixed 83060 83063 := g83059
private theorem h10_12 : Mixed 83059 83063 := mixed_join (b:=83060) h10_11 h11_12
private theorem h9_12 : Mixed 83048 83063 := mixed_join (b:=83059) h9_10 h10_12
private theorem h6_12 : Mixed 83023 83063 := mixed_join (b:=83048) h6_9 h9_12
private theorem h0_12 : Mixed 82997 83063 := mixed_join (b:=83023) h0_6 h6_12
private theorem h12_13 : Mixed 83063 83064 := r83063
private theorem h13_14 : Mixed 83064 83071 := g83063
private theorem h14_15 : Mixed 83071 83072 := r83071
private theorem h13_15 : Mixed 83064 83072 := mixed_join (b:=83071) h13_14 h14_15
private theorem h12_15 : Mixed 83063 83072 := mixed_join (b:=83064) h12_13 h13_15
private theorem h15_16 : Mixed 83072 83077 := g83071
private theorem h16_17 : Mixed 83077 83078 := r83077
private theorem h17_18 : Mixed 83078 83089 := g83077
private theorem h16_18 : Mixed 83077 83089 := mixed_join (b:=83078) h16_17 h17_18
private theorem h15_18 : Mixed 83072 83089 := mixed_join (b:=83077) h15_16 h16_18
private theorem h12_18 : Mixed 83063 83089 := mixed_join (b:=83072) h12_15 h15_18
private theorem h18_19 : Mixed 83089 83090 := r83089
private theorem h19_20 : Mixed 83090 83093 := g83089
private theorem h20_21 : Mixed 83093 83094 := r83093
private theorem h19_21 : Mixed 83090 83094 := mixed_join (b:=83093) h19_20 h20_21
private theorem h18_21 : Mixed 83089 83094 := mixed_join (b:=83090) h18_19 h19_21
private theorem h21_22 : Mixed 83094 83101 := g83093
private theorem h22_23 : Mixed 83101 83102 := r83101
private theorem h23_24 : Mixed 83102 83117 := g83101
private theorem h22_24 : Mixed 83101 83117 := mixed_join (b:=83102) h22_23 h23_24
private theorem h21_24 : Mixed 83094 83117 := mixed_join (b:=83101) h21_22 h22_24
private theorem h18_24 : Mixed 83089 83117 := mixed_join (b:=83094) h18_21 h21_24
private theorem h12_24 : Mixed 83063 83117 := mixed_join (b:=83089) h12_18 h18_24
private theorem h0_24 : Mixed 82997 83117 := mixed_join (b:=83063) h0_12 h12_24
private theorem h24_25 : Mixed 83117 83118 := r83117
private theorem h25_26 : Mixed 83118 83137 := g83117
private theorem h26_27 : Mixed 83137 83138 := r83137
private theorem h25_27 : Mixed 83118 83138 := mixed_join (b:=83137) h25_26 h26_27
private theorem h24_27 : Mixed 83117 83138 := mixed_join (b:=83118) h24_25 h25_27
private theorem h27_28 : Mixed 83138 83177 := g83137
private theorem h28_29 : Mixed 83177 83178 := r83177
private theorem h29_30 : Mixed 83178 83203 := g83177
private theorem h28_30 : Mixed 83177 83203 := mixed_join (b:=83178) h28_29 h29_30
private theorem h27_30 : Mixed 83138 83203 := mixed_join (b:=83177) h27_28 h28_30
private theorem h24_30 : Mixed 83117 83203 := mixed_join (b:=83138) h24_27 h27_30
private theorem h30_31 : Mixed 83203 83204 := r83203
private theorem h31_32 : Mixed 83204 83207 := g83203
private theorem h32_33 : Mixed 83207 83208 := r83207
private theorem h31_33 : Mixed 83204 83208 := mixed_join (b:=83207) h31_32 h32_33
private theorem h30_33 : Mixed 83203 83208 := mixed_join (b:=83204) h30_31 h31_33
private theorem h33_34 : Mixed 83208 83219 := g83207
private theorem h34_35 : Mixed 83219 83220 := r83219
private theorem h35_36 : Mixed 83220 83221 := g83219
private theorem h34_36 : Mixed 83219 83221 := mixed_join (b:=83220) h34_35 h35_36
private theorem h33_36 : Mixed 83208 83221 := mixed_join (b:=83219) h33_34 h34_36
private theorem h30_36 : Mixed 83203 83221 := mixed_join (b:=83208) h30_33 h33_36
private theorem h24_36 : Mixed 83117 83221 := mixed_join (b:=83203) h24_30 h30_36
private theorem h36_37 : Mixed 83221 83222 := r83221
private theorem h37_38 : Mixed 83222 83227 := g83221
private theorem h38_39 : Mixed 83227 83228 := r83227
private theorem h37_39 : Mixed 83222 83228 := mixed_join (b:=83227) h37_38 h38_39
private theorem h36_39 : Mixed 83221 83228 := mixed_join (b:=83222) h36_37 h37_39
private theorem h39_40 : Mixed 83228 83231 := g83227
private theorem h40_41 : Mixed 83231 83232 := r83231
private theorem h41_42 : Mixed 83232 83233 := g83231
private theorem h40_42 : Mixed 83231 83233 := mixed_join (b:=83232) h40_41 h41_42
private theorem h39_42 : Mixed 83228 83233 := mixed_join (b:=83231) h39_40 h40_42
private theorem h36_42 : Mixed 83221 83233 := mixed_join (b:=83228) h36_39 h39_42
private theorem h42_43 : Mixed 83233 83234 := r83233
private theorem h43_44 : Mixed 83234 83243 := g83233
private theorem h44_45 : Mixed 83243 83244 := r83243
private theorem h43_45 : Mixed 83234 83244 := mixed_join (b:=83243) h43_44 h44_45
private theorem h42_45 : Mixed 83233 83244 := mixed_join (b:=83234) h42_43 h43_45
private theorem h45_46 : Mixed 83244 83257 := g83243
private theorem h46_47 : Mixed 83257 83258 := r83257
private theorem h47_48 : Mixed 83258 83267 := g83257
private theorem h46_48 : Mixed 83257 83267 := mixed_join (b:=83258) h46_47 h47_48
private theorem h45_48 : Mixed 83244 83267 := mixed_join (b:=83257) h45_46 h46_48
private theorem h42_48 : Mixed 83233 83267 := mixed_join (b:=83244) h42_45 h45_48
private theorem h36_48 : Mixed 83221 83267 := mixed_join (b:=83233) h36_42 h42_48
private theorem h24_48 : Mixed 83117 83267 := mixed_join (b:=83221) h24_36 h36_48
private theorem h0_48 : Mixed 82997 83267 := mixed_join (b:=83117) h0_24 h24_48
private theorem h48_49 : Mixed 83267 83268 := r83267
private theorem h49_50 : Mixed 83268 83269 := g83267
private theorem h50_51 : Mixed 83269 83270 := r83269
private theorem h49_51 : Mixed 83268 83270 := mixed_join (b:=83269) h49_50 h50_51
private theorem h48_51 : Mixed 83267 83270 := mixed_join (b:=83268) h48_49 h49_51
private theorem h51_52 : Mixed 83270 83273 := g83269
private theorem h52_53 : Mixed 83273 83274 := r83273
private theorem h53_54 : Mixed 83274 83299 := g83273
private theorem h52_54 : Mixed 83273 83299 := mixed_join (b:=83274) h52_53 h53_54
private theorem h51_54 : Mixed 83270 83299 := mixed_join (b:=83273) h51_52 h52_54
private theorem h48_54 : Mixed 83267 83299 := mixed_join (b:=83270) h48_51 h51_54
private theorem h54_55 : Mixed 83299 83300 := r83299
private theorem h55_56 : Mixed 83300 83311 := g83299
private theorem h56_57 : Mixed 83311 83312 := r83311
private theorem h55_57 : Mixed 83300 83312 := mixed_join (b:=83311) h55_56 h56_57
private theorem h54_57 : Mixed 83299 83312 := mixed_join (b:=83300) h54_55 h55_57
private theorem h57_58 : Mixed 83312 83339 := g83311
private theorem h58_59 : Mixed 83339 83340 := r83339
private theorem h59_60 : Mixed 83340 83341 := g83339
private theorem h58_60 : Mixed 83339 83341 := mixed_join (b:=83340) h58_59 h59_60
private theorem h57_60 : Mixed 83312 83341 := mixed_join (b:=83339) h57_58 h58_60
private theorem h54_60 : Mixed 83299 83341 := mixed_join (b:=83312) h54_57 h57_60
private theorem h48_60 : Mixed 83267 83341 := mixed_join (b:=83299) h48_54 h54_60
private theorem h60_61 : Mixed 83341 83342 := r83341
private theorem h61_62 : Mixed 83342 83357 := g83341
private theorem h62_63 : Mixed 83357 83358 := r83357
private theorem h61_63 : Mixed 83342 83358 := mixed_join (b:=83357) h61_62 h62_63
private theorem h60_63 : Mixed 83341 83358 := mixed_join (b:=83342) h60_61 h61_63
private theorem h63_64 : Mixed 83358 83383 := g83357
private theorem h64_65 : Mixed 83383 83384 := r83383
private theorem h65_66 : Mixed 83384 83389 := g83383
private theorem h64_66 : Mixed 83383 83389 := mixed_join (b:=83384) h64_65 h65_66
private theorem h63_66 : Mixed 83358 83389 := mixed_join (b:=83383) h63_64 h64_66
private theorem h60_66 : Mixed 83341 83389 := mixed_join (b:=83358) h60_63 h63_66
private theorem h66_67 : Mixed 83389 83390 := r83389
private theorem h67_68 : Mixed 83390 83399 := g83389
private theorem h68_69 : Mixed 83399 83400 := r83399
private theorem h67_69 : Mixed 83390 83400 := mixed_join (b:=83399) h67_68 h68_69
private theorem h66_69 : Mixed 83389 83400 := mixed_join (b:=83390) h66_67 h67_69
private theorem h69_70 : Mixed 83400 83401 := g83399
private theorem h70_71 : Mixed 83401 83402 := r83401
private theorem h71_72 : Mixed 83402 83407 := g83401
private theorem h70_72 : Mixed 83401 83407 := mixed_join (b:=83402) h70_71 h71_72
private theorem h69_72 : Mixed 83400 83407 := mixed_join (b:=83401) h69_70 h70_72
private theorem h66_72 : Mixed 83389 83407 := mixed_join (b:=83400) h66_69 h69_72
private theorem h60_72 : Mixed 83341 83407 := mixed_join (b:=83389) h60_66 h66_72
private theorem h48_72 : Mixed 83267 83407 := mixed_join (b:=83341) h48_60 h60_72
private theorem h72_73 : Mixed 83407 83408 := r83407
private theorem h73_74 : Mixed 83408 83417 := g83407
private theorem h74_75 : Mixed 83417 83418 := r83417
private theorem h73_75 : Mixed 83408 83418 := mixed_join (b:=83417) h73_74 h74_75
private theorem h72_75 : Mixed 83407 83418 := mixed_join (b:=83408) h72_73 h73_75
private theorem h75_76 : Mixed 83418 83423 := g83417
private theorem h76_77 : Mixed 83423 83424 := r83423
private theorem h77_78 : Mixed 83424 83431 := g83423
private theorem h76_78 : Mixed 83423 83431 := mixed_join (b:=83424) h76_77 h77_78
private theorem h75_78 : Mixed 83418 83431 := mixed_join (b:=83423) h75_76 h76_78
private theorem h72_78 : Mixed 83407 83431 := mixed_join (b:=83418) h72_75 h75_78
private theorem h78_79 : Mixed 83431 83432 := r83431
private theorem h79_80 : Mixed 83432 83437 := g83431
private theorem h80_81 : Mixed 83437 83438 := r83437
private theorem h79_81 : Mixed 83432 83438 := mixed_join (b:=83437) h79_80 h80_81
private theorem h78_81 : Mixed 83431 83438 := mixed_join (b:=83432) h78_79 h79_81
private theorem h81_82 : Mixed 83438 83443 := g83437
private theorem h82_83 : Mixed 83443 83444 := r83443
private theorem h83_84 : Mixed 83444 83449 := g83443
private theorem h82_84 : Mixed 83443 83449 := mixed_join (b:=83444) h82_83 h83_84
private theorem h81_84 : Mixed 83438 83449 := mixed_join (b:=83443) h81_82 h82_84
private theorem h78_84 : Mixed 83431 83449 := mixed_join (b:=83438) h78_81 h81_84
private theorem h72_84 : Mixed 83407 83449 := mixed_join (b:=83431) h72_78 h78_84
private theorem h84_85 : Mixed 83449 83450 := r83449
private theorem h85_86 : Mixed 83450 83459 := g83449
private theorem h86_87 : Mixed 83459 83460 := r83459
private theorem h85_87 : Mixed 83450 83460 := mixed_join (b:=83459) h85_86 h86_87
private theorem h84_87 : Mixed 83449 83460 := mixed_join (b:=83450) h84_85 h85_87
private theorem h87_88 : Mixed 83460 83471 := g83459
private theorem h88_89 : Mixed 83471 83472 := r83471
private theorem h89_90 : Mixed 83472 83477 := g83471
private theorem h88_90 : Mixed 83471 83477 := mixed_join (b:=83472) h88_89 h89_90
private theorem h87_90 : Mixed 83460 83477 := mixed_join (b:=83471) h87_88 h88_90
private theorem h84_90 : Mixed 83449 83477 := mixed_join (b:=83460) h84_87 h87_90
private theorem h90_91 : Mixed 83477 83478 := r83477
private theorem h91_92 : Mixed 83478 83497 := g83477
private theorem h92_93 : Mixed 83497 83498 := r83497
private theorem h91_93 : Mixed 83478 83498 := mixed_join (b:=83497) h91_92 h92_93
private theorem h90_93 : Mixed 83477 83498 := mixed_join (b:=83478) h90_91 h91_93
private theorem h93_94 : Mixed 83498 83521 := g83497
private theorem h94_95 : Mixed 83521 83522 := r83521
private theorem h95_96 : Mixed 83522 83537 := g83521
private theorem h94_96 : Mixed 83521 83537 := mixed_join (b:=83522) h94_95 h95_96
private theorem h93_96 : Mixed 83498 83537 := mixed_join (b:=83521) h93_94 h94_96
private theorem h90_96 : Mixed 83477 83537 := mixed_join (b:=83498) h90_93 h93_96
private theorem h84_96 : Mixed 83449 83537 := mixed_join (b:=83477) h84_90 h90_96
private theorem h72_96 : Mixed 83407 83537 := mixed_join (b:=83449) h72_84 h84_96
private theorem h48_96 : Mixed 83267 83537 := mixed_join (b:=83407) h48_72 h72_96
private theorem h0_96 : Mixed 82997 83537 := mixed_join (b:=83267) h0_48 h48_96
public theorem rows : Mixed 82997 83537 := h0_96
end ButheNumeric.Rect.RectGroup171
