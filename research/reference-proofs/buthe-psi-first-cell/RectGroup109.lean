module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup109
private theorem s50131x0_1 : Sum (candidate 50131) 1 185 495 := checked (by decide +kernel)
private theorem p50131x0_1 : Sum (page 50131) 0 32 18419 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50131x1_2 : Sum (page 50131) 32 32 (-14831) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50131x0_2 : Sum (page 50131) 0 64 3588 := join (a:=0) (n:=32) (m:=32) (z:=18419) (w:=(-14831)) p50131x0_1 p50131x1_2
private theorem p50131x2_3 : Sum (page 50131) 64 32 (-18897) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50131x3_4 : Sum (page 50131) 96 9 13705 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50131x2_4 : Sum (page 50131) 64 41 (-5192) := join (a:=64) (n:=32) (m:=9) (z:=(-18897)) (w:=13705) p50131x2_3 p50131x3_4
private theorem p50131x0_4 : Sum (page 50131) 0 105 (-1604) := join (a:=0) (n:=64) (m:=41) (z:=3588) (w:=(-5192)) p50131x0_2 p50131x2_4
private theorem r50131 : Mixed 50131 50132 := rect_one (certify (K:=185) (blocks:=105) (s:=495) (t:=(-1604)) (by decide +kernel) s50131x0_1 p50131x0_4 (by decide +kernel))
private theorem g50131 : Mixed 50132 50147 := from_sparse (skip_interval (n:=15) (w:=0x80620148080e04288096a08028080604) (by decide +kernel))
private theorem s50147x0_1 : Sum (candidate 50147) 1 185 506 := checked (by decide +kernel)
private theorem p50147x0_1 : Sum (page 50147) 0 32 18383 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50147x1_2 : Sum (page 50147) 32 32 (-14772) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50147x0_2 : Sum (page 50147) 0 64 3611 := join (a:=0) (n:=32) (m:=32) (z:=18383) (w:=(-14772)) p50147x0_1 p50147x1_2
private theorem p50147x2_3 : Sum (page 50147) 64 32 (-18917) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50147x3_4 : Sum (page 50147) 96 9 13691 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50147x2_4 : Sum (page 50147) 64 41 (-5226) := join (a:=64) (n:=32) (m:=9) (z:=(-18917)) (w:=13691) p50147x2_3 p50147x3_4
private theorem p50147x0_4 : Sum (page 50147) 0 105 (-1615) := join (a:=0) (n:=64) (m:=41) (z:=3611) (w:=(-5226)) p50147x0_2 p50147x2_4
private theorem r50147 : Mixed 50147 50148 := rect_one (certify (K:=185) (blocks:=105) (s:=506) (t:=(-1615)) (by decide +kernel) s50147x0_1 p50147x0_4 (by decide +kernel))
private theorem g50147 : Mixed 50148 50153 := from_sparse (skip_interval (n:=5) (w:=0x8018081604) (by decide +kernel))
private theorem s50153x0_1 : Sum (candidate 50153) 1 185 458 := checked (by decide +kernel)
private theorem p50153x0_1 : Sum (page 50153) 0 32 18373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50153x1_2 : Sum (page 50153) 32 32 (-14718) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50153x0_2 : Sum (page 50153) 0 64 3655 := join (a:=0) (n:=32) (m:=32) (z:=18373) (w:=(-14718)) p50153x0_1 p50153x1_2
private theorem p50153x2_3 : Sum (page 50153) 64 32 (-18907) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50153x3_4 : Sum (page 50153) 96 9 13685 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50153x2_4 : Sum (page 50153) 64 41 (-5222) := join (a:=64) (n:=32) (m:=9) (z:=(-18907)) (w:=13685) p50153x2_3 p50153x3_4
private theorem p50153x0_4 : Sum (page 50153) 0 105 (-1567) := join (a:=0) (n:=64) (m:=41) (z:=3655) (w:=(-5222)) p50153x0_2 p50153x2_4
private theorem r50153 : Mixed 50153 50154 := rect_one (certify (K:=185) (blocks:=105) (s:=458) (t:=(-1567)) (by decide +kernel) s50153x0_1 p50153x0_4 (by decide +kernel))
private theorem g50153 : Mixed 50154 50159 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s50159x0_1 : Sum (candidate 50159) 1 185 502 := checked (by decide +kernel)
private theorem p50159x0_1 : Sum (page 50159) 0 32 18322 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50159x1_2 : Sum (page 50159) 32 32 (-14756) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50159x0_2 : Sum (page 50159) 0 64 3566 := join (a:=0) (n:=32) (m:=32) (z:=18322) (w:=(-14756)) p50159x0_1 p50159x1_2
private theorem p50159x2_3 : Sum (page 50159) 64 32 (-18878) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50159x3_4 : Sum (page 50159) 96 9 13701 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50159x2_4 : Sum (page 50159) 64 41 (-5177) := join (a:=64) (n:=32) (m:=9) (z:=(-18878)) (w:=13701) p50159x2_3 p50159x3_4
private theorem p50159x0_4 : Sum (page 50159) 0 105 (-1611) := join (a:=0) (n:=64) (m:=41) (z:=3566) (w:=(-5177)) p50159x0_2 p50159x2_4
private theorem r50159 : Mixed 50159 50160 := rect_one (certify (K:=185) (blocks:=105) (s:=502) (t:=(-1611)) (by decide +kernel) s50159x0_1 p50159x0_4 (by decide +kernel))
private theorem g50159 : Mixed 50160 50177 := from_sparse (skip_interval (n:=17) (w:=0x31048090604058080608068080a0401808ce10) (by decide +kernel))
private theorem s50177x0_1 : Sum (candidate 50177) 1 185 452 := checked (by decide +kernel)
private theorem p50177x0_1 : Sum (page 50177) 0 32 18340 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50177x1_2 : Sum (page 50177) 32 32 (-14729) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50177x0_2 : Sum (page 50177) 0 64 3611 := join (a:=0) (n:=32) (m:=32) (z:=18340) (w:=(-14729)) p50177x0_1 p50177x1_2
private theorem p50177x2_3 : Sum (page 50177) 64 32 (-18856) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50177x3_4 : Sum (page 50177) 96 9 13684 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50177x2_4 : Sum (page 50177) 64 41 (-5172) := join (a:=64) (n:=32) (m:=9) (z:=(-18856)) (w:=13684) p50177x2_3 p50177x3_4
private theorem p50177x0_4 : Sum (page 50177) 0 105 (-1561) := join (a:=0) (n:=64) (m:=41) (z:=3611) (w:=(-5172)) p50177x0_2 p50177x2_4
private theorem r50177 : Mixed 50177 50178 := rect_one (certify (K:=185) (blocks:=105) (s:=452) (t:=(-1561)) (by decide +kernel) s50177x0_1 p50177x0_4 (by decide +kernel))
private theorem g50177 : Mixed 50178 50207 := from_sparse (skip_interval (n:=29) (w:=0x2018107a02088200602038100a020d8406a020f8100602028200e02018111602) (by decide +kernel))
private theorem s50207x0_1 : Sum (candidate 50207) 1 185 577 := checked (by decide +kernel)
private theorem p50207x0_1 : Sum (page 50207) 0 32 18343 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50207x1_2 : Sum (page 50207) 32 32 (-14868) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50207x0_2 : Sum (page 50207) 0 64 3475 := join (a:=0) (n:=32) (m:=32) (z:=18343) (w:=(-14868)) p50207x0_1 p50207x1_2
private theorem p50207x2_3 : Sum (page 50207) 64 32 (-18846) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50207x3_4 : Sum (page 50207) 96 9 13685 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50207x2_4 : Sum (page 50207) 64 41 (-5161) := join (a:=64) (n:=32) (m:=9) (z:=(-18846)) (w:=13685) p50207x2_3 p50207x3_4
private theorem p50207x0_4 : Sum (page 50207) 0 105 (-1686) := join (a:=0) (n:=64) (m:=41) (z:=3475) (w:=(-5161)) p50207x0_2 p50207x2_4
private theorem r50207 : Mixed 50207 50208 := rect_one (certify (K:=185) (blocks:=105) (s:=577) (t:=(-1686)) (by decide +kernel) s50207x0_1 p50207x0_4 (by decide +kernel))
private theorem g50207 : Mixed 50208 50221 := from_sparse (skip_interval (n:=13) (w:=0x4068080608028092a04048082e20) (by decide +kernel))
private theorem s50221x0_1 : Sum (candidate 50221) 1 185 557 := checked (by decide +kernel)
private theorem p50221x0_1 : Sum (page 50221) 0 32 18307 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50221x1_2 : Sum (page 50221) 32 32 (-14767) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50221x0_2 : Sum (page 50221) 0 64 3540 := join (a:=0) (n:=32) (m:=32) (z:=18307) (w:=(-14767)) p50221x0_1 p50221x1_2
private theorem p50221x2_3 : Sum (page 50221) 64 32 (-18862) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50221x3_4 : Sum (page 50221) 96 9 13656 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50221x2_4 : Sum (page 50221) 64 41 (-5206) := join (a:=64) (n:=32) (m:=9) (z:=(-18862)) (w:=13656) p50221x2_3 p50221x3_4
private theorem p50221x0_4 : Sum (page 50221) 0 105 (-1666) := join (a:=0) (n:=64) (m:=41) (z:=3540) (w:=(-5206)) p50221x0_2 p50221x2_4
private theorem r50221 : Mixed 50221 50222 := rect_one (certify (K:=185) (blocks:=105) (s:=557) (t:=(-1666)) (by decide +kernel) s50221x0_1 p50221x0_4 (by decide +kernel))
private theorem g50221 : Mixed 50222 50227 := from_sparse (skip_interval (n:=5) (w:=0x20c8400602) (by decide +kernel))
private theorem s50227x0_1 : Sum (candidate 50227) 1 185 499 := checked (by decide +kernel)
private theorem p50227x0_1 : Sum (page 50227) 0 32 18334 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50227x1_2 : Sum (page 50227) 32 32 (-14778) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50227x0_2 : Sum (page 50227) 0 64 3556 := join (a:=0) (n:=32) (m:=32) (z:=18334) (w:=(-14778)) p50227x0_1 p50227x1_2
private theorem p50227x2_3 : Sum (page 50227) 64 32 (-18837) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50227x3_4 : Sum (page 50227) 96 9 13673 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50227x2_4 : Sum (page 50227) 64 41 (-5164) := join (a:=64) (n:=32) (m:=9) (z:=(-18837)) (w:=13673) p50227x2_3 p50227x3_4
private theorem p50227x0_4 : Sum (page 50227) 0 105 (-1608) := join (a:=0) (n:=64) (m:=41) (z:=3556) (w:=(-5164)) p50227x0_2 p50227x2_4
private theorem r50227 : Mixed 50227 50228 := rect_one (certify (K:=185) (blocks:=105) (s:=499) (t:=(-1608)) (by decide +kernel) s50227x0_1 p50227x0_4 (by decide +kernel))
private theorem g50227 : Mixed 50228 50231 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s50231x0_1 : Sum (candidate 50231) 1 185 502 := checked (by decide +kernel)
private theorem p50231x0_1 : Sum (page 50231) 0 32 18345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50231x1_2 : Sum (page 50231) 32 32 (-14796) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50231x0_2 : Sum (page 50231) 0 64 3549 := join (a:=0) (n:=32) (m:=32) (z:=18345) (w:=(-14796)) p50231x0_1 p50231x1_2
private theorem p50231x2_3 : Sum (page 50231) 64 32 (-18829) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50231x3_4 : Sum (page 50231) 96 9 13669 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50231x2_4 : Sum (page 50231) 64 41 (-5160) := join (a:=64) (n:=32) (m:=9) (z:=(-18829)) (w:=13669) p50231x2_3 p50231x3_4
private theorem p50231x0_4 : Sum (page 50231) 0 105 (-1611) := join (a:=0) (n:=64) (m:=41) (z:=3549) (w:=(-5160)) p50231x0_2 p50231x2_4
private theorem r50231 : Mixed 50231 50232 := rect_one (certify (K:=185) (blocks:=105) (s:=502) (t:=(-1611)) (by decide +kernel) s50231x0_1 p50231x0_4 (by decide +kernel))
private theorem g50231 : Mixed 50232 50261 := from_sparse (skip_interval (n:=29) (w:=0x4018083a100280806040f808da080d8080a04178080640038081604018097e08) (by decide +kernel))
private theorem s50261x0_1 : Sum (candidate 50261) 1 185 451 := checked (by decide +kernel)
private theorem p50261x0_1 : Sum (page 50261) 0 32 18289 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50261x1_2 : Sum (page 50261) 32 32 (-14752) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50261x0_2 : Sum (page 50261) 0 64 3537 := join (a:=0) (n:=32) (m:=32) (z:=18289) (w:=(-14752)) p50261x0_1 p50261x1_2
private theorem p50261x2_3 : Sum (page 50261) 64 32 (-18785) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50261x3_4 : Sum (page 50261) 96 9 13688 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50261x2_4 : Sum (page 50261) 64 41 (-5097) := join (a:=64) (n:=32) (m:=9) (z:=(-18785)) (w:=13688) p50261x2_3 p50261x3_4
private theorem p50261x0_4 : Sum (page 50261) 0 105 (-1560) := join (a:=0) (n:=64) (m:=41) (z:=3537) (w:=(-5097)) p50261x0_2 p50261x2_4
private theorem r50261 : Mixed 50261 50262 := rect_one (certify (K:=185) (blocks:=105) (s:=451) (t:=(-1560)) (by decide +kernel) s50261x0_1 p50261x0_4 (by decide +kernel))
private theorem g50261 : Mixed 50262 50263 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s50263x0_1 : Sum (candidate 50263) 1 185 449 := checked (by decide +kernel)
private theorem p50263x0_1 : Sum (page 50263) 0 32 18308 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50263x1_2 : Sum (page 50263) 32 32 (-14752) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50263x0_2 : Sum (page 50263) 0 64 3556 := join (a:=0) (n:=32) (m:=32) (z:=18308) (w:=(-14752)) p50263x0_1 p50263x1_2
private theorem p50263x2_3 : Sum (page 50263) 64 32 (-18806) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50263x3_4 : Sum (page 50263) 96 9 13692 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50263x2_4 : Sum (page 50263) 64 41 (-5114) := join (a:=64) (n:=32) (m:=9) (z:=(-18806)) (w:=13692) p50263x2_3 p50263x3_4
private theorem p50263x0_4 : Sum (page 50263) 0 105 (-1558) := join (a:=0) (n:=64) (m:=41) (z:=3556) (w:=(-5114)) p50263x0_2 p50263x2_4
private theorem r50263 : Mixed 50263 50264 := rect_one (certify (K:=185) (blocks:=105) (s:=449) (t:=(-1558)) (by decide +kernel) s50263x0_1 p50263x0_4 (by decide +kernel))
private theorem g50263 : Mixed 50264 50273 := from_sparse (skip_interval (n:=9) (w:=0x20018082204038081208) (by decide +kernel))
private theorem s50273x0_1 : Sum (candidate 50273) 1 185 386 := checked (by decide +kernel)
private theorem p50273x0_1 : Sum (page 50273) 0 32 18339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50273x1_2 : Sum (page 50273) 32 32 (-14768) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50273x0_2 : Sum (page 50273) 0 64 3571 := join (a:=0) (n:=32) (m:=32) (z:=18339) (w:=(-14768)) p50273x0_1 p50273x1_2
private theorem p50273x2_3 : Sum (page 50273) 64 32 (-18798) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50273x3_4 : Sum (page 50273) 96 9 13732 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50273x2_4 : Sum (page 50273) 64 41 (-5066) := join (a:=64) (n:=32) (m:=9) (z:=(-18798)) (w:=13732) p50273x2_3 p50273x3_4
private theorem p50273x0_4 : Sum (page 50273) 0 105 (-1495) := join (a:=0) (n:=64) (m:=41) (z:=3571) (w:=(-5066)) p50273x0_2 p50273x2_4
private theorem r50273 : Mixed 50273 50274 := rect_one (certify (K:=185) (blocks:=105) (s:=386) (t:=(-1495)) (by decide +kernel) s50273x0_1 p50273x0_4 (by decide +kernel))
private theorem g50273 : Mixed 50274 50287 := from_sparse (skip_interval (n:=13) (w:=0x2028101202038211202018103202) (by decide +kernel))
private theorem s50287x0_1 : Sum (candidate 50287) 1 184 374 := checked (by decide +kernel)
private theorem p50287x0_1 : Sum (page 50287) 0 32 18337 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50287x1_2 : Sum (page 50287) 32 32 (-14734) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50287x0_2 : Sum (page 50287) 0 64 3603 := join (a:=0) (n:=32) (m:=32) (z:=18337) (w:=(-14734)) p50287x0_1 p50287x1_2
private theorem p50287x2_3 : Sum (page 50287) 64 32 (-18783) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50287x3_4 : Sum (page 50287) 96 9 13703 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50287x2_4 : Sum (page 50287) 64 41 (-5080) := join (a:=64) (n:=32) (m:=9) (z:=(-18783)) (w:=13703) p50287x2_3 p50287x3_4
private theorem p50287x0_4 : Sum (page 50287) 0 105 (-1477) := join (a:=0) (n:=64) (m:=41) (z:=3603) (w:=(-5080)) p50287x0_2 p50287x2_4
private theorem r50287 : Mixed 50287 50288 := rect_one (certify (K:=184) (blocks:=105) (s:=374) (t:=(-1477)) (by decide +kernel) s50287x0_1 p50287x0_4 (by decide +kernel))
private theorem g50287 : Mixed 50288 50291 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s50291x0_1 : Sum (candidate 50291) 1 184 377 := checked (by decide +kernel)
private theorem p50291x0_1 : Sum (page 50291) 0 32 18342 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50291x1_2 : Sum (page 50291) 32 32 (-14746) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50291x0_2 : Sum (page 50291) 0 64 3596 := join (a:=0) (n:=32) (m:=32) (z:=18342) (w:=(-14746)) p50291x0_1 p50291x1_2
private theorem p50291x2_3 : Sum (page 50291) 64 32 (-18791) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50291x3_4 : Sum (page 50291) 96 9 13715 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50291x2_4 : Sum (page 50291) 64 41 (-5076) := join (a:=64) (n:=32) (m:=9) (z:=(-18791)) (w:=13715) p50291x2_3 p50291x3_4
private theorem p50291x0_4 : Sum (page 50291) 0 105 (-1480) := join (a:=0) (n:=64) (m:=41) (z:=3596) (w:=(-5076)) p50291x0_2 p50291x2_4
private theorem r50291 : Mixed 50291 50292 := rect_one (certify (K:=184) (blocks:=105) (s:=377) (t:=(-1480)) (by decide +kernel) s50291x0_1 p50291x0_4 (by decide +kernel))
private theorem g50291 : Mixed 50292 50311 := from_sparse (skip_interval (n:=19) (w:=0x80e04018080a80058082e04598081a08018082604) (by decide +kernel))
private theorem s50311x0_1 : Sum (candidate 50311) 1 184 427 := checked (by decide +kernel)
private theorem p50311x0_1 : Sum (page 50311) 0 32 18295 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50311x1_2 : Sum (page 50311) 32 32 (-14721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50311x0_2 : Sum (page 50311) 0 64 3574 := join (a:=0) (n:=32) (m:=32) (z:=18295) (w:=(-14721)) p50311x0_1 p50311x1_2
private theorem p50311x2_3 : Sum (page 50311) 64 32 (-18804) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50311x3_4 : Sum (page 50311) 96 9 13700 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50311x2_4 : Sum (page 50311) 64 41 (-5104) := join (a:=64) (n:=32) (m:=9) (z:=(-18804)) (w:=13700) p50311x2_3 p50311x3_4
private theorem p50311x0_4 : Sum (page 50311) 0 105 (-1530) := join (a:=0) (n:=64) (m:=41) (z:=3574) (w:=(-5104)) p50311x0_2 p50311x2_4
private theorem r50311 : Mixed 50311 50312 := rect_one (certify (K:=184) (blocks:=105) (s:=427) (t:=(-1530)) (by decide +kernel) s50311x0_1 p50311x0_4 (by decide +kernel))
private theorem g50311 : Mixed 50312 50321 := from_sparse (skip_interval (n:=9) (w:=0x10048088604028080608) (by decide +kernel))
private theorem s50321x0_1 : Sum (candidate 50321) 1 184 511 := checked (by decide +kernel)
private theorem p50321x0_1 : Sum (page 50321) 0 32 18265 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50321x1_2 : Sum (page 50321) 32 32 (-14727) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50321x0_2 : Sum (page 50321) 0 64 3538 := join (a:=0) (n:=32) (m:=32) (z:=18265) (w:=(-14727)) p50321x0_1 p50321x1_2
private theorem p50321x2_3 : Sum (page 50321) 64 32 (-18842) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50321x3_4 : Sum (page 50321) 96 9 13690 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50321x2_4 : Sum (page 50321) 64 41 (-5152) := join (a:=64) (n:=32) (m:=9) (z:=(-18842)) (w:=13690) p50321x2_3 p50321x3_4
private theorem p50321x0_4 : Sum (page 50321) 0 105 (-1614) := join (a:=0) (n:=64) (m:=41) (z:=3538) (w:=(-5152)) p50321x0_2 p50321x2_4
private theorem r50321 : Mixed 50321 50322 := rect_one (certify (K:=184) (blocks:=105) (s:=511) (t:=(-1614)) (by decide +kernel) s50321x0_1 p50321x0_4 (by decide +kernel))
private theorem g50321 : Mixed 50322 50329 := from_sparse (skip_interval (n:=7) (w:=0x207602018106202) (by decide +kernel))
private theorem s50329x0_1 : Sum (candidate 50329) 1 184 473 := checked (by decide +kernel)
private theorem p50329x0_1 : Sum (page 50329) 0 32 18271 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50329x1_2 : Sum (page 50329) 32 32 (-14708) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50329x0_2 : Sum (page 50329) 0 64 3563 := join (a:=0) (n:=32) (m:=32) (z:=18271) (w:=(-14708)) p50329x0_1 p50329x1_2
private theorem p50329x2_3 : Sum (page 50329) 64 32 (-18823) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50329x3_4 : Sum (page 50329) 96 9 13684 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50329x2_4 : Sum (page 50329) 64 41 (-5139) := join (a:=64) (n:=32) (m:=9) (z:=(-18823)) (w:=13684) p50329x2_3 p50329x3_4
private theorem p50329x0_4 : Sum (page 50329) 0 105 (-1576) := join (a:=0) (n:=64) (m:=41) (z:=3563) (w:=(-5139)) p50329x0_2 p50329x2_4
private theorem r50329 : Mixed 50329 50330 := rect_one (certify (K:=184) (blocks:=105) (s:=473) (t:=(-1576)) (by decide +kernel) s50329x0_1 p50329x0_4 (by decide +kernel))
private theorem g50329 : Mixed 50330 50333 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s50333x0_1 : Sum (candidate 50333) 1 184 505 := checked (by decide +kernel)
private theorem p50333x0_1 : Sum (page 50333) 0 32 18271 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50333x1_2 : Sum (page 50333) 32 32 (-14725) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50333x0_2 : Sum (page 50333) 0 64 3546 := join (a:=0) (n:=32) (m:=32) (z:=18271) (w:=(-14725)) p50333x0_1 p50333x1_2
private theorem p50333x2_3 : Sum (page 50333) 64 32 (-18841) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50333x3_4 : Sum (page 50333) 96 9 13687 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50333x2_4 : Sum (page 50333) 64 41 (-5154) := join (a:=64) (n:=32) (m:=9) (z:=(-18841)) (w:=13687) p50333x2_3 p50333x3_4
private theorem p50333x0_4 : Sum (page 50333) 0 105 (-1608) := join (a:=0) (n:=64) (m:=41) (z:=3546) (w:=(-5154)) p50333x0_2 p50333x2_4
private theorem r50333 : Mixed 50333 50334 := rect_one (certify (K:=184) (blocks:=105) (s:=505) (t:=(-1608)) (by decide +kernel) s50333x0_1 p50333x0_4 (by decide +kernel))
private theorem g50333 : Mixed 50334 50341 := from_sparse (skip_interval (n:=7) (w:=0x108e02048800a02) (by decide +kernel))
private theorem s50341x0_1 : Sum (candidate 50341) 1 184 513 := checked (by decide +kernel)
private theorem p50341x0_1 : Sum (page 50341) 0 32 18352 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50341x1_2 : Sum (page 50341) 32 32 (-14784) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50341x0_2 : Sum (page 50341) 0 64 3568 := join (a:=0) (n:=32) (m:=32) (z:=18352) (w:=(-14784)) p50341x0_1 p50341x1_2
private theorem p50341x2_3 : Sum (page 50341) 64 32 (-18845) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50341x3_4 : Sum (page 50341) 96 9 13661 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50341x2_4 : Sum (page 50341) 64 41 (-5184) := join (a:=64) (n:=32) (m:=9) (z:=(-18845)) (w:=13661) p50341x2_3 p50341x3_4
private theorem p50341x0_4 : Sum (page 50341) 0 105 (-1616) := join (a:=0) (n:=64) (m:=41) (z:=3568) (w:=(-5184)) p50341x0_2 p50341x2_4
private theorem r50341 : Mixed 50341 50342 := rect_one (certify (K:=184) (blocks:=105) (s:=513) (t:=(-1616)) (by decide +kernel) s50341x0_1 p50341x0_4 (by decide +kernel))
private theorem g50341 : Mixed 50342 50359 := from_sparse (skip_interval (n:=17) (w:=0x2128103602158400e02018101602028200602) (by decide +kernel))
private theorem s50359x0_1 : Sum (candidate 50359) 1 184 518 := checked (by decide +kernel)
private theorem p50359x0_1 : Sum (page 50359) 0 32 18281 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50359x1_2 : Sum (page 50359) 32 32 (-14757) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50359x0_2 : Sum (page 50359) 0 64 3524 := join (a:=0) (n:=32) (m:=32) (z:=18281) (w:=(-14757)) p50359x0_1 p50359x1_2
private theorem p50359x2_3 : Sum (page 50359) 64 32 (-18808) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50359x3_4 : Sum (page 50359) 96 9 13663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50359x2_4 : Sum (page 50359) 64 41 (-5145) := join (a:=64) (n:=32) (m:=9) (z:=(-18808)) (w:=13663) p50359x2_3 p50359x3_4
private theorem p50359x0_4 : Sum (page 50359) 0 105 (-1621) := join (a:=0) (n:=64) (m:=41) (z:=3524) (w:=(-5145)) p50359x0_2 p50359x2_4
private theorem r50359 : Mixed 50359 50360 := rect_one (certify (K:=184) (blocks:=105) (s:=518) (t:=(-1621)) (by decide +kernel) s50359x0_1 p50359x0_4 (by decide +kernel))
private theorem g50359 : Mixed 50360 50363 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s50363x0_1 : Sum (candidate 50363) 1 184 490 := checked (by decide +kernel)
private theorem p50363x0_1 : Sum (page 50363) 0 32 18286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50363x1_2 : Sum (page 50363) 32 32 (-14749) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50363x0_2 : Sum (page 50363) 0 64 3537 := join (a:=0) (n:=32) (m:=32) (z:=18286) (w:=(-14749)) p50363x0_1 p50363x1_2
private theorem p50363x2_3 : Sum (page 50363) 64 32 (-18793) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50363x3_4 : Sum (page 50363) 96 9 13663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50363x2_4 : Sum (page 50363) 64 41 (-5130) := join (a:=64) (n:=32) (m:=9) (z:=(-18793)) (w:=13663) p50363x2_3 p50363x3_4
private theorem p50363x0_4 : Sum (page 50363) 0 105 (-1593) := join (a:=0) (n:=64) (m:=41) (z:=3537) (w:=(-5130)) p50363x0_2 p50363x2_4
private theorem r50363 : Mixed 50363 50364 := rect_one (certify (K:=184) (blocks:=105) (s:=490) (t:=(-1593)) (by decide +kernel) s50363x0_1 p50363x0_4 (by decide +kernel))
private theorem g50363 : Mixed 50364 50377 := from_sparse (skip_interval (n:=13) (w:=0x83e8081204088081640018080a04) (by decide +kernel))
private theorem s50377x0_1 : Sum (candidate 50377) 1 184 492 := checked (by decide +kernel)
private theorem p50377x0_1 : Sum (page 50377) 0 32 18263 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50377x1_2 : Sum (page 50377) 32 32 (-14726) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50377x0_2 : Sum (page 50377) 0 64 3537 := join (a:=0) (n:=32) (m:=32) (z:=18263) (w:=(-14726)) p50377x0_1 p50377x1_2
private theorem p50377x2_3 : Sum (page 50377) 64 32 (-18790) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50377x3_4 : Sum (page 50377) 96 9 13658 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50377x2_4 : Sum (page 50377) 64 41 (-5132) := join (a:=64) (n:=32) (m:=9) (z:=(-18790)) (w:=13658) p50377x2_3 p50377x3_4
private theorem p50377x0_4 : Sum (page 50377) 0 105 (-1595) := join (a:=0) (n:=64) (m:=41) (z:=3537) (w:=(-5132)) p50377x0_2 p50377x2_4
private theorem r50377 : Mixed 50377 50378 := rect_one (certify (K:=184) (blocks:=105) (s:=492) (t:=(-1595)) (by decide +kernel) s50377x0_1 p50377x0_4 (by decide +kernel))
private theorem g50377 : Mixed 50378 50383 := from_sparse (skip_interval (n:=5) (w:=0x2298100602) (by decide +kernel))
private theorem s50383x0_1 : Sum (candidate 50383) 1 184 527 := checked (by decide +kernel)
private theorem p50383x0_1 : Sum (page 50383) 0 32 18297 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50383x1_2 : Sum (page 50383) 32 32 (-14719) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50383x0_2 : Sum (page 50383) 0 64 3578 := join (a:=0) (n:=32) (m:=32) (z:=18297) (w:=(-14719)) p50383x0_1 p50383x1_2
private theorem p50383x2_3 : Sum (page 50383) 64 32 (-18838) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50383x3_4 : Sum (page 50383) 96 9 13630 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50383x2_4 : Sum (page 50383) 64 41 (-5208) := join (a:=64) (n:=32) (m:=9) (z:=(-18838)) (w:=13630) p50383x2_3 p50383x3_4
private theorem p50383x0_4 : Sum (page 50383) 0 105 (-1630) := join (a:=0) (n:=64) (m:=41) (z:=3578) (w:=(-5208)) p50383x0_2 p50383x2_4
private theorem r50383 : Mixed 50383 50384 := rect_one (certify (K:=184) (blocks:=105) (s:=527) (t:=(-1630)) (by decide +kernel) s50383x0_1 p50383x0_4 (by decide +kernel))
private theorem g50383 : Mixed 50384 50387 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s50387x0_1 : Sum (candidate 50387) 1 184 591 := checked (by decide +kernel)
private theorem p50387x0_1 : Sum (page 50387) 0 32 18277 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50387x1_2 : Sum (page 50387) 32 32 (-14773) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50387x0_2 : Sum (page 50387) 0 64 3504 := join (a:=0) (n:=32) (m:=32) (z:=18277) (w:=(-14773)) p50387x0_1 p50387x1_2
private theorem p50387x2_3 : Sum (page 50387) 64 32 (-18814) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50387x3_4 : Sum (page 50387) 96 9 13616 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50387x2_4 : Sum (page 50387) 64 41 (-5198) := join (a:=64) (n:=32) (m:=9) (z:=(-18814)) (w:=13616) p50387x2_3 p50387x3_4
private theorem p50387x0_4 : Sum (page 50387) 0 105 (-1694) := join (a:=0) (n:=64) (m:=41) (z:=3504) (w:=(-5198)) p50387x0_2 p50387x2_4
private theorem r50387 : Mixed 50387 50388 := rect_one (certify (K:=184) (blocks:=105) (s:=591) (t:=(-1694)) (by decide +kernel) s50387x0_1 p50387x0_4 (by decide +kernel))
private theorem g50387 : Mixed 50388 50411 := from_sparse (skip_interval (n:=23) (w:=0x83608038080a04018081a20328080604028080e08048085204) (by decide +kernel))
private theorem s50411x0_1 : Sum (candidate 50411) 1 184 579 := checked (by decide +kernel)
private theorem p50411x0_1 : Sum (page 50411) 0 32 18270 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50411x1_2 : Sum (page 50411) 32 32 (-14742) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50411x0_2 : Sum (page 50411) 0 64 3528 := join (a:=0) (n:=32) (m:=32) (z:=18270) (w:=(-14742)) p50411x0_1 p50411x1_2
private theorem p50411x2_3 : Sum (page 50411) 64 32 (-18838) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50411x3_4 : Sum (page 50411) 96 9 13628 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50411x2_4 : Sum (page 50411) 64 41 (-5210) := join (a:=64) (n:=32) (m:=9) (z:=(-18838)) (w:=13628) p50411x2_3 p50411x3_4
private theorem p50411x0_4 : Sum (page 50411) 0 105 (-1682) := join (a:=0) (n:=64) (m:=41) (z:=3528) (w:=(-5210)) p50411x0_2 p50411x2_4
private theorem r50411 : Mixed 50411 50412 := rect_one (certify (K:=184) (blocks:=105) (s:=579) (t:=(-1682)) (by decide +kernel) s50411x0_1 p50411x0_4 (by decide +kernel))
private theorem g50411 : Mixed 50412 50417 := from_sparse (skip_interval (n:=5) (w:=0x10018081604) (by decide +kernel))
private theorem s50417x0_1 : Sum (candidate 50417) 1 184 529 := checked (by decide +kernel)
private theorem p50417x0_1 : Sum (page 50417) 0 32 18268 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50417x1_2 : Sum (page 50417) 32 32 (-14711) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50417x0_2 : Sum (page 50417) 0 64 3557 := join (a:=0) (n:=32) (m:=32) (z:=18268) (w:=(-14711)) p50417x0_1 p50417x1_2
private theorem p50417x2_3 : Sum (page 50417) 64 32 (-18823) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50417x3_4 : Sum (page 50417) 96 9 13634 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50417x2_4 : Sum (page 50417) 64 41 (-5189) := join (a:=64) (n:=32) (m:=9) (z:=(-18823)) (w:=13634) p50417x2_3 p50417x3_4
private theorem p50417x0_4 : Sum (page 50417) 0 105 (-1632) := join (a:=0) (n:=64) (m:=41) (z:=3557) (w:=(-5189)) p50417x0_2 p50417x2_4
private theorem r50417 : Mixed 50417 50418 := rect_one (certify (K:=184) (blocks:=105) (s:=529) (t:=(-1632)) (by decide +kernel) s50417x0_1 p50417x0_4 (by decide +kernel))
private theorem g50417 : Mixed 50418 50423 := from_sparse (skip_interval (n:=5) (w:=0x201810fe02) (by decide +kernel))
private theorem s50423x0_1 : Sum (candidate 50423) 1 184 490 := checked (by decide +kernel)
private theorem p50423x0_1 : Sum (page 50423) 0 32 18257 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50423x1_2 : Sum (page 50423) 32 32 (-14682) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50423x0_2 : Sum (page 50423) 0 64 3575 := join (a:=0) (n:=32) (m:=32) (z:=18257) (w:=(-14682)) p50423x0_1 p50423x1_2
private theorem p50423x2_3 : Sum (page 50423) 64 32 (-18804) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50423x3_4 : Sum (page 50423) 96 9 13636 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50423x2_4 : Sum (page 50423) 64 41 (-5168) := join (a:=64) (n:=32) (m:=9) (z:=(-18804)) (w:=13636) p50423x2_3 p50423x3_4
private theorem p50423x0_4 : Sum (page 50423) 0 105 (-1593) := join (a:=0) (n:=64) (m:=41) (z:=3575) (w:=(-5168)) p50423x0_2 p50423x2_4
private theorem r50423 : Mixed 50423 50424 := rect_one (certify (K:=184) (blocks:=105) (s:=490) (t:=(-1593)) (by decide +kernel) s50423x0_1 p50423x0_4 (by decide +kernel))
private theorem g50423 : Mixed 50424 50441 := from_sparse (skip_interval (n:=17) (w:=0x8018083e040280806c50e809a604048083208) (by decide +kernel))
private theorem s50441x0_1 : Sum (candidate 50441) 1 184 437 := checked (by decide +kernel)
private theorem p50441x0_1 : Sum (page 50441) 0 32 18299 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50441x1_2 : Sum (page 50441) 32 32 (-14685) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50441x0_2 : Sum (page 50441) 0 64 3614 := join (a:=0) (n:=32) (m:=32) (z:=18299) (w:=(-14685)) p50441x0_1 p50441x1_2
private theorem p50441x2_3 : Sum (page 50441) 64 32 (-18773) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50441x3_4 : Sum (page 50441) 96 9 13619 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50441x2_4 : Sum (page 50441) 64 41 (-5154) := join (a:=64) (n:=32) (m:=9) (z:=(-18773)) (w:=13619) p50441x2_3 p50441x3_4
private theorem p50441x0_4 : Sum (page 50441) 0 105 (-1540) := join (a:=0) (n:=64) (m:=41) (z:=3614) (w:=(-5154)) p50441x0_2 p50441x2_4
private theorem r50441 : Mixed 50441 50442 := rect_one (certify (K:=184) (blocks:=105) (s:=437) (t:=(-1540)) (by decide +kernel) s50441x0_1 p50441x0_4 (by decide +kernel))
private theorem g50441 : Mixed 50442 50459 := from_sparse (skip_interval (n:=17) (w:=0x2018200a02068100602038407a02048109202) (by decide +kernel))
private theorem s50459x0_1 : Sum (candidate 50459) 1 184 495 := checked (by decide +kernel)
private theorem p50459x0_1 : Sum (page 50459) 0 32 18169 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50459x1_2 : Sum (page 50459) 32 32 (-14683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50459x0_2 : Sum (page 50459) 0 64 3486 := join (a:=0) (n:=32) (m:=32) (z:=18169) (w:=(-14683)) p50459x0_1 p50459x1_2
private theorem p50459x2_3 : Sum (page 50459) 64 32 (-18687) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50459x3_4 : Sum (page 50459) 96 9 13603 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50459x2_4 : Sum (page 50459) 64 41 (-5084) := join (a:=64) (n:=32) (m:=9) (z:=(-18687)) (w:=13603) p50459x2_3 p50459x3_4
private theorem p50459x0_4 : Sum (page 50459) 0 105 (-1598) := join (a:=0) (n:=64) (m:=41) (z:=3486) (w:=(-5084)) p50459x0_2 p50459x2_4
private theorem r50459 : Mixed 50459 50460 := rect_one (certify (K:=184) (blocks:=105) (s:=495) (t:=(-1598)) (by decide +kernel) s50459x0_1 p50459x0_4 (by decide +kernel))
private theorem g50459 : Mixed 50460 50461 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s50461x0_1 : Sum (candidate 50461) 1 184 496 := checked (by decide +kernel)
private theorem p50461x0_1 : Sum (page 50461) 0 32 18170 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50461x1_2 : Sum (page 50461) 32 32 (-14682) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50461x0_2 : Sum (page 50461) 0 64 3488 := join (a:=0) (n:=32) (m:=32) (z:=18170) (w:=(-14682)) p50461x0_1 p50461x1_2
private theorem p50461x2_3 : Sum (page 50461) 64 32 (-18699) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50461x3_4 : Sum (page 50461) 96 9 13612 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50461x2_4 : Sum (page 50461) 64 41 (-5087) := join (a:=64) (n:=32) (m:=9) (z:=(-18699)) (w:=13612) p50461x2_3 p50461x3_4
private theorem p50461x0_4 : Sum (page 50461) 0 105 (-1599) := join (a:=0) (n:=64) (m:=41) (z:=3488) (w:=(-5087)) p50461x0_2 p50461x2_4
private theorem r50461 : Mixed 50461 50462 := rect_one (certify (K:=184) (blocks:=105) (s:=496) (t:=(-1599)) (by decide +kernel) s50461x0_1 p50461x0_4 (by decide +kernel))
private theorem g50461 : Mixed 50462 50497 := from_sparse (skip_interval (n:=35) (w:=0x1000a02018100e020e820060202810260204840160203810060208820520201810da0202880a202) (by decide +kernel))
private theorem s50497x0_1 : Sum (candidate 50497) 1 184 401 := checked (by decide +kernel)
private theorem p50497x0_1 : Sum (page 50497) 0 32 18278 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50497x1_2 : Sum (page 50497) 32 32 (-14721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50497x0_2 : Sum (page 50497) 0 64 3557 := join (a:=0) (n:=32) (m:=32) (z:=18278) (w:=(-14721)) p50497x0_1 p50497x1_2
private theorem p50497x2_3 : Sum (page 50497) 64 32 (-18660) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50497x3_4 : Sum (page 50497) 96 9 13599 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50497x2_4 : Sum (page 50497) 64 41 (-5061) := join (a:=64) (n:=32) (m:=9) (z:=(-18660)) (w:=13599) p50497x2_3 p50497x3_4
private theorem p50497x0_4 : Sum (page 50497) 0 105 (-1504) := join (a:=0) (n:=64) (m:=41) (z:=3557) (w:=(-5061)) p50497x0_2 p50497x2_4
private theorem r50497 : Mixed 50497 50498 := rect_one (certify (K:=184) (blocks:=105) (s:=401) (t:=(-1504)) (by decide +kernel) s50497x0_1 p50497x0_4 (by decide +kernel))
private theorem g50497 : Mixed 50498 50503 := from_sparse (skip_interval (n:=5) (w:=0x2058101202) (by decide +kernel))
private theorem s50503x0_1 : Sum (candidate 50503) 1 184 386 := checked (by decide +kernel)
private theorem p50503x0_1 : Sum (page 50503) 0 32 18286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50503x1_2 : Sum (page 50503) 32 32 (-14678) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50503x0_2 : Sum (page 50503) 0 64 3608 := join (a:=0) (n:=32) (m:=32) (z:=18286) (w:=(-14678)) p50503x0_1 p50503x1_2
private theorem p50503x2_3 : Sum (page 50503) 64 32 (-18688) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50503x3_4 : Sum (page 50503) 96 9 13591 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50503x2_4 : Sum (page 50503) 64 41 (-5097) := join (a:=64) (n:=32) (m:=9) (z:=(-18688)) (w:=13591) p50503x2_3 p50503x3_4
private theorem p50503x0_4 : Sum (page 50503) 0 105 (-1489) := join (a:=0) (n:=64) (m:=41) (z:=3608) (w:=(-5097)) p50503x0_2 p50503x2_4
private theorem r50503 : Mixed 50503 50504 := rect_one (certify (K:=184) (blocks:=105) (s:=386) (t:=(-1489)) (by decide +kernel) s50503x0_1 p50503x0_4 (by decide +kernel))
private theorem g50503 : Mixed 50504 50513 := from_sparse (skip_interval (n:=9) (w:=0x10018086a04088080608) (by decide +kernel))
private theorem s50513x0_1 : Sum (candidate 50513) 1 184 458 := checked (by decide +kernel)
private theorem p50513x0_1 : Sum (page 50513) 0 32 18191 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50513x1_2 : Sum (page 50513) 32 32 (-14670) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50513x0_2 : Sum (page 50513) 0 64 3521 := join (a:=0) (n:=32) (m:=32) (z:=18191) (w:=(-14670)) p50513x0_1 p50513x1_2
private theorem p50513x2_3 : Sum (page 50513) 64 32 (-18690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50513x3_4 : Sum (page 50513) 96 9 13608 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50513x2_4 : Sum (page 50513) 64 41 (-5082) := join (a:=64) (n:=32) (m:=9) (z:=(-18690)) (w:=13608) p50513x2_3 p50513x3_4
private theorem p50513x0_4 : Sum (page 50513) 0 105 (-1561) := join (a:=0) (n:=64) (m:=41) (z:=3521) (w:=(-5082)) p50513x0_2 p50513x2_4
private theorem r50513 : Mixed 50513 50514 := rect_one (certify (K:=184) (blocks:=105) (s:=458) (t:=(-1561)) (by decide +kernel) s50513x0_1 p50513x0_4 (by decide +kernel))
private theorem g50513 : Mixed 50514 50527 := from_sparse (skip_interval (n:=13) (w:=0x20c81006020982062020d8100a02) (by decide +kernel))
private theorem s50527x0_1 : Sum (candidate 50527) 1 184 430 := checked (by decide +kernel)
private theorem p50527x0_1 : Sum (page 50527) 0 32 18179 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50527x1_2 : Sum (page 50527) 32 32 (-14699) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50527x0_2 : Sum (page 50527) 0 64 3480 := join (a:=0) (n:=32) (m:=32) (z:=18179) (w:=(-14699)) p50527x0_1 p50527x1_2
private theorem p50527x2_3 : Sum (page 50527) 64 32 (-18653) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50527x3_4 : Sum (page 50527) 96 9 13640 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50527x2_4 : Sum (page 50527) 64 41 (-5013) := join (a:=64) (n:=32) (m:=9) (z:=(-18653)) (w:=13640) p50527x2_3 p50527x3_4
private theorem p50527x0_4 : Sum (page 50527) 0 105 (-1533) := join (a:=0) (n:=64) (m:=41) (z:=3480) (w:=(-5013)) p50527x0_2 p50527x2_4
private theorem r50527 : Mixed 50527 50528 := rect_one (certify (K:=184) (blocks:=105) (s:=430) (t:=(-1533)) (by decide +kernel) s50527x0_1 p50527x0_4 (by decide +kernel))
private theorem g50527 : Mixed 50528 50539 := from_sparse (skip_interval (n:=11) (w:=0x8c208048080e040b8080620) (by decide +kernel))
private theorem s50539x0_1 : Sum (candidate 50539) 1 184 480 := checked (by decide +kernel)
private theorem p50539x0_1 : Sum (page 50539) 0 32 18229 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50539x1_2 : Sum (page 50539) 32 32 (-14708) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50539x0_2 : Sum (page 50539) 0 64 3521 := join (a:=0) (n:=32) (m:=32) (z:=18229) (w:=(-14708)) p50539x0_1 p50539x1_2
private theorem p50539x2_3 : Sum (page 50539) 64 32 (-18744) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50539x3_4 : Sum (page 50539) 96 9 13640 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50539x2_4 : Sum (page 50539) 64 41 (-5104) := join (a:=64) (n:=32) (m:=9) (z:=(-18744)) (w:=13640) p50539x2_3 p50539x3_4
private theorem p50539x0_4 : Sum (page 50539) 0 105 (-1583) := join (a:=0) (n:=64) (m:=41) (z:=3521) (w:=(-5104)) p50539x0_2 p50539x2_4
private theorem r50539 : Mixed 50539 50540 := rect_one (certify (K:=184) (blocks:=105) (s:=480) (t:=(-1583)) (by decide +kernel) s50539x0_1 p50539x0_4 (by decide +kernel))
private theorem g50539 : Mixed 50540 50543 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s50543x0_1 : Sum (candidate 50543) 1 184 519 := checked (by decide +kernel)
private theorem p50543x0_1 : Sum (page 50543) 0 32 18269 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50543x1_2 : Sum (page 50543) 32 32 (-14762) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50543x0_2 : Sum (page 50543) 0 64 3507 := join (a:=0) (n:=32) (m:=32) (z:=18269) (w:=(-14762)) p50543x0_1 p50543x1_2
private theorem p50543x2_3 : Sum (page 50543) 64 32 (-18754) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50543x3_4 : Sum (page 50543) 96 9 13625 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50543x2_4 : Sum (page 50543) 64 41 (-5129) := join (a:=64) (n:=32) (m:=9) (z:=(-18754)) (w:=13625) p50543x2_3 p50543x3_4
private theorem p50543x0_4 : Sum (page 50543) 0 105 (-1622) := join (a:=0) (n:=64) (m:=41) (z:=3507) (w:=(-5129)) p50543x0_2 p50543x2_4
private theorem r50543 : Mixed 50543 50544 := rect_one (certify (K:=184) (blocks:=105) (s:=519) (t:=(-1622)) (by decide +kernel) s50543x0_1 p50543x0_4 (by decide +kernel))
private theorem g50543 : Mixed 50544 50549 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s50549x0_1 : Sum (candidate 50549) 1 183 521 := checked (by decide +kernel)
private theorem p50549x0_1 : Sum (page 50549) 0 32 18219 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50549x1_2 : Sum (page 50549) 32 32 (-14709) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50549x0_2 : Sum (page 50549) 0 64 3510 := join (a:=0) (n:=32) (m:=32) (z:=18219) (w:=(-14709)) p50549x0_1 p50549x1_2
private theorem p50549x2_3 : Sum (page 50549) 64 32 (-18766) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50549x3_4 : Sum (page 50549) 96 9 13638 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50549x2_4 : Sum (page 50549) 64 41 (-5128) := join (a:=64) (n:=32) (m:=9) (z:=(-18766)) (w:=13638) p50549x2_3 p50549x3_4
private theorem p50549x0_4 : Sum (page 50549) 0 105 (-1618) := join (a:=0) (n:=64) (m:=41) (z:=3510) (w:=(-5128)) p50549x0_2 p50549x2_4
private theorem r50549 : Mixed 50549 50550 := rect_one (certify (K:=183) (blocks:=105) (s:=521) (t:=(-1618)) (by decide +kernel) s50549x0_1 p50549x0_4 (by decide +kernel))
private theorem g50549 : Mixed 50550 50551 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s50551x0_1 : Sum (candidate 50551) 1 183 528 := checked (by decide +kernel)
private theorem p50551x0_1 : Sum (page 50551) 0 32 18193 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50551x1_2 : Sum (page 50551) 32 32 (-14702) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50551x0_2 : Sum (page 50551) 0 64 3491 := join (a:=0) (n:=32) (m:=32) (z:=18193) (w:=(-14702)) p50551x0_1 p50551x1_2
private theorem p50551x2_3 : Sum (page 50551) 64 32 (-18763) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50551x3_4 : Sum (page 50551) 96 9 13647 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50551x2_4 : Sum (page 50551) 64 41 (-5116) := join (a:=64) (n:=32) (m:=9) (z:=(-18763)) (w:=13647) p50551x2_3 p50551x3_4
private theorem p50551x0_4 : Sum (page 50551) 0 105 (-1625) := join (a:=0) (n:=64) (m:=41) (z:=3491) (w:=(-5116)) p50551x0_2 p50551x2_4
private theorem r50551 : Mixed 50551 50552 := rect_one (certify (K:=183) (blocks:=105) (s:=528) (t:=(-1625)) (by decide +kernel) s50551x0_1 p50551x0_4 (by decide +kernel))
private theorem g50551 : Mixed 50552 50581 := from_sparse (skip_interval (n:=29) (w:=0x41280806100c808ce040d8087a080580806041d8080e80018081a04028081208) (by decide +kernel))
private theorem s50581x0_1 : Sum (candidate 50581) 1 183 525 := checked (by decide +kernel)
private theorem p50581x0_1 : Sum (page 50581) 0 32 18199 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50581x1_2 : Sum (page 50581) 32 32 (-14705) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50581x0_2 : Sum (page 50581) 0 64 3494 := join (a:=0) (n:=32) (m:=32) (z:=18199) (w:=(-14705)) p50581x0_1 p50581x1_2
private theorem p50581x2_3 : Sum (page 50581) 64 32 (-18745) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50581x3_4 : Sum (page 50581) 96 9 13629 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50581x2_4 : Sum (page 50581) 64 41 (-5116) := join (a:=64) (n:=32) (m:=9) (z:=(-18745)) (w:=13629) p50581x2_3 p50581x3_4
private theorem p50581x0_4 : Sum (page 50581) 0 105 (-1622) := join (a:=0) (n:=64) (m:=41) (z:=3494) (w:=(-5116)) p50581x0_2 p50581x2_4
private theorem r50581 : Mixed 50581 50582 := rect_one (certify (K:=183) (blocks:=105) (s:=525) (t:=(-1622)) (by decide +kernel) s50581x0_1 p50581x0_4 (by decide +kernel))
private theorem g50581 : Mixed 50582 50587 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s50587x0_1 : Sum (candidate 50587) 1 183 523 := checked (by decide +kernel)
private theorem p50587x0_1 : Sum (page 50587) 0 32 18176 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50587x1_2 : Sum (page 50587) 32 32 (-14675) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50587x0_2 : Sum (page 50587) 0 64 3501 := join (a:=0) (n:=32) (m:=32) (z:=18176) (w:=(-14675)) p50587x0_1 p50587x1_2
private theorem p50587x2_3 : Sum (page 50587) 64 32 (-18729) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50587x3_4 : Sum (page 50587) 96 9 13608 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50587x2_4 : Sum (page 50587) 64 41 (-5121) := join (a:=64) (n:=32) (m:=9) (z:=(-18729)) (w:=13608) p50587x2_3 p50587x3_4
private theorem p50587x0_4 : Sum (page 50587) 0 105 (-1620) := join (a:=0) (n:=64) (m:=41) (z:=3501) (w:=(-5121)) p50587x0_2 p50587x2_4
private theorem r50587 : Mixed 50587 50588 := rect_one (certify (K:=183) (blocks:=105) (s:=523) (t:=(-1620)) (by decide +kernel) s50587x0_1 p50587x0_4 (by decide +kernel))
private theorem g50587 : Mixed 50588 50591 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s50591x0_1 : Sum (candidate 50591) 1 183 496 := checked (by decide +kernel)
private theorem p50591x0_1 : Sum (page 50591) 0 32 18165 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50591x1_2 : Sum (page 50591) 32 32 (-14659) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50591x0_2 : Sum (page 50591) 0 64 3506 := join (a:=0) (n:=32) (m:=32) (z:=18165) (w:=(-14659)) p50591x0_1 p50591x1_2
private theorem p50591x2_3 : Sum (page 50591) 64 32 (-18707) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50591x3_4 : Sum (page 50591) 96 9 13608 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50591x2_4 : Sum (page 50591) 64 41 (-5099) := join (a:=64) (n:=32) (m:=9) (z:=(-18707)) (w:=13608) p50591x2_3 p50591x3_4
private theorem p50591x0_4 : Sum (page 50591) 0 105 (-1593) := join (a:=0) (n:=64) (m:=41) (z:=3506) (w:=(-5099)) p50591x0_2 p50591x2_4
private theorem r50591 : Mixed 50591 50592 := rect_one (certify (K:=183) (blocks:=105) (s:=496) (t:=(-1593)) (by decide +kernel) s50591x0_1 p50591x0_4 (by decide +kernel))
private theorem g50591 : Mixed 50592 50593 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s50593x0_1 : Sum (candidate 50593) 1 183 542 := checked (by decide +kernel)
private theorem p50593x0_1 : Sum (page 50593) 0 32 18154 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50593x1_2 : Sum (page 50593) 32 32 (-14659) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50593x0_2 : Sum (page 50593) 0 64 3495 := join (a:=0) (n:=32) (m:=32) (z:=18154) (w:=(-14659)) p50593x0_1 p50593x1_2
private theorem p50593x2_3 : Sum (page 50593) 64 32 (-18738) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50593x3_4 : Sum (page 50593) 96 9 13604 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50593x2_4 : Sum (page 50593) 64 41 (-5134) := join (a:=64) (n:=32) (m:=9) (z:=(-18738)) (w:=13604) p50593x2_3 p50593x3_4
private theorem p50593x0_4 : Sum (page 50593) 0 105 (-1639) := join (a:=0) (n:=64) (m:=41) (z:=3495) (w:=(-5134)) p50593x0_2 p50593x2_4
private theorem r50593 : Mixed 50593 50594 := rect_one (certify (K:=183) (blocks:=105) (s:=542) (t:=(-1639)) (by decide +kernel) s50593x0_1 p50593x0_4 (by decide +kernel))
private theorem g50593 : Mixed 50594 50599 := from_sparse (skip_interval (n:=5) (w:=0x2098100602) (by decide +kernel))
private theorem s50599x0_1 : Sum (candidate 50599) 1 183 527 := checked (by decide +kernel)
private theorem p50599x0_1 : Sum (page 50599) 0 32 18152 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50599x1_2 : Sum (page 50599) 32 32 (-14618) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50599x0_2 : Sum (page 50599) 0 64 3534 := join (a:=0) (n:=32) (m:=32) (z:=18152) (w:=(-14618)) p50599x0_1 p50599x1_2
private theorem p50599x2_3 : Sum (page 50599) 64 32 (-18744) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50599x3_4 : Sum (page 50599) 96 9 13586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50599x2_4 : Sum (page 50599) 64 41 (-5158) := join (a:=64) (n:=32) (m:=9) (z:=(-18744)) (w:=13586) p50599x2_3 p50599x3_4
private theorem p50599x0_4 : Sum (page 50599) 0 105 (-1624) := join (a:=0) (n:=64) (m:=41) (z:=3534) (w:=(-5158)) p50599x0_2 p50599x2_4
private theorem r50599 : Mixed 50599 50600 := rect_one (certify (K:=183) (blocks:=105) (s:=527) (t:=(-1624)) (by decide +kernel) s50599x0_1 p50599x0_4 (by decide +kernel))
private theorem g50599 : Mixed 50600 50627 := from_sparse (skip_interval (n:=27) (w:=0x8a2400b809be04018086208028080604058081a10048080a04038080608) (by decide +kernel))
private theorem s50627x0_1 : Sum (candidate 50627) 1 183 479 := checked (by decide +kernel)
private theorem p50627x0_1 : Sum (page 50627) 0 32 18237 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50627x1_2 : Sum (page 50627) 32 32 (-14610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50627x0_2 : Sum (page 50627) 0 64 3627 := join (a:=0) (n:=32) (m:=32) (z:=18237) (w:=(-14610)) p50627x0_1 p50627x1_2
private theorem p50627x2_3 : Sum (page 50627) 64 32 (-18781) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50627x3_4 : Sum (page 50627) 96 9 13578 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50627x2_4 : Sum (page 50627) 64 41 (-5203) := join (a:=64) (n:=32) (m:=9) (z:=(-18781)) (w:=13578) p50627x2_3 p50627x3_4
private theorem p50627x0_4 : Sum (page 50627) 0 105 (-1576) := join (a:=0) (n:=64) (m:=41) (z:=3627) (w:=(-5203)) p50627x0_2 p50627x2_4
private theorem r50627 : Mixed 50627 50628 := rect_one (certify (K:=183) (blocks:=105) (s:=479) (t:=(-1576)) (by decide +kernel) s50627x0_1 p50627x0_4 (by decide +kernel))
private theorem g50627 : Mixed 50628 50647 := from_sparse (skip_interval (n:=19) (w:=0x80a0404808b210278080604028081608018098a04) (by decide +kernel))
private theorem s50647x0_1 : Sum (candidate 50647) 1 183 609 := checked (by decide +kernel)
private theorem p50647x0_1 : Sum (page 50647) 0 32 18128 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50647x1_2 : Sum (page 50647) 32 32 (-14625) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50647x0_2 : Sum (page 50647) 0 64 3503 := join (a:=0) (n:=32) (m:=32) (z:=18128) (w:=(-14625)) p50647x0_1 p50647x1_2
private theorem p50647x2_3 : Sum (page 50647) 64 32 (-18753) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50647x3_4 : Sum (page 50647) 96 9 13544 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50647x2_4 : Sum (page 50647) 64 41 (-5209) := join (a:=64) (n:=32) (m:=9) (z:=(-18753)) (w:=13544) p50647x2_3 p50647x3_4
private theorem p50647x0_4 : Sum (page 50647) 0 105 (-1706) := join (a:=0) (n:=64) (m:=41) (z:=3503) (w:=(-5209)) p50647x0_2 p50647x2_4
private theorem r50647 : Mixed 50647 50648 := rect_one (certify (K:=183) (blocks:=105) (s:=609) (t:=(-1706)) (by decide +kernel) s50647x0_1 p50647x0_4 (by decide +kernel))
private theorem g50647 : Mixed 50648 50651 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s50651x0_1 : Sum (candidate 50651) 1 183 627 := checked (by decide +kernel)
private theorem p50651x0_1 : Sum (page 50651) 0 32 18147 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50651x1_2 : Sum (page 50651) 32 32 (-14639) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50651x0_2 : Sum (page 50651) 0 64 3508 := join (a:=0) (n:=32) (m:=32) (z:=18147) (w:=(-14639)) p50651x0_1 p50651x1_2
private theorem p50651x2_3 : Sum (page 50651) 64 32 (-18782) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50651x3_4 : Sum (page 50651) 96 9 13550 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50651x2_4 : Sum (page 50651) 64 41 (-5232) := join (a:=64) (n:=32) (m:=9) (z:=(-18782)) (w:=13550) p50651x2_3 p50651x3_4
private theorem p50651x0_4 : Sum (page 50651) 0 105 (-1724) := join (a:=0) (n:=64) (m:=41) (z:=3508) (w:=(-5232)) p50651x0_2 p50651x2_4
private theorem r50651 : Mixed 50651 50652 := rect_one (certify (K:=183) (blocks:=105) (s:=627) (t:=(-1724)) (by decide +kernel) s50651x0_1 p50651x0_4 (by decide +kernel))
private theorem g50651 : Mixed 50652 50653 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s50653x0_1 : Sum (candidate 50653) 1 183 615 := checked (by decide +kernel)
private theorem p50653x0_1 : Sum (page 50653) 0 32 18168 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50653x1_2 : Sum (page 50653) 32 32 (-14643) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50653x0_2 : Sum (page 50653) 0 64 3525 := join (a:=0) (n:=32) (m:=32) (z:=18168) (w:=(-14643)) p50653x0_1 p50653x1_2
private theorem p50653x2_3 : Sum (page 50653) 64 32 (-18779) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50653x3_4 : Sum (page 50653) 96 9 13542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50653x2_4 : Sum (page 50653) 64 41 (-5237) := join (a:=64) (n:=32) (m:=9) (z:=(-18779)) (w:=13542) p50653x2_3 p50653x3_4
private theorem p50653x0_4 : Sum (page 50653) 0 105 (-1712) := join (a:=0) (n:=64) (m:=41) (z:=3525) (w:=(-5237)) p50653x0_2 p50653x2_4
private theorem r50653 : Mixed 50653 50654 := rect_one (certify (K:=183) (blocks:=105) (s:=615) (t:=(-1712)) (by decide +kernel) s50653x0_1 p50653x0_4 (by decide +kernel))
private theorem g50653 : Mixed 50654 50671 := from_sparse (skip_interval (n:=17) (w:=0x20b8100602028203a02048100e02598800602) (by decide +kernel))
private theorem s50671x0_1 : Sum (candidate 50671) 1 183 555 := checked (by decide +kernel)
private theorem p50671x0_1 : Sum (page 50671) 0 32 18202 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50671x1_2 : Sum (page 50671) 32 32 (-14726) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50671x0_2 : Sum (page 50671) 0 64 3476 := join (a:=0) (n:=32) (m:=32) (z:=18202) (w:=(-14726)) p50671x0_1 p50671x1_2
private theorem p50671x2_3 : Sum (page 50671) 64 32 (-18690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50671x3_4 : Sum (page 50671) 96 9 13562 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50671x2_4 : Sum (page 50671) 64 41 (-5128) := join (a:=64) (n:=32) (m:=9) (z:=(-18690)) (w:=13562) p50671x2_3 p50671x3_4
private theorem p50671x0_4 : Sum (page 50671) 0 105 (-1652) := join (a:=0) (n:=64) (m:=41) (z:=3476) (w:=(-5128)) p50671x0_2 p50671x2_4
private theorem r50671 : Mixed 50671 50672 := rect_one (certify (K:=183) (blocks:=105) (s:=555) (t:=(-1652)) (by decide +kernel) s50671x0_1 p50671x0_4 (by decide +kernel))
private theorem g50671 : Mixed 50672 50683 := from_sparse (skip_interval (n:=11) (w:=0x876080d80816040c8080610) (by decide +kernel))
private theorem h0_1 : Mixed 50131 50132 := r50131
private theorem h1_2 : Mixed 50132 50147 := g50131
private theorem h2_3 : Mixed 50147 50148 := r50147
private theorem h1_3 : Mixed 50132 50148 := mixed_join (b:=50147) h1_2 h2_3
private theorem h0_3 : Mixed 50131 50148 := mixed_join (b:=50132) h0_1 h1_3
private theorem h3_4 : Mixed 50148 50153 := g50147
private theorem h4_5 : Mixed 50153 50154 := r50153
private theorem h5_6 : Mixed 50154 50159 := g50153
private theorem h4_6 : Mixed 50153 50159 := mixed_join (b:=50154) h4_5 h5_6
private theorem h3_6 : Mixed 50148 50159 := mixed_join (b:=50153) h3_4 h4_6
private theorem h0_6 : Mixed 50131 50159 := mixed_join (b:=50148) h0_3 h3_6
private theorem h6_7 : Mixed 50159 50160 := r50159
private theorem h7_8 : Mixed 50160 50177 := g50159
private theorem h8_9 : Mixed 50177 50178 := r50177
private theorem h7_9 : Mixed 50160 50178 := mixed_join (b:=50177) h7_8 h8_9
private theorem h6_9 : Mixed 50159 50178 := mixed_join (b:=50160) h6_7 h7_9
private theorem h9_10 : Mixed 50178 50207 := g50177
private theorem h10_11 : Mixed 50207 50208 := r50207
private theorem h11_12 : Mixed 50208 50221 := g50207
private theorem h10_12 : Mixed 50207 50221 := mixed_join (b:=50208) h10_11 h11_12
private theorem h9_12 : Mixed 50178 50221 := mixed_join (b:=50207) h9_10 h10_12
private theorem h6_12 : Mixed 50159 50221 := mixed_join (b:=50178) h6_9 h9_12
private theorem h0_12 : Mixed 50131 50221 := mixed_join (b:=50159) h0_6 h6_12
private theorem h12_13 : Mixed 50221 50222 := r50221
private theorem h13_14 : Mixed 50222 50227 := g50221
private theorem h14_15 : Mixed 50227 50228 := r50227
private theorem h13_15 : Mixed 50222 50228 := mixed_join (b:=50227) h13_14 h14_15
private theorem h12_15 : Mixed 50221 50228 := mixed_join (b:=50222) h12_13 h13_15
private theorem h15_16 : Mixed 50228 50231 := g50227
private theorem h16_17 : Mixed 50231 50232 := r50231
private theorem h17_18 : Mixed 50232 50261 := g50231
private theorem h16_18 : Mixed 50231 50261 := mixed_join (b:=50232) h16_17 h17_18
private theorem h15_18 : Mixed 50228 50261 := mixed_join (b:=50231) h15_16 h16_18
private theorem h12_18 : Mixed 50221 50261 := mixed_join (b:=50228) h12_15 h15_18
private theorem h18_19 : Mixed 50261 50262 := r50261
private theorem h19_20 : Mixed 50262 50263 := g50261
private theorem h20_21 : Mixed 50263 50264 := r50263
private theorem h19_21 : Mixed 50262 50264 := mixed_join (b:=50263) h19_20 h20_21
private theorem h18_21 : Mixed 50261 50264 := mixed_join (b:=50262) h18_19 h19_21
private theorem h21_22 : Mixed 50264 50273 := g50263
private theorem h22_23 : Mixed 50273 50274 := r50273
private theorem h23_24 : Mixed 50274 50287 := g50273
private theorem h22_24 : Mixed 50273 50287 := mixed_join (b:=50274) h22_23 h23_24
private theorem h21_24 : Mixed 50264 50287 := mixed_join (b:=50273) h21_22 h22_24
private theorem h18_24 : Mixed 50261 50287 := mixed_join (b:=50264) h18_21 h21_24
private theorem h12_24 : Mixed 50221 50287 := mixed_join (b:=50261) h12_18 h18_24
private theorem h0_24 : Mixed 50131 50287 := mixed_join (b:=50221) h0_12 h12_24
private theorem h24_25 : Mixed 50287 50288 := r50287
private theorem h25_26 : Mixed 50288 50291 := g50287
private theorem h26_27 : Mixed 50291 50292 := r50291
private theorem h25_27 : Mixed 50288 50292 := mixed_join (b:=50291) h25_26 h26_27
private theorem h24_27 : Mixed 50287 50292 := mixed_join (b:=50288) h24_25 h25_27
private theorem h27_28 : Mixed 50292 50311 := g50291
private theorem h28_29 : Mixed 50311 50312 := r50311
private theorem h29_30 : Mixed 50312 50321 := g50311
private theorem h28_30 : Mixed 50311 50321 := mixed_join (b:=50312) h28_29 h29_30
private theorem h27_30 : Mixed 50292 50321 := mixed_join (b:=50311) h27_28 h28_30
private theorem h24_30 : Mixed 50287 50321 := mixed_join (b:=50292) h24_27 h27_30
private theorem h30_31 : Mixed 50321 50322 := r50321
private theorem h31_32 : Mixed 50322 50329 := g50321
private theorem h32_33 : Mixed 50329 50330 := r50329
private theorem h31_33 : Mixed 50322 50330 := mixed_join (b:=50329) h31_32 h32_33
private theorem h30_33 : Mixed 50321 50330 := mixed_join (b:=50322) h30_31 h31_33
private theorem h33_34 : Mixed 50330 50333 := g50329
private theorem h34_35 : Mixed 50333 50334 := r50333
private theorem h35_36 : Mixed 50334 50341 := g50333
private theorem h34_36 : Mixed 50333 50341 := mixed_join (b:=50334) h34_35 h35_36
private theorem h33_36 : Mixed 50330 50341 := mixed_join (b:=50333) h33_34 h34_36
private theorem h30_36 : Mixed 50321 50341 := mixed_join (b:=50330) h30_33 h33_36
private theorem h24_36 : Mixed 50287 50341 := mixed_join (b:=50321) h24_30 h30_36
private theorem h36_37 : Mixed 50341 50342 := r50341
private theorem h37_38 : Mixed 50342 50359 := g50341
private theorem h38_39 : Mixed 50359 50360 := r50359
private theorem h37_39 : Mixed 50342 50360 := mixed_join (b:=50359) h37_38 h38_39
private theorem h36_39 : Mixed 50341 50360 := mixed_join (b:=50342) h36_37 h37_39
private theorem h39_40 : Mixed 50360 50363 := g50359
private theorem h40_41 : Mixed 50363 50364 := r50363
private theorem h41_42 : Mixed 50364 50377 := g50363
private theorem h40_42 : Mixed 50363 50377 := mixed_join (b:=50364) h40_41 h41_42
private theorem h39_42 : Mixed 50360 50377 := mixed_join (b:=50363) h39_40 h40_42
private theorem h36_42 : Mixed 50341 50377 := mixed_join (b:=50360) h36_39 h39_42
private theorem h42_43 : Mixed 50377 50378 := r50377
private theorem h43_44 : Mixed 50378 50383 := g50377
private theorem h44_45 : Mixed 50383 50384 := r50383
private theorem h43_45 : Mixed 50378 50384 := mixed_join (b:=50383) h43_44 h44_45
private theorem h42_45 : Mixed 50377 50384 := mixed_join (b:=50378) h42_43 h43_45
private theorem h45_46 : Mixed 50384 50387 := g50383
private theorem h46_47 : Mixed 50387 50388 := r50387
private theorem h47_48 : Mixed 50388 50411 := g50387
private theorem h46_48 : Mixed 50387 50411 := mixed_join (b:=50388) h46_47 h47_48
private theorem h45_48 : Mixed 50384 50411 := mixed_join (b:=50387) h45_46 h46_48
private theorem h42_48 : Mixed 50377 50411 := mixed_join (b:=50384) h42_45 h45_48
private theorem h36_48 : Mixed 50341 50411 := mixed_join (b:=50377) h36_42 h42_48
private theorem h24_48 : Mixed 50287 50411 := mixed_join (b:=50341) h24_36 h36_48
private theorem h0_48 : Mixed 50131 50411 := mixed_join (b:=50287) h0_24 h24_48
private theorem h48_49 : Mixed 50411 50412 := r50411
private theorem h49_50 : Mixed 50412 50417 := g50411
private theorem h50_51 : Mixed 50417 50418 := r50417
private theorem h49_51 : Mixed 50412 50418 := mixed_join (b:=50417) h49_50 h50_51
private theorem h48_51 : Mixed 50411 50418 := mixed_join (b:=50412) h48_49 h49_51
private theorem h51_52 : Mixed 50418 50423 := g50417
private theorem h52_53 : Mixed 50423 50424 := r50423
private theorem h53_54 : Mixed 50424 50441 := g50423
private theorem h52_54 : Mixed 50423 50441 := mixed_join (b:=50424) h52_53 h53_54
private theorem h51_54 : Mixed 50418 50441 := mixed_join (b:=50423) h51_52 h52_54
private theorem h48_54 : Mixed 50411 50441 := mixed_join (b:=50418) h48_51 h51_54
private theorem h54_55 : Mixed 50441 50442 := r50441
private theorem h55_56 : Mixed 50442 50459 := g50441
private theorem h56_57 : Mixed 50459 50460 := r50459
private theorem h55_57 : Mixed 50442 50460 := mixed_join (b:=50459) h55_56 h56_57
private theorem h54_57 : Mixed 50441 50460 := mixed_join (b:=50442) h54_55 h55_57
private theorem h57_58 : Mixed 50460 50461 := g50459
private theorem h58_59 : Mixed 50461 50462 := r50461
private theorem h59_60 : Mixed 50462 50497 := g50461
private theorem h58_60 : Mixed 50461 50497 := mixed_join (b:=50462) h58_59 h59_60
private theorem h57_60 : Mixed 50460 50497 := mixed_join (b:=50461) h57_58 h58_60
private theorem h54_60 : Mixed 50441 50497 := mixed_join (b:=50460) h54_57 h57_60
private theorem h48_60 : Mixed 50411 50497 := mixed_join (b:=50441) h48_54 h54_60
private theorem h60_61 : Mixed 50497 50498 := r50497
private theorem h61_62 : Mixed 50498 50503 := g50497
private theorem h62_63 : Mixed 50503 50504 := r50503
private theorem h61_63 : Mixed 50498 50504 := mixed_join (b:=50503) h61_62 h62_63
private theorem h60_63 : Mixed 50497 50504 := mixed_join (b:=50498) h60_61 h61_63
private theorem h63_64 : Mixed 50504 50513 := g50503
private theorem h64_65 : Mixed 50513 50514 := r50513
private theorem h65_66 : Mixed 50514 50527 := g50513
private theorem h64_66 : Mixed 50513 50527 := mixed_join (b:=50514) h64_65 h65_66
private theorem h63_66 : Mixed 50504 50527 := mixed_join (b:=50513) h63_64 h64_66
private theorem h60_66 : Mixed 50497 50527 := mixed_join (b:=50504) h60_63 h63_66
private theorem h66_67 : Mixed 50527 50528 := r50527
private theorem h67_68 : Mixed 50528 50539 := g50527
private theorem h68_69 : Mixed 50539 50540 := r50539
private theorem h67_69 : Mixed 50528 50540 := mixed_join (b:=50539) h67_68 h68_69
private theorem h66_69 : Mixed 50527 50540 := mixed_join (b:=50528) h66_67 h67_69
private theorem h69_70 : Mixed 50540 50543 := g50539
private theorem h70_71 : Mixed 50543 50544 := r50543
private theorem h71_72 : Mixed 50544 50549 := g50543
private theorem h70_72 : Mixed 50543 50549 := mixed_join (b:=50544) h70_71 h71_72
private theorem h69_72 : Mixed 50540 50549 := mixed_join (b:=50543) h69_70 h70_72
private theorem h66_72 : Mixed 50527 50549 := mixed_join (b:=50540) h66_69 h69_72
private theorem h60_72 : Mixed 50497 50549 := mixed_join (b:=50527) h60_66 h66_72
private theorem h48_72 : Mixed 50411 50549 := mixed_join (b:=50497) h48_60 h60_72
private theorem h72_73 : Mixed 50549 50550 := r50549
private theorem h73_74 : Mixed 50550 50551 := g50549
private theorem h74_75 : Mixed 50551 50552 := r50551
private theorem h73_75 : Mixed 50550 50552 := mixed_join (b:=50551) h73_74 h74_75
private theorem h72_75 : Mixed 50549 50552 := mixed_join (b:=50550) h72_73 h73_75
private theorem h75_76 : Mixed 50552 50581 := g50551
private theorem h76_77 : Mixed 50581 50582 := r50581
private theorem h77_78 : Mixed 50582 50587 := g50581
private theorem h76_78 : Mixed 50581 50587 := mixed_join (b:=50582) h76_77 h77_78
private theorem h75_78 : Mixed 50552 50587 := mixed_join (b:=50581) h75_76 h76_78
private theorem h72_78 : Mixed 50549 50587 := mixed_join (b:=50552) h72_75 h75_78
private theorem h78_79 : Mixed 50587 50588 := r50587
private theorem h79_80 : Mixed 50588 50591 := g50587
private theorem h80_81 : Mixed 50591 50592 := r50591
private theorem h79_81 : Mixed 50588 50592 := mixed_join (b:=50591) h79_80 h80_81
private theorem h78_81 : Mixed 50587 50592 := mixed_join (b:=50588) h78_79 h79_81
private theorem h81_82 : Mixed 50592 50593 := g50591
private theorem h82_83 : Mixed 50593 50594 := r50593
private theorem h83_84 : Mixed 50594 50599 := g50593
private theorem h82_84 : Mixed 50593 50599 := mixed_join (b:=50594) h82_83 h83_84
private theorem h81_84 : Mixed 50592 50599 := mixed_join (b:=50593) h81_82 h82_84
private theorem h78_84 : Mixed 50587 50599 := mixed_join (b:=50592) h78_81 h81_84
private theorem h72_84 : Mixed 50549 50599 := mixed_join (b:=50587) h72_78 h78_84
private theorem h84_85 : Mixed 50599 50600 := r50599
private theorem h85_86 : Mixed 50600 50627 := g50599
private theorem h86_87 : Mixed 50627 50628 := r50627
private theorem h85_87 : Mixed 50600 50628 := mixed_join (b:=50627) h85_86 h86_87
private theorem h84_87 : Mixed 50599 50628 := mixed_join (b:=50600) h84_85 h85_87
private theorem h87_88 : Mixed 50628 50647 := g50627
private theorem h88_89 : Mixed 50647 50648 := r50647
private theorem h89_90 : Mixed 50648 50651 := g50647
private theorem h88_90 : Mixed 50647 50651 := mixed_join (b:=50648) h88_89 h89_90
private theorem h87_90 : Mixed 50628 50651 := mixed_join (b:=50647) h87_88 h88_90
private theorem h84_90 : Mixed 50599 50651 := mixed_join (b:=50628) h84_87 h87_90
private theorem h90_91 : Mixed 50651 50652 := r50651
private theorem h91_92 : Mixed 50652 50653 := g50651
private theorem h92_93 : Mixed 50653 50654 := r50653
private theorem h91_93 : Mixed 50652 50654 := mixed_join (b:=50653) h91_92 h92_93
private theorem h90_93 : Mixed 50651 50654 := mixed_join (b:=50652) h90_91 h91_93
private theorem h93_94 : Mixed 50654 50671 := g50653
private theorem h94_95 : Mixed 50671 50672 := r50671
private theorem h95_96 : Mixed 50672 50683 := g50671
private theorem h94_96 : Mixed 50671 50683 := mixed_join (b:=50672) h94_95 h95_96
private theorem h93_96 : Mixed 50654 50683 := mixed_join (b:=50671) h93_94 h94_96
private theorem h90_96 : Mixed 50651 50683 := mixed_join (b:=50654) h90_93 h93_96
private theorem h84_96 : Mixed 50599 50683 := mixed_join (b:=50651) h84_90 h90_96
private theorem h72_96 : Mixed 50549 50683 := mixed_join (b:=50599) h72_84 h84_96
private theorem h48_96 : Mixed 50411 50683 := mixed_join (b:=50549) h48_72 h72_96
private theorem h0_96 : Mixed 50131 50683 := mixed_join (b:=50411) h0_48 h48_96
public theorem rows : Mixed 50131 50683 := h0_96
end ButheNumeric.Rect.RectGroup109
