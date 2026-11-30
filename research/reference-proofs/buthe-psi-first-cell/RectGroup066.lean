module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup066
private theorem s28463x0_1 : Sum (candidate 28463) 1 192 (-503) := checked (by decide +kernel)
private theorem s28463x1_2 : Sum (candidate 28463) 193 54 (-269) := checked (by decide +kernel)
private theorem s28463x0_2 : Sum (candidate 28463) 1 246 (-772) := join (a:=1) (n:=192) (m:=54) (z:=(-503)) (w:=(-269)) s28463x0_1 s28463x1_2
private theorem p28463x0_1 : Sum (page 28463) 0 32 32364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28463x1_2 : Sum (page 28463) 32 32 (-26128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28463x0_2 : Sum (page 28463) 0 64 6236 := join (a:=0) (n:=32) (m:=32) (z:=32364) (w:=(-26128)) p28463x0_1 p28463x1_2
private theorem p28463x2_3 : Sum (page 28463) 64 32 (-33298) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28463x3_4 : Sum (page 28463) 96 32 23604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28463x4_5 : Sum (page 28463) 128 11 (-20615) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28463x3_5 : Sum (page 28463) 96 43 2989 := join (a:=96) (n:=32) (m:=11) (z:=23604) (w:=(-20615)) p28463x3_4 p28463x4_5
private theorem p28463x2_5 : Sum (page 28463) 64 75 (-30309) := join (a:=64) (n:=32) (m:=43) (z:=(-33298)) (w:=2989) p28463x2_3 p28463x3_5
private theorem p28463x0_5 : Sum (page 28463) 0 139 (-24073) := join (a:=0) (n:=64) (m:=75) (z:=6236) (w:=(-30309)) p28463x0_2 p28463x2_5
private theorem r28463 : Mixed 28463 28464 := rect_one (certify (K:=246) (blocks:=139) (s:=(-772)) (t:=(-24073)) (by decide +kernel) s28463x0_2 p28463x0_5 (by decide +kernel))
private theorem g28463 : Mixed 28464 28477 := from_sparse (skip_interval (n:=13) (w:=0x40c808060823808a604048080a10) (by decide +kernel))
private theorem s28477x0_1 : Sum (candidate 28477) 1 192 (-691) := checked (by decide +kernel)
private theorem s28477x1_2 : Sum (candidate 28477) 193 54 (-261) := checked (by decide +kernel)
private theorem s28477x0_2 : Sum (candidate 28477) 1 246 (-952) := join (a:=1) (n:=192) (m:=54) (z:=(-691)) (w:=(-261)) s28477x0_1 s28477x1_2
private theorem p28477x0_1 : Sum (page 28477) 0 32 32355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28477x1_2 : Sum (page 28477) 32 32 (-26057) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28477x0_2 : Sum (page 28477) 0 64 6298 := join (a:=0) (n:=32) (m:=32) (z:=32355) (w:=(-26057)) p28477x0_1 p28477x1_2
private theorem p28477x2_3 : Sum (page 28477) 64 32 (-33236) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28477x3_4 : Sum (page 28477) 96 32 23617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28477x4_5 : Sum (page 28477) 128 11 (-20572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28477x3_5 : Sum (page 28477) 96 43 3045 := join (a:=96) (n:=32) (m:=11) (z:=23617) (w:=(-20572)) p28477x3_4 p28477x4_5
private theorem p28477x2_5 : Sum (page 28477) 64 75 (-30191) := join (a:=64) (n:=32) (m:=43) (z:=(-33236)) (w:=3045) p28477x2_3 p28477x3_5
private theorem p28477x0_5 : Sum (page 28477) 0 139 (-23893) := join (a:=0) (n:=64) (m:=75) (z:=6298) (w:=(-30191)) p28477x0_2 p28477x2_5
private theorem r28477 : Mixed 28477 28478 := rect_one (certify (K:=246) (blocks:=139) (s:=(-952)) (t:=(-23893)) (by decide +kernel) s28477x0_2 p28477x0_5 (by decide +kernel))
private theorem g28477 : Mixed 28478 28493 := from_sparse (skip_interval (n:=15) (w:=0x1006020f8207a020d8100e02099000602) (by decide +kernel))
private theorem s28493x0_1 : Sum (candidate 28493) 1 192 (-567) := checked (by decide +kernel)
private theorem s28493x1_2 : Sum (candidate 28493) 193 54 (-343) := checked (by decide +kernel)
private theorem s28493x0_2 : Sum (candidate 28493) 1 246 (-910) := join (a:=1) (n:=192) (m:=54) (z:=(-567)) (w:=(-343)) s28493x0_1 s28493x1_2
private theorem p28493x0_1 : Sum (page 28493) 0 32 32268 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28493x1_2 : Sum (page 28493) 32 32 (-26023) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28493x0_2 : Sum (page 28493) 0 64 6245 := join (a:=0) (n:=32) (m:=32) (z:=32268) (w:=(-26023)) p28493x0_1 p28493x1_2
private theorem p28493x2_3 : Sum (page 28493) 64 32 (-33213) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28493x3_4 : Sum (page 28493) 96 32 23579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28493x4_5 : Sum (page 28493) 128 11 (-20546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28493x3_5 : Sum (page 28493) 96 43 3033 := join (a:=96) (n:=32) (m:=11) (z:=23579) (w:=(-20546)) p28493x3_4 p28493x4_5
private theorem p28493x2_5 : Sum (page 28493) 64 75 (-30180) := join (a:=64) (n:=32) (m:=43) (z:=(-33213)) (w:=3033) p28493x2_3 p28493x3_5
private theorem p28493x0_5 : Sum (page 28493) 0 139 (-23935) := join (a:=0) (n:=64) (m:=75) (z:=6245) (w:=(-30180)) p28493x0_2 p28493x2_5
private theorem r28493 : Mixed 28493 28494 := rect_one (certify (K:=246) (blocks:=139) (s:=(-910)) (t:=(-23935)) (by decide +kernel) s28493x0_2 p28493x0_5 (by decide +kernel))
private theorem g28493 : Mixed 28494 28499 := from_sparse (skip_interval (n:=5) (w:=0x2018400a02) (by decide +kernel))
private theorem s28499x0_1 : Sum (candidate 28499) 1 192 (-609) := checked (by decide +kernel)
private theorem s28499x1_2 : Sum (candidate 28499) 193 54 (-319) := checked (by decide +kernel)
private theorem s28499x0_2 : Sum (candidate 28499) 1 246 (-928) := join (a:=1) (n:=192) (m:=54) (z:=(-609)) (w:=(-319)) s28499x0_1 s28499x1_2
private theorem p28499x0_1 : Sum (page 28499) 0 32 32356 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28499x1_2 : Sum (page 28499) 32 32 (-26022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28499x0_2 : Sum (page 28499) 0 64 6334 := join (a:=0) (n:=32) (m:=32) (z:=32356) (w:=(-26022)) p28499x0_1 p28499x1_2
private theorem p28499x2_3 : Sum (page 28499) 64 32 (-33252) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28499x3_4 : Sum (page 28499) 96 32 23550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28499x4_5 : Sum (page 28499) 128 11 (-20549) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28499x3_5 : Sum (page 28499) 96 43 3001 := join (a:=96) (n:=32) (m:=11) (z:=23550) (w:=(-20549)) p28499x3_4 p28499x4_5
private theorem p28499x2_5 : Sum (page 28499) 64 75 (-30251) := join (a:=64) (n:=32) (m:=43) (z:=(-33252)) (w:=3001) p28499x2_3 p28499x3_5
private theorem p28499x0_5 : Sum (page 28499) 0 139 (-23917) := join (a:=0) (n:=64) (m:=75) (z:=6334) (w:=(-30251)) p28499x0_2 p28499x2_5
private theorem r28499 : Mixed 28499 28500 := rect_one (certify (K:=246) (blocks:=139) (s:=(-928)) (t:=(-23917)) (by decide +kernel) s28499x0_2 p28499x0_5 (by decide +kernel))
private theorem g28499 : Mixed 28500 28513 := from_sparse (skip_interval (n:=13) (w:=0x200380806040e8080a08048081604) (by decide +kernel))
private theorem s28513x0_1 : Sum (candidate 28513) 1 192 (-427) := checked (by decide +kernel)
private theorem s28513x1_2 : Sum (candidate 28513) 193 54 (-322) := checked (by decide +kernel)
private theorem s28513x0_2 : Sum (candidate 28513) 1 246 (-749) := join (a:=1) (n:=192) (m:=54) (z:=(-427)) (w:=(-322)) s28513x0_1 s28513x1_2
private theorem p28513x0_1 : Sum (page 28513) 0 32 32290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28513x1_2 : Sum (page 28513) 32 32 (-26013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28513x0_2 : Sum (page 28513) 0 64 6277 := join (a:=0) (n:=32) (m:=32) (z:=32290) (w:=(-26013)) p28513x0_1 p28513x1_2
private theorem p28513x2_3 : Sum (page 28513) 64 32 (-33310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28513x3_4 : Sum (page 28513) 96 32 23541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28513x4_5 : Sum (page 28513) 128 11 (-20604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28513x3_5 : Sum (page 28513) 96 43 2937 := join (a:=96) (n:=32) (m:=11) (z:=23541) (w:=(-20604)) p28513x3_4 p28513x4_5
private theorem p28513x2_5 : Sum (page 28513) 64 75 (-30373) := join (a:=64) (n:=32) (m:=43) (z:=(-33310)) (w:=2937) p28513x2_3 p28513x3_5
private theorem p28513x0_5 : Sum (page 28513) 0 139 (-24096) := join (a:=0) (n:=64) (m:=75) (z:=6277) (w:=(-30373)) p28513x0_2 p28513x2_5
private theorem r28513 : Mixed 28513 28514 := rect_one (certify (K:=246) (blocks:=139) (s:=(-749)) (t:=(-24096)) (by decide +kernel) s28513x0_2 p28513x0_5 (by decide +kernel))
private theorem g28513 : Mixed 28514 28517 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s28517x0_1 : Sum (candidate 28517) 1 192 (-387) := checked (by decide +kernel)
private theorem s28517x1_2 : Sum (candidate 28517) 193 54 (-380) := checked (by decide +kernel)
private theorem s28517x0_2 : Sum (candidate 28517) 1 246 (-767) := join (a:=1) (n:=192) (m:=54) (z:=(-387)) (w:=(-380)) s28517x0_1 s28517x1_2
private theorem p28517x0_1 : Sum (page 28517) 0 32 32276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28517x1_2 : Sum (page 28517) 32 32 (-26025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28517x0_2 : Sum (page 28517) 0 64 6251 := join (a:=0) (n:=32) (m:=32) (z:=32276) (w:=(-26025)) p28517x0_1 p28517x1_2
private theorem p28517x2_3 : Sum (page 28517) 64 32 (-33268) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28517x3_4 : Sum (page 28517) 96 32 23533 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28517x4_5 : Sum (page 28517) 128 11 (-20594) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28517x3_5 : Sum (page 28517) 96 43 2939 := join (a:=96) (n:=32) (m:=11) (z:=23533) (w:=(-20594)) p28517x3_4 p28517x4_5
private theorem p28517x2_5 : Sum (page 28517) 64 75 (-30329) := join (a:=64) (n:=32) (m:=43) (z:=(-33268)) (w:=2939) p28517x2_3 p28517x3_5
private theorem p28517x0_5 : Sum (page 28517) 0 139 (-24078) := join (a:=0) (n:=64) (m:=75) (z:=6251) (w:=(-30329)) p28517x0_2 p28517x2_5
private theorem r28517 : Mixed 28517 28518 := rect_one (certify (K:=246) (blocks:=139) (s:=(-767)) (t:=(-24078)) (by decide +kernel) s28517x0_2 p28517x0_5 (by decide +kernel))
private theorem g28517 : Mixed 28518 28537 := from_sparse (skip_interval (n:=19) (w:=0x200a0201810ce021784006020c8101602048209e02) (by decide +kernel))
private theorem s28537x0_1 : Sum (candidate 28537) 1 192 (-511) := checked (by decide +kernel)
private theorem s28537x1_2 : Sum (candidate 28537) 193 54 (-407) := checked (by decide +kernel)
private theorem s28537x0_2 : Sum (candidate 28537) 1 246 (-918) := join (a:=1) (n:=192) (m:=54) (z:=(-511)) (w:=(-407)) s28537x0_1 s28537x1_2
private theorem p28537x0_1 : Sum (page 28537) 0 32 32235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28537x1_2 : Sum (page 28537) 32 32 (-26015) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28537x0_2 : Sum (page 28537) 0 64 6220 := join (a:=0) (n:=32) (m:=32) (z:=32235) (w:=(-26015)) p28537x0_1 p28537x1_2
private theorem p28537x2_3 : Sum (page 28537) 64 32 (-33175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28537x3_4 : Sum (page 28537) 96 32 23580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28537x4_5 : Sum (page 28537) 128 11 (-20552) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28537x3_5 : Sum (page 28537) 96 43 3028 := join (a:=96) (n:=32) (m:=11) (z:=23580) (w:=(-20552)) p28537x3_4 p28537x4_5
private theorem p28537x2_5 : Sum (page 28537) 64 75 (-30147) := join (a:=64) (n:=32) (m:=43) (z:=(-33175)) (w:=3028) p28537x2_3 p28537x3_5
private theorem p28537x0_5 : Sum (page 28537) 0 139 (-23927) := join (a:=0) (n:=64) (m:=75) (z:=6220) (w:=(-30147)) p28537x0_2 p28537x2_5
private theorem r28537 : Mixed 28537 28538 := rect_one (certify (K:=246) (blocks:=139) (s:=(-918)) (t:=(-23927)) (by decide +kernel) s28537x0_2 p28537x0_5 (by decide +kernel))
private theorem g28537 : Mixed 28538 28541 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s28541x0_1 : Sum (candidate 28541) 1 192 (-521) := checked (by decide +kernel)
private theorem s28541x1_2 : Sum (candidate 28541) 193 54 (-398) := checked (by decide +kernel)
private theorem s28541x0_2 : Sum (candidate 28541) 1 246 (-919) := join (a:=1) (n:=192) (m:=54) (z:=(-521)) (w:=(-398)) s28541x0_1 s28541x1_2
private theorem p28541x0_1 : Sum (page 28541) 0 32 32268 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28541x1_2 : Sum (page 28541) 32 32 (-26047) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28541x0_2 : Sum (page 28541) 0 64 6221 := join (a:=0) (n:=32) (m:=32) (z:=32268) (w:=(-26047)) p28541x0_1 p28541x1_2
private theorem p28541x2_3 : Sum (page 28541) 64 32 (-33181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28541x3_4 : Sum (page 28541) 96 32 23582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28541x4_5 : Sum (page 28541) 128 11 (-20548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28541x3_5 : Sum (page 28541) 96 43 3034 := join (a:=96) (n:=32) (m:=11) (z:=23582) (w:=(-20548)) p28541x3_4 p28541x4_5
private theorem p28541x2_5 : Sum (page 28541) 64 75 (-30147) := join (a:=64) (n:=32) (m:=43) (z:=(-33181)) (w:=3034) p28541x2_3 p28541x3_5
private theorem p28541x0_5 : Sum (page 28541) 0 139 (-23926) := join (a:=0) (n:=64) (m:=75) (z:=6221) (w:=(-30147)) p28541x0_2 p28541x2_5
private theorem r28541 : Mixed 28541 28542 := rect_one (certify (K:=246) (blocks:=139) (s:=(-919)) (t:=(-23926)) (by decide +kernel) s28541x0_2 p28541x0_5 (by decide +kernel))
private theorem g28541 : Mixed 28542 28547 := from_sparse (skip_interval (n:=5) (w:=0x201a002202) (by decide +kernel))
private theorem s28547x0_1 : Sum (candidate 28547) 1 192 (-558) := checked (by decide +kernel)
private theorem s28547x1_2 : Sum (candidate 28547) 193 54 (-442) := checked (by decide +kernel)
private theorem s28547x0_2 : Sum (candidate 28547) 1 246 (-1000) := join (a:=1) (n:=192) (m:=54) (z:=(-558)) (w:=(-442)) s28547x0_1 s28547x1_2
private theorem p28547x0_1 : Sum (page 28547) 0 32 32237 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28547x1_2 : Sum (page 28547) 32 32 (-25977) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28547x0_2 : Sum (page 28547) 0 64 6260 := join (a:=0) (n:=32) (m:=32) (z:=32237) (w:=(-25977)) p28547x0_1 p28547x1_2
private theorem p28547x2_3 : Sum (page 28547) 64 32 (-33129) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28547x3_4 : Sum (page 28547) 96 32 23574 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28547x4_5 : Sum (page 28547) 128 11 (-20550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28547x3_5 : Sum (page 28547) 96 43 3024 := join (a:=96) (n:=32) (m:=11) (z:=23574) (w:=(-20550)) p28547x3_4 p28547x4_5
private theorem p28547x2_5 : Sum (page 28547) 64 75 (-30105) := join (a:=64) (n:=32) (m:=43) (z:=(-33129)) (w:=3024) p28547x2_3 p28547x3_5
private theorem p28547x0_5 : Sum (page 28547) 0 139 (-23845) := join (a:=0) (n:=64) (m:=75) (z:=6260) (w:=(-30105)) p28547x0_2 p28547x2_5
private theorem r28547 : Mixed 28547 28548 := rect_one (certify (K:=246) (blocks:=139) (s:=(-1000)) (t:=(-23845)) (by decide +kernel) s28547x0_2 p28547x0_5 (by decide +kernel))
private theorem g28547 : Mixed 28548 28549 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s28549x0_1 : Sum (candidate 28549) 1 192 (-562) := checked (by decide +kernel)
private theorem s28549x1_2 : Sum (candidate 28549) 193 54 (-457) := checked (by decide +kernel)
private theorem s28549x0_2 : Sum (candidate 28549) 1 246 (-1019) := join (a:=1) (n:=192) (m:=54) (z:=(-562)) (w:=(-457)) s28549x0_1 s28549x1_2
private theorem p28549x0_1 : Sum (page 28549) 0 32 32259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28549x1_2 : Sum (page 28549) 32 32 (-25983) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28549x0_2 : Sum (page 28549) 0 64 6276 := join (a:=0) (n:=32) (m:=32) (z:=32259) (w:=(-25983)) p28549x0_1 p28549x1_2
private theorem p28549x2_3 : Sum (page 28549) 64 32 (-33124) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28549x3_4 : Sum (page 28549) 96 32 23570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28549x4_5 : Sum (page 28549) 128 11 (-20548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28549x3_5 : Sum (page 28549) 96 43 3022 := join (a:=96) (n:=32) (m:=11) (z:=23570) (w:=(-20548)) p28549x3_4 p28549x4_5
private theorem p28549x2_5 : Sum (page 28549) 64 75 (-30102) := join (a:=64) (n:=32) (m:=43) (z:=(-33124)) (w:=3022) p28549x2_3 p28549x3_5
private theorem p28549x0_5 : Sum (page 28549) 0 139 (-23826) := join (a:=0) (n:=64) (m:=75) (z:=6276) (w:=(-30102)) p28549x0_2 p28549x2_5
private theorem r28549 : Mixed 28549 28550 := rect_one (certify (K:=246) (blocks:=139) (s:=(-1019)) (t:=(-23826)) (by decide +kernel) s28549x0_2 p28549x0_5 (by decide +kernel))
private theorem g28549 : Mixed 28550 28559 := from_sparse (skip_interval (n:=9) (w:=0x2048100a02038200602) (by decide +kernel))
private theorem s28559x0_1 : Sum (candidate 28559) 1 192 (-505) := checked (by decide +kernel)
private theorem s28559x1_2 : Sum (candidate 28559) 193 54 (-432) := checked (by decide +kernel)
private theorem s28559x0_2 : Sum (candidate 28559) 1 246 (-937) := join (a:=1) (n:=192) (m:=54) (z:=(-505)) (w:=(-432)) s28559x0_1 s28559x1_2
private theorem p28559x0_1 : Sum (page 28559) 0 32 32209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28559x1_2 : Sum (page 28559) 32 32 (-25971) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28559x0_2 : Sum (page 28559) 0 64 6238 := join (a:=0) (n:=32) (m:=32) (z:=32209) (w:=(-25971)) p28559x0_1 p28559x1_2
private theorem p28559x2_3 : Sum (page 28559) 64 32 (-33131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28559x3_4 : Sum (page 28559) 96 32 23507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28559x4_5 : Sum (page 28559) 128 11 (-20522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28559x3_5 : Sum (page 28559) 96 43 2985 := join (a:=96) (n:=32) (m:=11) (z:=23507) (w:=(-20522)) p28559x3_4 p28559x4_5
private theorem p28559x2_5 : Sum (page 28559) 64 75 (-30146) := join (a:=64) (n:=32) (m:=43) (z:=(-33131)) (w:=2985) p28559x2_3 p28559x3_5
private theorem p28559x0_5 : Sum (page 28559) 0 139 (-23908) := join (a:=0) (n:=64) (m:=75) (z:=6238) (w:=(-30146)) p28559x0_2 p28559x2_5
private theorem r28559 : Mixed 28559 28560 := rect_one (certify (K:=246) (blocks:=139) (s:=(-937)) (t:=(-23908)) (by decide +kernel) s28559x0_2 p28559x0_5 (by decide +kernel))
private theorem g28559 : Mixed 28560 28561 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s28561x0_1 : Sum (candidate 28561) 1 192 (-508) := checked (by decide +kernel)
private theorem s28561x1_2 : Sum (candidate 28561) 193 53 (-344) := checked (by decide +kernel)
private theorem s28561x0_2 : Sum (candidate 28561) 1 245 (-852) := join (a:=1) (n:=192) (m:=53) (z:=(-508)) (w:=(-344)) s28561x0_1 s28561x1_2
private theorem p28561x0_1 : Sum (page 28561) 0 32 32261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28561x1_2 : Sum (page 28561) 32 32 (-25959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28561x0_2 : Sum (page 28561) 0 64 6302 := join (a:=0) (n:=32) (m:=32) (z:=32261) (w:=(-25959)) p28561x0_1 p28561x1_2
private theorem p28561x2_3 : Sum (page 28561) 64 32 (-33172) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28561x3_4 : Sum (page 28561) 96 32 23495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28561x4_5 : Sum (page 28561) 128 11 (-20517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28561x3_5 : Sum (page 28561) 96 43 2978 := join (a:=96) (n:=32) (m:=11) (z:=23495) (w:=(-20517)) p28561x3_4 p28561x4_5
private theorem p28561x2_5 : Sum (page 28561) 64 75 (-30194) := join (a:=64) (n:=32) (m:=43) (z:=(-33172)) (w:=2978) p28561x2_3 p28561x3_5
private theorem p28561x0_5 : Sum (page 28561) 0 139 (-23892) := join (a:=0) (n:=64) (m:=75) (z:=6302) (w:=(-30194)) p28561x0_2 p28561x2_5
private theorem r28561 : Mixed 28561 28562 := rect_one (certify (K:=245) (blocks:=139) (s:=(-852)) (t:=(-23892)) (by decide +kernel) s28561x0_2 p28561x0_5 (by decide +kernel))
private theorem g28561 : Mixed 28562 28571 := from_sparse (skip_interval (n:=9) (w:=0x2018206202028100602) (by decide +kernel))
private theorem s28571x0_1 : Sum (candidate 28571) 1 192 (-451) := checked (by decide +kernel)
private theorem s28571x1_2 : Sum (candidate 28571) 193 53 (-345) := checked (by decide +kernel)
private theorem s28571x0_2 : Sum (candidate 28571) 1 245 (-796) := join (a:=1) (n:=192) (m:=53) (z:=(-451)) (w:=(-345)) s28571x0_1 s28571x1_2
private theorem p28571x0_1 : Sum (page 28571) 0 32 32246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28571x1_2 : Sum (page 28571) 32 32 (-26034) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28571x0_2 : Sum (page 28571) 0 64 6212 := join (a:=0) (n:=32) (m:=32) (z:=32246) (w:=(-26034)) p28571x0_1 p28571x1_2
private theorem p28571x2_3 : Sum (page 28571) 64 32 (-33157) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28571x3_4 : Sum (page 28571) 96 32 23526 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28571x4_5 : Sum (page 28571) 128 11 (-20529) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28571x3_5 : Sum (page 28571) 96 43 2997 := join (a:=96) (n:=32) (m:=11) (z:=23526) (w:=(-20529)) p28571x3_4 p28571x4_5
private theorem p28571x2_5 : Sum (page 28571) 64 75 (-30160) := join (a:=64) (n:=32) (m:=43) (z:=(-33157)) (w:=2997) p28571x2_3 p28571x3_5
private theorem p28571x0_5 : Sum (page 28571) 0 139 (-23948) := join (a:=0) (n:=64) (m:=75) (z:=6212) (w:=(-30160)) p28571x0_2 p28571x2_5
private theorem r28571 : Mixed 28571 28572 := rect_one (certify (K:=245) (blocks:=139) (s:=(-796)) (t:=(-23948)) (by decide +kernel) s28571x0_2 p28571x0_5 (by decide +kernel))
private theorem g28571 : Mixed 28572 28573 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s28573x0_1 : Sum (candidate 28573) 1 192 (-423) := checked (by decide +kernel)
private theorem s28573x1_2 : Sum (candidate 28573) 193 53 (-368) := checked (by decide +kernel)
private theorem s28573x0_2 : Sum (candidate 28573) 1 245 (-791) := join (a:=1) (n:=192) (m:=53) (z:=(-423)) (w:=(-368)) s28573x0_1 s28573x1_2
private theorem p28573x0_1 : Sum (page 28573) 0 32 32218 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28573x1_2 : Sum (page 28573) 32 32 (-26025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28573x0_2 : Sum (page 28573) 0 64 6193 := join (a:=0) (n:=32) (m:=32) (z:=32218) (w:=(-26025)) p28573x0_1 p28573x1_2
private theorem p28573x2_3 : Sum (page 28573) 64 32 (-33141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28573x3_4 : Sum (page 28573) 96 32 23525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28573x4_5 : Sum (page 28573) 128 11 (-20530) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28573x3_5 : Sum (page 28573) 96 43 2995 := join (a:=96) (n:=32) (m:=11) (z:=23525) (w:=(-20530)) p28573x3_4 p28573x4_5
private theorem p28573x2_5 : Sum (page 28573) 64 75 (-30146) := join (a:=64) (n:=32) (m:=43) (z:=(-33141)) (w:=2995) p28573x2_3 p28573x3_5
private theorem p28573x0_5 : Sum (page 28573) 0 139 (-23953) := join (a:=0) (n:=64) (m:=75) (z:=6193) (w:=(-30146)) p28573x0_2 p28573x2_5
private theorem r28573 : Mixed 28573 28574 := rect_one (certify (K:=245) (blocks:=139) (s:=(-791)) (t:=(-23953)) (by decide +kernel) s28573x0_2 p28573x0_5 (by decide +kernel))
private theorem g28573 : Mixed 28574 28579 := from_sparse (skip_interval (n:=5) (w:=0x2088801202) (by decide +kernel))
private theorem s28579x0_1 : Sum (candidate 28579) 1 192 (-507) := checked (by decide +kernel)
private theorem s28579x1_2 : Sum (candidate 28579) 193 53 (-338) := checked (by decide +kernel)
private theorem s28579x0_2 : Sum (candidate 28579) 1 245 (-845) := join (a:=1) (n:=192) (m:=53) (z:=(-507)) (w:=(-338)) s28579x0_1 s28579x1_2
private theorem p28579x0_1 : Sum (page 28579) 0 32 32244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28579x1_2 : Sum (page 28579) 32 32 (-26006) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28579x0_2 : Sum (page 28579) 0 64 6238 := join (a:=0) (n:=32) (m:=32) (z:=32244) (w:=(-26006)) p28579x0_1 p28579x1_2
private theorem p28579x2_3 : Sum (page 28579) 64 32 (-33171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28579x3_4 : Sum (page 28579) 96 32 23549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28579x4_5 : Sum (page 28579) 128 11 (-20515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28579x3_5 : Sum (page 28579) 96 43 3034 := join (a:=96) (n:=32) (m:=11) (z:=23549) (w:=(-20515)) p28579x3_4 p28579x4_5
private theorem p28579x2_5 : Sum (page 28579) 64 75 (-30137) := join (a:=64) (n:=32) (m:=43) (z:=(-33171)) (w:=3034) p28579x2_3 p28579x3_5
private theorem p28579x0_5 : Sum (page 28579) 0 139 (-23899) := join (a:=0) (n:=64) (m:=75) (z:=6238) (w:=(-30137)) p28579x0_2 p28579x2_5
private theorem r28579 : Mixed 28579 28580 := rect_one (certify (K:=245) (blocks:=139) (s:=(-845)) (t:=(-23899)) (by decide +kernel) s28579x0_2 p28579x0_5 (by decide +kernel))
private theorem g28579 : Mixed 28580 28591 := from_sparse (skip_interval (n:=11) (w:=0x81604018080a08328080604) (by decide +kernel))
private theorem s28591x0_1 : Sum (candidate 28591) 1 192 (-560) := checked (by decide +kernel)
private theorem s28591x1_2 : Sum (candidate 28591) 193 53 (-335) := checked (by decide +kernel)
private theorem s28591x0_2 : Sum (candidate 28591) 1 245 (-895) := join (a:=1) (n:=192) (m:=53) (z:=(-560)) (w:=(-335)) s28591x0_1 s28591x1_2
private theorem p28591x0_1 : Sum (page 28591) 0 32 32174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28591x1_2 : Sum (page 28591) 32 32 (-25896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28591x0_2 : Sum (page 28591) 0 64 6278 := join (a:=0) (n:=32) (m:=32) (z:=32174) (w:=(-25896)) p28591x0_1 p28591x1_2
private theorem p28591x2_3 : Sum (page 28591) 64 32 (-33116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28591x3_4 : Sum (page 28591) 96 32 23485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28591x4_5 : Sum (page 28591) 128 11 (-20496) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28591x3_5 : Sum (page 28591) 96 43 2989 := join (a:=96) (n:=32) (m:=11) (z:=23485) (w:=(-20496)) p28591x3_4 p28591x4_5
private theorem p28591x2_5 : Sum (page 28591) 64 75 (-30127) := join (a:=64) (n:=32) (m:=43) (z:=(-33116)) (w:=2989) p28591x2_3 p28591x3_5
private theorem p28591x0_5 : Sum (page 28591) 0 139 (-23849) := join (a:=0) (n:=64) (m:=75) (z:=6278) (w:=(-30127)) p28591x0_2 p28591x2_5
private theorem r28591 : Mixed 28591 28592 := rect_one (certify (K:=245) (blocks:=139) (s:=(-895)) (t:=(-23849)) (by decide +kernel) s28591x0_2 p28591x0_5 (by decide +kernel))
private theorem g28591 : Mixed 28592 28597 := from_sparse (skip_interval (n:=5) (w:=0x402808a210) (by decide +kernel))
private theorem s28597x0_1 : Sum (candidate 28597) 1 192 (-567) := checked (by decide +kernel)
private theorem s28597x1_2 : Sum (candidate 28597) 193 53 (-313) := checked (by decide +kernel)
private theorem s28597x0_2 : Sum (candidate 28597) 1 245 (-880) := join (a:=1) (n:=192) (m:=53) (z:=(-567)) (w:=(-313)) s28597x0_1 s28597x1_2
private theorem p28597x0_1 : Sum (page 28597) 0 32 32217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28597x1_2 : Sum (page 28597) 32 32 (-25900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28597x0_2 : Sum (page 28597) 0 64 6317 := join (a:=0) (n:=32) (m:=32) (z:=32217) (w:=(-25900)) p28597x0_1 p28597x1_2
private theorem p28597x2_3 : Sum (page 28597) 64 32 (-33115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28597x3_4 : Sum (page 28597) 96 32 23457 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28597x4_5 : Sum (page 28597) 128 11 (-20523) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28597x3_5 : Sum (page 28597) 96 43 2934 := join (a:=96) (n:=32) (m:=11) (z:=23457) (w:=(-20523)) p28597x3_4 p28597x4_5
private theorem p28597x2_5 : Sum (page 28597) 64 75 (-30181) := join (a:=64) (n:=32) (m:=43) (z:=(-33115)) (w:=2934) p28597x2_3 p28597x3_5
private theorem p28597x0_5 : Sum (page 28597) 0 139 (-23864) := join (a:=0) (n:=64) (m:=75) (z:=6317) (w:=(-30181)) p28597x0_2 p28597x2_5
private theorem r28597 : Mixed 28597 28598 := rect_one (certify (K:=245) (blocks:=139) (s:=(-880)) (t:=(-23864)) (by decide +kernel) s28597x0_2 p28597x0_5 (by decide +kernel))
private theorem g28597 : Mixed 28598 28603 := from_sparse (skip_interval (n:=5) (w:=0x2128200602) (by decide +kernel))
private theorem s28603x0_1 : Sum (candidate 28603) 1 192 (-594) := checked (by decide +kernel)
private theorem s28603x1_2 : Sum (candidate 28603) 193 53 (-329) := checked (by decide +kernel)
private theorem s28603x0_2 : Sum (candidate 28603) 1 245 (-923) := join (a:=1) (n:=192) (m:=53) (z:=(-594)) (w:=(-329)) s28603x0_1 s28603x1_2
private theorem p28603x0_1 : Sum (page 28603) 0 32 32226 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28603x1_2 : Sum (page 28603) 32 32 (-25940) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28603x0_2 : Sum (page 28603) 0 64 6286 := join (a:=0) (n:=32) (m:=32) (z:=32226) (w:=(-25940)) p28603x0_1 p28603x1_2
private theorem p28603x2_3 : Sum (page 28603) 64 32 (-33087) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28603x3_4 : Sum (page 28603) 96 32 23463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28603x4_5 : Sum (page 28603) 128 11 (-20483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28603x3_5 : Sum (page 28603) 96 43 2980 := join (a:=96) (n:=32) (m:=11) (z:=23463) (w:=(-20483)) p28603x3_4 p28603x4_5
private theorem p28603x2_5 : Sum (page 28603) 64 75 (-30107) := join (a:=64) (n:=32) (m:=43) (z:=(-33087)) (w:=2980) p28603x2_3 p28603x3_5
private theorem p28603x0_5 : Sum (page 28603) 0 139 (-23821) := join (a:=0) (n:=64) (m:=75) (z:=6286) (w:=(-30107)) p28603x0_2 p28603x2_5
private theorem r28603 : Mixed 28603 28604 := rect_one (certify (K:=245) (blocks:=139) (s:=(-923)) (t:=(-23821)) (by decide +kernel) s28603x0_2 p28603x0_5 (by decide +kernel))
private theorem g28603 : Mixed 28604 28607 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s28607x0_1 : Sum (candidate 28607) 1 192 (-577) := checked (by decide +kernel)
private theorem s28607x1_2 : Sum (candidate 28607) 193 53 (-326) := checked (by decide +kernel)
private theorem s28607x0_2 : Sum (candidate 28607) 1 245 (-903) := join (a:=1) (n:=192) (m:=53) (z:=(-577)) (w:=(-326)) s28607x0_1 s28607x1_2
private theorem p28607x0_1 : Sum (page 28607) 0 32 32200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28607x1_2 : Sum (page 28607) 32 32 (-25967) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28607x0_2 : Sum (page 28607) 0 64 6233 := join (a:=0) (n:=32) (m:=32) (z:=32200) (w:=(-25967)) p28607x0_1 p28607x1_2
private theorem p28607x2_3 : Sum (page 28607) 64 32 (-33065) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28607x3_4 : Sum (page 28607) 96 32 23455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28607x4_5 : Sum (page 28607) 128 11 (-20464) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28607x3_5 : Sum (page 28607) 96 43 2991 := join (a:=96) (n:=32) (m:=11) (z:=23455) (w:=(-20464)) p28607x3_4 p28607x4_5
private theorem p28607x2_5 : Sum (page 28607) 64 75 (-30074) := join (a:=64) (n:=32) (m:=43) (z:=(-33065)) (w:=2991) p28607x2_3 p28607x3_5
private theorem p28607x0_5 : Sum (page 28607) 0 139 (-23841) := join (a:=0) (n:=64) (m:=75) (z:=6233) (w:=(-30074)) p28607x0_2 p28607x2_5
private theorem r28607 : Mixed 28607 28608 := rect_one (certify (K:=245) (blocks:=139) (s:=(-903)) (t:=(-23841)) (by decide +kernel) s28607x0_2 p28607x0_5 (by decide +kernel))
private theorem g28607 : Mixed 28608 28619 := from_sparse (skip_interval (n:=11) (w:=0x80608028081a04048080e40) (by decide +kernel))
private theorem s28619x0_1 : Sum (candidate 28619) 1 192 (-499) := checked (by decide +kernel)
private theorem s28619x1_2 : Sum (candidate 28619) 193 53 (-354) := checked (by decide +kernel)
private theorem s28619x0_2 : Sum (candidate 28619) 1 245 (-853) := join (a:=1) (n:=192) (m:=53) (z:=(-499)) (w:=(-354)) s28619x0_1 s28619x1_2
private theorem p28619x0_1 : Sum (page 28619) 0 32 32205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28619x1_2 : Sum (page 28619) 32 32 (-25982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28619x0_2 : Sum (page 28619) 0 64 6223 := join (a:=0) (n:=32) (m:=32) (z:=32205) (w:=(-25982)) p28619x0_1 p28619x1_2
private theorem p28619x2_3 : Sum (page 28619) 64 32 (-33094) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28619x3_4 : Sum (page 28619) 96 32 23463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28619x4_5 : Sum (page 28619) 128 11 (-20483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28619x3_5 : Sum (page 28619) 96 43 2980 := join (a:=96) (n:=32) (m:=11) (z:=23463) (w:=(-20483)) p28619x3_4 p28619x4_5
private theorem p28619x2_5 : Sum (page 28619) 64 75 (-30114) := join (a:=64) (n:=32) (m:=43) (z:=(-33094)) (w:=2980) p28619x2_3 p28619x3_5
private theorem p28619x0_5 : Sum (page 28619) 0 139 (-23891) := join (a:=0) (n:=64) (m:=75) (z:=6223) (w:=(-30114)) p28619x0_2 p28619x2_5
private theorem r28619 : Mixed 28619 28620 := rect_one (certify (K:=245) (blocks:=139) (s:=(-853)) (t:=(-23891)) (by decide +kernel) s28619x0_2 p28619x0_5 (by decide +kernel))
private theorem g28619 : Mixed 28620 28621 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s28621x0_1 : Sum (candidate 28621) 1 192 (-468) := checked (by decide +kernel)
private theorem s28621x1_2 : Sum (candidate 28621) 193 53 (-358) := checked (by decide +kernel)
private theorem s28621x0_2 : Sum (candidate 28621) 1 245 (-826) := join (a:=1) (n:=192) (m:=53) (z:=(-468)) (w:=(-358)) s28621x0_1 s28621x1_2
private theorem p28621x0_1 : Sum (page 28621) 0 32 32172 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28621x1_2 : Sum (page 28621) 32 32 (-25947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28621x0_2 : Sum (page 28621) 0 64 6225 := join (a:=0) (n:=32) (m:=32) (z:=32172) (w:=(-25947)) p28621x0_1 p28621x1_2
private theorem p28621x2_3 : Sum (page 28621) 64 32 (-33131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28621x3_4 : Sum (page 28621) 96 32 23472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28621x4_5 : Sum (page 28621) 128 11 (-20484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28621x3_5 : Sum (page 28621) 96 43 2988 := join (a:=96) (n:=32) (m:=11) (z:=23472) (w:=(-20484)) p28621x3_4 p28621x4_5
private theorem p28621x2_5 : Sum (page 28621) 64 75 (-30143) := join (a:=64) (n:=32) (m:=43) (z:=(-33131)) (w:=2988) p28621x2_3 p28621x3_5
private theorem p28621x0_5 : Sum (page 28621) 0 139 (-23918) := join (a:=0) (n:=64) (m:=75) (z:=6225) (w:=(-30143)) p28621x0_2 p28621x2_5
private theorem r28621 : Mixed 28621 28622 := rect_one (certify (K:=245) (blocks:=139) (s:=(-826)) (t:=(-23918)) (by decide +kernel) s28621x0_2 p28621x0_5 (by decide +kernel))
private theorem g28621 : Mixed 28622 28627 := from_sparse (skip_interval (n:=5) (w:=0x23e8400602) (by decide +kernel))
private theorem s28627x0_1 : Sum (candidate 28627) 1 192 (-546) := checked (by decide +kernel)
private theorem s28627x1_2 : Sum (candidate 28627) 193 53 (-385) := checked (by decide +kernel)
private theorem s28627x0_2 : Sum (candidate 28627) 1 245 (-931) := join (a:=1) (n:=192) (m:=53) (z:=(-546)) (w:=(-385)) s28627x0_1 s28627x1_2
private theorem p28627x0_1 : Sum (page 28627) 0 32 32209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28627x1_2 : Sum (page 28627) 32 32 (-25907) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28627x0_2 : Sum (page 28627) 0 64 6302 := join (a:=0) (n:=32) (m:=32) (z:=32209) (w:=(-25907)) p28627x0_1 p28627x1_2
private theorem p28627x2_3 : Sum (page 28627) 64 32 (-33120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28627x3_4 : Sum (page 28627) 96 32 23523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28627x4_5 : Sum (page 28627) 128 11 (-20518) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28627x3_5 : Sum (page 28627) 96 43 3005 := join (a:=96) (n:=32) (m:=11) (z:=23523) (w:=(-20518)) p28627x3_4 p28627x4_5
private theorem p28627x2_5 : Sum (page 28627) 64 75 (-30115) := join (a:=64) (n:=32) (m:=43) (z:=(-33120)) (w:=3005) p28627x2_3 p28627x3_5
private theorem p28627x0_5 : Sum (page 28627) 0 139 (-23813) := join (a:=0) (n:=64) (m:=75) (z:=6302) (w:=(-30115)) p28627x0_2 p28627x2_5
private theorem r28627 : Mixed 28627 28628 := rect_one (certify (K:=245) (blocks:=139) (s:=(-931)) (t:=(-23813)) (by decide +kernel) s28627x0_2 p28627x0_5 (by decide +kernel))
private theorem g28627 : Mixed 28628 28631 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s28631x0_1 : Sum (candidate 28631) 1 192 (-549) := checked (by decide +kernel)
private theorem s28631x1_2 : Sum (candidate 28631) 193 53 (-385) := checked (by decide +kernel)
private theorem s28631x0_2 : Sum (candidate 28631) 1 245 (-934) := join (a:=1) (n:=192) (m:=53) (z:=(-549)) (w:=(-385)) s28631x0_1 s28631x1_2
private theorem p28631x0_1 : Sum (page 28631) 0 32 32192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28631x1_2 : Sum (page 28631) 32 32 (-25911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28631x0_2 : Sum (page 28631) 0 64 6281 := join (a:=0) (n:=32) (m:=32) (z:=32192) (w:=(-25911)) p28631x0_1 p28631x1_2
private theorem p28631x2_3 : Sum (page 28631) 64 32 (-33110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28631x3_4 : Sum (page 28631) 96 32 23537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28631x4_5 : Sum (page 28631) 128 11 (-20518) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28631x3_5 : Sum (page 28631) 96 43 3019 := join (a:=96) (n:=32) (m:=11) (z:=23537) (w:=(-20518)) p28631x3_4 p28631x4_5
private theorem p28631x2_5 : Sum (page 28631) 64 75 (-30091) := join (a:=64) (n:=32) (m:=43) (z:=(-33110)) (w:=3019) p28631x2_3 p28631x3_5
private theorem p28631x0_5 : Sum (page 28631) 0 139 (-23810) := join (a:=0) (n:=64) (m:=75) (z:=6281) (w:=(-30091)) p28631x0_2 p28631x2_5
private theorem r28631 : Mixed 28631 28632 := rect_one (certify (K:=245) (blocks:=139) (s:=(-934)) (t:=(-23810)) (by decide +kernel) s28631x0_2 p28631x0_5 (by decide +kernel))
private theorem g28631 : Mixed 28632 28643 := from_sparse (skip_interval (n:=11) (w:=0x80620068080e04018081608) (by decide +kernel))
private theorem s28643x0_1 : Sum (candidate 28643) 1 192 (-523) := checked (by decide +kernel)
private theorem s28643x1_2 : Sum (candidate 28643) 193 53 (-367) := checked (by decide +kernel)
private theorem s28643x0_2 : Sum (candidate 28643) 1 245 (-890) := join (a:=1) (n:=192) (m:=53) (z:=(-523)) (w:=(-367)) s28643x0_1 s28643x1_2
private theorem p28643x0_1 : Sum (page 28643) 0 32 32164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28643x1_2 : Sum (page 28643) 32 32 (-25918) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28643x0_2 : Sum (page 28643) 0 64 6246 := join (a:=0) (n:=32) (m:=32) (z:=32164) (w:=(-25918)) p28643x0_1 p28643x1_2
private theorem p28643x2_3 : Sum (page 28643) 64 32 (-33106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28643x3_4 : Sum (page 28643) 96 32 23490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28643x4_5 : Sum (page 28643) 128 11 (-20484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28643x3_5 : Sum (page 28643) 96 43 3006 := join (a:=96) (n:=32) (m:=11) (z:=23490) (w:=(-20484)) p28643x3_4 p28643x4_5
private theorem p28643x2_5 : Sum (page 28643) 64 75 (-30100) := join (a:=64) (n:=32) (m:=43) (z:=(-33106)) (w:=3006) p28643x2_3 p28643x3_5
private theorem p28643x0_5 : Sum (page 28643) 0 139 (-23854) := join (a:=0) (n:=64) (m:=75) (z:=6246) (w:=(-30100)) p28643x0_2 p28643x2_5
private theorem r28643 : Mixed 28643 28644 := rect_one (certify (K:=245) (blocks:=139) (s:=(-890)) (t:=(-23854)) (by decide +kernel) s28643x0_2 p28643x0_5 (by decide +kernel))
private theorem g28643 : Mixed 28644 28649 := from_sparse (skip_interval (n:=5) (w:=0x80d8080a04) (by decide +kernel))
private theorem s28649x0_1 : Sum (candidate 28649) 1 192 (-464) := checked (by decide +kernel)
private theorem s28649x1_2 : Sum (candidate 28649) 193 53 (-418) := checked (by decide +kernel)
private theorem s28649x0_2 : Sum (candidate 28649) 1 245 (-882) := join (a:=1) (n:=192) (m:=53) (z:=(-464)) (w:=(-418)) s28649x0_1 s28649x1_2
private theorem p28649x0_1 : Sum (page 28649) 0 32 32134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28649x1_2 : Sum (page 28649) 32 32 (-25884) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28649x0_2 : Sum (page 28649) 0 64 6250 := join (a:=0) (n:=32) (m:=32) (z:=32134) (w:=(-25884)) p28649x0_1 p28649x1_2
private theorem p28649x2_3 : Sum (page 28649) 64 32 (-33079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28649x3_4 : Sum (page 28649) 96 32 23447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28649x4_5 : Sum (page 28649) 128 11 (-20480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28649x3_5 : Sum (page 28649) 96 43 2967 := join (a:=96) (n:=32) (m:=11) (z:=23447) (w:=(-20480)) p28649x3_4 p28649x4_5
private theorem p28649x2_5 : Sum (page 28649) 64 75 (-30112) := join (a:=64) (n:=32) (m:=43) (z:=(-33079)) (w:=2967) p28649x2_3 p28649x3_5
private theorem p28649x0_5 : Sum (page 28649) 0 139 (-23862) := join (a:=0) (n:=64) (m:=75) (z:=6250) (w:=(-30112)) p28649x0_2 p28649x2_5
private theorem r28649 : Mixed 28649 28650 := rect_one (certify (K:=245) (blocks:=139) (s:=(-882)) (t:=(-23862)) (by decide +kernel) s28649x0_2 p28649x0_5 (by decide +kernel))
private theorem g28649 : Mixed 28650 28657 := from_sparse (skip_interval (n:=7) (w:=0x400a02018100e02) (by decide +kernel))
private theorem s28657x0_1 : Sum (candidate 28657) 1 192 (-461) := checked (by decide +kernel)
private theorem s28657x1_2 : Sum (candidate 28657) 193 53 (-440) := checked (by decide +kernel)
private theorem s28657x0_2 : Sum (candidate 28657) 1 245 (-901) := join (a:=1) (n:=192) (m:=53) (z:=(-461)) (w:=(-440)) s28657x0_1 s28657x1_2
private theorem p28657x0_1 : Sum (page 28657) 0 32 32119 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28657x1_2 : Sum (page 28657) 32 32 (-25975) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28657x0_2 : Sum (page 28657) 0 64 6144 := join (a:=0) (n:=32) (m:=32) (z:=32119) (w:=(-25975)) p28657x0_1 p28657x1_2
private theorem p28657x2_3 : Sum (page 28657) 64 32 (-32975) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28657x3_4 : Sum (page 28657) 96 32 23453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28657x4_5 : Sum (page 28657) 128 11 (-20465) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28657x3_5 : Sum (page 28657) 96 43 2988 := join (a:=96) (n:=32) (m:=11) (z:=23453) (w:=(-20465)) p28657x3_4 p28657x4_5
private theorem p28657x2_5 : Sum (page 28657) 64 75 (-29987) := join (a:=64) (n:=32) (m:=43) (z:=(-32975)) (w:=2988) p28657x2_3 p28657x3_5
private theorem p28657x0_5 : Sum (page 28657) 0 139 (-23843) := join (a:=0) (n:=64) (m:=75) (z:=6144) (w:=(-29987)) p28657x0_2 p28657x2_5
private theorem r28657 : Mixed 28657 28658 := rect_one (certify (K:=245) (blocks:=139) (s:=(-901)) (t:=(-23843)) (by decide +kernel) s28657x0_2 p28657x0_5 (by decide +kernel))
private theorem g28657 : Mixed 28658 28661 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s28661x0_1 : Sum (candidate 28661) 1 192 (-465) := checked (by decide +kernel)
private theorem s28661x1_2 : Sum (candidate 28661) 193 53 (-445) := checked (by decide +kernel)
private theorem s28661x0_2 : Sum (candidate 28661) 1 245 (-910) := join (a:=1) (n:=192) (m:=53) (z:=(-465)) (w:=(-445)) s28661x0_1 s28661x1_2
private theorem p28661x0_1 : Sum (page 28661) 0 32 32133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28661x1_2 : Sum (page 28661) 32 32 (-25982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28661x0_2 : Sum (page 28661) 0 64 6151 := join (a:=0) (n:=32) (m:=32) (z:=32133) (w:=(-25982)) p28661x0_1 p28661x1_2
private theorem p28661x2_3 : Sum (page 28661) 64 32 (-32989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28661x3_4 : Sum (page 28661) 96 32 23474 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28661x4_5 : Sum (page 28661) 128 11 (-20470) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28661x3_5 : Sum (page 28661) 96 43 3004 := join (a:=96) (n:=32) (m:=11) (z:=23474) (w:=(-20470)) p28661x3_4 p28661x4_5
private theorem p28661x2_5 : Sum (page 28661) 64 75 (-29985) := join (a:=64) (n:=32) (m:=43) (z:=(-32989)) (w:=3004) p28661x2_3 p28661x3_5
private theorem p28661x0_5 : Sum (page 28661) 0 139 (-23834) := join (a:=0) (n:=64) (m:=75) (z:=6151) (w:=(-29985)) p28661x0_2 p28661x2_5
private theorem r28661 : Mixed 28661 28662 := rect_one (certify (K:=245) (blocks:=139) (s:=(-910)) (t:=(-23834)) (by decide +kernel) s28661x0_2 p28661x0_5 (by decide +kernel))
private theorem g28661 : Mixed 28662 28663 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s28663x0_1 : Sum (candidate 28663) 1 192 (-439) := checked (by decide +kernel)
private theorem s28663x1_2 : Sum (candidate 28663) 193 53 (-458) := checked (by decide +kernel)
private theorem s28663x0_2 : Sum (candidate 28663) 1 245 (-897) := join (a:=1) (n:=192) (m:=53) (z:=(-439)) (w:=(-458)) s28663x0_1 s28663x1_2
private theorem p28663x0_1 : Sum (page 28663) 0 32 32113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28663x1_2 : Sum (page 28663) 32 32 (-25945) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28663x0_2 : Sum (page 28663) 0 64 6168 := join (a:=0) (n:=32) (m:=32) (z:=32113) (w:=(-25945)) p28663x0_1 p28663x1_2
private theorem p28663x2_3 : Sum (page 28663) 64 32 (-33008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28663x3_4 : Sum (page 28663) 96 32 23463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28663x4_5 : Sum (page 28663) 128 11 (-20470) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28663x3_5 : Sum (page 28663) 96 43 2993 := join (a:=96) (n:=32) (m:=11) (z:=23463) (w:=(-20470)) p28663x3_4 p28663x4_5
private theorem p28663x2_5 : Sum (page 28663) 64 75 (-30015) := join (a:=64) (n:=32) (m:=43) (z:=(-33008)) (w:=2993) p28663x2_3 p28663x3_5
private theorem p28663x0_5 : Sum (page 28663) 0 139 (-23847) := join (a:=0) (n:=64) (m:=75) (z:=6168) (w:=(-30015)) p28663x0_2 p28663x2_5
private theorem r28663 : Mixed 28663 28664 := rect_one (certify (K:=245) (blocks:=139) (s:=(-897)) (t:=(-23847)) (by decide +kernel) s28663x0_2 p28663x0_5 (by decide +kernel))
private theorem g28663 : Mixed 28664 28669 := from_sparse (skip_interval (n:=5) (w:=0x4368081208) (by decide +kernel))
private theorem s28669x0_1 : Sum (candidate 28669) 1 192 (-482) := checked (by decide +kernel)
private theorem s28669x1_2 : Sum (candidate 28669) 193 53 (-482) := checked (by decide +kernel)
private theorem s28669x0_2 : Sum (candidate 28669) 1 245 (-964) := join (a:=1) (n:=192) (m:=53) (z:=(-482)) (w:=(-482)) s28669x0_1 s28669x1_2
private theorem p28669x0_1 : Sum (page 28669) 0 32 32115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28669x1_2 : Sum (page 28669) 32 32 (-25867) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28669x0_2 : Sum (page 28669) 0 64 6248 := join (a:=0) (n:=32) (m:=32) (z:=32115) (w:=(-25867)) p28669x0_1 p28669x1_2
private theorem p28669x2_3 : Sum (page 28669) 64 32 (-33021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28669x3_4 : Sum (page 28669) 96 32 23448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28669x4_5 : Sum (page 28669) 128 11 (-20455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28669x3_5 : Sum (page 28669) 96 43 2993 := join (a:=96) (n:=32) (m:=11) (z:=23448) (w:=(-20455)) p28669x3_4 p28669x4_5
private theorem p28669x2_5 : Sum (page 28669) 64 75 (-30028) := join (a:=64) (n:=32) (m:=43) (z:=(-33021)) (w:=2993) p28669x2_3 p28669x3_5
private theorem p28669x0_5 : Sum (page 28669) 0 139 (-23780) := join (a:=0) (n:=64) (m:=75) (z:=6248) (w:=(-30028)) p28669x0_2 p28669x2_5
private theorem r28669 : Mixed 28669 28670 := rect_one (certify (K:=245) (blocks:=139) (s:=(-964)) (t:=(-23780)) (by decide +kernel) s28669x0_2 p28669x0_5 (by decide +kernel))
private theorem g28669 : Mixed 28670 28687 := from_sparse (skip_interval (n:=17) (w:=0x20281012020b8200e020181032021a81c0602) (by decide +kernel))
private theorem s28687x0_1 : Sum (candidate 28687) 1 192 (-401) := checked (by decide +kernel)
private theorem s28687x1_2 : Sum (candidate 28687) 193 52 (-417) := checked (by decide +kernel)
private theorem s28687x0_2 : Sum (candidate 28687) 1 244 (-818) := join (a:=1) (n:=192) (m:=52) (z:=(-401)) (w:=(-417)) s28687x0_1 s28687x1_2
private theorem p28687x0_1 : Sum (page 28687) 0 32 32044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28687x1_2 : Sum (page 28687) 32 32 (-25835) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28687x0_2 : Sum (page 28687) 0 64 6209 := join (a:=0) (n:=32) (m:=32) (z:=32044) (w:=(-25835)) p28687x0_1 p28687x1_2
private theorem p28687x2_3 : Sum (page 28687) 64 32 (-33021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28687x3_4 : Sum (page 28687) 96 32 23436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28687x4_5 : Sum (page 28687) 128 11 (-20449) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28687x3_5 : Sum (page 28687) 96 43 2987 := join (a:=96) (n:=32) (m:=11) (z:=23436) (w:=(-20449)) p28687x3_4 p28687x4_5
private theorem p28687x2_5 : Sum (page 28687) 64 75 (-30034) := join (a:=64) (n:=32) (m:=43) (z:=(-33021)) (w:=2987) p28687x2_3 p28687x3_5
private theorem p28687x0_5 : Sum (page 28687) 0 139 (-23825) := join (a:=0) (n:=64) (m:=75) (z:=6209) (w:=(-30034)) p28687x0_2 p28687x2_5
private theorem r28687 : Mixed 28687 28688 := rect_one (certify (K:=244) (blocks:=139) (s:=(-818)) (t:=(-23825)) (by decide +kernel) s28687x0_2 p28687x0_5 (by decide +kernel))
private theorem g28687 : Mixed 28688 28697 := from_sparse (skip_interval (n:=9) (w:=0x8018080e04068080610) (by decide +kernel))
private theorem s28697x0_1 : Sum (candidate 28697) 1 192 (-296) := checked (by decide +kernel)
private theorem s28697x1_2 : Sum (candidate 28697) 193 52 (-437) := checked (by decide +kernel)
private theorem s28697x0_2 : Sum (candidate 28697) 1 244 (-733) := join (a:=1) (n:=192) (m:=52) (z:=(-296)) (w:=(-437)) s28697x0_1 s28697x1_2
private theorem p28697x0_1 : Sum (page 28697) 0 32 32036 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28697x1_2 : Sum (page 28697) 32 32 (-25867) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28697x0_2 : Sum (page 28697) 0 64 6169 := join (a:=0) (n:=32) (m:=32) (z:=32036) (w:=(-25867)) p28697x0_1 p28697x1_2
private theorem p28697x2_3 : Sum (page 28697) 64 32 (-33021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28697x3_4 : Sum (page 28697) 96 32 23361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28697x4_5 : Sum (page 28697) 128 11 (-20419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28697x3_5 : Sum (page 28697) 96 43 2942 := join (a:=96) (n:=32) (m:=11) (z:=23361) (w:=(-20419)) p28697x3_4 p28697x4_5
private theorem p28697x2_5 : Sum (page 28697) 64 75 (-30079) := join (a:=64) (n:=32) (m:=43) (z:=(-33021)) (w:=2942) p28697x2_3 p28697x3_5
private theorem p28697x0_5 : Sum (page 28697) 0 139 (-23910) := join (a:=0) (n:=64) (m:=75) (z:=6169) (w:=(-30079)) p28697x0_2 p28697x2_5
private theorem r28697 : Mixed 28697 28698 := rect_one (certify (K:=244) (blocks:=139) (s:=(-733)) (t:=(-23910)) (by decide +kernel) s28697x0_2 p28697x0_5 (by decide +kernel))
private theorem g28697 : Mixed 28698 28703 := from_sparse (skip_interval (n:=5) (w:=0x20d8101602) (by decide +kernel))
private theorem s28703x0_1 : Sum (candidate 28703) 1 192 (-346) := checked (by decide +kernel)
private theorem s28703x1_2 : Sum (candidate 28703) 193 52 (-420) := checked (by decide +kernel)
private theorem s28703x0_2 : Sum (candidate 28703) 1 244 (-766) := join (a:=1) (n:=192) (m:=52) (z:=(-346)) (w:=(-420)) s28703x0_1 s28703x1_2
private theorem p28703x0_1 : Sum (page 28703) 0 32 32129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28703x1_2 : Sum (page 28703) 32 32 (-25893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28703x0_2 : Sum (page 28703) 0 64 6236 := join (a:=0) (n:=32) (m:=32) (z:=32129) (w:=(-25893)) p28703x0_1 p28703x1_2
private theorem p28703x2_3 : Sum (page 28703) 64 32 (-33077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28703x3_4 : Sum (page 28703) 96 32 23400 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28703x4_5 : Sum (page 28703) 128 11 (-20436) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28703x3_5 : Sum (page 28703) 96 43 2964 := join (a:=96) (n:=32) (m:=11) (z:=23400) (w:=(-20436)) p28703x3_4 p28703x4_5
private theorem p28703x2_5 : Sum (page 28703) 64 75 (-30113) := join (a:=64) (n:=32) (m:=43) (z:=(-33077)) (w:=2964) p28703x2_3 p28703x3_5
private theorem p28703x0_5 : Sum (page 28703) 0 139 (-23877) := join (a:=0) (n:=64) (m:=75) (z:=6236) (w:=(-30113)) p28703x0_2 p28703x2_5
private theorem r28703 : Mixed 28703 28704 := rect_one (certify (K:=244) (blocks:=139) (s:=(-766)) (t:=(-23877)) (by decide +kernel) s28703x0_2 p28703x0_5 (by decide +kernel))
private theorem g28703 : Mixed 28704 28711 := from_sparse (skip_interval (n:=7) (w:=0x82604018080a20) (by decide +kernel))
private theorem s28711x0_1 : Sum (candidate 28711) 1 192 (-423) := checked (by decide +kernel)
private theorem s28711x1_2 : Sum (candidate 28711) 193 52 (-394) := checked (by decide +kernel)
private theorem s28711x0_2 : Sum (candidate 28711) 1 244 (-817) := join (a:=1) (n:=192) (m:=52) (z:=(-423)) (w:=(-394)) s28711x0_1 s28711x1_2
private theorem p28711x0_1 : Sum (page 28711) 0 32 32038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28711x1_2 : Sum (page 28711) 32 32 (-25827) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28711x0_2 : Sum (page 28711) 0 64 6211 := join (a:=0) (n:=32) (m:=32) (z:=32038) (w:=(-25827)) p28711x0_1 p28711x1_2
private theorem p28711x2_3 : Sum (page 28711) 64 32 (-33018) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28711x3_4 : Sum (page 28711) 96 32 23403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28711x4_5 : Sum (page 28711) 128 11 (-20422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28711x3_5 : Sum (page 28711) 96 43 2981 := join (a:=96) (n:=32) (m:=11) (z:=23403) (w:=(-20422)) p28711x3_4 p28711x4_5
private theorem p28711x2_5 : Sum (page 28711) 64 75 (-30037) := join (a:=64) (n:=32) (m:=43) (z:=(-33018)) (w:=2981) p28711x2_3 p28711x3_5
private theorem p28711x0_5 : Sum (page 28711) 0 139 (-23826) := join (a:=0) (n:=64) (m:=75) (z:=6211) (w:=(-30037)) p28711x0_2 p28711x2_5
private theorem r28711 : Mixed 28711 28712 := rect_one (certify (K:=244) (blocks:=139) (s:=(-817)) (t:=(-23826)) (by decide +kernel) s28711x0_2 p28711x0_5 (by decide +kernel))
private theorem g28711 : Mixed 28712 28723 := from_sparse (skip_interval (n:=11) (w:=0x80e10048081a04028080608) (by decide +kernel))
private theorem s28723x0_1 : Sum (candidate 28723) 1 192 (-606) := checked (by decide +kernel)
private theorem s28723x1_2 : Sum (candidate 28723) 193 52 (-383) := checked (by decide +kernel)
private theorem s28723x0_2 : Sum (candidate 28723) 1 244 (-989) := join (a:=1) (n:=192) (m:=52) (z:=(-606)) (w:=(-383)) s28723x0_1 s28723x1_2
private theorem p28723x0_1 : Sum (page 28723) 0 32 32060 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28723x1_2 : Sum (page 28723) 32 32 (-25766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28723x0_2 : Sum (page 28723) 0 64 6294 := join (a:=0) (n:=32) (m:=32) (z:=32060) (w:=(-25766)) p28723x0_1 p28723x1_2
private theorem p28723x2_3 : Sum (page 28723) 64 32 (-32932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28723x3_4 : Sum (page 28723) 96 32 23385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28723x4_5 : Sum (page 28723) 128 11 (-20401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28723x3_5 : Sum (page 28723) 96 43 2984 := join (a:=96) (n:=32) (m:=11) (z:=23385) (w:=(-20401)) p28723x3_4 p28723x4_5
private theorem p28723x2_5 : Sum (page 28723) 64 75 (-29948) := join (a:=64) (n:=32) (m:=43) (z:=(-32932)) (w:=2984) p28723x2_3 p28723x3_5
private theorem p28723x0_5 : Sum (page 28723) 0 139 (-23654) := join (a:=0) (n:=64) (m:=75) (z:=6294) (w:=(-29948)) p28723x0_2 p28723x2_5
private theorem r28723 : Mixed 28723 28724 := rect_one (certify (K:=244) (blocks:=139) (s:=(-989)) (t:=(-23654)) (by decide +kernel) s28723x0_2 p28723x0_5 (by decide +kernel))
private theorem g28723 : Mixed 28724 28729 := from_sparse (skip_interval (n:=5) (w:=0x80b8080604) (by decide +kernel))
private theorem s28729x0_1 : Sum (candidate 28729) 1 192 (-562) := checked (by decide +kernel)
private theorem s28729x1_2 : Sum (candidate 28729) 193 52 (-400) := checked (by decide +kernel)
private theorem s28729x0_2 : Sum (candidate 28729) 1 244 (-962) := join (a:=1) (n:=192) (m:=52) (z:=(-562)) (w:=(-400)) s28729x0_1 s28729x1_2
private theorem p28729x0_1 : Sum (page 28729) 0 32 32087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28729x1_2 : Sum (page 28729) 32 32 (-25844) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28729x0_2 : Sum (page 28729) 0 64 6243 := join (a:=0) (n:=32) (m:=32) (z:=32087) (w:=(-25844)) p28729x0_1 p28729x1_2
private theorem p28729x2_3 : Sum (page 28729) 64 32 (-32924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28729x3_4 : Sum (page 28729) 96 32 23424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28729x4_5 : Sum (page 28729) 128 11 (-20424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28729x3_5 : Sum (page 28729) 96 43 3000 := join (a:=96) (n:=32) (m:=11) (z:=23424) (w:=(-20424)) p28729x3_4 p28729x4_5
private theorem p28729x2_5 : Sum (page 28729) 64 75 (-29924) := join (a:=64) (n:=32) (m:=43) (z:=(-32924)) (w:=3000) p28729x2_3 p28729x3_5
private theorem p28729x0_5 : Sum (page 28729) 0 139 (-23681) := join (a:=0) (n:=64) (m:=75) (z:=6243) (w:=(-29924)) p28729x0_2 p28729x2_5
private theorem r28729 : Mixed 28729 28730 := rect_one (certify (K:=244) (blocks:=139) (s:=(-962)) (t:=(-23681)) (by decide +kernel) s28729x0_2 p28729x0_5 (by decide +kernel))
private theorem g28729 : Mixed 28730 28751 := from_sparse (skip_interval (n:=21) (w:=0x2018102202028200602148103a02049000a021d8100602) (by decide +kernel))
private theorem s28751x0_1 : Sum (candidate 28751) 1 192 (-466) := checked (by decide +kernel)
private theorem s28751x1_2 : Sum (candidate 28751) 193 52 (-395) := checked (by decide +kernel)
private theorem s28751x0_2 : Sum (candidate 28751) 1 244 (-861) := join (a:=1) (n:=192) (m:=52) (z:=(-466)) (w:=(-395)) s28751x0_1 s28751x1_2
private theorem p28751x0_1 : Sum (page 28751) 0 32 32048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28751x1_2 : Sum (page 28751) 32 32 (-25853) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28751x0_2 : Sum (page 28751) 0 64 6195 := join (a:=0) (n:=32) (m:=32) (z:=32048) (w:=(-25853)) p28751x0_1 p28751x1_2
private theorem p28751x2_3 : Sum (page 28751) 64 32 (-32977) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28751x3_4 : Sum (page 28751) 96 32 23410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28751x4_5 : Sum (page 28751) 128 11 (-20410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28751x3_5 : Sum (page 28751) 96 43 3000 := join (a:=96) (n:=32) (m:=11) (z:=23410) (w:=(-20410)) p28751x3_4 p28751x4_5
private theorem p28751x2_5 : Sum (page 28751) 64 75 (-29977) := join (a:=64) (n:=32) (m:=43) (z:=(-32977)) (w:=3000) p28751x2_3 p28751x3_5
private theorem p28751x0_5 : Sum (page 28751) 0 139 (-23782) := join (a:=0) (n:=64) (m:=75) (z:=6195) (w:=(-29977)) p28751x0_2 p28751x2_5
private theorem r28751 : Mixed 28751 28752 := rect_one (certify (K:=244) (blocks:=139) (s:=(-861)) (t:=(-23782)) (by decide +kernel) s28751x0_2 p28751x0_5 (by decide +kernel))
private theorem g28751 : Mixed 28752 28753 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s28753x0_1 : Sum (candidate 28753) 1 192 (-503) := checked (by decide +kernel)
private theorem s28753x1_2 : Sum (candidate 28753) 193 52 (-418) := checked (by decide +kernel)
private theorem s28753x0_2 : Sum (candidate 28753) 1 244 (-921) := join (a:=1) (n:=192) (m:=52) (z:=(-503)) (w:=(-418)) s28753x0_1 s28753x1_2
private theorem p28753x0_1 : Sum (page 28753) 0 32 32045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28753x1_2 : Sum (page 28753) 32 32 (-25809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28753x0_2 : Sum (page 28753) 0 64 6236 := join (a:=0) (n:=32) (m:=32) (z:=32045) (w:=(-25809)) p28753x0_1 p28753x1_2
private theorem p28753x2_3 : Sum (page 28753) 64 32 (-32984) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28753x3_4 : Sum (page 28753) 96 32 23414 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28753x4_5 : Sum (page 28753) 128 11 (-20388) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28753x3_5 : Sum (page 28753) 96 43 3026 := join (a:=96) (n:=32) (m:=11) (z:=23414) (w:=(-20388)) p28753x3_4 p28753x4_5
private theorem p28753x2_5 : Sum (page 28753) 64 75 (-29958) := join (a:=64) (n:=32) (m:=43) (z:=(-32984)) (w:=3026) p28753x2_3 p28753x3_5
private theorem p28753x0_5 : Sum (page 28753) 0 139 (-23722) := join (a:=0) (n:=64) (m:=75) (z:=6236) (w:=(-29958)) p28753x0_2 p28753x2_5
private theorem r28753 : Mixed 28753 28754 := rect_one (certify (K:=244) (blocks:=139) (s:=(-921)) (t:=(-23722)) (by decide +kernel) s28753x0_2 p28753x0_5 (by decide +kernel))
private theorem g28753 : Mixed 28754 28759 := from_sparse (skip_interval (n:=5) (w:=0x24a810a202) (by decide +kernel))
private theorem s28759x0_1 : Sum (candidate 28759) 1 192 (-424) := checked (by decide +kernel)
private theorem s28759x1_2 : Sum (candidate 28759) 193 52 (-426) := checked (by decide +kernel)
private theorem s28759x0_2 : Sum (candidate 28759) 1 244 (-850) := join (a:=1) (n:=192) (m:=52) (z:=(-424)) (w:=(-426)) s28759x0_1 s28759x1_2
private theorem p28759x0_1 : Sum (page 28759) 0 32 32055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28759x1_2 : Sum (page 28759) 32 32 (-25773) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28759x0_2 : Sum (page 28759) 0 64 6282 := join (a:=0) (n:=32) (m:=32) (z:=32055) (w:=(-25773)) p28759x0_1 p28759x1_2
private theorem p28759x2_3 : Sum (page 28759) 64 32 (-33035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28759x3_4 : Sum (page 28759) 96 32 23366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28759x4_5 : Sum (page 28759) 128 11 (-20406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28759x3_5 : Sum (page 28759) 96 43 2960 := join (a:=96) (n:=32) (m:=11) (z:=23366) (w:=(-20406)) p28759x3_4 p28759x4_5
private theorem p28759x2_5 : Sum (page 28759) 64 75 (-30075) := join (a:=64) (n:=32) (m:=43) (z:=(-33035)) (w:=2960) p28759x2_3 p28759x3_5
private theorem p28759x0_5 : Sum (page 28759) 0 139 (-23793) := join (a:=0) (n:=64) (m:=75) (z:=6282) (w:=(-30075)) p28759x0_2 p28759x2_5
private theorem r28759 : Mixed 28759 28760 := rect_one (certify (K:=244) (blocks:=139) (s:=(-850)) (t:=(-23793)) (by decide +kernel) s28759x0_2 p28759x0_5 (by decide +kernel))
private theorem g28759 : Mixed 28760 28771 := from_sparse (skip_interval (n:=11) (w:=0x81a20018080a04188080608) (by decide +kernel))
private theorem s28771x0_1 : Sum (candidate 28771) 1 192 (-407) := checked (by decide +kernel)
private theorem s28771x1_2 : Sum (candidate 28771) 193 52 (-432) := checked (by decide +kernel)
private theorem s28771x0_2 : Sum (candidate 28771) 1 244 (-839) := join (a:=1) (n:=192) (m:=52) (z:=(-407)) (w:=(-432)) s28771x0_1 s28771x1_2
private theorem p28771x0_1 : Sum (page 28771) 0 32 32000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28771x1_2 : Sum (page 28771) 32 32 (-25805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28771x0_2 : Sum (page 28771) 0 64 6195 := join (a:=0) (n:=32) (m:=32) (z:=32000) (w:=(-25805)) p28771x0_1 p28771x1_2
private theorem p28771x2_3 : Sum (page 28771) 64 32 (-32967) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28771x3_4 : Sum (page 28771) 96 32 23357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28771x4_5 : Sum (page 28771) 128 11 (-20389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28771x3_5 : Sum (page 28771) 96 43 2968 := join (a:=96) (n:=32) (m:=11) (z:=23357) (w:=(-20389)) p28771x3_4 p28771x4_5
private theorem p28771x2_5 : Sum (page 28771) 64 75 (-29999) := join (a:=64) (n:=32) (m:=43) (z:=(-32967)) (w:=2968) p28771x2_3 p28771x3_5
private theorem p28771x0_5 : Sum (page 28771) 0 139 (-23804) := join (a:=0) (n:=64) (m:=75) (z:=6195) (w:=(-29999)) p28771x0_2 p28771x2_5
private theorem r28771 : Mixed 28771 28772 := rect_one (certify (K:=244) (blocks:=139) (s:=(-839)) (t:=(-23804)) (by decide +kernel) s28771x0_2 p28771x0_5 (by decide +kernel))
private theorem g28771 : Mixed 28772 28789 := from_sparse (skip_interval (n:=17) (w:=0x4058080610358082204018080e080c8081204) (by decide +kernel))
private theorem s28789x0_1 : Sum (candidate 28789) 1 192 (-471) := checked (by decide +kernel)
private theorem s28789x1_2 : Sum (candidate 28789) 193 52 (-527) := checked (by decide +kernel)
private theorem s28789x0_2 : Sum (candidate 28789) 1 244 (-998) := join (a:=1) (n:=192) (m:=52) (z:=(-471)) (w:=(-527)) s28789x0_1 s28789x1_2
private theorem p28789x0_1 : Sum (page 28789) 0 32 31946 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28789x1_2 : Sum (page 28789) 32 32 (-25704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28789x0_2 : Sum (page 28789) 0 64 6242 := join (a:=0) (n:=32) (m:=32) (z:=31946) (w:=(-25704)) p28789x0_1 p28789x1_2
private theorem p28789x2_3 : Sum (page 28789) 64 32 (-32848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28789x3_4 : Sum (page 28789) 96 32 23328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28789x4_5 : Sum (page 28789) 128 11 (-20367) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28789x3_5 : Sum (page 28789) 96 43 2961 := join (a:=96) (n:=32) (m:=11) (z:=23328) (w:=(-20367)) p28789x3_4 p28789x4_5
private theorem p28789x2_5 : Sum (page 28789) 64 75 (-29887) := join (a:=64) (n:=32) (m:=43) (z:=(-32848)) (w:=2961) p28789x2_3 p28789x3_5
private theorem p28789x0_5 : Sum (page 28789) 0 139 (-23645) := join (a:=0) (n:=64) (m:=75) (z:=6242) (w:=(-29887)) p28789x0_2 p28789x2_5
private theorem r28789 : Mixed 28789 28790 := rect_one (certify (K:=244) (blocks:=139) (s:=(-998)) (t:=(-23645)) (by decide +kernel) s28789x0_2 p28789x0_5 (by decide +kernel))
private theorem g28789 : Mixed 28790 28793 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s28793x0_1 : Sum (candidate 28793) 1 192 (-460) := checked (by decide +kernel)
private theorem s28793x1_2 : Sum (candidate 28793) 193 52 (-530) := checked (by decide +kernel)
private theorem s28793x0_2 : Sum (candidate 28793) 1 244 (-990) := join (a:=1) (n:=192) (m:=52) (z:=(-460)) (w:=(-530)) s28793x0_1 s28793x1_2
private theorem p28793x0_1 : Sum (page 28793) 0 32 31954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28793x1_2 : Sum (page 28793) 32 32 (-25781) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28793x0_2 : Sum (page 28793) 0 64 6173 := join (a:=0) (n:=32) (m:=32) (z:=31954) (w:=(-25781)) p28793x0_1 p28793x1_2
private theorem p28793x2_3 : Sum (page 28793) 64 32 (-32842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28793x3_4 : Sum (page 28793) 96 32 23362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28793x4_5 : Sum (page 28793) 128 11 (-20346) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28793x3_5 : Sum (page 28793) 96 43 3016 := join (a:=96) (n:=32) (m:=11) (z:=23362) (w:=(-20346)) p28793x3_4 p28793x4_5
private theorem p28793x2_5 : Sum (page 28793) 64 75 (-29826) := join (a:=64) (n:=32) (m:=43) (z:=(-32842)) (w:=3016) p28793x2_3 p28793x3_5
private theorem p28793x0_5 : Sum (page 28793) 0 139 (-23653) := join (a:=0) (n:=64) (m:=75) (z:=6173) (w:=(-29826)) p28793x0_2 p28793x2_5
private theorem r28793 : Mixed 28793 28794 := rect_one (certify (K:=244) (blocks:=139) (s:=(-990)) (t:=(-23653)) (by decide +kernel) s28793x0_2 p28793x0_5 (by decide +kernel))
private theorem g28793 : Mixed 28794 28807 := from_sparse (skip_interval (n:=13) (w:=0x202810060229a003e02018100a02) (by decide +kernel))
private theorem s28807x0_1 : Sum (candidate 28807) 1 192 (-381) := checked (by decide +kernel)
private theorem s28807x1_2 : Sum (candidate 28807) 193 51 (-453) := checked (by decide +kernel)
private theorem s28807x0_2 : Sum (candidate 28807) 1 243 (-834) := join (a:=1) (n:=192) (m:=51) (z:=(-381)) (w:=(-453)) s28807x0_1 s28807x1_2
private theorem p28807x0_1 : Sum (page 28807) 0 32 31966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28807x1_2 : Sum (page 28807) 32 32 (-25807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28807x0_2 : Sum (page 28807) 0 64 6159 := join (a:=0) (n:=32) (m:=32) (z:=31966) (w:=(-25807)) p28807x0_1 p28807x1_2
private theorem p28807x2_3 : Sum (page 28807) 64 32 (-32844) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28807x3_4 : Sum (page 28807) 96 32 23320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28807x4_5 : Sum (page 28807) 128 11 (-20343) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28807x3_5 : Sum (page 28807) 96 43 2977 := join (a:=96) (n:=32) (m:=11) (z:=23320) (w:=(-20343)) p28807x3_4 p28807x4_5
private theorem p28807x2_5 : Sum (page 28807) 64 75 (-29867) := join (a:=64) (n:=32) (m:=43) (z:=(-32844)) (w:=2977) p28807x2_3 p28807x3_5
private theorem p28807x0_5 : Sum (page 28807) 0 139 (-23708) := join (a:=0) (n:=64) (m:=75) (z:=6159) (w:=(-29867)) p28807x0_2 p28807x2_5
private theorem r28807 : Mixed 28807 28808 := rect_one (certify (K:=243) (blocks:=139) (s:=(-834)) (t:=(-23708)) (by decide +kernel) s28807x0_2 p28807x0_5 (by decide +kernel))
private theorem g28807 : Mixed 28808 28813 := from_sparse (skip_interval (n:=5) (w:=0x4178083608) (by decide +kernel))
private theorem s28813x0_1 : Sum (candidate 28813) 1 192 (-360) := checked (by decide +kernel)
private theorem s28813x1_2 : Sum (candidate 28813) 193 51 (-508) := checked (by decide +kernel)
private theorem s28813x0_2 : Sum (candidate 28813) 1 243 (-868) := join (a:=1) (n:=192) (m:=51) (z:=(-360)) (w:=(-508)) s28813x0_1 s28813x1_2
private theorem p28813x0_1 : Sum (page 28813) 0 32 31963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28813x1_2 : Sum (page 28813) 32 32 (-25695) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28813x0_2 : Sum (page 28813) 0 64 6268 := join (a:=0) (n:=32) (m:=32) (z:=31963) (w:=(-25695)) p28813x0_1 p28813x1_2
private theorem p28813x2_3 : Sum (page 28813) 64 32 (-32846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28813x3_4 : Sum (page 28813) 96 32 23271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28813x4_5 : Sum (page 28813) 128 11 (-20367) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28813x3_5 : Sum (page 28813) 96 43 2904 := join (a:=96) (n:=32) (m:=11) (z:=23271) (w:=(-20367)) p28813x3_4 p28813x4_5
private theorem p28813x2_5 : Sum (page 28813) 64 75 (-29942) := join (a:=64) (n:=32) (m:=43) (z:=(-32846)) (w:=2904) p28813x2_3 p28813x3_5
private theorem p28813x0_5 : Sum (page 28813) 0 139 (-23674) := join (a:=0) (n:=64) (m:=75) (z:=6268) (w:=(-29942)) p28813x0_2 p28813x2_5
private theorem r28813 : Mixed 28813 28814 := rect_one (certify (K:=243) (blocks:=139) (s:=(-868)) (t:=(-23674)) (by decide +kernel) s28813x0_2 p28813x0_5 (by decide +kernel))
private theorem g28813 : Mixed 28814 28817 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s28817x0_1 : Sum (candidate 28817) 1 192 (-343) := checked (by decide +kernel)
private theorem s28817x1_2 : Sum (candidate 28817) 193 51 (-485) := checked (by decide +kernel)
private theorem s28817x0_2 : Sum (candidate 28817) 1 243 (-828) := join (a:=1) (n:=192) (m:=51) (z:=(-343)) (w:=(-485)) s28817x0_1 s28817x1_2
private theorem p28817x0_1 : Sum (page 28817) 0 32 31928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28817x1_2 : Sum (page 28817) 32 32 (-25702) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28817x0_2 : Sum (page 28817) 0 64 6226 := join (a:=0) (n:=32) (m:=32) (z:=31928) (w:=(-25702)) p28817x0_1 p28817x1_2
private theorem p28817x2_3 : Sum (page 28817) 64 32 (-32848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28817x3_4 : Sum (page 28817) 96 32 23257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28817x4_5 : Sum (page 28817) 128 11 (-20349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28817x3_5 : Sum (page 28817) 96 43 2908 := join (a:=96) (n:=32) (m:=11) (z:=23257) (w:=(-20349)) p28817x3_4 p28817x4_5
private theorem p28817x2_5 : Sum (page 28817) 64 75 (-29940) := join (a:=64) (n:=32) (m:=43) (z:=(-32848)) (w:=2908) p28817x2_3 p28817x3_5
private theorem p28817x0_5 : Sum (page 28817) 0 139 (-23714) := join (a:=0) (n:=64) (m:=75) (z:=6226) (w:=(-29940)) p28817x0_2 p28817x2_5
private theorem r28817 : Mixed 28817 28818 := rect_one (certify (K:=243) (blocks:=139) (s:=(-828)) (t:=(-23714)) (by decide +kernel) s28817x0_2 p28817x0_5 (by decide +kernel))
private theorem g28817 : Mixed 28818 28837 := from_sparse (skip_interval (n:=19) (w:=0x100a020188016023f81012020c8202602018100e02) (by decide +kernel))
private theorem s28837x0_1 : Sum (candidate 28837) 1 192 (-302) := checked (by decide +kernel)
private theorem s28837x1_2 : Sum (candidate 28837) 193 53 (-722) := checked (by decide +kernel)
private theorem s28837x0_2 : Sum (candidate 28837) 1 245 (-1024) := join (a:=1) (n:=192) (m:=53) (z:=(-302)) (w:=(-722)) s28837x0_1 s28837x1_2
private theorem p28837x0_1 : Sum (page 28837) 0 32 31933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28837x1_2 : Sum (page 28837) 32 32 (-25770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28837x0_2 : Sum (page 28837) 0 64 6163 := join (a:=0) (n:=32) (m:=32) (z:=31933) (w:=(-25770)) p28837x0_1 p28837x1_2
private theorem p28837x2_3 : Sum (page 28837) 64 32 (-32927) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28837x3_4 : Sum (page 28837) 96 32 23353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28837x4_5 : Sum (page 28837) 128 10 (-18594) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28837x3_5 : Sum (page 28837) 96 42 4759 := join (a:=96) (n:=32) (m:=10) (z:=23353) (w:=(-18594)) p28837x3_4 p28837x4_5
private theorem p28837x2_5 : Sum (page 28837) 64 74 (-28168) := join (a:=64) (n:=32) (m:=42) (z:=(-32927)) (w:=4759) p28837x2_3 p28837x3_5
private theorem p28837x0_5 : Sum (page 28837) 0 138 (-22005) := join (a:=0) (n:=64) (m:=74) (z:=6163) (w:=(-28168)) p28837x0_2 p28837x2_5
private theorem r28837 : Mixed 28837 28838 := rect_one (certify (K:=245) (blocks:=138) (s:=(-1024)) (t:=(-22005)) (by decide +kernel) s28837x0_2 p28837x0_5 (by decide +kernel))
private theorem g28837 : Mixed 28838 28843 := from_sparse (skip_interval (n:=5) (w:=0x24b8200602) (by decide +kernel))
private theorem s28843x0_1 : Sum (candidate 28843) 1 192 (-318) := checked (by decide +kernel)
private theorem s28843x1_2 : Sum (candidate 28843) 193 53 (-695) := checked (by decide +kernel)
private theorem s28843x0_2 : Sum (candidate 28843) 1 245 (-1013) := join (a:=1) (n:=192) (m:=53) (z:=(-318)) (w:=(-695)) s28843x0_1 s28843x1_2
private theorem p28843x0_1 : Sum (page 28843) 0 32 31973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28843x1_2 : Sum (page 28843) 32 32 (-25804) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28843x0_2 : Sum (page 28843) 0 64 6169 := join (a:=0) (n:=32) (m:=32) (z:=31973) (w:=(-25804)) p28843x0_1 p28843x1_2
private theorem p28843x2_3 : Sum (page 28843) 64 32 (-32933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28843x3_4 : Sum (page 28843) 96 32 23356 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28843x4_5 : Sum (page 28843) 128 10 (-18608) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28843x3_5 : Sum (page 28843) 96 42 4748 := join (a:=96) (n:=32) (m:=10) (z:=23356) (w:=(-18608)) p28843x3_4 p28843x4_5
private theorem p28843x2_5 : Sum (page 28843) 64 74 (-28185) := join (a:=64) (n:=32) (m:=42) (z:=(-32933)) (w:=4748) p28843x2_3 p28843x3_5
private theorem p28843x0_5 : Sum (page 28843) 0 138 (-22016) := join (a:=0) (n:=64) (m:=74) (z:=6169) (w:=(-28185)) p28843x0_2 p28843x2_5
private theorem r28843 : Mixed 28843 28844 := rect_one (certify (K:=245) (blocks:=138) (s:=(-1013)) (t:=(-22016)) (by decide +kernel) s28843x0_2 p28843x0_5 (by decide +kernel))
private theorem g28843 : Mixed 28844 28859 := from_sparse (skip_interval (n:=15) (w:=0x80608028081604018082210038081204) (by decide +kernel))
private theorem s28859x0_1 : Sum (candidate 28859) 1 192 (-410) := checked (by decide +kernel)
private theorem s28859x1_2 : Sum (candidate 28859) 193 53 (-691) := checked (by decide +kernel)
private theorem s28859x0_2 : Sum (candidate 28859) 1 245 (-1101) := join (a:=1) (n:=192) (m:=53) (z:=(-410)) (w:=(-691)) s28859x0_1 s28859x1_2
private theorem p28859x0_1 : Sum (page 28859) 0 32 31882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28859x1_2 : Sum (page 28859) 32 32 (-25718) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28859x0_2 : Sum (page 28859) 0 64 6164 := join (a:=0) (n:=32) (m:=32) (z:=31882) (w:=(-25718)) p28859x0_1 p28859x1_2
private theorem p28859x2_3 : Sum (page 28859) 64 32 (-32772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28859x3_4 : Sum (page 28859) 96 32 23291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28859x4_5 : Sum (page 28859) 128 10 (-18611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28859x3_5 : Sum (page 28859) 96 42 4680 := join (a:=96) (n:=32) (m:=10) (z:=23291) (w:=(-18611)) p28859x3_4 p28859x4_5
private theorem p28859x2_5 : Sum (page 28859) 64 74 (-28092) := join (a:=64) (n:=32) (m:=42) (z:=(-32772)) (w:=4680) p28859x2_3 p28859x3_5
private theorem p28859x0_5 : Sum (page 28859) 0 138 (-21928) := join (a:=0) (n:=64) (m:=74) (z:=6164) (w:=(-28092)) p28859x0_2 p28859x2_5
private theorem r28859 : Mixed 28859 28860 := rect_one (certify (K:=245) (blocks:=138) (s:=(-1101)) (t:=(-21928)) (by decide +kernel) s28859x0_2 p28859x0_5 (by decide +kernel))
private theorem g28859 : Mixed 28860 28867 := from_sparse (skip_interval (n:=7) (w:=0x80a400d8086204) (by decide +kernel))
private theorem s28867x0_1 : Sum (candidate 28867) 1 192 (-508) := checked (by decide +kernel)
private theorem s28867x1_2 : Sum (candidate 28867) 193 53 (-674) := checked (by decide +kernel)
private theorem s28867x0_2 : Sum (candidate 28867) 1 245 (-1182) := join (a:=1) (n:=192) (m:=53) (z:=(-508)) (w:=(-674)) s28867x0_1 s28867x1_2
private theorem p28867x0_1 : Sum (page 28867) 0 32 31889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28867x1_2 : Sum (page 28867) 32 32 (-25676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28867x0_2 : Sum (page 28867) 0 64 6213 := join (a:=0) (n:=32) (m:=32) (z:=31889) (w:=(-25676)) p28867x0_1 p28867x1_2
private theorem p28867x2_3 : Sum (page 28867) 64 32 (-32810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28867x3_4 : Sum (page 28867) 96 32 23338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28867x4_5 : Sum (page 28867) 128 10 (-18588) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p28867x3_5 : Sum (page 28867) 96 42 4750 := join (a:=96) (n:=32) (m:=10) (z:=23338) (w:=(-18588)) p28867x3_4 p28867x4_5
private theorem p28867x2_5 : Sum (page 28867) 64 74 (-28060) := join (a:=64) (n:=32) (m:=42) (z:=(-32810)) (w:=4750) p28867x2_3 p28867x3_5
private theorem p28867x0_5 : Sum (page 28867) 0 138 (-21847) := join (a:=0) (n:=64) (m:=74) (z:=6213) (w:=(-28060)) p28867x0_2 p28867x2_5
private theorem r28867 : Mixed 28867 28868 := rect_one (certify (K:=245) (blocks:=138) (s:=(-1182)) (t:=(-21847)) (by decide +kernel) s28867x0_2 p28867x0_5 (by decide +kernel))
private theorem g28867 : Mixed 28868 28871 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem h0_1 : Mixed 28463 28464 := r28463
private theorem h1_2 : Mixed 28464 28477 := g28463
private theorem h2_3 : Mixed 28477 28478 := r28477
private theorem h1_3 : Mixed 28464 28478 := mixed_join (b:=28477) h1_2 h2_3
private theorem h0_3 : Mixed 28463 28478 := mixed_join (b:=28464) h0_1 h1_3
private theorem h3_4 : Mixed 28478 28493 := g28477
private theorem h4_5 : Mixed 28493 28494 := r28493
private theorem h5_6 : Mixed 28494 28499 := g28493
private theorem h4_6 : Mixed 28493 28499 := mixed_join (b:=28494) h4_5 h5_6
private theorem h3_6 : Mixed 28478 28499 := mixed_join (b:=28493) h3_4 h4_6
private theorem h0_6 : Mixed 28463 28499 := mixed_join (b:=28478) h0_3 h3_6
private theorem h6_7 : Mixed 28499 28500 := r28499
private theorem h7_8 : Mixed 28500 28513 := g28499
private theorem h8_9 : Mixed 28513 28514 := r28513
private theorem h7_9 : Mixed 28500 28514 := mixed_join (b:=28513) h7_8 h8_9
private theorem h6_9 : Mixed 28499 28514 := mixed_join (b:=28500) h6_7 h7_9
private theorem h9_10 : Mixed 28514 28517 := g28513
private theorem h10_11 : Mixed 28517 28518 := r28517
private theorem h11_12 : Mixed 28518 28537 := g28517
private theorem h10_12 : Mixed 28517 28537 := mixed_join (b:=28518) h10_11 h11_12
private theorem h9_12 : Mixed 28514 28537 := mixed_join (b:=28517) h9_10 h10_12
private theorem h6_12 : Mixed 28499 28537 := mixed_join (b:=28514) h6_9 h9_12
private theorem h0_12 : Mixed 28463 28537 := mixed_join (b:=28499) h0_6 h6_12
private theorem h12_13 : Mixed 28537 28538 := r28537
private theorem h13_14 : Mixed 28538 28541 := g28537
private theorem h14_15 : Mixed 28541 28542 := r28541
private theorem h13_15 : Mixed 28538 28542 := mixed_join (b:=28541) h13_14 h14_15
private theorem h12_15 : Mixed 28537 28542 := mixed_join (b:=28538) h12_13 h13_15
private theorem h15_16 : Mixed 28542 28547 := g28541
private theorem h16_17 : Mixed 28547 28548 := r28547
private theorem h17_18 : Mixed 28548 28549 := g28547
private theorem h16_18 : Mixed 28547 28549 := mixed_join (b:=28548) h16_17 h17_18
private theorem h15_18 : Mixed 28542 28549 := mixed_join (b:=28547) h15_16 h16_18
private theorem h12_18 : Mixed 28537 28549 := mixed_join (b:=28542) h12_15 h15_18
private theorem h18_19 : Mixed 28549 28550 := r28549
private theorem h19_20 : Mixed 28550 28559 := g28549
private theorem h20_21 : Mixed 28559 28560 := r28559
private theorem h19_21 : Mixed 28550 28560 := mixed_join (b:=28559) h19_20 h20_21
private theorem h18_21 : Mixed 28549 28560 := mixed_join (b:=28550) h18_19 h19_21
private theorem h21_22 : Mixed 28560 28561 := g28559
private theorem h22_23 : Mixed 28561 28562 := r28561
private theorem h23_24 : Mixed 28562 28571 := g28561
private theorem h22_24 : Mixed 28561 28571 := mixed_join (b:=28562) h22_23 h23_24
private theorem h21_24 : Mixed 28560 28571 := mixed_join (b:=28561) h21_22 h22_24
private theorem h18_24 : Mixed 28549 28571 := mixed_join (b:=28560) h18_21 h21_24
private theorem h12_24 : Mixed 28537 28571 := mixed_join (b:=28549) h12_18 h18_24
private theorem h0_24 : Mixed 28463 28571 := mixed_join (b:=28537) h0_12 h12_24
private theorem h24_25 : Mixed 28571 28572 := r28571
private theorem h25_26 : Mixed 28572 28573 := g28571
private theorem h26_27 : Mixed 28573 28574 := r28573
private theorem h25_27 : Mixed 28572 28574 := mixed_join (b:=28573) h25_26 h26_27
private theorem h24_27 : Mixed 28571 28574 := mixed_join (b:=28572) h24_25 h25_27
private theorem h27_28 : Mixed 28574 28579 := g28573
private theorem h28_29 : Mixed 28579 28580 := r28579
private theorem h29_30 : Mixed 28580 28591 := g28579
private theorem h28_30 : Mixed 28579 28591 := mixed_join (b:=28580) h28_29 h29_30
private theorem h27_30 : Mixed 28574 28591 := mixed_join (b:=28579) h27_28 h28_30
private theorem h24_30 : Mixed 28571 28591 := mixed_join (b:=28574) h24_27 h27_30
private theorem h30_31 : Mixed 28591 28592 := r28591
private theorem h31_32 : Mixed 28592 28597 := g28591
private theorem h32_33 : Mixed 28597 28598 := r28597
private theorem h31_33 : Mixed 28592 28598 := mixed_join (b:=28597) h31_32 h32_33
private theorem h30_33 : Mixed 28591 28598 := mixed_join (b:=28592) h30_31 h31_33
private theorem h33_34 : Mixed 28598 28603 := g28597
private theorem h34_35 : Mixed 28603 28604 := r28603
private theorem h35_36 : Mixed 28604 28607 := g28603
private theorem h34_36 : Mixed 28603 28607 := mixed_join (b:=28604) h34_35 h35_36
private theorem h33_36 : Mixed 28598 28607 := mixed_join (b:=28603) h33_34 h34_36
private theorem h30_36 : Mixed 28591 28607 := mixed_join (b:=28598) h30_33 h33_36
private theorem h24_36 : Mixed 28571 28607 := mixed_join (b:=28591) h24_30 h30_36
private theorem h36_37 : Mixed 28607 28608 := r28607
private theorem h37_38 : Mixed 28608 28619 := g28607
private theorem h38_39 : Mixed 28619 28620 := r28619
private theorem h37_39 : Mixed 28608 28620 := mixed_join (b:=28619) h37_38 h38_39
private theorem h36_39 : Mixed 28607 28620 := mixed_join (b:=28608) h36_37 h37_39
private theorem h39_40 : Mixed 28620 28621 := g28619
private theorem h40_41 : Mixed 28621 28622 := r28621
private theorem h41_42 : Mixed 28622 28627 := g28621
private theorem h40_42 : Mixed 28621 28627 := mixed_join (b:=28622) h40_41 h41_42
private theorem h39_42 : Mixed 28620 28627 := mixed_join (b:=28621) h39_40 h40_42
private theorem h36_42 : Mixed 28607 28627 := mixed_join (b:=28620) h36_39 h39_42
private theorem h42_43 : Mixed 28627 28628 := r28627
private theorem h43_44 : Mixed 28628 28631 := g28627
private theorem h44_45 : Mixed 28631 28632 := r28631
private theorem h43_45 : Mixed 28628 28632 := mixed_join (b:=28631) h43_44 h44_45
private theorem h42_45 : Mixed 28627 28632 := mixed_join (b:=28628) h42_43 h43_45
private theorem h45_46 : Mixed 28632 28643 := g28631
private theorem h46_47 : Mixed 28643 28644 := r28643
private theorem h47_48 : Mixed 28644 28649 := g28643
private theorem h46_48 : Mixed 28643 28649 := mixed_join (b:=28644) h46_47 h47_48
private theorem h45_48 : Mixed 28632 28649 := mixed_join (b:=28643) h45_46 h46_48
private theorem h42_48 : Mixed 28627 28649 := mixed_join (b:=28632) h42_45 h45_48
private theorem h36_48 : Mixed 28607 28649 := mixed_join (b:=28627) h36_42 h42_48
private theorem h24_48 : Mixed 28571 28649 := mixed_join (b:=28607) h24_36 h36_48
private theorem h0_48 : Mixed 28463 28649 := mixed_join (b:=28571) h0_24 h24_48
private theorem h48_49 : Mixed 28649 28650 := r28649
private theorem h49_50 : Mixed 28650 28657 := g28649
private theorem h50_51 : Mixed 28657 28658 := r28657
private theorem h49_51 : Mixed 28650 28658 := mixed_join (b:=28657) h49_50 h50_51
private theorem h48_51 : Mixed 28649 28658 := mixed_join (b:=28650) h48_49 h49_51
private theorem h51_52 : Mixed 28658 28661 := g28657
private theorem h52_53 : Mixed 28661 28662 := r28661
private theorem h53_54 : Mixed 28662 28663 := g28661
private theorem h52_54 : Mixed 28661 28663 := mixed_join (b:=28662) h52_53 h53_54
private theorem h51_54 : Mixed 28658 28663 := mixed_join (b:=28661) h51_52 h52_54
private theorem h48_54 : Mixed 28649 28663 := mixed_join (b:=28658) h48_51 h51_54
private theorem h54_55 : Mixed 28663 28664 := r28663
private theorem h55_56 : Mixed 28664 28669 := g28663
private theorem h56_57 : Mixed 28669 28670 := r28669
private theorem h55_57 : Mixed 28664 28670 := mixed_join (b:=28669) h55_56 h56_57
private theorem h54_57 : Mixed 28663 28670 := mixed_join (b:=28664) h54_55 h55_57
private theorem h57_58 : Mixed 28670 28687 := g28669
private theorem h58_59 : Mixed 28687 28688 := r28687
private theorem h59_60 : Mixed 28688 28697 := g28687
private theorem h58_60 : Mixed 28687 28697 := mixed_join (b:=28688) h58_59 h59_60
private theorem h57_60 : Mixed 28670 28697 := mixed_join (b:=28687) h57_58 h58_60
private theorem h54_60 : Mixed 28663 28697 := mixed_join (b:=28670) h54_57 h57_60
private theorem h48_60 : Mixed 28649 28697 := mixed_join (b:=28663) h48_54 h54_60
private theorem h60_61 : Mixed 28697 28698 := r28697
private theorem h61_62 : Mixed 28698 28703 := g28697
private theorem h62_63 : Mixed 28703 28704 := r28703
private theorem h61_63 : Mixed 28698 28704 := mixed_join (b:=28703) h61_62 h62_63
private theorem h60_63 : Mixed 28697 28704 := mixed_join (b:=28698) h60_61 h61_63
private theorem h63_64 : Mixed 28704 28711 := g28703
private theorem h64_65 : Mixed 28711 28712 := r28711
private theorem h65_66 : Mixed 28712 28723 := g28711
private theorem h64_66 : Mixed 28711 28723 := mixed_join (b:=28712) h64_65 h65_66
private theorem h63_66 : Mixed 28704 28723 := mixed_join (b:=28711) h63_64 h64_66
private theorem h60_66 : Mixed 28697 28723 := mixed_join (b:=28704) h60_63 h63_66
private theorem h66_67 : Mixed 28723 28724 := r28723
private theorem h67_68 : Mixed 28724 28729 := g28723
private theorem h68_69 : Mixed 28729 28730 := r28729
private theorem h67_69 : Mixed 28724 28730 := mixed_join (b:=28729) h67_68 h68_69
private theorem h66_69 : Mixed 28723 28730 := mixed_join (b:=28724) h66_67 h67_69
private theorem h69_70 : Mixed 28730 28751 := g28729
private theorem h70_71 : Mixed 28751 28752 := r28751
private theorem h71_72 : Mixed 28752 28753 := g28751
private theorem h70_72 : Mixed 28751 28753 := mixed_join (b:=28752) h70_71 h71_72
private theorem h69_72 : Mixed 28730 28753 := mixed_join (b:=28751) h69_70 h70_72
private theorem h66_72 : Mixed 28723 28753 := mixed_join (b:=28730) h66_69 h69_72
private theorem h60_72 : Mixed 28697 28753 := mixed_join (b:=28723) h60_66 h66_72
private theorem h48_72 : Mixed 28649 28753 := mixed_join (b:=28697) h48_60 h60_72
private theorem h72_73 : Mixed 28753 28754 := r28753
private theorem h73_74 : Mixed 28754 28759 := g28753
private theorem h74_75 : Mixed 28759 28760 := r28759
private theorem h73_75 : Mixed 28754 28760 := mixed_join (b:=28759) h73_74 h74_75
private theorem h72_75 : Mixed 28753 28760 := mixed_join (b:=28754) h72_73 h73_75
private theorem h75_76 : Mixed 28760 28771 := g28759
private theorem h76_77 : Mixed 28771 28772 := r28771
private theorem h77_78 : Mixed 28772 28789 := g28771
private theorem h76_78 : Mixed 28771 28789 := mixed_join (b:=28772) h76_77 h77_78
private theorem h75_78 : Mixed 28760 28789 := mixed_join (b:=28771) h75_76 h76_78
private theorem h72_78 : Mixed 28753 28789 := mixed_join (b:=28760) h72_75 h75_78
private theorem h78_79 : Mixed 28789 28790 := r28789
private theorem h79_80 : Mixed 28790 28793 := g28789
private theorem h80_81 : Mixed 28793 28794 := r28793
private theorem h79_81 : Mixed 28790 28794 := mixed_join (b:=28793) h79_80 h80_81
private theorem h78_81 : Mixed 28789 28794 := mixed_join (b:=28790) h78_79 h79_81
private theorem h81_82 : Mixed 28794 28807 := g28793
private theorem h82_83 : Mixed 28807 28808 := r28807
private theorem h83_84 : Mixed 28808 28813 := g28807
private theorem h82_84 : Mixed 28807 28813 := mixed_join (b:=28808) h82_83 h83_84
private theorem h81_84 : Mixed 28794 28813 := mixed_join (b:=28807) h81_82 h82_84
private theorem h78_84 : Mixed 28789 28813 := mixed_join (b:=28794) h78_81 h81_84
private theorem h72_84 : Mixed 28753 28813 := mixed_join (b:=28789) h72_78 h78_84
private theorem h84_85 : Mixed 28813 28814 := r28813
private theorem h85_86 : Mixed 28814 28817 := g28813
private theorem h86_87 : Mixed 28817 28818 := r28817
private theorem h85_87 : Mixed 28814 28818 := mixed_join (b:=28817) h85_86 h86_87
private theorem h84_87 : Mixed 28813 28818 := mixed_join (b:=28814) h84_85 h85_87
private theorem h87_88 : Mixed 28818 28837 := g28817
private theorem h88_89 : Mixed 28837 28838 := r28837
private theorem h89_90 : Mixed 28838 28843 := g28837
private theorem h88_90 : Mixed 28837 28843 := mixed_join (b:=28838) h88_89 h89_90
private theorem h87_90 : Mixed 28818 28843 := mixed_join (b:=28837) h87_88 h88_90
private theorem h84_90 : Mixed 28813 28843 := mixed_join (b:=28818) h84_87 h87_90
private theorem h90_91 : Mixed 28843 28844 := r28843
private theorem h91_92 : Mixed 28844 28859 := g28843
private theorem h92_93 : Mixed 28859 28860 := r28859
private theorem h91_93 : Mixed 28844 28860 := mixed_join (b:=28859) h91_92 h92_93
private theorem h90_93 : Mixed 28843 28860 := mixed_join (b:=28844) h90_91 h91_93
private theorem h93_94 : Mixed 28860 28867 := g28859
private theorem h94_95 : Mixed 28867 28868 := r28867
private theorem h95_96 : Mixed 28868 28871 := g28867
private theorem h94_96 : Mixed 28867 28871 := mixed_join (b:=28868) h94_95 h95_96
private theorem h93_96 : Mixed 28860 28871 := mixed_join (b:=28867) h93_94 h94_96
private theorem h90_96 : Mixed 28843 28871 := mixed_join (b:=28860) h90_93 h93_96
private theorem h84_96 : Mixed 28813 28871 := mixed_join (b:=28843) h84_90 h90_96
private theorem h72_96 : Mixed 28753 28871 := mixed_join (b:=28813) h72_84 h84_96
private theorem h48_96 : Mixed 28649 28871 := mixed_join (b:=28753) h48_72 h72_96
private theorem h0_96 : Mixed 28463 28871 := mixed_join (b:=28649) h0_48 h48_96
public theorem rows : Mixed 28463 28871 := h0_96
end ButheNumeric.Rect.RectGroup066
