module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup175
private theorem s85213x0_1 : Sum (candidate 85213) 1 141 (-480) := checked (by decide +kernel)
private theorem p85213x0_1 : Sum (page 85213) 0 32 10838 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85213x1_2 : Sum (page 85213) 32 32 (-8716) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85213x2_3 : Sum (page 85213) 64 17 (-8691) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85213x1_3 : Sum (page 85213) 32 49 (-17407) := join (a:=32) (n:=32) (m:=17) (z:=(-8716)) (w:=(-8691)) p85213x1_2 p85213x2_3
private theorem p85213x0_3 : Sum (page 85213) 0 81 (-6569) := join (a:=0) (n:=32) (m:=49) (z:=10838) (w:=(-17407)) p85213x0_1 p85213x1_3
private theorem r85213 : Mixed 85213 85214 := rect_one (certify (K:=141) (blocks:=81) (s:=(-480)) (t:=(-6569)) (by decide +kernel) s85213x0_1 p85213x0_3 (by decide +kernel))
private theorem g85213 : Mixed 85214 85223 := from_sparse (skip_interval (n:=9) (w:=0x2048103e02058800602) (by decide +kernel))
private theorem s85223x0_1 : Sum (candidate 85223) 1 141 (-480) := checked (by decide +kernel)
private theorem p85223x0_1 : Sum (page 85223) 0 32 10850 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85223x1_2 : Sum (page 85223) 32 32 (-8734) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85223x2_3 : Sum (page 85223) 64 17 (-8685) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85223x1_3 : Sum (page 85223) 32 49 (-17419) := join (a:=32) (n:=32) (m:=17) (z:=(-8734)) (w:=(-8685)) p85223x1_2 p85223x2_3
private theorem p85223x0_3 : Sum (page 85223) 0 81 (-6569) := join (a:=0) (n:=32) (m:=49) (z:=10850) (w:=(-17419)) p85223x0_1 p85223x1_3
private theorem r85223 : Mixed 85223 85224 := rect_one (certify (K:=141) (blocks:=81) (s:=(-480)) (t:=(-6569)) (by decide +kernel) s85223x0_1 p85223x0_3 (by decide +kernel))
private theorem g85223 : Mixed 85224 85229 := from_sparse (skip_interval (n:=5) (w:=0x4018083208) (by decide +kernel))
private theorem s85229x0_1 : Sum (candidate 85229) 1 141 (-460) := checked (by decide +kernel)
private theorem p85229x0_1 : Sum (page 85229) 0 32 10854 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85229x1_2 : Sum (page 85229) 32 32 (-8771) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85229x2_3 : Sum (page 85229) 64 17 (-8672) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85229x1_3 : Sum (page 85229) 32 49 (-17443) := join (a:=32) (n:=32) (m:=17) (z:=(-8771)) (w:=(-8672)) p85229x1_2 p85229x2_3
private theorem p85229x0_3 : Sum (page 85229) 0 81 (-6589) := join (a:=0) (n:=32) (m:=49) (z:=10854) (w:=(-17443)) p85229x0_1 p85229x1_3
private theorem r85229 : Mixed 85229 85230 := rect_one (certify (K:=141) (blocks:=81) (s:=(-460)) (t:=(-6589)) (by decide +kernel) s85229x0_1 p85229x0_3 (by decide +kernel))
private theorem g85229 : Mixed 85230 85237 := from_sparse (skip_interval (n:=7) (w:=0x100a02018403a02) (by decide +kernel))
private theorem s85237x0_1 : Sum (candidate 85237) 1 141 (-459) := checked (by decide +kernel)
private theorem p85237x0_1 : Sum (page 85237) 0 32 10868 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85237x1_2 : Sum (page 85237) 32 32 (-8784) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85237x2_3 : Sum (page 85237) 64 17 (-8674) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85237x1_3 : Sum (page 85237) 32 49 (-17458) := join (a:=32) (n:=32) (m:=17) (z:=(-8784)) (w:=(-8674)) p85237x1_2 p85237x2_3
private theorem p85237x0_3 : Sum (page 85237) 0 81 (-6590) := join (a:=0) (n:=32) (m:=49) (z:=10868) (w:=(-17458)) p85237x0_1 p85237x1_3
private theorem r85237 : Mixed 85237 85238 := rect_one (certify (K:=141) (blocks:=81) (s:=(-459)) (t:=(-6590)) (by decide +kernel) s85237x0_1 p85237x0_3 (by decide +kernel))
private theorem g85237 : Mixed 85238 85243 := from_sparse (skip_interval (n:=5) (w:=0x2068203602) (by decide +kernel))
private theorem s85243x0_1 : Sum (candidate 85243) 1 141 (-441) := checked (by decide +kernel)
private theorem p85243x0_1 : Sum (page 85243) 0 32 10862 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85243x1_2 : Sum (page 85243) 32 32 (-8798) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85243x2_3 : Sum (page 85243) 64 17 (-8672) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85243x1_3 : Sum (page 85243) 32 49 (-17470) := join (a:=32) (n:=32) (m:=17) (z:=(-8798)) (w:=(-8672)) p85243x1_2 p85243x2_3
private theorem p85243x0_3 : Sum (page 85243) 0 81 (-6608) := join (a:=0) (n:=32) (m:=49) (z:=10862) (w:=(-17470)) p85243x0_1 p85243x1_3
private theorem r85243 : Mixed 85243 85244 := rect_one (certify (K:=141) (blocks:=81) (s:=(-441)) (t:=(-6608)) (by decide +kernel) s85243x0_1 p85243x0_3 (by decide +kernel))
private theorem g85243 : Mixed 85244 85247 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s85247x0_1 : Sum (candidate 85247) 1 141 (-460) := checked (by decide +kernel)
private theorem p85247x0_1 : Sum (page 85247) 0 32 10851 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85247x1_2 : Sum (page 85247) 32 32 (-8763) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85247x2_3 : Sum (page 85247) 64 17 (-8677) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85247x1_3 : Sum (page 85247) 32 49 (-17440) := join (a:=32) (n:=32) (m:=17) (z:=(-8763)) (w:=(-8677)) p85247x1_2 p85247x2_3
private theorem p85247x0_3 : Sum (page 85247) 0 81 (-6589) := join (a:=0) (n:=32) (m:=49) (z:=10851) (w:=(-17440)) p85247x0_1 p85247x1_3
private theorem r85247 : Mixed 85247 85248 := rect_one (certify (K:=141) (blocks:=81) (s:=(-460)) (t:=(-6589)) (by decide +kernel) s85247x0_1 p85247x0_3 (by decide +kernel))
private theorem g85247 : Mixed 85248 85259 := from_sparse (skip_interval (n:=11) (w:=0x81208028080e04018094700) (by decide +kernel))
private theorem s85259x0_1 : Sum (candidate 85259) 1 141 (-457) := checked (by decide +kernel)
private theorem p85259x0_1 : Sum (page 85259) 0 32 10788 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85259x1_2 : Sum (page 85259) 32 32 (-8724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85259x2_3 : Sum (page 85259) 64 17 (-8656) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85259x1_3 : Sum (page 85259) 32 49 (-17380) := join (a:=32) (n:=32) (m:=17) (z:=(-8724)) (w:=(-8656)) p85259x1_2 p85259x2_3
private theorem p85259x0_3 : Sum (page 85259) 0 81 (-6592) := join (a:=0) (n:=32) (m:=49) (z:=10788) (w:=(-17380)) p85259x0_1 p85259x1_3
private theorem r85259 : Mixed 85259 85260 := rect_one (certify (K:=141) (blocks:=81) (s:=(-457)) (t:=(-6592)) (by decide +kernel) s85259x0_1 p85259x0_3 (by decide +kernel))
private theorem g85259 : Mixed 85260 85297 := from_sparse (skip_interval (n:=37) (w:=0x10028081a04098082208018080a04058080620358086a040480a1a08238080604038080a10018081604) (by decide +kernel))
private theorem s85297x0_1 : Sum (candidate 85297) 1 141 (-416) := checked (by decide +kernel)
private theorem p85297x0_1 : Sum (page 85297) 0 32 10786 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85297x1_2 : Sum (page 85297) 32 32 (-8721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85297x2_3 : Sum (page 85297) 64 17 (-8698) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85297x1_3 : Sum (page 85297) 32 49 (-17419) := join (a:=32) (n:=32) (m:=17) (z:=(-8721)) (w:=(-8698)) p85297x1_2 p85297x2_3
private theorem p85297x0_3 : Sum (page 85297) 0 81 (-6633) := join (a:=0) (n:=32) (m:=49) (z:=10786) (w:=(-17419)) p85297x0_1 p85297x1_3
private theorem r85297 : Mixed 85297 85298 := rect_one (certify (K:=141) (blocks:=81) (s:=(-416)) (t:=(-6633)) (by decide +kernel) s85297x0_1 p85297x0_3 (by decide +kernel))
private theorem g85297 : Mixed 85298 85303 := from_sparse (skip_interval (n:=5) (w:=0x2628100602) (by decide +kernel))
private theorem s85303x0_1 : Sum (candidate 85303) 1 141 (-434) := checked (by decide +kernel)
private theorem p85303x0_1 : Sum (page 85303) 0 32 10775 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85303x1_2 : Sum (page 85303) 32 32 (-8697) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85303x2_3 : Sum (page 85303) 64 17 (-8693) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85303x1_3 : Sum (page 85303) 32 49 (-17390) := join (a:=32) (n:=32) (m:=17) (z:=(-8697)) (w:=(-8693)) p85303x1_2 p85303x2_3
private theorem p85303x0_3 : Sum (page 85303) 0 81 (-6615) := join (a:=0) (n:=32) (m:=49) (z:=10775) (w:=(-17390)) p85303x0_1 p85303x1_3
private theorem r85303 : Mixed 85303 85304 := rect_one (certify (K:=141) (blocks:=81) (s:=(-434)) (t:=(-6615)) (by decide +kernel) s85303x0_1 p85303x0_3 (by decide +kernel))
private theorem g85303 : Mixed 85304 85313 := from_sparse (skip_interval (n:=9) (w:=0x400480862040b8080608) (by decide +kernel))
private theorem s85313x0_1 : Sum (candidate 85313) 1 141 (-426) := checked (by decide +kernel)
private theorem p85313x0_1 : Sum (page 85313) 0 32 10768 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85313x1_2 : Sum (page 85313) 32 32 (-8678) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85313x2_3 : Sum (page 85313) 64 17 (-8713) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85313x1_3 : Sum (page 85313) 32 49 (-17391) := join (a:=32) (n:=32) (m:=17) (z:=(-8678)) (w:=(-8713)) p85313x1_2 p85313x2_3
private theorem p85313x0_3 : Sum (page 85313) 0 81 (-6623) := join (a:=0) (n:=32) (m:=49) (z:=10768) (w:=(-17391)) p85313x0_1 p85313x1_3
private theorem r85313 : Mixed 85313 85314 := rect_one (certify (K:=141) (blocks:=81) (s:=(-426)) (t:=(-6623)) (by decide +kernel) s85313x0_1 p85313x0_3 (by decide +kernel))
private theorem g85313 : Mixed 85314 85331 := from_sparse (skip_interval (n:=17) (w:=0x20484016020c8100602148201a02018100a02) (by decide +kernel))
private theorem s85331x0_1 : Sum (candidate 85331) 1 141 (-450) := checked (by decide +kernel)
private theorem p85331x0_1 : Sum (page 85331) 0 32 10724 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85331x1_2 : Sum (page 85331) 32 32 (-8603) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85331x2_3 : Sum (page 85331) 64 17 (-8720) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85331x1_3 : Sum (page 85331) 32 49 (-17323) := join (a:=32) (n:=32) (m:=17) (z:=(-8603)) (w:=(-8720)) p85331x1_2 p85331x2_3
private theorem p85331x0_3 : Sum (page 85331) 0 81 (-6599) := join (a:=0) (n:=32) (m:=49) (z:=10724) (w:=(-17323)) p85331x0_1 p85331x1_3
private theorem r85331 : Mixed 85331 85332 := rect_one (certify (K:=141) (blocks:=81) (s:=(-450)) (t:=(-6599)) (by decide +kernel) s85331x0_1 p85331x0_3 (by decide +kernel))
private theorem g85331 : Mixed 85332 85333 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s85333x0_1 : Sum (candidate 85333) 1 141 (-441) := checked (by decide +kernel)
private theorem p85333x0_1 : Sum (page 85333) 0 32 10721 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85333x1_2 : Sum (page 85333) 32 32 (-8613) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85333x2_3 : Sum (page 85333) 64 17 (-8716) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85333x1_3 : Sum (page 85333) 32 49 (-17329) := join (a:=32) (n:=32) (m:=17) (z:=(-8613)) (w:=(-8716)) p85333x1_2 p85333x2_3
private theorem p85333x0_3 : Sum (page 85333) 0 81 (-6608) := join (a:=0) (n:=32) (m:=49) (z:=10721) (w:=(-17329)) p85333x0_1 p85333x1_3
private theorem r85333 : Mixed 85333 85334 := rect_one (certify (K:=141) (blocks:=81) (s:=(-441)) (t:=(-6608)) (by decide +kernel) s85333x0_1 p85333x0_3 (by decide +kernel))
private theorem g85333 : Mixed 85334 85361 := from_sparse (skip_interval (n:=27) (w:=0x400602088100a02018200e02058103602028803e02018107a02038200602) (by decide +kernel))
private theorem s85361x0_1 : Sum (candidate 85361) 1 141 (-486) := checked (by decide +kernel)
private theorem p85361x0_1 : Sum (page 85361) 0 32 10785 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85361x1_2 : Sum (page 85361) 32 32 (-8627) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85361x2_3 : Sum (page 85361) 64 17 (-8721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85361x1_3 : Sum (page 85361) 32 49 (-17348) := join (a:=32) (n:=32) (m:=17) (z:=(-8627)) (w:=(-8721)) p85361x1_2 p85361x2_3
private theorem p85361x0_3 : Sum (page 85361) 0 81 (-6563) := join (a:=0) (n:=32) (m:=49) (z:=10785) (w:=(-17348)) p85361x0_1 p85361x1_3
private theorem r85361 : Mixed 85361 85362 := rect_one (certify (K:=141) (blocks:=81) (s:=(-486)) (t:=(-6563)) (by decide +kernel) s85361x0_1 p85361x0_3 (by decide +kernel))
private theorem g85361 : Mixed 85362 85363 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s85363x0_1 : Sum (candidate 85363) 1 141 (-477) := checked (by decide +kernel)
private theorem p85363x0_1 : Sum (page 85363) 0 32 10776 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85363x1_2 : Sum (page 85363) 32 32 (-8630) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85363x2_3 : Sum (page 85363) 64 17 (-8718) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85363x1_3 : Sum (page 85363) 32 49 (-17348) := join (a:=32) (n:=32) (m:=17) (z:=(-8630)) (w:=(-8718)) p85363x1_2 p85363x2_3
private theorem p85363x0_3 : Sum (page 85363) 0 81 (-6572) := join (a:=0) (n:=32) (m:=49) (z:=10776) (w:=(-17348)) p85363x0_1 p85363x1_3
private theorem r85363 : Mixed 85363 85364 := rect_one (certify (K:=141) (blocks:=81) (s:=(-477)) (t:=(-6572)) (by decide +kernel) s85363x0_1 p85363x0_3 (by decide +kernel))
private theorem g85363 : Mixed 85364 85369 := from_sparse (skip_interval (n:=5) (w:=0x8098081204) (by decide +kernel))
private theorem s85369x0_1 : Sum (candidate 85369) 1 141 (-478) := checked (by decide +kernel)
private theorem p85369x0_1 : Sum (page 85369) 0 32 10785 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85369x1_2 : Sum (page 85369) 32 32 (-8661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85369x2_3 : Sum (page 85369) 64 17 (-8695) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85369x1_3 : Sum (page 85369) 32 49 (-17356) := join (a:=32) (n:=32) (m:=17) (z:=(-8661)) (w:=(-8695)) p85369x1_2 p85369x2_3
private theorem p85369x0_3 : Sum (page 85369) 0 81 (-6571) := join (a:=0) (n:=32) (m:=49) (z:=10785) (w:=(-17356)) p85369x0_1 p85369x1_3
private theorem r85369 : Mixed 85369 85370 := rect_one (certify (K:=141) (blocks:=81) (s:=(-478)) (t:=(-6571)) (by decide +kernel) s85369x0_1 p85369x0_3 (by decide +kernel))
private theorem g85369 : Mixed 85370 85381 := from_sparse (skip_interval (n:=11) (w:=0x100e0201a00fa021d8100602) (by decide +kernel))
private theorem s85381x0_1 : Sum (candidate 85381) 1 141 (-492) := checked (by decide +kernel)
private theorem p85381x0_1 : Sum (page 85381) 0 32 10820 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85381x1_2 : Sum (page 85381) 32 32 (-8699) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85381x2_3 : Sum (page 85381) 64 17 (-8678) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85381x1_3 : Sum (page 85381) 32 49 (-17377) := join (a:=32) (n:=32) (m:=17) (z:=(-8699)) (w:=(-8678)) p85381x1_2 p85381x2_3
private theorem p85381x0_3 : Sum (page 85381) 0 81 (-6557) := join (a:=0) (n:=32) (m:=49) (z:=10820) (w:=(-17377)) p85381x0_1 p85381x1_3
private theorem r85381 : Mixed 85381 85382 := rect_one (certify (K:=141) (blocks:=81) (s:=(-492)) (t:=(-6557)) (by decide +kernel) s85381x0_1 p85381x0_3 (by decide +kernel))
private theorem g85381 : Mixed 85382 85411 := from_sparse (skip_interval (n:=29) (w:=0x26f88006020281052020d8202e0206810060203840220201810ce02028201202) (by decide +kernel))
private theorem s85411x0_1 : Sum (candidate 85411) 1 141 (-478) := checked (by decide +kernel)
private theorem p85411x0_1 : Sum (page 85411) 0 32 10791 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85411x1_2 : Sum (page 85411) 32 32 (-8694) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85411x2_3 : Sum (page 85411) 64 17 (-8668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85411x1_3 : Sum (page 85411) 32 49 (-17362) := join (a:=32) (n:=32) (m:=17) (z:=(-8694)) (w:=(-8668)) p85411x1_2 p85411x2_3
private theorem p85411x0_3 : Sum (page 85411) 0 81 (-6571) := join (a:=0) (n:=32) (m:=49) (z:=10791) (w:=(-17362)) p85411x0_1 p85411x1_3
private theorem r85411 : Mixed 85411 85412 := rect_one (certify (K:=141) (blocks:=81) (s:=(-478)) (t:=(-6571)) (by decide +kernel) s85411x0_1 p85411x0_3 (by decide +kernel))
private theorem g85411 : Mixed 85412 85427 := from_sparse (skip_interval (n:=15) (w:=0x80610068080e0404809ca08028080604) (by decide +kernel))
private theorem s85427x0_1 : Sum (candidate 85427) 1 141 (-475) := checked (by decide +kernel)
private theorem p85427x0_1 : Sum (page 85427) 0 32 10752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85427x1_2 : Sum (page 85427) 32 32 (-8680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85427x2_3 : Sum (page 85427) 64 17 (-8646) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85427x1_3 : Sum (page 85427) 32 49 (-17326) := join (a:=32) (n:=32) (m:=17) (z:=(-8680)) (w:=(-8646)) p85427x1_2 p85427x2_3
private theorem p85427x0_3 : Sum (page 85427) 0 81 (-6574) := join (a:=0) (n:=32) (m:=49) (z:=10752) (w:=(-17326)) p85427x0_1 p85427x1_3
private theorem r85427 : Mixed 85427 85428 := rect_one (certify (K:=141) (blocks:=81) (s:=(-475)) (t:=(-6574)) (by decide +kernel) s85427x0_1 p85427x0_3 (by decide +kernel))
private theorem g85427 : Mixed 85428 85429 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s85429x0_1 : Sum (candidate 85429) 1 141 (-471) := checked (by decide +kernel)
private theorem p85429x0_1 : Sum (page 85429) 0 32 10744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85429x1_2 : Sum (page 85429) 32 32 (-8682) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85429x2_3 : Sum (page 85429) 64 17 (-8640) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85429x1_3 : Sum (page 85429) 32 49 (-17322) := join (a:=32) (n:=32) (m:=17) (z:=(-8682)) (w:=(-8640)) p85429x1_2 p85429x2_3
private theorem p85429x0_3 : Sum (page 85429) 0 81 (-6578) := join (a:=0) (n:=32) (m:=49) (z:=10744) (w:=(-17322)) p85429x0_1 p85429x1_3
private theorem r85429 : Mixed 85429 85430 := rect_one (certify (K:=141) (blocks:=81) (s:=(-471)) (t:=(-6578)) (by decide +kernel) s85429x0_1 p85429x0_3 (by decide +kernel))
private theorem g85429 : Mixed 85430 85439 := from_sparse (skip_interval (n:=9) (w:=0x2048100a02128200602) (by decide +kernel))
private theorem s85439x0_1 : Sum (candidate 85439) 1 141 (-558) := checked (by decide +kernel)
private theorem p85439x0_1 : Sum (page 85439) 0 32 10792 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85439x1_2 : Sum (page 85439) 32 32 (-8663) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85439x2_3 : Sum (page 85439) 64 17 (-8620) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85439x1_3 : Sum (page 85439) 32 49 (-17283) := join (a:=32) (n:=32) (m:=17) (z:=(-8663)) (w:=(-8620)) p85439x1_2 p85439x2_3
private theorem p85439x0_3 : Sum (page 85439) 0 81 (-6491) := join (a:=0) (n:=32) (m:=49) (z:=10792) (w:=(-17283)) p85439x0_1 p85439x1_3
private theorem r85439 : Mixed 85439 85440 := rect_one (certify (K:=141) (blocks:=81) (s:=(-558)) (t:=(-6491)) (by decide +kernel) s85439x0_1 p85439x0_3 (by decide +kernel))
private theorem g85439 : Mixed 85440 85447 := from_sparse (skip_interval (n:=7) (w:=0x80a04018085640) (by decide +kernel))
private theorem s85447x0_1 : Sum (candidate 85447) 1 141 (-569) := checked (by decide +kernel)
private theorem p85447x0_1 : Sum (page 85447) 0 32 10805 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85447x1_2 : Sum (page 85447) 32 32 (-8671) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85447x2_3 : Sum (page 85447) 64 17 (-8614) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85447x1_3 : Sum (page 85447) 32 49 (-17285) := join (a:=32) (n:=32) (m:=17) (z:=(-8671)) (w:=(-8614)) p85447x1_2 p85447x2_3
private theorem p85447x0_3 : Sum (page 85447) 0 81 (-6480) := join (a:=0) (n:=32) (m:=49) (z:=10805) (w:=(-17285)) p85447x0_1 p85447x1_3
private theorem r85447 : Mixed 85447 85448 := rect_one (certify (K:=141) (blocks:=81) (s:=(-569)) (t:=(-6480)) (by decide +kernel) s85447x0_1 p85447x0_3 (by decide +kernel))
private theorem g85447 : Mixed 85448 85451 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s85451x0_1 : Sum (candidate 85451) 1 141 (-557) := checked (by decide +kernel)
private theorem p85451x0_1 : Sum (page 85451) 0 32 10775 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85451x1_2 : Sum (page 85451) 32 32 (-8656) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85451x2_3 : Sum (page 85451) 64 17 (-8611) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85451x1_3 : Sum (page 85451) 32 49 (-17267) := join (a:=32) (n:=32) (m:=17) (z:=(-8656)) (w:=(-8611)) p85451x1_2 p85451x2_3
private theorem p85451x0_3 : Sum (page 85451) 0 81 (-6492) := join (a:=0) (n:=32) (m:=49) (z:=10775) (w:=(-17267)) p85451x0_1 p85451x1_3
private theorem r85451 : Mixed 85451 85452 := rect_one (certify (K:=141) (blocks:=81) (s:=(-557)) (t:=(-6492)) (by decide +kernel) s85451x0_1 p85451x0_3 (by decide +kernel))
private theorem g85451 : Mixed 85452 85453 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s85453x0_1 : Sum (candidate 85453) 1 141 (-542) := checked (by decide +kernel)
private theorem p85453x0_1 : Sum (page 85453) 0 32 10753 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85453x1_2 : Sum (page 85453) 32 32 (-8663) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85453x2_3 : Sum (page 85453) 64 17 (-8597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85453x1_3 : Sum (page 85453) 32 49 (-17260) := join (a:=32) (n:=32) (m:=17) (z:=(-8663)) (w:=(-8597)) p85453x1_2 p85453x2_3
private theorem p85453x0_3 : Sum (page 85453) 0 81 (-6507) := join (a:=0) (n:=32) (m:=49) (z:=10753) (w:=(-17260)) p85453x0_1 p85453x1_3
private theorem r85453 : Mixed 85453 85454 := rect_one (certify (K:=141) (blocks:=81) (s:=(-542)) (t:=(-6507)) (by decide +kernel) s85453x0_1 p85453x0_3 (by decide +kernel))
private theorem g85453 : Mixed 85454 85469 := from_sparse (skip_interval (n:=15) (w:=0x100602028200e0201810160230840a202) (by decide +kernel))
private theorem s85469x0_1 : Sum (candidate 85469) 1 141 (-504) := checked (by decide +kernel)
private theorem p85469x0_1 : Sum (page 85469) 0 32 10788 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85469x1_2 : Sum (page 85469) 32 32 (-8740) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85469x2_3 : Sum (page 85469) 64 17 (-8593) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85469x1_3 : Sum (page 85469) 32 49 (-17333) := join (a:=32) (n:=32) (m:=17) (z:=(-8740)) (w:=(-8593)) p85469x1_2 p85469x2_3
private theorem p85469x0_3 : Sum (page 85469) 0 81 (-6545) := join (a:=0) (n:=32) (m:=49) (z:=10788) (w:=(-17333)) p85469x0_1 p85469x1_3
private theorem r85469 : Mixed 85469 85470 := rect_one (certify (K:=141) (blocks:=81) (s:=(-504)) (t:=(-6545)) (by decide +kernel) s85469x0_1 p85469x0_3 (by decide +kernel))
private theorem g85469 : Mixed 85470 85487 := from_sparse (skip_interval (n:=17) (w:=0x201810920205820060203810320204880fe02) (by decide +kernel))
private theorem s85487x0_1 : Sum (candidate 85487) 1 141 (-504) := checked (by decide +kernel)
private theorem p85487x0_1 : Sum (page 85487) 0 32 10777 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85487x1_2 : Sum (page 85487) 32 32 (-8722) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85487x2_3 : Sum (page 85487) 64 17 (-8600) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85487x1_3 : Sum (page 85487) 32 49 (-17322) := join (a:=32) (n:=32) (m:=17) (z:=(-8722)) (w:=(-8600)) p85487x1_2 p85487x2_3
private theorem p85487x0_3 : Sum (page 85487) 0 81 (-6545) := join (a:=0) (n:=32) (m:=49) (z:=10777) (w:=(-17322)) p85487x0_1 p85487x1_3
private theorem r85487 : Mixed 85487 85488 := rect_one (certify (K:=141) (blocks:=81) (s:=(-504)) (t:=(-6545)) (by decide +kernel) s85487x0_1 p85487x0_3 (by decide +kernel))
private theorem g85487 : Mixed 85488 85513 := from_sparse (skip_interval (n:=25) (w:=0x8748083604128080aa7018081a04608080608028082204048086a10) (by decide +kernel))
private theorem s85513x0_1 : Sum (candidate 85513) 1 140 (-395) := checked (by decide +kernel)
private theorem p85513x0_1 : Sum (page 85513) 0 32 10730 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85513x1_2 : Sum (page 85513) 32 32 (-8720) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85513x2_3 : Sum (page 85513) 64 17 (-8614) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85513x1_3 : Sum (page 85513) 32 49 (-17334) := join (a:=32) (n:=32) (m:=17) (z:=(-8720)) (w:=(-8614)) p85513x1_2 p85513x2_3
private theorem p85513x0_3 : Sum (page 85513) 0 81 (-6604) := join (a:=0) (n:=32) (m:=49) (z:=10730) (w:=(-17334)) p85513x0_1 p85513x1_3
private theorem r85513 : Mixed 85513 85514 := rect_one (certify (K:=140) (blocks:=81) (s:=(-395)) (t:=(-6604)) (by decide +kernel) s85513x0_1 p85513x0_3 (by decide +kernel))
private theorem g85513 : Mixed 85514 85517 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s85517x0_1 : Sum (candidate 85517) 1 140 (-412) := checked (by decide +kernel)
private theorem p85517x0_1 : Sum (page 85517) 0 32 10744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85517x1_2 : Sum (page 85517) 32 32 (-8722) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85517x2_3 : Sum (page 85517) 64 17 (-8609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85517x1_3 : Sum (page 85517) 32 49 (-17331) := join (a:=32) (n:=32) (m:=17) (z:=(-8722)) (w:=(-8609)) p85517x1_2 p85517x2_3
private theorem p85517x0_3 : Sum (page 85517) 0 81 (-6587) := join (a:=0) (n:=32) (m:=49) (z:=10744) (w:=(-17331)) p85517x0_1 p85517x1_3
private theorem r85517 : Mixed 85517 85518 := rect_one (certify (K:=140) (blocks:=81) (s:=(-412)) (t:=(-6587)) (by decide +kernel) s85517x0_1 p85517x0_3 (by decide +kernel))
private theorem g85517 : Mixed 85518 85523 := from_sparse (skip_interval (n:=5) (w:=0x2018400e02) (by decide +kernel))
private theorem s85523x0_1 : Sum (candidate 85523) 1 140 (-412) := checked (by decide +kernel)
private theorem p85523x0_1 : Sum (page 85523) 0 32 10754 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85523x1_2 : Sum (page 85523) 32 32 (-8721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85523x2_3 : Sum (page 85523) 64 17 (-8620) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85523x1_3 : Sum (page 85523) 32 49 (-17341) := join (a:=32) (n:=32) (m:=17) (z:=(-8721)) (w:=(-8620)) p85523x1_2 p85523x2_3
private theorem p85523x0_3 : Sum (page 85523) 0 81 (-6587) := join (a:=0) (n:=32) (m:=49) (z:=10754) (w:=(-17341)) p85523x0_1 p85523x1_3
private theorem r85523 : Mixed 85523 85524 := rect_one (certify (K:=140) (blocks:=81) (s:=(-412)) (t:=(-6587)) (by decide +kernel) s85523x0_1 p85523x0_3 (by decide +kernel))
private theorem g85523 : Mixed 85524 85531 := from_sparse (skip_interval (n:=7) (w:=0x8b208048083204) (by decide +kernel))
private theorem s85531x0_1 : Sum (candidate 85531) 1 140 (-401) := checked (by decide +kernel)
private theorem p85531x0_1 : Sum (page 85531) 0 32 10740 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85531x1_2 : Sum (page 85531) 32 32 (-8709) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85531x2_3 : Sum (page 85531) 64 17 (-8629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85531x1_3 : Sum (page 85531) 32 49 (-17338) := join (a:=32) (n:=32) (m:=17) (z:=(-8709)) (w:=(-8629)) p85531x1_2 p85531x2_3
private theorem p85531x0_3 : Sum (page 85531) 0 81 (-6598) := join (a:=0) (n:=32) (m:=49) (z:=10740) (w:=(-17338)) p85531x0_1 p85531x1_3
private theorem r85531 : Mixed 85531 85532 := rect_one (certify (K:=140) (blocks:=81) (s:=(-401)) (t:=(-6598)) (by decide +kernel) s85531x0_1 p85531x0_3 (by decide +kernel))
private theorem g85531 : Mixed 85532 85549 := from_sparse (skip_interval (n:=17) (w:=0x403808120841808e204018082e20028080604) (by decide +kernel))
private theorem s85549x0_1 : Sum (candidate 85549) 1 140 (-433) := checked (by decide +kernel)
private theorem p85549x0_1 : Sum (page 85549) 0 32 10731 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85549x1_2 : Sum (page 85549) 32 32 (-8661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85549x2_3 : Sum (page 85549) 64 17 (-8636) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85549x1_3 : Sum (page 85549) 32 49 (-17297) := join (a:=32) (n:=32) (m:=17) (z:=(-8661)) (w:=(-8636)) p85549x1_2 p85549x2_3
private theorem p85549x0_3 : Sum (page 85549) 0 81 (-6566) := join (a:=0) (n:=32) (m:=49) (z:=10731) (w:=(-17297)) p85549x0_1 p85549x1_3
private theorem r85549 : Mixed 85549 85550 := rect_one (certify (K:=140) (blocks:=81) (s:=(-433)) (t:=(-6566)) (by decide +kernel) s85549x0_1 p85549x0_3 (by decide +kernel))
private theorem g85549 : Mixed 85550 85571 := from_sparse (skip_interval (n:=21) (w:=0x2019005202028103602038208602018100a02068400602) (by decide +kernel))
private theorem s85571x0_1 : Sum (candidate 85571) 1 140 (-449) := checked (by decide +kernel)
private theorem p85571x0_1 : Sum (page 85571) 0 32 10762 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85571x1_2 : Sum (page 85571) 32 32 (-8676) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85571x2_3 : Sum (page 85571) 64 17 (-8636) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85571x1_3 : Sum (page 85571) 32 49 (-17312) := join (a:=32) (n:=32) (m:=17) (z:=(-8676)) (w:=(-8636)) p85571x1_2 p85571x2_3
private theorem p85571x0_3 : Sum (page 85571) 0 81 (-6550) := join (a:=0) (n:=32) (m:=49) (z:=10762) (w:=(-17312)) p85571x0_1 p85571x1_3
private theorem r85571 : Mixed 85571 85572 := rect_one (certify (K:=140) (blocks:=81) (s:=(-449)) (t:=(-6550)) (by decide +kernel) s85571x0_1 p85571x0_3 (by decide +kernel))
private theorem g85571 : Mixed 85572 85577 := from_sparse (skip_interval (n:=5) (w:=0x801808a604) (by decide +kernel))
private theorem s85577x0_1 : Sum (candidate 85577) 1 140 (-452) := checked (by decide +kernel)
private theorem p85577x0_1 : Sum (page 85577) 0 32 10751 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85577x1_2 : Sum (page 85577) 32 32 (-8667) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85577x2_3 : Sum (page 85577) 64 17 (-8631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85577x1_3 : Sum (page 85577) 32 49 (-17298) := join (a:=32) (n:=32) (m:=17) (z:=(-8667)) (w:=(-8631)) p85577x1_2 p85577x2_3
private theorem p85577x0_3 : Sum (page 85577) 0 81 (-6547) := join (a:=0) (n:=32) (m:=49) (z:=10751) (w:=(-17298)) p85577x0_1 p85577x1_3
private theorem r85577 : Mixed 85577 85578 := rect_one (certify (K:=140) (blocks:=81) (s:=(-452)) (t:=(-6547)) (by decide +kernel) s85577x0_1 p85577x0_3 (by decide +kernel))
private theorem g85577 : Mixed 85578 85597 := from_sparse (skip_interval (n:=19) (w:=0x100a02018201602038100602028402e02048101a02) (by decide +kernel))
private theorem s85597x0_1 : Sum (candidate 85597) 1 140 (-461) := checked (by decide +kernel)
private theorem p85597x0_1 : Sum (page 85597) 0 32 10749 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85597x1_2 : Sum (page 85597) 32 32 (-8650) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85597x2_3 : Sum (page 85597) 64 17 (-8637) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85597x1_3 : Sum (page 85597) 32 49 (-17287) := join (a:=32) (n:=32) (m:=17) (z:=(-8650)) (w:=(-8637)) p85597x1_2 p85597x2_3
private theorem p85597x0_3 : Sum (page 85597) 0 81 (-6538) := join (a:=0) (n:=32) (m:=49) (z:=10749) (w:=(-17287)) p85597x0_1 p85597x1_3
private theorem r85597 : Mixed 85597 85598 := rect_one (certify (K:=140) (blocks:=81) (s:=(-461)) (t:=(-6538)) (by decide +kernel) s85597x0_1 p85597x0_3 (by decide +kernel))
private theorem g85597 : Mixed 85598 85601 := from_sparse (skip_interval (n:=3) (w:=0x801202) (by decide +kernel))
private theorem s85601x0_1 : Sum (candidate 85601) 1 140 (-444) := checked (by decide +kernel)
private theorem p85601x0_1 : Sum (page 85601) 0 32 10741 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85601x1_2 : Sum (page 85601) 32 32 (-8657) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85601x2_3 : Sum (page 85601) 64 17 (-8639) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85601x1_3 : Sum (page 85601) 32 49 (-17296) := join (a:=32) (n:=32) (m:=17) (z:=(-8657)) (w:=(-8639)) p85601x1_2 p85601x2_3
private theorem p85601x0_3 : Sum (page 85601) 0 81 (-6555) := join (a:=0) (n:=32) (m:=49) (z:=10741) (w:=(-17296)) p85601x0_1 p85601x1_3
private theorem r85601 : Mixed 85601 85602 := rect_one (certify (K:=140) (blocks:=81) (s:=(-444)) (t:=(-6555)) (by decide +kernel) s85601x0_1 p85601x0_3 (by decide +kernel))
private theorem g85601 : Mixed 85602 85607 := from_sparse (skip_interval (n:=5) (w:=0x2018106202) (by decide +kernel))
private theorem s85607x0_1 : Sum (candidate 85607) 1 140 (-443) := checked (by decide +kernel)
private theorem p85607x0_1 : Sum (page 85607) 0 32 10740 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85607x1_2 : Sum (page 85607) 32 32 (-8654) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85607x2_3 : Sum (page 85607) 64 17 (-8642) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85607x1_3 : Sum (page 85607) 32 49 (-17296) := join (a:=32) (n:=32) (m:=17) (z:=(-8654)) (w:=(-8642)) p85607x1_2 p85607x2_3
private theorem p85607x0_3 : Sum (page 85607) 0 81 (-6556) := join (a:=0) (n:=32) (m:=49) (z:=10740) (w:=(-17296)) p85607x0_1 p85607x1_3
private theorem r85607 : Mixed 85607 85608 := rect_one (certify (K:=140) (blocks:=81) (s:=(-443)) (t:=(-6556)) (by decide +kernel) s85607x0_1 p85607x0_3 (by decide +kernel))
private theorem g85607 : Mixed 85608 85619 := from_sparse (skip_interval (n:=11) (w:=0x8a210028081604018087608) (by decide +kernel))
private theorem s85619x0_1 : Sum (candidate 85619) 1 140 (-445) := checked (by decide +kernel)
private theorem p85619x0_1 : Sum (page 85619) 0 32 10758 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85619x1_2 : Sum (page 85619) 32 32 (-8666) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85619x2_3 : Sum (page 85619) 64 17 (-8646) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85619x1_3 : Sum (page 85619) 32 49 (-17312) := join (a:=32) (n:=32) (m:=17) (z:=(-8666)) (w:=(-8646)) p85619x1_2 p85619x2_3
private theorem p85619x0_3 : Sum (page 85619) 0 81 (-6554) := join (a:=0) (n:=32) (m:=49) (z:=10758) (w:=(-17312)) p85619x0_1 p85619x1_3
private theorem r85619 : Mixed 85619 85620 := rect_one (certify (K:=140) (blocks:=81) (s:=(-445)) (t:=(-6554)) (by decide +kernel) s85619x0_1 p85619x0_3 (by decide +kernel))
private theorem g85619 : Mixed 85620 85621 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s85621x0_1 : Sum (candidate 85621) 1 140 (-442) := checked (by decide +kernel)
private theorem p85621x0_1 : Sum (page 85621) 0 32 10747 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85621x1_2 : Sum (page 85621) 32 32 (-8668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85621x2_3 : Sum (page 85621) 64 17 (-8636) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85621x1_3 : Sum (page 85621) 32 49 (-17304) := join (a:=32) (n:=32) (m:=17) (z:=(-8668)) (w:=(-8636)) p85621x1_2 p85621x2_3
private theorem p85621x0_3 : Sum (page 85621) 0 81 (-6557) := join (a:=0) (n:=32) (m:=49) (z:=10747) (w:=(-17304)) p85621x0_1 p85621x1_3
private theorem r85621 : Mixed 85621 85622 := rect_one (certify (K:=140) (blocks:=81) (s:=(-442)) (t:=(-6557)) (by decide +kernel) s85621x0_1 p85621x0_3 (by decide +kernel))
private theorem g85621 : Mixed 85622 85627 := from_sparse (skip_interval (n:=5) (w:=0x2448200602) (by decide +kernel))
private theorem s85627x0_1 : Sum (candidate 85627) 1 140 (-440) := checked (by decide +kernel)
private theorem p85627x0_1 : Sum (page 85627) 0 32 10725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85627x1_2 : Sum (page 85627) 32 32 (-8647) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85627x2_3 : Sum (page 85627) 64 17 (-8637) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85627x1_3 : Sum (page 85627) 32 49 (-17284) := join (a:=32) (n:=32) (m:=17) (z:=(-8647)) (w:=(-8637)) p85627x1_2 p85627x2_3
private theorem p85627x0_3 : Sum (page 85627) 0 81 (-6559) := join (a:=0) (n:=32) (m:=49) (z:=10725) (w:=(-17284)) p85627x0_1 p85627x1_3
private theorem r85627 : Mixed 85627 85628 := rect_one (certify (K:=140) (blocks:=81) (s:=(-440)) (t:=(-6559)) (by decide +kernel) s85627x0_1 p85627x0_3 (by decide +kernel))
private theorem g85627 : Mixed 85628 85639 := from_sparse (skip_interval (n:=11) (w:=0x83a04048082680038080604) (by decide +kernel))
private theorem s85639x0_1 : Sum (candidate 85639) 1 140 (-473) := checked (by decide +kernel)
private theorem p85639x0_1 : Sum (page 85639) 0 32 10724 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85639x1_2 : Sum (page 85639) 32 32 (-8609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85639x2_3 : Sum (page 85639) 64 17 (-8641) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85639x1_3 : Sum (page 85639) 32 49 (-17250) := join (a:=32) (n:=32) (m:=17) (z:=(-8609)) (w:=(-8641)) p85639x1_2 p85639x2_3
private theorem p85639x0_3 : Sum (page 85639) 0 81 (-6526) := join (a:=0) (n:=32) (m:=49) (z:=10724) (w:=(-17250)) p85639x0_1 p85639x1_3
private theorem r85639 : Mixed 85639 85640 := rect_one (certify (K:=140) (blocks:=81) (s:=(-473)) (t:=(-6526)) (by decide +kernel) s85639x0_1 p85639x0_3 (by decide +kernel))
private theorem g85639 : Mixed 85640 85643 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s85643x0_1 : Sum (candidate 85643) 1 140 (-507) := checked (by decide +kernel)
private theorem p85643x0_1 : Sum (page 85643) 0 32 10746 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85643x1_2 : Sum (page 85643) 32 32 (-8607) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85643x2_3 : Sum (page 85643) 64 17 (-8631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85643x1_3 : Sum (page 85643) 32 49 (-17238) := join (a:=32) (n:=32) (m:=17) (z:=(-8607)) (w:=(-8631)) p85643x1_2 p85643x2_3
private theorem p85643x0_3 : Sum (page 85643) 0 81 (-6492) := join (a:=0) (n:=32) (m:=49) (z:=10746) (w:=(-17238)) p85643x0_1 p85643x1_3
private theorem r85643 : Mixed 85643 85644 := rect_one (certify (K:=140) (blocks:=81) (s:=(-507)) (t:=(-6492)) (by decide +kernel) s85643x0_1 p85643x0_3 (by decide +kernel))
private theorem g85643 : Mixed 85644 85661 := from_sparse (skip_interval (n:=17) (w:=0x4018081608028081204308085210018080a04) (by decide +kernel))
private theorem s85661x0_1 : Sum (candidate 85661) 1 140 (-437) := checked (by decide +kernel)
private theorem p85661x0_1 : Sum (page 85661) 0 32 10740 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85661x1_2 : Sum (page 85661) 32 32 (-8655) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85661x2_3 : Sum (page 85661) 64 17 (-8647) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85661x1_3 : Sum (page 85661) 32 49 (-17302) := join (a:=32) (n:=32) (m:=17) (z:=(-8655)) (w:=(-8647)) p85661x1_2 p85661x2_3
private theorem p85661x0_3 : Sum (page 85661) 0 81 (-6562) := join (a:=0) (n:=32) (m:=49) (z:=10740) (w:=(-17302)) p85661x0_1 p85661x1_3
private theorem r85661 : Mixed 85661 85662 := rect_one (certify (K:=140) (blocks:=81) (s:=(-437)) (t:=(-6562)) (by decide +kernel) s85661x0_1 p85661x0_3 (by decide +kernel))
private theorem g85661 : Mixed 85662 85667 := from_sparse (skip_interval (n:=5) (w:=0x2018802202) (by decide +kernel))
private theorem s85667x0_1 : Sum (candidate 85667) 1 140 (-478) := checked (by decide +kernel)
private theorem p85667x0_1 : Sum (page 85667) 0 32 10717 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85667x1_2 : Sum (page 85667) 32 32 (-8597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85667x2_3 : Sum (page 85667) 64 17 (-8641) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85667x1_3 : Sum (page 85667) 32 49 (-17238) := join (a:=32) (n:=32) (m:=17) (z:=(-8597)) (w:=(-8641)) p85667x1_2 p85667x2_3
private theorem p85667x0_3 : Sum (page 85667) 0 81 (-6521) := join (a:=0) (n:=32) (m:=49) (z:=10717) (w:=(-17238)) p85667x0_1 p85667x1_3
private theorem r85667 : Mixed 85667 85668 := rect_one (certify (K:=140) (blocks:=81) (s:=(-478)) (t:=(-6521)) (by decide +kernel) s85667x0_1 p85667x0_3 (by decide +kernel))
private theorem g85667 : Mixed 85668 85669 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s85669x0_1 : Sum (candidate 85669) 1 140 (-481) := checked (by decide +kernel)
private theorem p85669x0_1 : Sum (page 85669) 0 32 10724 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85669x1_2 : Sum (page 85669) 32 32 (-8595) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85669x2_3 : Sum (page 85669) 64 17 (-8647) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85669x1_3 : Sum (page 85669) 32 49 (-17242) := join (a:=32) (n:=32) (m:=17) (z:=(-8595)) (w:=(-8647)) p85669x1_2 p85669x2_3
private theorem p85669x0_3 : Sum (page 85669) 0 81 (-6518) := join (a:=0) (n:=32) (m:=49) (z:=10724) (w:=(-17242)) p85669x0_1 p85669x1_3
private theorem r85669 : Mixed 85669 85670 := rect_one (certify (K:=140) (blocks:=81) (s:=(-481)) (t:=(-6518)) (by decide +kernel) s85669x0_1 p85669x0_3 (by decide +kernel))
private theorem g85669 : Mixed 85670 85691 := from_sparse (skip_interval (n:=21) (w:=0x2048200e02028100602178401602018103202038203602) (by decide +kernel))
private theorem s85691x0_1 : Sum (candidate 85691) 1 140 (-492) := checked (by decide +kernel)
private theorem p85691x0_1 : Sum (page 85691) 0 32 10747 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85691x1_2 : Sum (page 85691) 32 32 (-8574) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85691x2_3 : Sum (page 85691) 64 17 (-8680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85691x1_3 : Sum (page 85691) 32 49 (-17254) := join (a:=32) (n:=32) (m:=17) (z:=(-8574)) (w:=(-8680)) p85691x1_2 p85691x2_3
private theorem p85691x0_3 : Sum (page 85691) 0 81 (-6507) := join (a:=0) (n:=32) (m:=49) (z:=10747) (w:=(-17254)) p85691x0_1 p85691x1_3
private theorem r85691 : Mixed 85691 85692 := rect_one (certify (K:=140) (blocks:=81) (s:=(-492)) (t:=(-6507)) (by decide +kernel) s85691x0_1 p85691x0_3 (by decide +kernel))
private theorem g85691 : Mixed 85692 85703 := from_sparse (skip_interval (n:=11) (w:=0x80604158082240018088604) (by decide +kernel))
private theorem s85703x0_1 : Sum (candidate 85703) 1 140 (-503) := checked (by decide +kernel)
private theorem p85703x0_1 : Sum (page 85703) 0 32 10766 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85703x1_2 : Sum (page 85703) 32 32 (-8582) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85703x2_3 : Sum (page 85703) 64 17 (-8680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85703x1_3 : Sum (page 85703) 32 49 (-17262) := join (a:=32) (n:=32) (m:=17) (z:=(-8582)) (w:=(-8680)) p85703x1_2 p85703x2_3
private theorem p85703x0_3 : Sum (page 85703) 0 81 (-6496) := join (a:=0) (n:=32) (m:=49) (z:=10766) (w:=(-17262)) p85703x0_1 p85703x1_3
private theorem r85703 : Mixed 85703 85704 := rect_one (certify (K:=140) (blocks:=81) (s:=(-503)) (t:=(-6496)) (by decide +kernel) s85703x0_1 p85703x0_3 (by decide +kernel))
private theorem g85703 : Mixed 85704 85711 := from_sparse (skip_interval (n:=7) (w:=0x81a04048080a08) (by decide +kernel))
private theorem s85711x0_1 : Sum (candidate 85711) 1 140 (-482) := checked (by decide +kernel)
private theorem p85711x0_1 : Sum (page 85711) 0 32 10753 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85711x1_2 : Sum (page 85711) 32 32 (-8597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85711x2_3 : Sum (page 85711) 64 17 (-8673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85711x1_3 : Sum (page 85711) 32 49 (-17270) := join (a:=32) (n:=32) (m:=17) (z:=(-8597)) (w:=(-8673)) p85711x1_2 p85711x2_3
private theorem p85711x0_3 : Sum (page 85711) 0 81 (-6517) := join (a:=0) (n:=32) (m:=49) (z:=10753) (w:=(-17270)) p85711x0_1 p85711x1_3
private theorem r85711 : Mixed 85711 85712 := rect_one (certify (K:=140) (blocks:=81) (s:=(-482)) (t:=(-6517)) (by decide +kernel) s85711x0_1 p85711x0_3 (by decide +kernel))
private theorem g85711 : Mixed 85712 85717 := from_sparse (skip_interval (n:=5) (w:=0x4028080610) (by decide +kernel))
private theorem s85717x0_1 : Sum (candidate 85717) 1 140 (-477) := checked (by decide +kernel)
private theorem p85717x0_1 : Sum (page 85717) 0 32 10725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85717x1_2 : Sum (page 85717) 32 32 (-8575) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85717x2_3 : Sum (page 85717) 64 17 (-8672) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85717x1_3 : Sum (page 85717) 32 49 (-17247) := join (a:=32) (n:=32) (m:=17) (z:=(-8575)) (w:=(-8672)) p85717x1_2 p85717x2_3
private theorem p85717x0_3 : Sum (page 85717) 0 81 (-6522) := join (a:=0) (n:=32) (m:=49) (z:=10725) (w:=(-17247)) p85717x0_1 p85717x1_3
private theorem r85717 : Mixed 85717 85718 := rect_one (certify (K:=140) (blocks:=81) (s:=(-477)) (t:=(-6522)) (by decide +kernel) s85717x0_1 p85717x0_3 (by decide +kernel))
private theorem g85717 : Mixed 85718 85733 := from_sparse (skip_interval (n:=15) (w:=0x1006020388076020d81016020b8200602) (by decide +kernel))
private theorem s85733x0_1 : Sum (candidate 85733) 1 140 (-460) := checked (by decide +kernel)
private theorem p85733x0_1 : Sum (page 85733) 0 32 10754 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85733x1_2 : Sum (page 85733) 32 32 (-8631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85733x2_3 : Sum (page 85733) 64 17 (-8662) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p85733x1_3 : Sum (page 85733) 32 49 (-17293) := join (a:=32) (n:=32) (m:=17) (z:=(-8631)) (w:=(-8662)) p85733x1_2 p85733x2_3
private theorem p85733x0_3 : Sum (page 85733) 0 81 (-6539) := join (a:=0) (n:=32) (m:=49) (z:=10754) (w:=(-17293)) p85733x0_1 p85733x1_3
private theorem r85733 : Mixed 85733 85734 := rect_one (certify (K:=140) (blocks:=81) (s:=(-460)) (t:=(-6539)) (by decide +kernel) s85733x0_1 p85733x0_3 (by decide +kernel))
private theorem g85733 : Mixed 85734 85751 := from_sparse (skip_interval (n:=17) (w:=0x201810260202840120259810a602018200a02) (by decide +kernel))
private theorem h0_1 : Mixed 85213 85214 := r85213
private theorem h1_2 : Mixed 85214 85223 := g85213
private theorem h2_3 : Mixed 85223 85224 := r85223
private theorem h1_3 : Mixed 85214 85224 := mixed_join (b:=85223) h1_2 h2_3
private theorem h0_3 : Mixed 85213 85224 := mixed_join (b:=85214) h0_1 h1_3
private theorem h3_4 : Mixed 85224 85229 := g85223
private theorem h4_5 : Mixed 85229 85230 := r85229
private theorem h5_6 : Mixed 85230 85237 := g85229
private theorem h4_6 : Mixed 85229 85237 := mixed_join (b:=85230) h4_5 h5_6
private theorem h3_6 : Mixed 85224 85237 := mixed_join (b:=85229) h3_4 h4_6
private theorem h0_6 : Mixed 85213 85237 := mixed_join (b:=85224) h0_3 h3_6
private theorem h6_7 : Mixed 85237 85238 := r85237
private theorem h7_8 : Mixed 85238 85243 := g85237
private theorem h8_9 : Mixed 85243 85244 := r85243
private theorem h7_9 : Mixed 85238 85244 := mixed_join (b:=85243) h7_8 h8_9
private theorem h6_9 : Mixed 85237 85244 := mixed_join (b:=85238) h6_7 h7_9
private theorem h9_10 : Mixed 85244 85247 := g85243
private theorem h10_11 : Mixed 85247 85248 := r85247
private theorem h11_12 : Mixed 85248 85259 := g85247
private theorem h10_12 : Mixed 85247 85259 := mixed_join (b:=85248) h10_11 h11_12
private theorem h9_12 : Mixed 85244 85259 := mixed_join (b:=85247) h9_10 h10_12
private theorem h6_12 : Mixed 85237 85259 := mixed_join (b:=85244) h6_9 h9_12
private theorem h0_12 : Mixed 85213 85259 := mixed_join (b:=85237) h0_6 h6_12
private theorem h12_13 : Mixed 85259 85260 := r85259
private theorem h13_14 : Mixed 85260 85297 := g85259
private theorem h14_15 : Mixed 85297 85298 := r85297
private theorem h13_15 : Mixed 85260 85298 := mixed_join (b:=85297) h13_14 h14_15
private theorem h12_15 : Mixed 85259 85298 := mixed_join (b:=85260) h12_13 h13_15
private theorem h15_16 : Mixed 85298 85303 := g85297
private theorem h16_17 : Mixed 85303 85304 := r85303
private theorem h17_18 : Mixed 85304 85313 := g85303
private theorem h16_18 : Mixed 85303 85313 := mixed_join (b:=85304) h16_17 h17_18
private theorem h15_18 : Mixed 85298 85313 := mixed_join (b:=85303) h15_16 h16_18
private theorem h12_18 : Mixed 85259 85313 := mixed_join (b:=85298) h12_15 h15_18
private theorem h18_19 : Mixed 85313 85314 := r85313
private theorem h19_20 : Mixed 85314 85331 := g85313
private theorem h20_21 : Mixed 85331 85332 := r85331
private theorem h19_21 : Mixed 85314 85332 := mixed_join (b:=85331) h19_20 h20_21
private theorem h18_21 : Mixed 85313 85332 := mixed_join (b:=85314) h18_19 h19_21
private theorem h21_22 : Mixed 85332 85333 := g85331
private theorem h22_23 : Mixed 85333 85334 := r85333
private theorem h23_24 : Mixed 85334 85361 := g85333
private theorem h22_24 : Mixed 85333 85361 := mixed_join (b:=85334) h22_23 h23_24
private theorem h21_24 : Mixed 85332 85361 := mixed_join (b:=85333) h21_22 h22_24
private theorem h18_24 : Mixed 85313 85361 := mixed_join (b:=85332) h18_21 h21_24
private theorem h12_24 : Mixed 85259 85361 := mixed_join (b:=85313) h12_18 h18_24
private theorem h0_24 : Mixed 85213 85361 := mixed_join (b:=85259) h0_12 h12_24
private theorem h24_25 : Mixed 85361 85362 := r85361
private theorem h25_26 : Mixed 85362 85363 := g85361
private theorem h26_27 : Mixed 85363 85364 := r85363
private theorem h25_27 : Mixed 85362 85364 := mixed_join (b:=85363) h25_26 h26_27
private theorem h24_27 : Mixed 85361 85364 := mixed_join (b:=85362) h24_25 h25_27
private theorem h27_28 : Mixed 85364 85369 := g85363
private theorem h28_29 : Mixed 85369 85370 := r85369
private theorem h29_30 : Mixed 85370 85381 := g85369
private theorem h28_30 : Mixed 85369 85381 := mixed_join (b:=85370) h28_29 h29_30
private theorem h27_30 : Mixed 85364 85381 := mixed_join (b:=85369) h27_28 h28_30
private theorem h24_30 : Mixed 85361 85381 := mixed_join (b:=85364) h24_27 h27_30
private theorem h30_31 : Mixed 85381 85382 := r85381
private theorem h31_32 : Mixed 85382 85411 := g85381
private theorem h32_33 : Mixed 85411 85412 := r85411
private theorem h31_33 : Mixed 85382 85412 := mixed_join (b:=85411) h31_32 h32_33
private theorem h30_33 : Mixed 85381 85412 := mixed_join (b:=85382) h30_31 h31_33
private theorem h33_34 : Mixed 85412 85427 := g85411
private theorem h34_35 : Mixed 85427 85428 := r85427
private theorem h35_36 : Mixed 85428 85429 := g85427
private theorem h34_36 : Mixed 85427 85429 := mixed_join (b:=85428) h34_35 h35_36
private theorem h33_36 : Mixed 85412 85429 := mixed_join (b:=85427) h33_34 h34_36
private theorem h30_36 : Mixed 85381 85429 := mixed_join (b:=85412) h30_33 h33_36
private theorem h24_36 : Mixed 85361 85429 := mixed_join (b:=85381) h24_30 h30_36
private theorem h36_37 : Mixed 85429 85430 := r85429
private theorem h37_38 : Mixed 85430 85439 := g85429
private theorem h38_39 : Mixed 85439 85440 := r85439
private theorem h37_39 : Mixed 85430 85440 := mixed_join (b:=85439) h37_38 h38_39
private theorem h36_39 : Mixed 85429 85440 := mixed_join (b:=85430) h36_37 h37_39
private theorem h39_40 : Mixed 85440 85447 := g85439
private theorem h40_41 : Mixed 85447 85448 := r85447
private theorem h41_42 : Mixed 85448 85451 := g85447
private theorem h40_42 : Mixed 85447 85451 := mixed_join (b:=85448) h40_41 h41_42
private theorem h39_42 : Mixed 85440 85451 := mixed_join (b:=85447) h39_40 h40_42
private theorem h36_42 : Mixed 85429 85451 := mixed_join (b:=85440) h36_39 h39_42
private theorem h42_43 : Mixed 85451 85452 := r85451
private theorem h43_44 : Mixed 85452 85453 := g85451
private theorem h44_45 : Mixed 85453 85454 := r85453
private theorem h43_45 : Mixed 85452 85454 := mixed_join (b:=85453) h43_44 h44_45
private theorem h42_45 : Mixed 85451 85454 := mixed_join (b:=85452) h42_43 h43_45
private theorem h45_46 : Mixed 85454 85469 := g85453
private theorem h46_47 : Mixed 85469 85470 := r85469
private theorem h47_48 : Mixed 85470 85487 := g85469
private theorem h46_48 : Mixed 85469 85487 := mixed_join (b:=85470) h46_47 h47_48
private theorem h45_48 : Mixed 85454 85487 := mixed_join (b:=85469) h45_46 h46_48
private theorem h42_48 : Mixed 85451 85487 := mixed_join (b:=85454) h42_45 h45_48
private theorem h36_48 : Mixed 85429 85487 := mixed_join (b:=85451) h36_42 h42_48
private theorem h24_48 : Mixed 85361 85487 := mixed_join (b:=85429) h24_36 h36_48
private theorem h0_48 : Mixed 85213 85487 := mixed_join (b:=85361) h0_24 h24_48
private theorem h48_49 : Mixed 85487 85488 := r85487
private theorem h49_50 : Mixed 85488 85513 := g85487
private theorem h50_51 : Mixed 85513 85514 := r85513
private theorem h49_51 : Mixed 85488 85514 := mixed_join (b:=85513) h49_50 h50_51
private theorem h48_51 : Mixed 85487 85514 := mixed_join (b:=85488) h48_49 h49_51
private theorem h51_52 : Mixed 85514 85517 := g85513
private theorem h52_53 : Mixed 85517 85518 := r85517
private theorem h53_54 : Mixed 85518 85523 := g85517
private theorem h52_54 : Mixed 85517 85523 := mixed_join (b:=85518) h52_53 h53_54
private theorem h51_54 : Mixed 85514 85523 := mixed_join (b:=85517) h51_52 h52_54
private theorem h48_54 : Mixed 85487 85523 := mixed_join (b:=85514) h48_51 h51_54
private theorem h54_55 : Mixed 85523 85524 := r85523
private theorem h55_56 : Mixed 85524 85531 := g85523
private theorem h56_57 : Mixed 85531 85532 := r85531
private theorem h55_57 : Mixed 85524 85532 := mixed_join (b:=85531) h55_56 h56_57
private theorem h54_57 : Mixed 85523 85532 := mixed_join (b:=85524) h54_55 h55_57
private theorem h57_58 : Mixed 85532 85549 := g85531
private theorem h58_59 : Mixed 85549 85550 := r85549
private theorem h59_60 : Mixed 85550 85571 := g85549
private theorem h58_60 : Mixed 85549 85571 := mixed_join (b:=85550) h58_59 h59_60
private theorem h57_60 : Mixed 85532 85571 := mixed_join (b:=85549) h57_58 h58_60
private theorem h54_60 : Mixed 85523 85571 := mixed_join (b:=85532) h54_57 h57_60
private theorem h48_60 : Mixed 85487 85571 := mixed_join (b:=85523) h48_54 h54_60
private theorem h60_61 : Mixed 85571 85572 := r85571
private theorem h61_62 : Mixed 85572 85577 := g85571
private theorem h62_63 : Mixed 85577 85578 := r85577
private theorem h61_63 : Mixed 85572 85578 := mixed_join (b:=85577) h61_62 h62_63
private theorem h60_63 : Mixed 85571 85578 := mixed_join (b:=85572) h60_61 h61_63
private theorem h63_64 : Mixed 85578 85597 := g85577
private theorem h64_65 : Mixed 85597 85598 := r85597
private theorem h65_66 : Mixed 85598 85601 := g85597
private theorem h64_66 : Mixed 85597 85601 := mixed_join (b:=85598) h64_65 h65_66
private theorem h63_66 : Mixed 85578 85601 := mixed_join (b:=85597) h63_64 h64_66
private theorem h60_66 : Mixed 85571 85601 := mixed_join (b:=85578) h60_63 h63_66
private theorem h66_67 : Mixed 85601 85602 := r85601
private theorem h67_68 : Mixed 85602 85607 := g85601
private theorem h68_69 : Mixed 85607 85608 := r85607
private theorem h67_69 : Mixed 85602 85608 := mixed_join (b:=85607) h67_68 h68_69
private theorem h66_69 : Mixed 85601 85608 := mixed_join (b:=85602) h66_67 h67_69
private theorem h69_70 : Mixed 85608 85619 := g85607
private theorem h70_71 : Mixed 85619 85620 := r85619
private theorem h71_72 : Mixed 85620 85621 := g85619
private theorem h70_72 : Mixed 85619 85621 := mixed_join (b:=85620) h70_71 h71_72
private theorem h69_72 : Mixed 85608 85621 := mixed_join (b:=85619) h69_70 h70_72
private theorem h66_72 : Mixed 85601 85621 := mixed_join (b:=85608) h66_69 h69_72
private theorem h60_72 : Mixed 85571 85621 := mixed_join (b:=85601) h60_66 h66_72
private theorem h48_72 : Mixed 85487 85621 := mixed_join (b:=85571) h48_60 h60_72
private theorem h72_73 : Mixed 85621 85622 := r85621
private theorem h73_74 : Mixed 85622 85627 := g85621
private theorem h74_75 : Mixed 85627 85628 := r85627
private theorem h73_75 : Mixed 85622 85628 := mixed_join (b:=85627) h73_74 h74_75
private theorem h72_75 : Mixed 85621 85628 := mixed_join (b:=85622) h72_73 h73_75
private theorem h75_76 : Mixed 85628 85639 := g85627
private theorem h76_77 : Mixed 85639 85640 := r85639
private theorem h77_78 : Mixed 85640 85643 := g85639
private theorem h76_78 : Mixed 85639 85643 := mixed_join (b:=85640) h76_77 h77_78
private theorem h75_78 : Mixed 85628 85643 := mixed_join (b:=85639) h75_76 h76_78
private theorem h72_78 : Mixed 85621 85643 := mixed_join (b:=85628) h72_75 h75_78
private theorem h78_79 : Mixed 85643 85644 := r85643
private theorem h79_80 : Mixed 85644 85661 := g85643
private theorem h80_81 : Mixed 85661 85662 := r85661
private theorem h79_81 : Mixed 85644 85662 := mixed_join (b:=85661) h79_80 h80_81
private theorem h78_81 : Mixed 85643 85662 := mixed_join (b:=85644) h78_79 h79_81
private theorem h81_82 : Mixed 85662 85667 := g85661
private theorem h82_83 : Mixed 85667 85668 := r85667
private theorem h83_84 : Mixed 85668 85669 := g85667
private theorem h82_84 : Mixed 85667 85669 := mixed_join (b:=85668) h82_83 h83_84
private theorem h81_84 : Mixed 85662 85669 := mixed_join (b:=85667) h81_82 h82_84
private theorem h78_84 : Mixed 85643 85669 := mixed_join (b:=85662) h78_81 h81_84
private theorem h72_84 : Mixed 85621 85669 := mixed_join (b:=85643) h72_78 h78_84
private theorem h84_85 : Mixed 85669 85670 := r85669
private theorem h85_86 : Mixed 85670 85691 := g85669
private theorem h86_87 : Mixed 85691 85692 := r85691
private theorem h85_87 : Mixed 85670 85692 := mixed_join (b:=85691) h85_86 h86_87
private theorem h84_87 : Mixed 85669 85692 := mixed_join (b:=85670) h84_85 h85_87
private theorem h87_88 : Mixed 85692 85703 := g85691
private theorem h88_89 : Mixed 85703 85704 := r85703
private theorem h89_90 : Mixed 85704 85711 := g85703
private theorem h88_90 : Mixed 85703 85711 := mixed_join (b:=85704) h88_89 h89_90
private theorem h87_90 : Mixed 85692 85711 := mixed_join (b:=85703) h87_88 h88_90
private theorem h84_90 : Mixed 85669 85711 := mixed_join (b:=85692) h84_87 h87_90
private theorem h90_91 : Mixed 85711 85712 := r85711
private theorem h91_92 : Mixed 85712 85717 := g85711
private theorem h92_93 : Mixed 85717 85718 := r85717
private theorem h91_93 : Mixed 85712 85718 := mixed_join (b:=85717) h91_92 h92_93
private theorem h90_93 : Mixed 85711 85718 := mixed_join (b:=85712) h90_91 h91_93
private theorem h93_94 : Mixed 85718 85733 := g85717
private theorem h94_95 : Mixed 85733 85734 := r85733
private theorem h95_96 : Mixed 85734 85751 := g85733
private theorem h94_96 : Mixed 85733 85751 := mixed_join (b:=85734) h94_95 h95_96
private theorem h93_96 : Mixed 85718 85751 := mixed_join (b:=85733) h93_94 h94_96
private theorem h90_96 : Mixed 85711 85751 := mixed_join (b:=85718) h90_93 h93_96
private theorem h84_96 : Mixed 85669 85751 := mixed_join (b:=85711) h84_90 h90_96
private theorem h72_96 : Mixed 85621 85751 := mixed_join (b:=85669) h72_84 h84_96
private theorem h48_96 : Mixed 85487 85751 := mixed_join (b:=85621) h48_72 h72_96
private theorem h0_96 : Mixed 85213 85751 := mixed_join (b:=85487) h0_48 h48_96
public theorem rows : Mixed 85213 85751 := h0_96
end ButheNumeric.Rect.RectGroup175
