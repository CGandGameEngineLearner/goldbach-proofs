module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup239
private theorem s120709x0_1 : Sum (candidate 120709) 1 118 (-97) := checked (by decide +kernel)
private theorem p120709x0_1 : Sum (page 120709) 0 32 7635 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120709x1_2 : Sum (page 120709) 32 32 (-6082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120709x2_3 : Sum (page 120709) 64 4 9401 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120709x1_3 : Sum (page 120709) 32 36 3319 := join (a:=32) (n:=32) (m:=4) (z:=(-6082)) (w:=9401) p120709x1_2 p120709x2_3
private theorem p120709x0_3 : Sum (page 120709) 0 68 10954 := join (a:=0) (n:=32) (m:=36) (z:=7635) (w:=3319) p120709x0_1 p120709x1_3
private theorem r120709 : Mixed 120709 120710 := rect_one (certify (K:=118) (blocks:=68) (s:=(-97)) (t:=10954) (by decide +kernel) s120709x0_1 p120709x0_3 (by decide +kernel))
private theorem g120709 : Mixed 120710 120713 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s120713x0_1 : Sum (candidate 120713) 1 118 (-72) := checked (by decide +kernel)
private theorem p120713x0_1 : Sum (page 120713) 0 32 7634 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120713x1_2 : Sum (page 120713) 32 32 (-6104) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120713x2_3 : Sum (page 120713) 64 4 9399 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120713x1_3 : Sum (page 120713) 32 36 3295 := join (a:=32) (n:=32) (m:=4) (z:=(-6104)) (w:=9399) p120713x1_2 p120713x2_3
private theorem p120713x0_3 : Sum (page 120713) 0 68 10929 := join (a:=0) (n:=32) (m:=36) (z:=7634) (w:=3295) p120713x0_1 p120713x1_3
private theorem r120713 : Mixed 120713 120714 := rect_one (certify (K:=118) (blocks:=68) (s:=(-72)) (t:=10929) (by decide +kernel) s120713x0_1 p120713x0_3 (by decide +kernel))
private theorem g120713 : Mixed 120714 120721 := from_sparse (skip_interval (n:=7) (w:=0x407a020d8100a02) (by decide +kernel))
private theorem s120721x0_1 : Sum (candidate 120721) 1 118 (-77) := checked (by decide +kernel)
private theorem p120721x0_1 : Sum (page 120721) 0 32 7618 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120721x1_2 : Sum (page 120721) 32 32 (-6083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120721x2_3 : Sum (page 120721) 64 4 9399 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120721x1_3 : Sum (page 120721) 32 36 3316 := join (a:=32) (n:=32) (m:=4) (z:=(-6083)) (w:=9399) p120721x1_2 p120721x2_3
private theorem p120721x0_3 : Sum (page 120721) 0 68 10934 := join (a:=0) (n:=32) (m:=36) (z:=7618) (w:=3316) p120721x0_1 p120721x1_3
private theorem r120721 : Mixed 120721 120722 := rect_one (certify (K:=118) (blocks:=68) (s:=(-77)) (t:=10934) (by decide +kernel) s120721x0_1 p120721x0_3 (by decide +kernel))
private theorem g120721 : Mixed 120722 120737 := from_sparse (skip_interval (n:=15) (w:=0x8012024e8101a02018202e020c8100602) (by decide +kernel))
private theorem s120737x0_1 : Sum (candidate 120737) 1 118 (-52) := checked (by decide +kernel)
private theorem p120737x0_1 : Sum (page 120737) 0 32 7610 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120737x1_2 : Sum (page 120737) 32 32 (-6105) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120737x2_3 : Sum (page 120737) 64 4 9404 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120737x1_3 : Sum (page 120737) 32 36 3299 := join (a:=32) (n:=32) (m:=4) (z:=(-6105)) (w:=9404) p120737x1_2 p120737x2_3
private theorem p120737x0_3 : Sum (page 120737) 0 68 10909 := join (a:=0) (n:=32) (m:=36) (z:=7610) (w:=3299) p120737x0_1 p120737x1_3
private theorem r120737 : Mixed 120737 120738 := rect_one (certify (K:=118) (blocks:=68) (s:=(-52)) (t:=10909) (by decide +kernel) s120737x0_1 p120737x0_3 (by decide +kernel))
private theorem g120737 : Mixed 120738 120739 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s120739x0_1 : Sum (candidate 120739) 1 118 (-44) := checked (by decide +kernel)
private theorem p120739x0_1 : Sum (page 120739) 0 32 7608 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120739x1_2 : Sum (page 120739) 32 32 (-6107) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120739x2_3 : Sum (page 120739) 64 4 9400 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120739x1_3 : Sum (page 120739) 32 36 3293 := join (a:=32) (n:=32) (m:=4) (z:=(-6107)) (w:=9400) p120739x1_2 p120739x2_3
private theorem p120739x0_3 : Sum (page 120739) 0 68 10901 := join (a:=0) (n:=32) (m:=36) (z:=7608) (w:=3293) p120739x0_1 p120739x1_3
private theorem r120739 : Mixed 120739 120740 := rect_one (certify (K:=118) (blocks:=68) (s:=(-44)) (t:=10901) (by decide +kernel) s120739x0_1 p120739x0_3 (by decide +kernel))
private theorem g120739 : Mixed 120740 120749 := from_sparse (skip_interval (n:=9) (w:=0x4018080a08038080604) (by decide +kernel))
private theorem s120749x0_1 : Sum (candidate 120749) 1 118 (-26) := checked (by decide +kernel)
private theorem p120749x0_1 : Sum (page 120749) 0 32 7597 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120749x1_2 : Sum (page 120749) 32 32 (-6117) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120749x2_3 : Sum (page 120749) 64 4 9403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120749x1_3 : Sum (page 120749) 32 36 3286 := join (a:=32) (n:=32) (m:=4) (z:=(-6117)) (w:=9403) p120749x1_2 p120749x2_3
private theorem p120749x0_3 : Sum (page 120749) 0 68 10883 := join (a:=0) (n:=32) (m:=36) (z:=7597) (w:=3286) p120749x0_1 p120749x1_3
private theorem r120749 : Mixed 120749 120750 := rect_one (certify (K:=118) (blocks:=68) (s:=(-26)) (t:=10883) (by decide +kernel) s120749x0_1 p120749x0_3 (by decide +kernel))
private theorem g120749 : Mixed 120750 120763 := from_sparse (skip_interval (n:=13) (w:=0x2628200602038100a02048402202) (by decide +kernel))
private theorem s120763x0_1 : Sum (candidate 120763) 1 118 (-3) := checked (by decide +kernel)
private theorem p120763x0_1 : Sum (page 120763) 0 32 7594 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120763x1_2 : Sum (page 120763) 32 32 (-6141) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120763x2_3 : Sum (page 120763) 64 4 9407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120763x1_3 : Sum (page 120763) 32 36 3266 := join (a:=32) (n:=32) (m:=4) (z:=(-6141)) (w:=9407) p120763x1_2 p120763x2_3
private theorem p120763x0_3 : Sum (page 120763) 0 68 10860 := join (a:=0) (n:=32) (m:=36) (z:=7594) (w:=3266) p120763x0_1 p120763x1_3
private theorem r120763 : Mixed 120763 120764 := rect_one (certify (K:=118) (blocks:=68) (s:=(-3)) (t:=10860) (by decide +kernel) s120763x0_1 p120763x0_3 (by decide +kernel))
private theorem g120763 : Mixed 120764 120767 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s120767x0_1 : Sum (candidate 120767) 1 118 (-4) := checked (by decide +kernel)
private theorem p120767x0_1 : Sum (page 120767) 0 32 7607 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120767x1_2 : Sum (page 120767) 32 32 (-6153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120767x2_3 : Sum (page 120767) 64 4 9407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120767x1_3 : Sum (page 120767) 32 36 3254 := join (a:=32) (n:=32) (m:=4) (z:=(-6153)) (w:=9407) p120767x1_2 p120767x2_3
private theorem p120767x0_3 : Sum (page 120767) 0 68 10861 := join (a:=0) (n:=32) (m:=36) (z:=7607) (w:=3254) p120767x0_1 p120767x1_3
private theorem r120767 : Mixed 120767 120768 := rect_one (certify (K:=118) (blocks:=68) (s:=(-4)) (t:=10861) (by decide +kernel) s120767x0_1 p120767x0_3 (by decide +kernel))
private theorem g120767 : Mixed 120768 120779 := from_sparse (skip_interval (n:=11) (w:=0x806080c8082e04798081640) (by decide +kernel))
private theorem s120779x0_1 : Sum (candidate 120779) 1 118 (-7) := checked (by decide +kernel)
private theorem p120779x0_1 : Sum (page 120779) 0 32 7592 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120779x1_2 : Sum (page 120779) 32 32 (-6126) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120779x2_3 : Sum (page 120779) 64 4 9398 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120779x1_3 : Sum (page 120779) 32 36 3272 := join (a:=32) (n:=32) (m:=4) (z:=(-6126)) (w:=9398) p120779x1_2 p120779x2_3
private theorem p120779x0_3 : Sum (page 120779) 0 68 10864 := join (a:=0) (n:=32) (m:=36) (z:=7592) (w:=3272) p120779x0_1 p120779x1_3
private theorem r120779 : Mixed 120779 120780 := rect_one (certify (K:=118) (blocks:=68) (s:=(-7)) (t:=10864) (by decide +kernel) s120779x0_1 p120779x0_3 (by decide +kernel))
private theorem g120779 : Mixed 120780 120811 := from_sparse (skip_interval (n:=31) (w:=0x81a08048080a0435808062003808e204018098e08058081204158080a100180a1a04) (by decide +kernel))
private theorem s120811x0_1 : Sum (candidate 120811) 1 118 (-10) := checked (by decide +kernel)
private theorem p120811x0_1 : Sum (page 120811) 0 32 7604 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120811x1_2 : Sum (page 120811) 32 32 (-6129) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120811x2_3 : Sum (page 120811) 64 4 9392 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120811x1_3 : Sum (page 120811) 32 36 3263 := join (a:=32) (n:=32) (m:=4) (z:=(-6129)) (w:=9392) p120811x1_2 p120811x2_3
private theorem p120811x0_3 : Sum (page 120811) 0 68 10867 := join (a:=0) (n:=32) (m:=36) (z:=7604) (w:=3263) p120811x0_1 p120811x1_3
private theorem r120811 : Mixed 120811 120812 := rect_one (certify (K:=118) (blocks:=68) (s:=(-10)) (t:=10867) (by decide +kernel) s120811x0_1 p120811x0_3 (by decide +kernel))
private theorem g120811 : Mixed 120812 120817 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s120817x0_1 : Sum (candidate 120817) 1 118 (-17) := checked (by decide +kernel)
private theorem p120817x0_1 : Sum (page 120817) 0 32 7608 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120817x1_2 : Sum (page 120817) 32 32 (-6123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120817x2_3 : Sum (page 120817) 64 4 9389 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120817x1_3 : Sum (page 120817) 32 36 3266 := join (a:=32) (n:=32) (m:=4) (z:=(-6123)) (w:=9389) p120817x1_2 p120817x2_3
private theorem p120817x0_3 : Sum (page 120817) 0 68 10874 := join (a:=0) (n:=32) (m:=36) (z:=7608) (w:=3266) p120817x0_1 p120817x1_3
private theorem r120817 : Mixed 120817 120818 := rect_one (certify (K:=118) (blocks:=68) (s:=(-17)) (t:=10874) (by decide +kernel) s120817x0_1 p120817x0_3 (by decide +kernel))
private theorem g120817 : Mixed 120818 120823 := from_sparse (skip_interval (n:=5) (w:=0x2098100602) (by decide +kernel))
private theorem s120823x0_1 : Sum (candidate 120823) 1 118 (-13) := checked (by decide +kernel)
private theorem p120823x0_1 : Sum (page 120823) 0 32 7583 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120823x1_2 : Sum (page 120823) 32 32 (-6103) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120823x2_3 : Sum (page 120823) 64 4 9390 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120823x1_3 : Sum (page 120823) 32 36 3287 := join (a:=32) (n:=32) (m:=4) (z:=(-6103)) (w:=9390) p120823x1_2 p120823x2_3
private theorem p120823x0_3 : Sum (page 120823) 0 68 10870 := join (a:=0) (n:=32) (m:=36) (z:=7583) (w:=3287) p120823x0_1 p120823x1_3
private theorem r120823 : Mixed 120823 120824 := rect_one (certify (K:=118) (blocks:=68) (s:=(-13)) (t:=10870) (by decide +kernel) s120823x0_1 p120823x0_3 (by decide +kernel))
private theorem g120823 : Mixed 120824 120829 := from_sparse (skip_interval (n:=5) (w:=0x4038083608) (by decide +kernel))
private theorem s120829x0_1 : Sum (candidate 120829) 1 118 (-27) := checked (by decide +kernel)
private theorem p120829x0_1 : Sum (page 120829) 0 32 7593 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120829x1_2 : Sum (page 120829) 32 32 (-6101) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120829x2_3 : Sum (page 120829) 64 4 9392 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120829x1_3 : Sum (page 120829) 32 36 3291 := join (a:=32) (n:=32) (m:=4) (z:=(-6101)) (w:=9392) p120829x1_2 p120829x2_3
private theorem p120829x0_3 : Sum (page 120829) 0 68 10884 := join (a:=0) (n:=32) (m:=36) (z:=7593) (w:=3291) p120829x0_1 p120829x1_3
private theorem r120829 : Mixed 120829 120830 := rect_one (certify (K:=118) (blocks:=68) (s:=(-27)) (t:=10884) (by decide +kernel) s120829x0_1 p120829x0_3 (by decide +kernel))
private theorem g120829 : Mixed 120830 120833 := from_sparse (skip_interval (n:=3) (w:=0xec0602) (by decide +kernel))
private theorem s120833x0_1 : Sum (candidate 120833) 1 118 (-32) := checked (by decide +kernel)
private theorem p120833x0_1 : Sum (page 120833) 0 32 7602 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120833x1_2 : Sum (page 120833) 32 32 (-6102) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120833x2_3 : Sum (page 120833) 64 4 9389 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120833x1_3 : Sum (page 120833) 32 36 3287 := join (a:=32) (n:=32) (m:=4) (z:=(-6102)) (w:=9389) p120833x1_2 p120833x2_3
private theorem p120833x0_3 : Sum (page 120833) 0 68 10889 := join (a:=0) (n:=32) (m:=36) (z:=7602) (w:=3287) p120833x0_1 p120833x1_3
private theorem r120833 : Mixed 120833 120834 := rect_one (certify (K:=118) (blocks:=68) (s:=(-32)) (t:=10889) (by decide +kernel) s120833x0_1 p120833x0_3 (by decide +kernel))
private theorem g120833 : Mixed 120834 120847 := from_sparse (skip_interval (n:=13) (w:=0x2028101202038212a02018100a02) (by decide +kernel))
private theorem s120847x0_1 : Sum (candidate 120847) 1 118 (-20) := checked (by decide +kernel)
private theorem p120847x0_1 : Sum (page 120847) 0 32 7608 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120847x1_2 : Sum (page 120847) 32 32 (-6120) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120847x2_3 : Sum (page 120847) 64 4 9389 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120847x1_3 : Sum (page 120847) 32 36 3269 := join (a:=32) (n:=32) (m:=4) (z:=(-6120)) (w:=9389) p120847x1_2 p120847x2_3
private theorem p120847x0_3 : Sum (page 120847) 0 68 10877 := join (a:=0) (n:=32) (m:=36) (z:=7608) (w:=3269) p120847x0_1 p120847x1_3
private theorem r120847 : Mixed 120847 120848 := rect_one (certify (K:=118) (blocks:=68) (s:=(-20)) (t:=10877) (by decide +kernel) s120847x0_1 p120847x0_3 (by decide +kernel))
private theorem g120847 : Mixed 120848 120851 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s120851x0_1 : Sum (candidate 120851) 1 118 5 := checked (by decide +kernel)
private theorem p120851x0_1 : Sum (page 120851) 0 32 7589 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120851x1_2 : Sum (page 120851) 32 32 (-6129) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120851x2_3 : Sum (page 120851) 64 4 9392 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120851x1_3 : Sum (page 120851) 32 36 3263 := join (a:=32) (n:=32) (m:=4) (z:=(-6129)) (w:=9392) p120851x1_2 p120851x2_3
private theorem p120851x0_3 : Sum (page 120851) 0 68 10852 := join (a:=0) (n:=32) (m:=36) (z:=7589) (w:=3263) p120851x0_1 p120851x1_3
private theorem r120851 : Mixed 120851 120852 := rect_one (certify (K:=118) (blocks:=68) (s:=5) (t:=10852) (by decide +kernel) s120851x0_1 p120851x0_3 (by decide +kernel))
private theorem g120851 : Mixed 120852 120863 := from_sparse (skip_interval (n:=11) (w:=0x81204098081608018082204) (by decide +kernel))
private theorem s120863x0_1 : Sum (candidate 120863) 1 118 21 := checked (by decide +kernel)
private theorem p120863x0_1 : Sum (page 120863) 0 32 7579 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120863x1_2 : Sum (page 120863) 32 32 (-6128) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120863x2_3 : Sum (page 120863) 64 4 9385 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120863x1_3 : Sum (page 120863) 32 36 3257 := join (a:=32) (n:=32) (m:=4) (z:=(-6128)) (w:=9385) p120863x1_2 p120863x2_3
private theorem p120863x0_3 : Sum (page 120863) 0 68 10836 := join (a:=0) (n:=32) (m:=36) (z:=7579) (w:=3257) p120863x0_1 p120863x1_3
private theorem r120863 : Mixed 120863 120864 := rect_one (certify (K:=118) (blocks:=68) (s:=21) (t:=10836) (by decide +kernel) s120863x0_1 p120863x0_3 (by decide +kernel))
private theorem g120863 : Mixed 120864 120871 := from_sparse (skip_interval (n:=7) (w:=0x80e04018080a20) (by decide +kernel))
private theorem s120871x0_1 : Sum (candidate 120871) 1 118 40 := checked (by decide +kernel)
private theorem p120871x0_1 : Sum (page 120871) 0 32 7581 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120871x1_2 : Sum (page 120871) 32 32 (-6152) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120871x2_3 : Sum (page 120871) 64 4 9388 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120871x1_3 : Sum (page 120871) 32 36 3236 := join (a:=32) (n:=32) (m:=4) (z:=(-6152)) (w:=9388) p120871x1_2 p120871x2_3
private theorem p120871x0_3 : Sum (page 120871) 0 68 10817 := join (a:=0) (n:=32) (m:=36) (z:=7581) (w:=3236) p120871x0_1 p120871x1_3
private theorem r120871 : Mixed 120871 120872 := rect_one (certify (K:=118) (blocks:=68) (s:=40) (t:=10817) (by decide +kernel) s120871x0_1 p120871x0_3 (by decide +kernel))
private theorem g120871 : Mixed 120872 120877 := from_sparse (skip_interval (n:=5) (w:=0x43e8080608) (by decide +kernel))
private theorem s120877x0_1 : Sum (candidate 120877) 1 118 44 := checked (by decide +kernel)
private theorem p120877x0_1 : Sum (page 120877) 0 32 7586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120877x1_2 : Sum (page 120877) 32 32 (-6159) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120877x2_3 : Sum (page 120877) 64 4 9386 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120877x1_3 : Sum (page 120877) 32 36 3227 := join (a:=32) (n:=32) (m:=4) (z:=(-6159)) (w:=9386) p120877x1_2 p120877x2_3
private theorem p120877x0_3 : Sum (page 120877) 0 68 10813 := join (a:=0) (n:=32) (m:=36) (z:=7586) (w:=3227) p120877x0_1 p120877x1_3
private theorem r120877 : Mixed 120877 120878 := rect_one (certify (K:=118) (blocks:=68) (s:=44) (t:=10813) (by decide +kernel) s120877x0_1 p120877x0_3 (by decide +kernel))
private theorem g120877 : Mixed 120878 120889 := from_sparse (skip_interval (n:=11) (w:=0x201a02018106202368403602) (by decide +kernel))
private theorem s120889x0_1 : Sum (candidate 120889) 1 118 43 := checked (by decide +kernel)
private theorem p120889x0_1 : Sum (page 120889) 0 32 7611 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120889x1_2 : Sum (page 120889) 32 32 (-6184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120889x2_3 : Sum (page 120889) 64 4 9387 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120889x1_3 : Sum (page 120889) 32 36 3203 := join (a:=32) (n:=32) (m:=4) (z:=(-6184)) (w:=9387) p120889x1_2 p120889x2_3
private theorem p120889x0_3 : Sum (page 120889) 0 68 10814 := join (a:=0) (n:=32) (m:=36) (z:=7611) (w:=3203) p120889x0_1 p120889x1_3
private theorem r120889 : Mixed 120889 120890 := rect_one (certify (K:=118) (blocks:=68) (s:=43) (t:=10814) (by decide +kernel) s120889x0_1 p120889x0_3 (by decide +kernel))
private theorem g120889 : Mixed 120890 120899 := from_sparse (skip_interval (n:=9) (w:=0x2049000a021a8100602) (by decide +kernel))
private theorem s120899x0_1 : Sum (candidate 120899) 1 118 50 := checked (by decide +kernel)
private theorem p120899x0_1 : Sum (page 120899) 0 32 7607 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120899x1_2 : Sum (page 120899) 32 32 (-6184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120899x2_3 : Sum (page 120899) 64 4 9384 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120899x1_3 : Sum (page 120899) 32 36 3200 := join (a:=32) (n:=32) (m:=4) (z:=(-6184)) (w:=9384) p120899x1_2 p120899x2_3
private theorem p120899x0_3 : Sum (page 120899) 0 68 10807 := join (a:=0) (n:=32) (m:=36) (z:=7607) (w:=3200) p120899x0_1 p120899x1_3
private theorem r120899 : Mixed 120899 120900 := rect_one (certify (K:=118) (blocks:=68) (s:=50) (t:=10807) (by decide +kernel) s120899x0_1 p120899x0_3 (by decide +kernel))
private theorem g120899 : Mixed 120900 120907 := from_sparse (skip_interval (n:=7) (w:=0x80a08018081604) (by decide +kernel))
private theorem s120907x0_1 : Sum (candidate 120907) 1 118 55 := checked (by decide +kernel)
private theorem p120907x0_1 : Sum (page 120907) 0 32 7623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120907x1_2 : Sum (page 120907) 32 32 (-6206) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120907x2_3 : Sum (page 120907) 64 4 9385 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120907x1_3 : Sum (page 120907) 32 36 3179 := join (a:=32) (n:=32) (m:=4) (z:=(-6206)) (w:=9385) p120907x1_2 p120907x2_3
private theorem p120907x0_3 : Sum (page 120907) 0 68 10802 := join (a:=0) (n:=32) (m:=36) (z:=7623) (w:=3179) p120907x0_1 p120907x1_3
private theorem r120907 : Mixed 120907 120908 := rect_one (certify (K:=118) (blocks:=68) (s:=55) (t:=10802) (by decide +kernel) s120907x0_1 p120907x0_3 (by decide +kernel))
private theorem g120907 : Mixed 120908 120917 := from_sparse (skip_interval (n:=9) (w:=0x4048081a10038080604) (by decide +kernel))
private theorem s120917x0_1 : Sum (candidate 120917) 1 118 46 := checked (by decide +kernel)
private theorem p120917x0_1 : Sum (page 120917) 0 32 7636 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120917x1_2 : Sum (page 120917) 32 32 (-6202) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120917x2_3 : Sum (page 120917) 64 4 9377 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120917x1_3 : Sum (page 120917) 32 36 3175 := join (a:=32) (n:=32) (m:=4) (z:=(-6202)) (w:=9377) p120917x1_2 p120917x2_3
private theorem p120917x0_3 : Sum (page 120917) 0 68 10811 := join (a:=0) (n:=32) (m:=36) (z:=7636) (w:=3175) p120917x0_1 p120917x1_3
private theorem r120917 : Mixed 120917 120918 := rect_one (certify (K:=118) (blocks:=68) (s:=46) (t:=10811) (by decide +kernel) s120917x0_1 p120917x0_3 (by decide +kernel))
private theorem g120917 : Mixed 120918 120919 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s120919x0_1 : Sum (candidate 120919) 1 118 46 := checked (by decide +kernel)
private theorem p120919x0_1 : Sum (page 120919) 0 32 7633 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120919x1_2 : Sum (page 120919) 32 32 (-6198) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120919x2_3 : Sum (page 120919) 64 4 9376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120919x1_3 : Sum (page 120919) 32 36 3178 := join (a:=32) (n:=32) (m:=4) (z:=(-6198)) (w:=9376) p120919x1_2 p120919x2_3
private theorem p120919x0_3 : Sum (page 120919) 0 68 10811 := join (a:=0) (n:=32) (m:=36) (z:=7633) (w:=3178) p120919x0_1 p120919x1_3
private theorem r120919 : Mixed 120919 120920 := rect_one (certify (K:=118) (blocks:=68) (s:=46) (t:=10811) (by decide +kernel) s120919x0_1 p120919x0_3 (by decide +kernel))
private theorem g120919 : Mixed 120920 120929 := from_sparse (skip_interval (n:=9) (w:=0x20018083204058080608) (by decide +kernel))
private theorem s120929x0_1 : Sum (candidate 120929) 1 118 43 := checked (by decide +kernel)
private theorem p120929x0_1 : Sum (page 120929) 0 32 7631 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120929x1_2 : Sum (page 120929) 32 32 (-6193) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120929x2_3 : Sum (page 120929) 64 4 9376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120929x1_3 : Sum (page 120929) 32 36 3183 := join (a:=32) (n:=32) (m:=4) (z:=(-6193)) (w:=9376) p120929x1_2 p120929x2_3
private theorem p120929x0_3 : Sum (page 120929) 0 68 10814 := join (a:=0) (n:=32) (m:=36) (z:=7631) (w:=3183) p120929x0_1 p120929x1_3
private theorem r120929 : Mixed 120929 120930 := rect_one (certify (K:=118) (blocks:=68) (s:=43) (t:=10814) (by decide +kernel) s120929x0_1 p120929x0_3 (by decide +kernel))
private theorem g120929 : Mixed 120930 120937 := from_sparse (skip_interval (n:=7) (w:=0x200a02288103e02) (by decide +kernel))
private theorem s120937x0_1 : Sum (candidate 120937) 1 118 80 := checked (by decide +kernel)
private theorem p120937x0_1 : Sum (page 120937) 0 32 7624 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120937x1_2 : Sum (page 120937) 32 32 (-6219) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120937x2_3 : Sum (page 120937) 64 4 9372 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120937x1_3 : Sum (page 120937) 32 36 3153 := join (a:=32) (n:=32) (m:=4) (z:=(-6219)) (w:=9372) p120937x1_2 p120937x2_3
private theorem p120937x0_3 : Sum (page 120937) 0 68 10777 := join (a:=0) (n:=32) (m:=36) (z:=7624) (w:=3153) p120937x0_1 p120937x1_3
private theorem r120937 : Mixed 120937 120938 := rect_one (certify (K:=118) (blocks:=68) (s:=80) (t:=10777) (by decide +kernel) s120937x0_1 p120937x0_3 (by decide +kernel))
private theorem g120937 : Mixed 120938 120941 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s120941x0_1 : Sum (candidate 120941) 1 118 77 := checked (by decide +kernel)
private theorem p120941x0_1 : Sum (page 120941) 0 32 7616 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120941x1_2 : Sum (page 120941) 32 32 (-6208) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120941x2_3 : Sum (page 120941) 64 4 9372 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120941x1_3 : Sum (page 120941) 32 36 3164 := join (a:=32) (n:=32) (m:=4) (z:=(-6208)) (w:=9372) p120941x1_2 p120941x2_3
private theorem p120941x0_3 : Sum (page 120941) 0 68 10780 := join (a:=0) (n:=32) (m:=36) (z:=7616) (w:=3164) p120941x0_1 p120941x1_3
private theorem r120941 : Mixed 120941 120942 := rect_one (certify (K:=118) (blocks:=68) (s:=77) (t:=10780) (by decide +kernel) s120941x0_1 p120941x0_3 (by decide +kernel))
private theorem g120941 : Mixed 120942 120943 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s120943x0_1 : Sum (candidate 120943) 1 118 81 := checked (by decide +kernel)
private theorem p120943x0_1 : Sum (page 120943) 0 32 7621 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120943x1_2 : Sum (page 120943) 32 32 (-6216) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120943x2_3 : Sum (page 120943) 64 4 9371 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120943x1_3 : Sum (page 120943) 32 36 3155 := join (a:=32) (n:=32) (m:=4) (z:=(-6216)) (w:=9371) p120943x1_2 p120943x2_3
private theorem p120943x0_3 : Sum (page 120943) 0 68 10776 := join (a:=0) (n:=32) (m:=36) (z:=7621) (w:=3155) p120943x0_1 p120943x1_3
private theorem r120943 : Mixed 120943 120944 := rect_one (certify (K:=118) (blocks:=68) (s:=81) (t:=10776) (by decide +kernel) s120943x0_1 p120943x0_3 (by decide +kernel))
private theorem g120943 : Mixed 120944 120947 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s120947x0_1 : Sum (candidate 120947) 1 118 85 := checked (by decide +kernel)
private theorem p120947x0_1 : Sum (page 120947) 0 32 7607 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120947x1_2 : Sum (page 120947) 32 32 (-6200) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120947x2_3 : Sum (page 120947) 64 4 9365 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120947x1_3 : Sum (page 120947) 32 36 3165 := join (a:=32) (n:=32) (m:=4) (z:=(-6200)) (w:=9365) p120947x1_2 p120947x2_3
private theorem p120947x0_3 : Sum (page 120947) 0 68 10772 := join (a:=0) (n:=32) (m:=36) (z:=7607) (w:=3165) p120947x0_1 p120947x1_3
private theorem r120947 : Mixed 120947 120948 := rect_one (certify (K:=118) (blocks:=68) (s:=85) (t:=10772) (by decide +kernel) s120947x0_1 p120947x0_3 (by decide +kernel))
private theorem g120947 : Mixed 120948 120977 := from_sparse (skip_interval (n:=29) (w:=0x10018082604448081208038080a040180892800e8080604028080e08048089e04) (by decide +kernel))
private theorem s120977x0_1 : Sum (candidate 120977) 1 118 42 := checked (by decide +kernel)
private theorem p120977x0_1 : Sum (page 120977) 0 32 7590 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120977x1_2 : Sum (page 120977) 32 32 (-6152) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120977x2_3 : Sum (page 120977) 64 4 9377 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120977x1_3 : Sum (page 120977) 32 36 3225 := join (a:=32) (n:=32) (m:=4) (z:=(-6152)) (w:=9377) p120977x1_2 p120977x2_3
private theorem p120977x0_3 : Sum (page 120977) 0 68 10815 := join (a:=0) (n:=32) (m:=36) (z:=7590) (w:=3225) p120977x0_1 p120977x1_3
private theorem r120977 : Mixed 120977 120978 := rect_one (certify (K:=118) (blocks:=68) (s:=42) (t:=10815) (by decide +kernel) s120977x0_1 p120977x0_3 (by decide +kernel))
private theorem g120977 : Mixed 120978 120997 := from_sparse (skip_interval (n:=19) (w:=0x100a02018801a0205810360202822a202018126e02) (by decide +kernel))
private theorem s120997x0_1 : Sum (candidate 120997) 1 118 47 := checked (by decide +kernel)
private theorem p120997x0_1 : Sum (page 120997) 0 32 7620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120997x1_2 : Sum (page 120997) 32 32 (-6186) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120997x2_3 : Sum (page 120997) 64 4 9376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120997x1_3 : Sum (page 120997) 32 36 3190 := join (a:=32) (n:=32) (m:=4) (z:=(-6186)) (w:=9376) p120997x1_2 p120997x2_3
private theorem p120997x0_3 : Sum (page 120997) 0 68 10810 := join (a:=0) (n:=32) (m:=36) (z:=7620) (w:=3190) p120997x0_1 p120997x1_3
private theorem r120997 : Mixed 120997 120998 := rect_one (certify (K:=118) (blocks:=68) (s:=47) (t:=10810) (by decide +kernel) s120997x0_1 p120997x0_3 (by decide +kernel))
private theorem g120997 : Mixed 120998 121001 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s121001x0_1 : Sum (candidate 121001) 1 118 40 := checked (by decide +kernel)
private theorem p121001x0_1 : Sum (page 121001) 0 32 7623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121001x1_2 : Sum (page 121001) 32 32 (-6177) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121001x2_3 : Sum (page 121001) 64 4 9371 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121001x1_3 : Sum (page 121001) 32 36 3194 := join (a:=32) (n:=32) (m:=4) (z:=(-6177)) (w:=9371) p121001x1_2 p121001x2_3
private theorem p121001x0_3 : Sum (page 121001) 0 68 10817 := join (a:=0) (n:=32) (m:=36) (z:=7623) (w:=3194) p121001x0_1 p121001x1_3
private theorem r121001 : Mixed 121001 121002 := rect_one (certify (K:=118) (blocks:=68) (s:=40) (t:=10817) (by decide +kernel) s121001x0_1 p121001x0_3 (by decide +kernel))
private theorem g121001 : Mixed 121002 121007 := from_sparse (skip_interval (n:=5) (w:=0x2048102e02) (by decide +kernel))
private theorem s121007x0_1 : Sum (candidate 121007) 1 118 42 := checked (by decide +kernel)
private theorem p121007x0_1 : Sum (page 121007) 0 32 7620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121007x1_2 : Sum (page 121007) 32 32 (-6179) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121007x2_3 : Sum (page 121007) 64 4 9374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121007x1_3 : Sum (page 121007) 32 36 3195 := join (a:=32) (n:=32) (m:=4) (z:=(-6179)) (w:=9374) p121007x1_2 p121007x2_3
private theorem p121007x0_3 : Sum (page 121007) 0 68 10815 := join (a:=0) (n:=32) (m:=36) (z:=7620) (w:=3195) p121007x0_1 p121007x1_3
private theorem r121007 : Mixed 121007 121008 := rect_one (certify (K:=118) (blocks:=68) (s:=42) (t:=10815) (by decide +kernel) s121007x0_1 p121007x0_3 (by decide +kernel))
private theorem g121007 : Mixed 121008 121013 := from_sparse (skip_interval (n:=5) (w:=0x4018080e10) (by decide +kernel))
private theorem s121013x0_1 : Sum (candidate 121013) 1 118 42 := checked (by decide +kernel)
private theorem p121013x0_1 : Sum (page 121013) 0 32 7595 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121013x1_2 : Sum (page 121013) 32 32 (-6154) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121013x2_3 : Sum (page 121013) 64 4 9374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121013x1_3 : Sum (page 121013) 32 36 3220 := join (a:=32) (n:=32) (m:=4) (z:=(-6154)) (w:=9374) p121013x1_2 p121013x2_3
private theorem p121013x0_3 : Sum (page 121013) 0 68 10815 := join (a:=0) (n:=32) (m:=36) (z:=7595) (w:=3220) p121013x0_1 p121013x1_3
private theorem r121013 : Mixed 121013 121014 := rect_one (certify (K:=118) (blocks:=68) (s:=42) (t:=10815) (by decide +kernel) s121013x0_1 p121013x0_3 (by decide +kernel))
private theorem g121013 : Mixed 121014 121019 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s121019x0_1 : Sum (candidate 121019) 1 118 30 := checked (by decide +kernel)
private theorem p121019x0_1 : Sum (page 121019) 0 32 7590 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121019x1_2 : Sum (page 121019) 32 32 (-6140) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121019x2_3 : Sum (page 121019) 64 4 9377 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121019x1_3 : Sum (page 121019) 32 36 3237 := join (a:=32) (n:=32) (m:=4) (z:=(-6140)) (w:=9377) p121019x1_2 p121019x2_3
private theorem p121019x0_3 : Sum (page 121019) 0 68 10827 := join (a:=0) (n:=32) (m:=36) (z:=7590) (w:=3237) p121019x0_1 p121019x1_3
private theorem r121019 : Mixed 121019 121020 := rect_one (certify (K:=118) (blocks:=68) (s:=30) (t:=10827) (by decide +kernel) s121019x0_1 p121019x0_3 (by decide +kernel))
private theorem g121019 : Mixed 121020 121021 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s121021x0_1 : Sum (candidate 121021) 1 118 22 := checked (by decide +kernel)
private theorem p121021x0_1 : Sum (page 121021) 0 32 7592 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121021x1_2 : Sum (page 121021) 32 32 (-6132) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121021x2_3 : Sum (page 121021) 64 4 9375 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121021x1_3 : Sum (page 121021) 32 36 3243 := join (a:=32) (n:=32) (m:=4) (z:=(-6132)) (w:=9375) p121021x1_2 p121021x2_3
private theorem p121021x0_3 : Sum (page 121021) 0 68 10835 := join (a:=0) (n:=32) (m:=36) (z:=7592) (w:=3243) p121021x0_1 p121021x1_3
private theorem r121021 : Mixed 121021 121022 := rect_one (certify (K:=118) (blocks:=68) (s:=22) (t:=10835) (by decide +kernel) s121021x0_1 p121021x0_3 (by decide +kernel))
private theorem g121021 : Mixed 121022 121039 := from_sparse (skip_interval (n:=17) (w:=0x203810060205820fe02018104a020c9001202) (by decide +kernel))
private theorem s121039x0_1 : Sum (candidate 121039) 1 118 29 := checked (by decide +kernel)
private theorem p121039x0_1 : Sum (page 121039) 0 32 7589 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121039x1_2 : Sum (page 121039) 32 32 (-6121) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121039x2_3 : Sum (page 121039) 64 4 9360 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121039x1_3 : Sum (page 121039) 32 36 3239 := join (a:=32) (n:=32) (m:=4) (z:=(-6121)) (w:=9360) p121039x1_2 p121039x2_3
private theorem p121039x0_3 : Sum (page 121039) 0 68 10828 := join (a:=0) (n:=32) (m:=36) (z:=7589) (w:=3239) p121039x0_1 p121039x1_3
private theorem r121039 : Mixed 121039 121040 := rect_one (certify (K:=118) (blocks:=68) (s:=29) (t:=10828) (by decide +kernel) s121039x0_1 p121039x0_3 (by decide +kernel))
private theorem g121039 : Mixed 121040 121061 := from_sparse (skip_interval (n:=21) (w:=0x4048082220028080604038082608018080a04068083610) (by decide +kernel))
private theorem s121061x0_1 : Sum (candidate 121061) 1 118 28 := checked (by decide +kernel)
private theorem p121061x0_1 : Sum (page 121061) 0 32 7593 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121061x1_2 : Sum (page 121061) 32 32 (-6127) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121061x2_3 : Sum (page 121061) 64 4 9363 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121061x1_3 : Sum (page 121061) 32 36 3236 := join (a:=32) (n:=32) (m:=4) (z:=(-6127)) (w:=9363) p121061x1_2 p121061x2_3
private theorem p121061x0_3 : Sum (page 121061) 0 68 10829 := join (a:=0) (n:=32) (m:=36) (z:=7593) (w:=3236) p121061x0_1 p121061x1_3
private theorem r121061 : Mixed 121061 121062 := rect_one (certify (K:=118) (blocks:=68) (s:=28) (t:=10829) (by decide +kernel) s121061x0_1 p121061x0_3 (by decide +kernel))
private theorem g121061 : Mixed 121062 121063 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s121063x0_1 : Sum (candidate 121063) 1 118 27 := checked (by decide +kernel)
private theorem p121063x0_1 : Sum (page 121063) 0 32 7601 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121063x1_2 : Sum (page 121063) 32 32 (-6132) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121063x2_3 : Sum (page 121063) 64 4 9361 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121063x1_3 : Sum (page 121063) 32 36 3229 := join (a:=32) (n:=32) (m:=4) (z:=(-6132)) (w:=9361) p121063x1_2 p121063x2_3
private theorem p121063x0_3 : Sum (page 121063) 0 68 10830 := join (a:=0) (n:=32) (m:=36) (z:=7601) (w:=3229) p121063x0_1 p121063x1_3
private theorem r121063 : Mixed 121063 121064 := rect_one (certify (K:=118) (blocks:=68) (s:=27) (t:=10830) (by decide +kernel) s121063x0_1 p121063x0_3 (by decide +kernel))
private theorem g121063 : Mixed 121064 121067 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s121067x0_1 : Sum (candidate 121067) 1 118 35 := checked (by decide +kernel)
private theorem p121067x0_1 : Sum (page 121067) 0 32 7601 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121067x1_2 : Sum (page 121067) 32 32 (-6141) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121067x2_3 : Sum (page 121067) 64 4 9362 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121067x1_3 : Sum (page 121067) 32 36 3221 := join (a:=32) (n:=32) (m:=4) (z:=(-6141)) (w:=9362) p121067x1_2 p121067x2_3
private theorem p121067x0_3 : Sum (page 121067) 0 68 10822 := join (a:=0) (n:=32) (m:=36) (z:=7601) (w:=3221) p121067x0_1 p121067x1_3
private theorem r121067 : Mixed 121067 121068 := rect_one (certify (K:=118) (blocks:=68) (s:=35) (t:=10822) (by decide +kernel) s121067x0_1 p121067x0_3 (by decide +kernel))
private theorem g121067 : Mixed 121068 121081 := from_sparse (skip_interval (n:=13) (w:=0x8ab80812040c8085210018081a04) (by decide +kernel))
private theorem s121081x0_1 : Sum (candidate 121081) 1 118 48 := checked (by decide +kernel)
private theorem p121081x0_1 : Sum (page 121081) 0 32 7589 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121081x1_2 : Sum (page 121081) 32 32 (-6136) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121081x2_3 : Sum (page 121081) 64 4 9356 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121081x1_3 : Sum (page 121081) 32 36 3220 := join (a:=32) (n:=32) (m:=4) (z:=(-6136)) (w:=9356) p121081x1_2 p121081x2_3
private theorem p121081x0_3 : Sum (page 121081) 0 68 10809 := join (a:=0) (n:=32) (m:=36) (z:=7589) (w:=3220) p121081x0_1 p121081x1_3
private theorem r121081 : Mixed 121081 121082 := rect_one (certify (K:=118) (blocks:=68) (s:=48) (t:=10809) (by decide +kernel) s121081x0_1 p121081x0_3 (by decide +kernel))
private theorem g121081 : Mixed 121082 121123 := from_sparse (skip_interval (n:=41) (w:=0x20388006020f8100a0204822320251810060202842b60201810160229820a20203812420201c002602028100602) (by decide +kernel))
private theorem s121123x0_1 : Sum (candidate 121123) 1 118 47 := checked (by decide +kernel)
private theorem p121123x0_1 : Sum (page 121123) 0 32 7608 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121123x1_2 : Sum (page 121123) 32 32 (-6154) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121123x2_3 : Sum (page 121123) 64 4 9356 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121123x1_3 : Sum (page 121123) 32 36 3202 := join (a:=32) (n:=32) (m:=4) (z:=(-6154)) (w:=9356) p121123x1_2 p121123x2_3
private theorem p121123x0_3 : Sum (page 121123) 0 68 10810 := join (a:=0) (n:=32) (m:=36) (z:=7608) (w:=3202) p121123x0_1 p121123x1_3
private theorem r121123 : Mixed 121123 121124 := rect_one (certify (K:=118) (blocks:=68) (s:=47) (t:=10810) (by decide +kernel) s121123x0_1 p121123x0_3 (by decide +kernel))
private theorem g121123 : Mixed 121124 121139 := from_sparse (skip_interval (n:=15) (w:=0x80610028083a0404808b2081d8080604) (by decide +kernel))
private theorem s121139x0_1 : Sum (candidate 121139) 1 118 41 := checked (by decide +kernel)
private theorem p121139x0_1 : Sum (page 121139) 0 32 7579 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121139x1_2 : Sum (page 121139) 32 32 (-6111) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121139x2_3 : Sum (page 121139) 64 4 9348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121139x1_3 : Sum (page 121139) 32 36 3237 := join (a:=32) (n:=32) (m:=4) (z:=(-6111)) (w:=9348) p121139x1_2 p121139x2_3
private theorem p121139x0_3 : Sum (page 121139) 0 68 10816 := join (a:=0) (n:=32) (m:=36) (z:=7579) (w:=3237) p121139x0_1 p121139x1_3
private theorem r121139 : Mixed 121139 121140 := rect_one (certify (K:=118) (blocks:=68) (s:=41) (t:=10816) (by decide +kernel) s121139x0_1 p121139x0_3 (by decide +kernel))
private theorem g121139 : Mixed 121140 121151 := from_sparse (skip_interval (n:=11) (w:=0x83604068080a0801809ca04) (by decide +kernel))
private theorem s121151x0_1 : Sum (candidate 121151) 1 118 61 := checked (by decide +kernel)
private theorem p121151x0_1 : Sum (page 121151) 0 32 7560 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121151x1_2 : Sum (page 121151) 32 32 (-6109) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121151x2_3 : Sum (page 121151) 64 4 9345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121151x1_3 : Sum (page 121151) 32 36 3236 := join (a:=32) (n:=32) (m:=4) (z:=(-6109)) (w:=9345) p121151x1_2 p121151x2_3
private theorem p121151x0_3 : Sum (page 121151) 0 68 10796 := join (a:=0) (n:=32) (m:=36) (z:=7560) (w:=3236) p121151x0_1 p121151x1_3
private theorem r121151 : Mixed 121151 121152 := rect_one (certify (K:=118) (blocks:=68) (s:=61) (t:=10796) (by decide +kernel) s121151x0_1 p121151x0_3 (by decide +kernel))
private theorem g121151 : Mixed 121152 121157 := from_sparse (skip_interval (n:=5) (w:=0x401808c240) (by decide +kernel))
private theorem s121157x0_1 : Sum (candidate 121157) 1 118 52 := checked (by decide +kernel)
private theorem p121157x0_1 : Sum (page 121157) 0 32 7574 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121157x1_2 : Sum (page 121157) 32 32 (-6112) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121157x2_3 : Sum (page 121157) 64 4 9343 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121157x1_3 : Sum (page 121157) 32 36 3231 := join (a:=32) (n:=32) (m:=4) (z:=(-6112)) (w:=9343) p121157x1_2 p121157x2_3
private theorem p121157x0_3 : Sum (page 121157) 0 68 10805 := join (a:=0) (n:=32) (m:=36) (z:=7574) (w:=3231) p121157x0_1 p121157x1_3
private theorem r121157 : Mixed 121157 121158 := rect_one (certify (K:=118) (blocks:=68) (s:=52) (t:=10805) (by decide +kernel) s121157x0_1 p121157x0_3 (by decide +kernel))
private theorem g121157 : Mixed 121158 121169 := from_sparse (skip_interval (n:=11) (w:=0x401202028100e02018202202) (by decide +kernel))
private theorem s121169x0_1 : Sum (candidate 121169) 1 118 44 := checked (by decide +kernel)
private theorem p121169x0_1 : Sum (page 121169) 0 32 7600 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121169x1_2 : Sum (page 121169) 32 32 (-6133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121169x2_3 : Sum (page 121169) 64 4 9346 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121169x1_3 : Sum (page 121169) 32 36 3213 := join (a:=32) (n:=32) (m:=4) (z:=(-6133)) (w:=9346) p121169x1_2 p121169x2_3
private theorem p121169x0_3 : Sum (page 121169) 0 68 10813 := join (a:=0) (n:=32) (m:=36) (z:=7600) (w:=3213) p121169x0_1 p121169x1_3
private theorem r121169 : Mixed 121169 121170 := rect_one (certify (K:=118) (blocks:=68) (s:=44) (t:=10813) (by decide +kernel) s121169x0_1 p121169x0_3 (by decide +kernel))
private theorem g121169 : Mixed 121170 121171 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s121171x0_1 : Sum (candidate 121171) 1 118 50 := checked (by decide +kernel)
private theorem p121171x0_1 : Sum (page 121171) 0 32 7603 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121171x1_2 : Sum (page 121171) 32 32 (-6143) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121171x2_3 : Sum (page 121171) 64 4 9347 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121171x1_3 : Sum (page 121171) 32 36 3204 := join (a:=32) (n:=32) (m:=4) (z:=(-6143)) (w:=9347) p121171x1_2 p121171x2_3
private theorem p121171x0_3 : Sum (page 121171) 0 68 10807 := join (a:=0) (n:=32) (m:=36) (z:=7603) (w:=3204) p121171x0_1 p121171x1_3
private theorem r121171 : Mixed 121171 121172 := rect_one (certify (K:=118) (blocks:=68) (s:=50) (t:=10807) (by decide +kernel) s121171x0_1 p121171x0_3 (by decide +kernel))
private theorem g121171 : Mixed 121172 121181 := from_sparse (skip_interval (n:=9) (w:=0x40180862080c8080604) (by decide +kernel))
private theorem s121181x0_1 : Sum (candidate 121181) 1 118 49 := checked (by decide +kernel)
private theorem p121181x0_1 : Sum (page 121181) 0 32 7619 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121181x1_2 : Sum (page 121181) 32 32 (-6156) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121181x2_3 : Sum (page 121181) 64 4 9345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p121181x1_3 : Sum (page 121181) 32 36 3189 := join (a:=32) (n:=32) (m:=4) (z:=(-6156)) (w:=9345) p121181x1_2 p121181x2_3
private theorem p121181x0_3 : Sum (page 121181) 0 68 10808 := join (a:=0) (n:=32) (m:=36) (z:=7619) (w:=3189) p121181x0_1 p121181x1_3
private theorem r121181 : Mixed 121181 121182 := rect_one (certify (K:=118) (blocks:=68) (s:=49) (t:=10808) (by decide +kernel) s121181x0_1 p121181x0_3 (by decide +kernel))
private theorem g121181 : Mixed 121182 121189 := from_sparse (skip_interval (n:=7) (w:=0x101602048816602) (by decide +kernel))
private theorem h0_1 : Mixed 120709 120710 := r120709
private theorem h1_2 : Mixed 120710 120713 := g120709
private theorem h2_3 : Mixed 120713 120714 := r120713
private theorem h1_3 : Mixed 120710 120714 := mixed_join (b:=120713) h1_2 h2_3
private theorem h0_3 : Mixed 120709 120714 := mixed_join (b:=120710) h0_1 h1_3
private theorem h3_4 : Mixed 120714 120721 := g120713
private theorem h4_5 : Mixed 120721 120722 := r120721
private theorem h5_6 : Mixed 120722 120737 := g120721
private theorem h4_6 : Mixed 120721 120737 := mixed_join (b:=120722) h4_5 h5_6
private theorem h3_6 : Mixed 120714 120737 := mixed_join (b:=120721) h3_4 h4_6
private theorem h0_6 : Mixed 120709 120737 := mixed_join (b:=120714) h0_3 h3_6
private theorem h6_7 : Mixed 120737 120738 := r120737
private theorem h7_8 : Mixed 120738 120739 := g120737
private theorem h8_9 : Mixed 120739 120740 := r120739
private theorem h7_9 : Mixed 120738 120740 := mixed_join (b:=120739) h7_8 h8_9
private theorem h6_9 : Mixed 120737 120740 := mixed_join (b:=120738) h6_7 h7_9
private theorem h9_10 : Mixed 120740 120749 := g120739
private theorem h10_11 : Mixed 120749 120750 := r120749
private theorem h11_12 : Mixed 120750 120763 := g120749
private theorem h10_12 : Mixed 120749 120763 := mixed_join (b:=120750) h10_11 h11_12
private theorem h9_12 : Mixed 120740 120763 := mixed_join (b:=120749) h9_10 h10_12
private theorem h6_12 : Mixed 120737 120763 := mixed_join (b:=120740) h6_9 h9_12
private theorem h0_12 : Mixed 120709 120763 := mixed_join (b:=120737) h0_6 h6_12
private theorem h12_13 : Mixed 120763 120764 := r120763
private theorem h13_14 : Mixed 120764 120767 := g120763
private theorem h14_15 : Mixed 120767 120768 := r120767
private theorem h13_15 : Mixed 120764 120768 := mixed_join (b:=120767) h13_14 h14_15
private theorem h12_15 : Mixed 120763 120768 := mixed_join (b:=120764) h12_13 h13_15
private theorem h15_16 : Mixed 120768 120779 := g120767
private theorem h16_17 : Mixed 120779 120780 := r120779
private theorem h17_18 : Mixed 120780 120811 := g120779
private theorem h16_18 : Mixed 120779 120811 := mixed_join (b:=120780) h16_17 h17_18
private theorem h15_18 : Mixed 120768 120811 := mixed_join (b:=120779) h15_16 h16_18
private theorem h12_18 : Mixed 120763 120811 := mixed_join (b:=120768) h12_15 h15_18
private theorem h18_19 : Mixed 120811 120812 := r120811
private theorem h19_20 : Mixed 120812 120817 := g120811
private theorem h20_21 : Mixed 120817 120818 := r120817
private theorem h19_21 : Mixed 120812 120818 := mixed_join (b:=120817) h19_20 h20_21
private theorem h18_21 : Mixed 120811 120818 := mixed_join (b:=120812) h18_19 h19_21
private theorem h21_22 : Mixed 120818 120823 := g120817
private theorem h22_23 : Mixed 120823 120824 := r120823
private theorem h23_24 : Mixed 120824 120829 := g120823
private theorem h22_24 : Mixed 120823 120829 := mixed_join (b:=120824) h22_23 h23_24
private theorem h21_24 : Mixed 120818 120829 := mixed_join (b:=120823) h21_22 h22_24
private theorem h18_24 : Mixed 120811 120829 := mixed_join (b:=120818) h18_21 h21_24
private theorem h12_24 : Mixed 120763 120829 := mixed_join (b:=120811) h12_18 h18_24
private theorem h0_24 : Mixed 120709 120829 := mixed_join (b:=120763) h0_12 h12_24
private theorem h24_25 : Mixed 120829 120830 := r120829
private theorem h25_26 : Mixed 120830 120833 := g120829
private theorem h26_27 : Mixed 120833 120834 := r120833
private theorem h25_27 : Mixed 120830 120834 := mixed_join (b:=120833) h25_26 h26_27
private theorem h24_27 : Mixed 120829 120834 := mixed_join (b:=120830) h24_25 h25_27
private theorem h27_28 : Mixed 120834 120847 := g120833
private theorem h28_29 : Mixed 120847 120848 := r120847
private theorem h29_30 : Mixed 120848 120851 := g120847
private theorem h28_30 : Mixed 120847 120851 := mixed_join (b:=120848) h28_29 h29_30
private theorem h27_30 : Mixed 120834 120851 := mixed_join (b:=120847) h27_28 h28_30
private theorem h24_30 : Mixed 120829 120851 := mixed_join (b:=120834) h24_27 h27_30
private theorem h30_31 : Mixed 120851 120852 := r120851
private theorem h31_32 : Mixed 120852 120863 := g120851
private theorem h32_33 : Mixed 120863 120864 := r120863
private theorem h31_33 : Mixed 120852 120864 := mixed_join (b:=120863) h31_32 h32_33
private theorem h30_33 : Mixed 120851 120864 := mixed_join (b:=120852) h30_31 h31_33
private theorem h33_34 : Mixed 120864 120871 := g120863
private theorem h34_35 : Mixed 120871 120872 := r120871
private theorem h35_36 : Mixed 120872 120877 := g120871
private theorem h34_36 : Mixed 120871 120877 := mixed_join (b:=120872) h34_35 h35_36
private theorem h33_36 : Mixed 120864 120877 := mixed_join (b:=120871) h33_34 h34_36
private theorem h30_36 : Mixed 120851 120877 := mixed_join (b:=120864) h30_33 h33_36
private theorem h24_36 : Mixed 120829 120877 := mixed_join (b:=120851) h24_30 h30_36
private theorem h36_37 : Mixed 120877 120878 := r120877
private theorem h37_38 : Mixed 120878 120889 := g120877
private theorem h38_39 : Mixed 120889 120890 := r120889
private theorem h37_39 : Mixed 120878 120890 := mixed_join (b:=120889) h37_38 h38_39
private theorem h36_39 : Mixed 120877 120890 := mixed_join (b:=120878) h36_37 h37_39
private theorem h39_40 : Mixed 120890 120899 := g120889
private theorem h40_41 : Mixed 120899 120900 := r120899
private theorem h41_42 : Mixed 120900 120907 := g120899
private theorem h40_42 : Mixed 120899 120907 := mixed_join (b:=120900) h40_41 h41_42
private theorem h39_42 : Mixed 120890 120907 := mixed_join (b:=120899) h39_40 h40_42
private theorem h36_42 : Mixed 120877 120907 := mixed_join (b:=120890) h36_39 h39_42
private theorem h42_43 : Mixed 120907 120908 := r120907
private theorem h43_44 : Mixed 120908 120917 := g120907
private theorem h44_45 : Mixed 120917 120918 := r120917
private theorem h43_45 : Mixed 120908 120918 := mixed_join (b:=120917) h43_44 h44_45
private theorem h42_45 : Mixed 120907 120918 := mixed_join (b:=120908) h42_43 h43_45
private theorem h45_46 : Mixed 120918 120919 := g120917
private theorem h46_47 : Mixed 120919 120920 := r120919
private theorem h47_48 : Mixed 120920 120929 := g120919
private theorem h46_48 : Mixed 120919 120929 := mixed_join (b:=120920) h46_47 h47_48
private theorem h45_48 : Mixed 120918 120929 := mixed_join (b:=120919) h45_46 h46_48
private theorem h42_48 : Mixed 120907 120929 := mixed_join (b:=120918) h42_45 h45_48
private theorem h36_48 : Mixed 120877 120929 := mixed_join (b:=120907) h36_42 h42_48
private theorem h24_48 : Mixed 120829 120929 := mixed_join (b:=120877) h24_36 h36_48
private theorem h0_48 : Mixed 120709 120929 := mixed_join (b:=120829) h0_24 h24_48
private theorem h48_49 : Mixed 120929 120930 := r120929
private theorem h49_50 : Mixed 120930 120937 := g120929
private theorem h50_51 : Mixed 120937 120938 := r120937
private theorem h49_51 : Mixed 120930 120938 := mixed_join (b:=120937) h49_50 h50_51
private theorem h48_51 : Mixed 120929 120938 := mixed_join (b:=120930) h48_49 h49_51
private theorem h51_52 : Mixed 120938 120941 := g120937
private theorem h52_53 : Mixed 120941 120942 := r120941
private theorem h53_54 : Mixed 120942 120943 := g120941
private theorem h52_54 : Mixed 120941 120943 := mixed_join (b:=120942) h52_53 h53_54
private theorem h51_54 : Mixed 120938 120943 := mixed_join (b:=120941) h51_52 h52_54
private theorem h48_54 : Mixed 120929 120943 := mixed_join (b:=120938) h48_51 h51_54
private theorem h54_55 : Mixed 120943 120944 := r120943
private theorem h55_56 : Mixed 120944 120947 := g120943
private theorem h56_57 : Mixed 120947 120948 := r120947
private theorem h55_57 : Mixed 120944 120948 := mixed_join (b:=120947) h55_56 h56_57
private theorem h54_57 : Mixed 120943 120948 := mixed_join (b:=120944) h54_55 h55_57
private theorem h57_58 : Mixed 120948 120977 := g120947
private theorem h58_59 : Mixed 120977 120978 := r120977
private theorem h59_60 : Mixed 120978 120997 := g120977
private theorem h58_60 : Mixed 120977 120997 := mixed_join (b:=120978) h58_59 h59_60
private theorem h57_60 : Mixed 120948 120997 := mixed_join (b:=120977) h57_58 h58_60
private theorem h54_60 : Mixed 120943 120997 := mixed_join (b:=120948) h54_57 h57_60
private theorem h48_60 : Mixed 120929 120997 := mixed_join (b:=120943) h48_54 h54_60
private theorem h60_61 : Mixed 120997 120998 := r120997
private theorem h61_62 : Mixed 120998 121001 := g120997
private theorem h62_63 : Mixed 121001 121002 := r121001
private theorem h61_63 : Mixed 120998 121002 := mixed_join (b:=121001) h61_62 h62_63
private theorem h60_63 : Mixed 120997 121002 := mixed_join (b:=120998) h60_61 h61_63
private theorem h63_64 : Mixed 121002 121007 := g121001
private theorem h64_65 : Mixed 121007 121008 := r121007
private theorem h65_66 : Mixed 121008 121013 := g121007
private theorem h64_66 : Mixed 121007 121013 := mixed_join (b:=121008) h64_65 h65_66
private theorem h63_66 : Mixed 121002 121013 := mixed_join (b:=121007) h63_64 h64_66
private theorem h60_66 : Mixed 120997 121013 := mixed_join (b:=121002) h60_63 h63_66
private theorem h66_67 : Mixed 121013 121014 := r121013
private theorem h67_68 : Mixed 121014 121019 := g121013
private theorem h68_69 : Mixed 121019 121020 := r121019
private theorem h67_69 : Mixed 121014 121020 := mixed_join (b:=121019) h67_68 h68_69
private theorem h66_69 : Mixed 121013 121020 := mixed_join (b:=121014) h66_67 h67_69
private theorem h69_70 : Mixed 121020 121021 := g121019
private theorem h70_71 : Mixed 121021 121022 := r121021
private theorem h71_72 : Mixed 121022 121039 := g121021
private theorem h70_72 : Mixed 121021 121039 := mixed_join (b:=121022) h70_71 h71_72
private theorem h69_72 : Mixed 121020 121039 := mixed_join (b:=121021) h69_70 h70_72
private theorem h66_72 : Mixed 121013 121039 := mixed_join (b:=121020) h66_69 h69_72
private theorem h60_72 : Mixed 120997 121039 := mixed_join (b:=121013) h60_66 h66_72
private theorem h48_72 : Mixed 120929 121039 := mixed_join (b:=120997) h48_60 h60_72
private theorem h72_73 : Mixed 121039 121040 := r121039
private theorem h73_74 : Mixed 121040 121061 := g121039
private theorem h74_75 : Mixed 121061 121062 := r121061
private theorem h73_75 : Mixed 121040 121062 := mixed_join (b:=121061) h73_74 h74_75
private theorem h72_75 : Mixed 121039 121062 := mixed_join (b:=121040) h72_73 h73_75
private theorem h75_76 : Mixed 121062 121063 := g121061
private theorem h76_77 : Mixed 121063 121064 := r121063
private theorem h77_78 : Mixed 121064 121067 := g121063
private theorem h76_78 : Mixed 121063 121067 := mixed_join (b:=121064) h76_77 h77_78
private theorem h75_78 : Mixed 121062 121067 := mixed_join (b:=121063) h75_76 h76_78
private theorem h72_78 : Mixed 121039 121067 := mixed_join (b:=121062) h72_75 h75_78
private theorem h78_79 : Mixed 121067 121068 := r121067
private theorem h79_80 : Mixed 121068 121081 := g121067
private theorem h80_81 : Mixed 121081 121082 := r121081
private theorem h79_81 : Mixed 121068 121082 := mixed_join (b:=121081) h79_80 h80_81
private theorem h78_81 : Mixed 121067 121082 := mixed_join (b:=121068) h78_79 h79_81
private theorem h81_82 : Mixed 121082 121123 := g121081
private theorem h82_83 : Mixed 121123 121124 := r121123
private theorem h83_84 : Mixed 121124 121139 := g121123
private theorem h82_84 : Mixed 121123 121139 := mixed_join (b:=121124) h82_83 h83_84
private theorem h81_84 : Mixed 121082 121139 := mixed_join (b:=121123) h81_82 h82_84
private theorem h78_84 : Mixed 121067 121139 := mixed_join (b:=121082) h78_81 h81_84
private theorem h72_84 : Mixed 121039 121139 := mixed_join (b:=121067) h72_78 h78_84
private theorem h84_85 : Mixed 121139 121140 := r121139
private theorem h85_86 : Mixed 121140 121151 := g121139
private theorem h86_87 : Mixed 121151 121152 := r121151
private theorem h85_87 : Mixed 121140 121152 := mixed_join (b:=121151) h85_86 h86_87
private theorem h84_87 : Mixed 121139 121152 := mixed_join (b:=121140) h84_85 h85_87
private theorem h87_88 : Mixed 121152 121157 := g121151
private theorem h88_89 : Mixed 121157 121158 := r121157
private theorem h89_90 : Mixed 121158 121169 := g121157
private theorem h88_90 : Mixed 121157 121169 := mixed_join (b:=121158) h88_89 h89_90
private theorem h87_90 : Mixed 121152 121169 := mixed_join (b:=121157) h87_88 h88_90
private theorem h84_90 : Mixed 121139 121169 := mixed_join (b:=121152) h84_87 h87_90
private theorem h90_91 : Mixed 121169 121170 := r121169
private theorem h91_92 : Mixed 121170 121171 := g121169
private theorem h92_93 : Mixed 121171 121172 := r121171
private theorem h91_93 : Mixed 121170 121172 := mixed_join (b:=121171) h91_92 h92_93
private theorem h90_93 : Mixed 121169 121172 := mixed_join (b:=121170) h90_91 h91_93
private theorem h93_94 : Mixed 121172 121181 := g121171
private theorem h94_95 : Mixed 121181 121182 := r121181
private theorem h95_96 : Mixed 121182 121189 := g121181
private theorem h94_96 : Mixed 121181 121189 := mixed_join (b:=121182) h94_95 h95_96
private theorem h93_96 : Mixed 121172 121189 := mixed_join (b:=121181) h93_94 h94_96
private theorem h90_96 : Mixed 121169 121189 := mixed_join (b:=121172) h90_93 h93_96
private theorem h84_96 : Mixed 121139 121189 := mixed_join (b:=121169) h84_90 h90_96
private theorem h72_96 : Mixed 121039 121189 := mixed_join (b:=121139) h72_84 h84_96
private theorem h48_96 : Mixed 120929 121189 := mixed_join (b:=121039) h48_72 h72_96
private theorem h0_96 : Mixed 120709 121189 := mixed_join (b:=120929) h0_48 h48_96
public theorem rows : Mixed 120709 121189 := h0_96
end ButheNumeric.Rect.RectGroup239
