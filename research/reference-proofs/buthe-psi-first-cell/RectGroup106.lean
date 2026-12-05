module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup106
private theorem s48673x0_1 : Sum (candidate 48673) 1 187 490 := checked (by decide +kernel)
private theorem p48673x0_1 : Sum (page 48673) 0 32 18897 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48673x1_2 : Sum (page 48673) 32 32 (-15225) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48673x0_2 : Sum (page 48673) 0 64 3672 := join (a:=0) (n:=32) (m:=32) (z:=18897) (w:=(-15225)) p48673x0_1 p48673x1_2
private theorem p48673x2_3 : Sum (page 48673) 64 32 (-19416) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48673x3_4 : Sum (page 48673) 96 11 13759 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48673x2_4 : Sum (page 48673) 64 43 (-5657) := join (a:=64) (n:=32) (m:=11) (z:=(-19416)) (w:=13759) p48673x2_3 p48673x3_4
private theorem p48673x0_4 : Sum (page 48673) 0 107 (-1985) := join (a:=0) (n:=64) (m:=43) (z:=3672) (w:=(-5657)) p48673x0_2 p48673x2_4
private theorem r48673 : Mixed 48673 48674 := rect_one (certify (K:=187) (blocks:=107) (s:=490) (t:=(-1985)) (by decide +kernel) s48673x0_1 p48673x0_4 (by decide +kernel))
private theorem g48673 : Mixed 48674 48677 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s48677x0_1 : Sum (candidate 48677) 1 187 467 := checked (by decide +kernel)
private theorem p48677x0_1 : Sum (page 48677) 0 32 18907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48677x1_2 : Sum (page 48677) 32 32 (-15243) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48677x0_2 : Sum (page 48677) 0 64 3664 := join (a:=0) (n:=32) (m:=32) (z:=18907) (w:=(-15243)) p48677x0_1 p48677x1_2
private theorem p48677x2_3 : Sum (page 48677) 64 32 (-19392) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48677x3_4 : Sum (page 48677) 96 11 13766 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48677x2_4 : Sum (page 48677) 64 43 (-5626) := join (a:=64) (n:=32) (m:=11) (z:=(-19392)) (w:=13766) p48677x2_3 p48677x3_4
private theorem p48677x0_4 : Sum (page 48677) 0 107 (-1962) := join (a:=0) (n:=64) (m:=43) (z:=3664) (w:=(-5626)) p48677x0_2 p48677x2_4
private theorem r48677 : Mixed 48677 48678 := rect_one (certify (K:=187) (blocks:=107) (s:=467) (t:=(-1962)) (by decide +kernel) s48677x0_1 p48677x0_4 (by decide +kernel))
private theorem g48677 : Mixed 48678 48679 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s48679x0_1 : Sum (candidate 48679) 1 187 443 := checked (by decide +kernel)
private theorem p48679x0_1 : Sum (page 48679) 0 32 18904 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48679x1_2 : Sum (page 48679) 32 32 (-15232) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48679x0_2 : Sum (page 48679) 0 64 3672 := join (a:=0) (n:=32) (m:=32) (z:=18904) (w:=(-15232)) p48679x0_1 p48679x1_2
private theorem p48679x2_3 : Sum (page 48679) 64 32 (-19376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48679x3_4 : Sum (page 48679) 96 11 13766 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48679x2_4 : Sum (page 48679) 64 43 (-5610) := join (a:=64) (n:=32) (m:=11) (z:=(-19376)) (w:=13766) p48679x2_3 p48679x3_4
private theorem p48679x0_4 : Sum (page 48679) 0 107 (-1938) := join (a:=0) (n:=64) (m:=43) (z:=3672) (w:=(-5610)) p48679x0_2 p48679x2_4
private theorem r48679 : Mixed 48679 48680 := rect_one (certify (K:=187) (blocks:=107) (s:=443) (t:=(-1938)) (by decide +kernel) s48679x0_1 p48679x0_4 (by decide +kernel))
private theorem g48679 : Mixed 48680 48731 := from_sparse (skip_interval (n:=51) (w:=0x8060803808320401808a610058081204028080e080180886041a8080640388083e040480816080280806040b8096a10018080a042c808a208) (by decide +kernel))
private theorem s48731x0_1 : Sum (candidate 48731) 1 187 550 := checked (by decide +kernel)
private theorem p48731x0_1 : Sum (page 48731) 0 32 18890 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48731x1_2 : Sum (page 48731) 32 32 (-15221) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48731x0_2 : Sum (page 48731) 0 64 3669 := join (a:=0) (n:=32) (m:=32) (z:=18890) (w:=(-15221)) p48731x0_1 p48731x1_2
private theorem p48731x2_3 : Sum (page 48731) 64 32 (-19487) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48731x3_4 : Sum (page 48731) 96 11 13773 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48731x2_4 : Sum (page 48731) 64 43 (-5714) := join (a:=64) (n:=32) (m:=11) (z:=(-19487)) (w:=13773) p48731x2_3 p48731x3_4
private theorem p48731x0_4 : Sum (page 48731) 0 107 (-2045) := join (a:=0) (n:=64) (m:=43) (z:=3669) (w:=(-5714)) p48731x0_2 p48731x2_4
private theorem r48731 : Mixed 48731 48732 := rect_one (certify (K:=187) (blocks:=107) (s:=550) (t:=(-2045)) (by decide +kernel) s48731x0_1 p48731x0_4 (by decide +kernel))
private theorem g48731 : Mixed 48732 48733 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s48733x0_1 : Sum (candidate 48733) 1 187 573 := checked (by decide +kernel)
private theorem p48733x0_1 : Sum (page 48733) 0 32 18888 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48733x1_2 : Sum (page 48733) 32 32 (-15236) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48733x0_2 : Sum (page 48733) 0 64 3652 := join (a:=0) (n:=32) (m:=32) (z:=18888) (w:=(-15236)) p48733x0_1 p48733x1_2
private theorem p48733x2_3 : Sum (page 48733) 64 32 (-19487) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48733x3_4 : Sum (page 48733) 96 11 13767 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48733x2_4 : Sum (page 48733) 64 43 (-5720) := join (a:=64) (n:=32) (m:=11) (z:=(-19487)) (w:=13767) p48733x2_3 p48733x3_4
private theorem p48733x0_4 : Sum (page 48733) 0 107 (-2068) := join (a:=0) (n:=64) (m:=43) (z:=3652) (w:=(-5720)) p48733x0_2 p48733x2_4
private theorem r48733 : Mixed 48733 48734 := rect_one (certify (K:=187) (blocks:=107) (s:=573) (t:=(-2068)) (by decide +kernel) s48733x0_1 p48733x0_4 (by decide +kernel))
private theorem g48733 : Mixed 48734 48751 := from_sparse (skip_interval (n:=17) (w:=0x20e8100602028209e02018102202068803602) (by decide +kernel))
private theorem s48751x0_1 : Sum (candidate 48751) 1 187 598 := checked (by decide +kernel)
private theorem p48751x0_1 : Sum (page 48751) 0 32 18890 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48751x1_2 : Sum (page 48751) 32 32 (-15286) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48751x0_2 : Sum (page 48751) 0 64 3604 := join (a:=0) (n:=32) (m:=32) (z:=18890) (w:=(-15286)) p48751x0_1 p48751x1_2
private theorem p48751x2_3 : Sum (page 48751) 64 32 (-19469) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48751x3_4 : Sum (page 48751) 96 11 13772 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48751x2_4 : Sum (page 48751) 64 43 (-5697) := join (a:=64) (n:=32) (m:=11) (z:=(-19469)) (w:=13772) p48751x2_3 p48751x3_4
private theorem p48751x0_4 : Sum (page 48751) 0 107 (-2093) := join (a:=0) (n:=64) (m:=43) (z:=3604) (w:=(-5697)) p48751x0_2 p48751x2_4
private theorem r48751 : Mixed 48751 48752 := rect_one (certify (K:=187) (blocks:=107) (s:=598) (t:=(-2093)) (by decide +kernel) s48751x0_1 p48751x0_4 (by decide +kernel))
private theorem g48751 : Mixed 48752 48757 := from_sparse (skip_interval (n:=5) (w:=0x4028081210) (by decide +kernel))
private theorem s48757x0_1 : Sum (candidate 48757) 1 187 523 := checked (by decide +kernel)
private theorem p48757x0_1 : Sum (page 48757) 0 32 18898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48757x1_2 : Sum (page 48757) 32 32 (-15243) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48757x0_2 : Sum (page 48757) 0 64 3655 := join (a:=0) (n:=32) (m:=32) (z:=18898) (w:=(-15243)) p48757x0_1 p48757x1_2
private theorem p48757x2_3 : Sum (page 48757) 64 32 (-19438) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48757x3_4 : Sum (page 48757) 96 11 13765 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48757x2_4 : Sum (page 48757) 64 43 (-5673) := join (a:=64) (n:=32) (m:=11) (z:=(-19438)) (w:=13765) p48757x2_3 p48757x3_4
private theorem p48757x0_4 : Sum (page 48757) 0 107 (-2018) := join (a:=0) (n:=64) (m:=43) (z:=3655) (w:=(-5673)) p48757x0_2 p48757x2_4
private theorem r48757 : Mixed 48757 48758 := rect_one (certify (K:=187) (blocks:=107) (s:=523) (t:=(-2018)) (by decide +kernel) s48757x0_1 p48757x0_4 (by decide +kernel))
private theorem g48757 : Mixed 48758 48761 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s48761x0_1 : Sum (candidate 48761) 1 187 538 := checked (by decide +kernel)
private theorem p48761x0_1 : Sum (page 48761) 0 32 18921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48761x1_2 : Sum (page 48761) 32 32 (-15274) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48761x0_2 : Sum (page 48761) 0 64 3647 := join (a:=0) (n:=32) (m:=32) (z:=18921) (w:=(-15274)) p48761x0_1 p48761x1_2
private theorem p48761x2_3 : Sum (page 48761) 64 32 (-19440) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48761x3_4 : Sum (page 48761) 96 11 13760 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48761x2_4 : Sum (page 48761) 64 43 (-5680) := join (a:=64) (n:=32) (m:=11) (z:=(-19440)) (w:=13760) p48761x2_3 p48761x3_4
private theorem p48761x0_4 : Sum (page 48761) 0 107 (-2033) := join (a:=0) (n:=64) (m:=43) (z:=3647) (w:=(-5680)) p48761x0_2 p48761x2_4
private theorem r48761 : Mixed 48761 48762 := rect_one (certify (K:=187) (blocks:=107) (s:=538) (t:=(-2033)) (by decide +kernel) s48761x0_1 p48761x0_4 (by decide +kernel))
private theorem g48761 : Mixed 48762 48767 := from_sparse (skip_interval (n:=5) (w:=0x201810f202) (by decide +kernel))
private theorem s48767x0_1 : Sum (candidate 48767) 1 187 566 := checked (by decide +kernel)
private theorem p48767x0_1 : Sum (page 48767) 0 32 18919 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48767x1_2 : Sum (page 48767) 32 32 (-15283) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48767x0_2 : Sum (page 48767) 0 64 3636 := join (a:=0) (n:=32) (m:=32) (z:=18919) (w:=(-15283)) p48767x0_1 p48767x1_2
private theorem p48767x2_3 : Sum (page 48767) 64 32 (-19445) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48767x3_4 : Sum (page 48767) 96 11 13748 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48767x2_4 : Sum (page 48767) 64 43 (-5697) := join (a:=64) (n:=32) (m:=11) (z:=(-19445)) (w:=13748) p48767x2_3 p48767x3_4
private theorem p48767x0_4 : Sum (page 48767) 0 107 (-2061) := join (a:=0) (n:=64) (m:=43) (z:=3636) (w:=(-5697)) p48767x0_2 p48767x2_4
private theorem r48767 : Mixed 48767 48768 := rect_one (certify (K:=187) (blocks:=107) (s:=566) (t:=(-2061)) (by decide +kernel) s48767x0_1 p48767x0_4 (by decide +kernel))
private theorem g48767 : Mixed 48768 48779 := from_sparse (skip_interval (n:=11) (w:=0x806080c8082204048080e80) (by decide +kernel))
private theorem s48779x0_1 : Sum (candidate 48779) 1 187 525 := checked (by decide +kernel)
private theorem p48779x0_1 : Sum (page 48779) 0 32 18873 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48779x1_2 : Sum (page 48779) 32 32 (-15225) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48779x0_2 : Sum (page 48779) 0 64 3648 := join (a:=0) (n:=32) (m:=32) (z:=18873) (w:=(-15225)) p48779x0_1 p48779x1_2
private theorem p48779x2_3 : Sum (page 48779) 64 32 (-19440) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48779x3_4 : Sum (page 48779) 96 11 13772 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48779x2_4 : Sum (page 48779) 64 43 (-5668) := join (a:=64) (n:=32) (m:=11) (z:=(-19440)) (w:=13772) p48779x2_3 p48779x3_4
private theorem p48779x0_4 : Sum (page 48779) 0 107 (-2020) := join (a:=0) (n:=64) (m:=43) (z:=3648) (w:=(-5668)) p48779x0_2 p48779x2_4
private theorem r48779 : Mixed 48779 48780 := rect_one (certify (K:=187) (blocks:=107) (s:=525) (t:=(-2020)) (by decide +kernel) s48779x0_1 p48779x0_4 (by decide +kernel))
private theorem g48779 : Mixed 48780 48781 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s48781x0_1 : Sum (candidate 48781) 1 187 524 := checked (by decide +kernel)
private theorem p48781x0_1 : Sum (page 48781) 0 32 18874 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48781x1_2 : Sum (page 48781) 32 32 (-15213) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48781x0_2 : Sum (page 48781) 0 64 3661 := join (a:=0) (n:=32) (m:=32) (z:=18874) (w:=(-15213)) p48781x0_1 p48781x1_2
private theorem p48781x2_3 : Sum (page 48781) 64 32 (-19453) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48781x3_4 : Sum (page 48781) 96 11 13773 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48781x2_4 : Sum (page 48781) 64 43 (-5680) := join (a:=64) (n:=32) (m:=11) (z:=(-19453)) (w:=13773) p48781x2_3 p48781x3_4
private theorem p48781x0_4 : Sum (page 48781) 0 107 (-2019) := join (a:=0) (n:=64) (m:=43) (z:=3661) (w:=(-5680)) p48781x0_2 p48781x2_4
private theorem r48781 : Mixed 48781 48782 := rect_one (certify (K:=187) (blocks:=107) (s:=524) (t:=(-2019)) (by decide +kernel) s48781x0_1 p48781x0_4 (by decide +kernel))
private theorem g48781 : Mixed 48782 48787 := from_sparse (skip_interval (n:=5) (w:=0x2028400602) (by decide +kernel))
private theorem s48787x0_1 : Sum (candidate 48787) 1 187 447 := checked (by decide +kernel)
private theorem p48787x0_1 : Sum (page 48787) 0 32 18866 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48787x1_2 : Sum (page 48787) 32 32 (-15189) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48787x0_2 : Sum (page 48787) 0 64 3677 := join (a:=0) (n:=32) (m:=32) (z:=18866) (w:=(-15189)) p48787x0_1 p48787x1_2
private theorem p48787x2_3 : Sum (page 48787) 64 32 (-19412) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48787x3_4 : Sum (page 48787) 96 11 13793 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48787x2_4 : Sum (page 48787) 64 43 (-5619) := join (a:=64) (n:=32) (m:=11) (z:=(-19412)) (w:=13793) p48787x2_3 p48787x3_4
private theorem p48787x0_4 : Sum (page 48787) 0 107 (-1942) := join (a:=0) (n:=64) (m:=43) (z:=3677) (w:=(-5619)) p48787x0_2 p48787x2_4
private theorem r48787 : Mixed 48787 48788 := rect_one (certify (K:=187) (blocks:=107) (s:=447) (t:=(-1942)) (by decide +kernel) s48787x0_1 p48787x0_4 (by decide +kernel))
private theorem g48787 : Mixed 48788 48799 := from_sparse (skip_interval (n:=11) (w:=0x80e04018087608308083604) (by decide +kernel))
private theorem s48799x0_1 : Sum (candidate 48799) 1 187 446 := checked (by decide +kernel)
private theorem p48799x0_1 : Sum (page 48799) 0 32 18801 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48799x1_2 : Sum (page 48799) 32 32 (-15161) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48799x0_2 : Sum (page 48799) 0 64 3640 := join (a:=0) (n:=32) (m:=32) (z:=18801) (w:=(-15161)) p48799x0_1 p48799x1_2
private theorem p48799x2_3 : Sum (page 48799) 64 32 (-19356) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48799x3_4 : Sum (page 48799) 96 11 13775 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48799x2_4 : Sum (page 48799) 64 43 (-5581) := join (a:=64) (n:=32) (m:=11) (z:=(-19356)) (w:=13775) p48799x2_3 p48799x3_4
private theorem p48799x0_4 : Sum (page 48799) 0 107 (-1941) := join (a:=0) (n:=64) (m:=43) (z:=3640) (w:=(-5581)) p48799x0_2 p48799x2_4
private theorem r48799 : Mixed 48799 48800 := rect_one (certify (K:=187) (blocks:=107) (s:=446) (t:=(-1941)) (by decide +kernel) s48799x0_1 p48799x0_4 (by decide +kernel))
private theorem g48799 : Mixed 48800 48809 := from_sparse (skip_interval (n:=9) (w:=0x8048080a04128080620) (by decide +kernel))
private theorem s48809x0_1 : Sum (candidate 48809) 1 186 451 := checked (by decide +kernel)
private theorem p48809x0_1 : Sum (page 48809) 0 32 18845 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48809x1_2 : Sum (page 48809) 32 32 (-15188) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48809x0_2 : Sum (page 48809) 0 64 3657 := join (a:=0) (n:=32) (m:=32) (z:=18845) (w:=(-15188)) p48809x0_1 p48809x1_2
private theorem p48809x2_3 : Sum (page 48809) 64 32 (-19373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48809x3_4 : Sum (page 48809) 96 11 13778 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48809x2_4 : Sum (page 48809) 64 43 (-5595) := join (a:=64) (n:=32) (m:=11) (z:=(-19373)) (w:=13778) p48809x2_3 p48809x3_4
private theorem p48809x0_4 : Sum (page 48809) 0 107 (-1938) := join (a:=0) (n:=64) (m:=43) (z:=3657) (w:=(-5595)) p48809x0_2 p48809x2_4
private theorem r48809 : Mixed 48809 48810 := rect_one (certify (K:=186) (blocks:=107) (s:=451) (t:=(-1938)) (by decide +kernel) s48809x0_1 p48809x0_4 (by decide +kernel))
private theorem g48809 : Mixed 48810 48817 := from_sparse (skip_interval (n:=7) (w:=0x400a02018100e02) (by decide +kernel))
private theorem s48817x0_1 : Sum (candidate 48817) 1 186 443 := checked (by decide +kernel)
private theorem p48817x0_1 : Sum (page 48817) 0 32 18873 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48817x1_2 : Sum (page 48817) 32 32 (-15167) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48817x0_2 : Sum (page 48817) 0 64 3706 := join (a:=0) (n:=32) (m:=32) (z:=18873) (w:=(-15167)) p48817x0_1 p48817x1_2
private theorem p48817x2_3 : Sum (page 48817) 64 32 (-19384) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48817x3_4 : Sum (page 48817) 96 11 13748 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48817x2_4 : Sum (page 48817) 64 43 (-5636) := join (a:=64) (n:=32) (m:=11) (z:=(-19384)) (w:=13748) p48817x2_3 p48817x3_4
private theorem p48817x0_4 : Sum (page 48817) 0 107 (-1930) := join (a:=0) (n:=64) (m:=43) (z:=3706) (w:=(-5636)) p48817x0_2 p48817x2_4
private theorem r48817 : Mixed 48817 48818 := rect_one (certify (K:=186) (blocks:=107) (s:=443) (t:=(-1930)) (by decide +kernel) s48817x0_1 p48817x0_4 (by decide +kernel))
private theorem g48817 : Mixed 48818 48821 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s48821x0_1 : Sum (candidate 48821) 1 186 426 := checked (by decide +kernel)
private theorem p48821x0_1 : Sum (page 48821) 0 32 18876 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48821x1_2 : Sum (page 48821) 32 32 (-15217) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48821x0_2 : Sum (page 48821) 0 64 3659 := join (a:=0) (n:=32) (m:=32) (z:=18876) (w:=(-15217)) p48821x0_1 p48821x1_2
private theorem p48821x2_3 : Sum (page 48821) 64 32 (-19328) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48821x3_4 : Sum (page 48821) 96 11 13756 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48821x2_4 : Sum (page 48821) 64 43 (-5572) := join (a:=64) (n:=32) (m:=11) (z:=(-19328)) (w:=13756) p48821x2_3 p48821x3_4
private theorem p48821x0_4 : Sum (page 48821) 0 107 (-1913) := join (a:=0) (n:=64) (m:=43) (z:=3659) (w:=(-5572)) p48821x0_2 p48821x2_4
private theorem r48821 : Mixed 48821 48822 := rect_one (certify (K:=186) (blocks:=107) (s:=426) (t:=(-1913)) (by decide +kernel) s48821x0_1 p48821x0_4 (by decide +kernel))
private theorem g48821 : Mixed 48822 48823 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s48823x0_1 : Sum (candidate 48823) 1 186 395 := checked (by decide +kernel)
private theorem p48823x0_1 : Sum (page 48823) 0 32 18889 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48823x1_2 : Sum (page 48823) 32 32 (-15209) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48823x0_2 : Sum (page 48823) 0 64 3680 := join (a:=0) (n:=32) (m:=32) (z:=18889) (w:=(-15209)) p48823x0_1 p48823x1_2
private theorem p48823x2_3 : Sum (page 48823) 64 32 (-19333) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48823x3_4 : Sum (page 48823) 96 11 13771 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48823x2_4 : Sum (page 48823) 64 43 (-5562) := join (a:=64) (n:=32) (m:=11) (z:=(-19333)) (w:=13771) p48823x2_3 p48823x3_4
private theorem p48823x0_4 : Sum (page 48823) 0 107 (-1882) := join (a:=0) (n:=64) (m:=43) (z:=3680) (w:=(-5562)) p48823x0_2 p48823x2_4
private theorem r48823 : Mixed 48823 48824 := rect_one (certify (K:=186) (blocks:=107) (s:=395) (t:=(-1882)) (by decide +kernel) s48823x0_1 p48823x0_4 (by decide +kernel))
private theorem g48823 : Mixed 48824 48847 := from_sparse (skip_interval (n:=23) (w:=0x80a04218095208038080604028085e400180816044e8081208) (by decide +kernel))
private theorem s48847x0_1 : Sum (candidate 48847) 1 186 399 := checked (by decide +kernel)
private theorem p48847x0_1 : Sum (page 48847) 0 32 18788 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48847x1_2 : Sum (page 48847) 32 32 (-15153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48847x0_2 : Sum (page 48847) 0 64 3635 := join (a:=0) (n:=32) (m:=32) (z:=18788) (w:=(-15153)) p48847x0_1 p48847x1_2
private theorem p48847x2_3 : Sum (page 48847) 64 32 (-19267) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48847x3_4 : Sum (page 48847) 96 11 13746 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48847x2_4 : Sum (page 48847) 64 43 (-5521) := join (a:=64) (n:=32) (m:=11) (z:=(-19267)) (w:=13746) p48847x2_3 p48847x3_4
private theorem p48847x0_4 : Sum (page 48847) 0 107 (-1886) := join (a:=0) (n:=64) (m:=43) (z:=3635) (w:=(-5521)) p48847x0_2 p48847x2_4
private theorem r48847 : Mixed 48847 48848 := rect_one (certify (K:=186) (blocks:=107) (s:=399) (t:=(-1886)) (by decide +kernel) s48847x0_1 p48847x0_4 (by decide +kernel))
private theorem g48847 : Mixed 48848 48857 := from_sparse (skip_interval (n:=9) (w:=0x8018086204058080610) (by decide +kernel))
private theorem s48857x0_1 : Sum (candidate 48857) 1 186 377 := checked (by decide +kernel)
private theorem p48857x0_1 : Sum (page 48857) 0 32 18816 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48857x1_2 : Sum (page 48857) 32 32 (-15193) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48857x0_2 : Sum (page 48857) 0 64 3623 := join (a:=0) (n:=32) (m:=32) (z:=18816) (w:=(-15193)) p48857x0_1 p48857x1_2
private theorem p48857x2_3 : Sum (page 48857) 64 32 (-19257) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48857x3_4 : Sum (page 48857) 96 11 13770 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48857x2_4 : Sum (page 48857) 64 43 (-5487) := join (a:=64) (n:=32) (m:=11) (z:=(-19257)) (w:=13770) p48857x2_3 p48857x3_4
private theorem p48857x0_4 : Sum (page 48857) 0 107 (-1864) := join (a:=0) (n:=64) (m:=43) (z:=3623) (w:=(-5487)) p48857x0_2 p48857x2_4
private theorem r48857 : Mixed 48857 48858 := rect_one (certify (K:=186) (blocks:=107) (s:=377) (t:=(-1864)) (by decide +kernel) s48857x0_1 p48857x0_4 (by decide +kernel))
private theorem g48857 : Mixed 48858 48859 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s48859x0_1 : Sum (candidate 48859) 1 186 371 := checked (by decide +kernel)
private theorem p48859x0_1 : Sum (page 48859) 0 32 18814 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48859x1_2 : Sum (page 48859) 32 32 (-15176) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48859x0_2 : Sum (page 48859) 0 64 3638 := join (a:=0) (n:=32) (m:=32) (z:=18814) (w:=(-15176)) p48859x0_1 p48859x1_2
private theorem p48859x2_3 : Sum (page 48859) 64 32 (-19268) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48859x3_4 : Sum (page 48859) 96 11 13772 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48859x2_4 : Sum (page 48859) 64 43 (-5496) := join (a:=64) (n:=32) (m:=11) (z:=(-19268)) (w:=13772) p48859x2_3 p48859x3_4
private theorem p48859x0_4 : Sum (page 48859) 0 107 (-1858) := join (a:=0) (n:=64) (m:=43) (z:=3638) (w:=(-5496)) p48859x0_2 p48859x2_4
private theorem r48859 : Mixed 48859 48860 := rect_one (certify (K:=186) (blocks:=107) (s:=371) (t:=(-1858)) (by decide +kernel) s48859x0_1 p48859x0_4 (by decide +kernel))
private theorem g48859 : Mixed 48860 48869 := from_sparse (skip_interval (n:=9) (w:=0x4018080a20418081204) (by decide +kernel))
private theorem s48869x0_1 : Sum (candidate 48869) 1 186 384 := checked (by decide +kernel)
private theorem p48869x0_1 : Sum (page 48869) 0 32 18815 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48869x1_2 : Sum (page 48869) 32 32 (-15185) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48869x0_2 : Sum (page 48869) 0 64 3630 := join (a:=0) (n:=32) (m:=32) (z:=18815) (w:=(-15185)) p48869x0_1 p48869x1_2
private theorem p48869x2_3 : Sum (page 48869) 64 32 (-19268) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48869x3_4 : Sum (page 48869) 96 11 13767 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48869x2_4 : Sum (page 48869) 64 43 (-5501) := join (a:=64) (n:=32) (m:=11) (z:=(-19268)) (w:=13767) p48869x2_3 p48869x3_4
private theorem p48869x0_4 : Sum (page 48869) 0 107 (-1871) := join (a:=0) (n:=64) (m:=43) (z:=3630) (w:=(-5501)) p48869x0_2 p48869x2_4
private theorem r48869 : Mixed 48869 48870 := rect_one (certify (K:=186) (blocks:=107) (s:=384) (t:=(-1871)) (by decide +kernel) s48869x0_1 p48869x0_4 (by decide +kernel))
private theorem g48869 : Mixed 48870 48871 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s48871x0_1 : Sum (candidate 48871) 1 186 408 := checked (by decide +kernel)
private theorem p48871x0_1 : Sum (page 48871) 0 32 18865 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48871x1_2 : Sum (page 48871) 32 32 (-15202) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48871x0_2 : Sum (page 48871) 0 64 3663 := join (a:=0) (n:=32) (m:=32) (z:=18865) (w:=(-15202)) p48871x0_1 p48871x1_2
private theorem p48871x2_3 : Sum (page 48871) 64 32 (-19318) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48871x3_4 : Sum (page 48871) 96 11 13760 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48871x2_4 : Sum (page 48871) 64 43 (-5558) := join (a:=64) (n:=32) (m:=11) (z:=(-19318)) (w:=13760) p48871x2_3 p48871x3_4
private theorem p48871x0_4 : Sum (page 48871) 0 107 (-1895) := join (a:=0) (n:=64) (m:=43) (z:=3663) (w:=(-5558)) p48871x0_2 p48871x2_4
private theorem r48871 : Mixed 48871 48872 := rect_one (certify (K:=186) (blocks:=107) (s:=408) (t:=(-1895)) (by decide +kernel) s48871x0_1 p48871x0_4 (by decide +kernel))
private theorem g48871 : Mixed 48872 48883 := from_sparse (skip_interval (n:=11) (w:=0x80e10048084a043e8080608) (by decide +kernel))
private theorem s48883x0_1 : Sum (candidate 48883) 1 188 458 := checked (by decide +kernel)
private theorem p48883x0_1 : Sum (page 48883) 0 32 18906 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48883x1_2 : Sum (page 48883) 32 32 (-15230) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48883x0_2 : Sum (page 48883) 0 64 3676 := join (a:=0) (n:=32) (m:=32) (z:=18906) (w:=(-15230)) p48883x0_1 p48883x1_2
private theorem p48883x2_3 : Sum (page 48883) 64 32 (-19375) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48883x3_4 : Sum (page 48883) 96 10 14114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48883x2_4 : Sum (page 48883) 64 42 (-5261) := join (a:=64) (n:=32) (m:=10) (z:=(-19375)) (w:=14114) p48883x2_3 p48883x3_4
private theorem p48883x0_4 : Sum (page 48883) 0 106 (-1585) := join (a:=0) (n:=64) (m:=42) (z:=3676) (w:=(-5261)) p48883x0_2 p48883x2_4
private theorem r48883 : Mixed 48883 48884 := rect_one (certify (K:=188) (blocks:=106) (s:=458) (t:=(-1585)) (by decide +kernel) s48883x0_1 p48883x0_4 (by decide +kernel))
private theorem g48883 : Mixed 48884 48889 := from_sparse (skip_interval (n:=5) (w:=0x8098080604) (by decide +kernel))
private theorem s48889x0_1 : Sum (candidate 48889) 1 188 517 := checked (by decide +kernel)
private theorem p48889x0_1 : Sum (page 48889) 0 32 18842 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48889x1_2 : Sum (page 48889) 32 32 (-15218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48889x0_2 : Sum (page 48889) 0 64 3624 := join (a:=0) (n:=32) (m:=32) (z:=18842) (w:=(-15218)) p48889x0_1 p48889x1_2
private theorem p48889x2_3 : Sum (page 48889) 64 32 (-19367) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48889x3_4 : Sum (page 48889) 96 10 14099 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48889x2_4 : Sum (page 48889) 64 42 (-5268) := join (a:=64) (n:=32) (m:=10) (z:=(-19367)) (w:=14099) p48889x2_3 p48889x3_4
private theorem p48889x0_4 : Sum (page 48889) 0 106 (-1644) := join (a:=0) (n:=64) (m:=42) (z:=3624) (w:=(-5268)) p48889x0_2 p48889x2_4
private theorem r48889 : Mixed 48889 48890 := rect_one (certify (K:=188) (blocks:=106) (s:=517) (t:=(-1644)) (by decide +kernel) s48889x0_1 p48889x0_4 (by decide +kernel))
private theorem g48889 : Mixed 48890 48907 := from_sparse (skip_interval (n:=17) (w:=0x202820060227810d6020dafc0a02068100602) (by decide +kernel))
private theorem s48907x0_1 : Sum (candidate 48907) 1 188 605 := checked (by decide +kernel)
private theorem p48907x0_1 : Sum (page 48907) 0 32 18839 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48907x1_2 : Sum (page 48907) 32 32 (-15206) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48907x0_2 : Sum (page 48907) 0 64 3633 := join (a:=0) (n:=32) (m:=32) (z:=18839) (w:=(-15206)) p48907x0_1 p48907x1_2
private theorem p48907x2_3 : Sum (page 48907) 64 32 (-19410) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48907x3_4 : Sum (page 48907) 96 10 14045 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48907x2_4 : Sum (page 48907) 64 42 (-5365) := join (a:=64) (n:=32) (m:=10) (z:=(-19410)) (w:=14045) p48907x2_3 p48907x3_4
private theorem p48907x0_4 : Sum (page 48907) 0 106 (-1732) := join (a:=0) (n:=64) (m:=42) (z:=3633) (w:=(-5365)) p48907x0_2 p48907x2_4
private theorem r48907 : Mixed 48907 48908 := rect_one (certify (K:=188) (blocks:=106) (s:=605) (t:=(-1732)) (by decide +kernel) s48907x0_1 p48907x0_4 (by decide +kernel))
private theorem g48907 : Mixed 48908 48947 := from_sparse (skip_interval (n:=39) (w:=0x8061008808da04018080e0802808120453808e2200180832040380806080680816040480852101d8080604) (by decide +kernel))
private theorem s48947x0_1 : Sum (candidate 48947) 1 188 563 := checked (by decide +kernel)
private theorem p48947x0_1 : Sum (page 48947) 0 32 18870 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48947x1_2 : Sum (page 48947) 32 32 (-15153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48947x0_2 : Sum (page 48947) 0 64 3717 := join (a:=0) (n:=32) (m:=32) (z:=18870) (w:=(-15153)) p48947x0_1 p48947x1_2
private theorem p48947x2_3 : Sum (page 48947) 64 32 (-19445) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48947x3_4 : Sum (page 48947) 96 10 14038 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48947x2_4 : Sum (page 48947) 64 42 (-5407) := join (a:=64) (n:=32) (m:=10) (z:=(-19445)) (w:=14038) p48947x2_3 p48947x3_4
private theorem p48947x0_4 : Sum (page 48947) 0 106 (-1690) := join (a:=0) (n:=64) (m:=42) (z:=3717) (w:=(-5407)) p48947x0_2 p48947x2_4
private theorem r48947 : Mixed 48947 48948 := rect_one (certify (K:=188) (blocks:=106) (s:=563) (t:=(-1690)) (by decide +kernel) s48947x0_1 p48947x0_4 (by decide +kernel))
private theorem g48947 : Mixed 48948 48953 := from_sparse (skip_interval (n:=5) (w:=0x80d8083e04) (by decide +kernel))
private theorem s48953x0_1 : Sum (candidate 48953) 1 188 538 := checked (by decide +kernel)
private theorem p48953x0_1 : Sum (page 48953) 0 32 18847 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48953x1_2 : Sum (page 48953) 32 32 (-15147) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48953x0_2 : Sum (page 48953) 0 64 3700 := join (a:=0) (n:=32) (m:=32) (z:=18847) (w:=(-15147)) p48953x0_1 p48953x1_2
private theorem p48953x2_3 : Sum (page 48953) 64 32 (-19418) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48953x3_4 : Sum (page 48953) 96 10 14053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48953x2_4 : Sum (page 48953) 64 42 (-5365) := join (a:=64) (n:=32) (m:=10) (z:=(-19418)) (w:=14053) p48953x2_3 p48953x3_4
private theorem p48953x0_4 : Sum (page 48953) 0 106 (-1665) := join (a:=0) (n:=64) (m:=42) (z:=3700) (w:=(-5365)) p48953x0_2 p48953x2_4
private theorem r48953 : Mixed 48953 48954 := rect_one (certify (K:=188) (blocks:=106) (s:=538) (t:=(-1665)) (by decide +kernel) s48953x0_1 p48953x0_4 (by decide +kernel))
private theorem g48953 : Mixed 48954 48973 := from_sparse (skip_interval (n:=19) (w:=0x101a02048202e02028100602059015a02018100a02) (by decide +kernel))
private theorem s48973x0_1 : Sum (candidate 48973) 1 188 524 := checked (by decide +kernel)
private theorem p48973x0_1 : Sum (page 48973) 0 32 18789 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48973x1_2 : Sum (page 48973) 32 32 (-15179) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48973x0_2 : Sum (page 48973) 0 64 3610 := join (a:=0) (n:=32) (m:=32) (z:=18789) (w:=(-15179)) p48973x0_1 p48973x1_2
private theorem p48973x2_3 : Sum (page 48973) 64 32 (-19335) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48973x3_4 : Sum (page 48973) 96 10 14074 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48973x2_4 : Sum (page 48973) 64 42 (-5261) := join (a:=64) (n:=32) (m:=10) (z:=(-19335)) (w:=14074) p48973x2_3 p48973x3_4
private theorem p48973x0_4 : Sum (page 48973) 0 106 (-1651) := join (a:=0) (n:=64) (m:=42) (z:=3610) (w:=(-5261)) p48973x0_2 p48973x2_4
private theorem r48973 : Mixed 48973 48974 := rect_one (certify (K:=188) (blocks:=106) (s:=524) (t:=(-1651)) (by decide +kernel) s48973x0_1 p48973x0_4 (by decide +kernel))
private theorem g48973 : Mixed 48974 48989 := from_sparse (skip_interval (n:=15) (w:=0x101202028201602018100e02088400602) (by decide +kernel))
private theorem s48989x0_1 : Sum (candidate 48989) 1 188 480 := checked (by decide +kernel)
private theorem p48989x0_1 : Sum (page 48989) 0 32 18767 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48989x1_2 : Sum (page 48989) 32 32 (-15144) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48989x0_2 : Sum (page 48989) 0 64 3623 := join (a:=0) (n:=32) (m:=32) (z:=18767) (w:=(-15144)) p48989x0_1 p48989x1_2
private theorem p48989x2_3 : Sum (page 48989) 64 32 (-19298) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48989x3_4 : Sum (page 48989) 96 10 14068 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48989x2_4 : Sum (page 48989) 64 42 (-5230) := join (a:=64) (n:=32) (m:=10) (z:=(-19298)) (w:=14068) p48989x2_3 p48989x3_4
private theorem p48989x0_4 : Sum (page 48989) 0 106 (-1607) := join (a:=0) (n:=64) (m:=42) (z:=3623) (w:=(-5230)) p48989x0_2 p48989x2_4
private theorem r48989 : Mixed 48989 48990 := rect_one (certify (K:=188) (blocks:=106) (s:=480) (t:=(-1607)) (by decide +kernel) s48989x0_1 p48989x0_4 (by decide +kernel))
private theorem g48989 : Mixed 48990 48991 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s48991x0_1 : Sum (candidate 48991) 1 188 482 := checked (by decide +kernel)
private theorem p48991x0_1 : Sum (page 48991) 0 32 18780 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48991x1_2 : Sum (page 48991) 32 32 (-15155) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48991x0_2 : Sum (page 48991) 0 64 3625 := join (a:=0) (n:=32) (m:=32) (z:=18780) (w:=(-15155)) p48991x0_1 p48991x1_2
private theorem p48991x2_3 : Sum (page 48991) 64 32 (-19295) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48991x3_4 : Sum (page 48991) 96 10 14061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48991x2_4 : Sum (page 48991) 64 42 (-5234) := join (a:=64) (n:=32) (m:=10) (z:=(-19295)) (w:=14061) p48991x2_3 p48991x3_4
private theorem p48991x0_4 : Sum (page 48991) 0 106 (-1609) := join (a:=0) (n:=64) (m:=42) (z:=3625) (w:=(-5234)) p48991x0_2 p48991x2_4
private theorem r48991 : Mixed 48991 48992 := rect_one (certify (K:=188) (blocks:=106) (s:=482) (t:=(-1609)) (by decide +kernel) s48991x0_1 p48991x0_4 (by decide +kernel))
private theorem g48991 : Mixed 48992 49003 := from_sparse (skip_interval (n:=11) (w:=0x82608018081a04028080620) (by decide +kernel))
private theorem s49003x0_1 : Sum (candidate 49003) 1 188 423 := checked (by decide +kernel)
private theorem p49003x0_1 : Sum (page 49003) 0 32 18848 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49003x1_2 : Sum (page 49003) 32 32 (-15153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49003x0_2 : Sum (page 49003) 0 64 3695 := join (a:=0) (n:=32) (m:=32) (z:=18848) (w:=(-15153)) p49003x0_1 p49003x1_2
private theorem p49003x2_3 : Sum (page 49003) 64 32 (-19288) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49003x3_4 : Sum (page 49003) 96 10 14043 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49003x2_4 : Sum (page 49003) 64 42 (-5245) := join (a:=64) (n:=32) (m:=10) (z:=(-19288)) (w:=14043) p49003x2_3 p49003x3_4
private theorem p49003x0_4 : Sum (page 49003) 0 106 (-1550) := join (a:=0) (n:=64) (m:=42) (z:=3695) (w:=(-5245)) p49003x0_2 p49003x2_4
private theorem r49003 : Mixed 49003 49004 := rect_one (certify (K:=188) (blocks:=106) (s:=423) (t:=(-1550)) (by decide +kernel) s49003x0_1 p49003x0_4 (by decide +kernel))
private theorem g49003 : Mixed 49004 49009 := from_sparse (skip_interval (n:=5) (w:=0x1003808a204) (by decide +kernel))
private theorem s49009x0_1 : Sum (candidate 49009) 1 187 384 := checked (by decide +kernel)
private theorem p49009x0_1 : Sum (page 49009) 0 32 18840 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49009x1_2 : Sum (page 49009) 32 32 (-15141) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49009x0_2 : Sum (page 49009) 0 64 3699 := join (a:=0) (n:=32) (m:=32) (z:=18840) (w:=(-15141)) p49009x0_1 p49009x1_2
private theorem p49009x2_3 : Sum (page 49009) 64 32 (-19251) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49009x3_4 : Sum (page 49009) 96 10 14047 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49009x2_4 : Sum (page 49009) 64 42 (-5204) := join (a:=64) (n:=32) (m:=10) (z:=(-19251)) (w:=14047) p49009x2_3 p49009x3_4
private theorem p49009x0_4 : Sum (page 49009) 0 106 (-1505) := join (a:=0) (n:=64) (m:=42) (z:=3699) (w:=(-5204)) p49009x0_2 p49009x2_4
private theorem r49009 : Mixed 49009 49010 := rect_one (certify (K:=187) (blocks:=106) (s:=384) (t:=(-1505)) (by decide +kernel) s49009x0_1 p49009x0_4 (by decide +kernel))
private theorem g49009 : Mixed 49010 49019 := from_sparse (skip_interval (n:=9) (w:=0x2018200a020b8100602) (by decide +kernel))
private theorem s49019x0_1 : Sum (candidate 49019) 1 187 373 := checked (by decide +kernel)
private theorem p49019x0_1 : Sum (page 49019) 0 32 18750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49019x1_2 : Sum (page 49019) 32 32 (-15094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49019x0_2 : Sum (page 49019) 0 64 3656 := join (a:=0) (n:=32) (m:=32) (z:=18750) (w:=(-15094)) p49019x0_1 p49019x1_2
private theorem p49019x2_3 : Sum (page 49019) 64 32 (-19196) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49019x3_4 : Sum (page 49019) 96 10 14046 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49019x2_4 : Sum (page 49019) 64 42 (-5150) := join (a:=64) (n:=32) (m:=10) (z:=(-19196)) (w:=14046) p49019x2_3 p49019x3_4
private theorem p49019x0_4 : Sum (page 49019) 0 106 (-1494) := join (a:=0) (n:=64) (m:=42) (z:=3656) (w:=(-5150)) p49019x0_2 p49019x2_4
private theorem r49019 : Mixed 49019 49020 := rect_one (certify (K:=187) (blocks:=106) (s:=373) (t:=(-1494)) (by decide +kernel) s49019x0_1 p49019x0_4 (by decide +kernel))
private theorem g49019 : Mixed 49020 49031 := from_sparse (skip_interval (n:=11) (w:=0x80604058083280048080e04) (by decide +kernel))
private theorem s49031x0_1 : Sum (candidate 49031) 1 187 406 := checked (by decide +kernel)
private theorem p49031x0_1 : Sum (page 49031) 0 32 18759 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49031x1_2 : Sum (page 49031) 32 32 (-15096) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49031x0_2 : Sum (page 49031) 0 64 3663 := join (a:=0) (n:=32) (m:=32) (z:=18759) (w:=(-15096)) p49031x0_1 p49031x1_2
private theorem p49031x2_3 : Sum (page 49031) 64 32 (-19257) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49031x3_4 : Sum (page 49031) 96 10 14067 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49031x2_4 : Sum (page 49031) 64 42 (-5190) := join (a:=64) (n:=32) (m:=10) (z:=(-19257)) (w:=14067) p49031x2_3 p49031x3_4
private theorem p49031x0_4 : Sum (page 49031) 0 106 (-1527) := join (a:=0) (n:=64) (m:=42) (z:=3663) (w:=(-5190)) p49031x0_2 p49031x2_4
private theorem r49031 : Mixed 49031 49032 := rect_one (certify (K:=187) (blocks:=106) (s:=406) (t:=(-1527)) (by decide +kernel) s49031x0_1 p49031x0_4 (by decide +kernel))
private theorem g49031 : Mixed 49032 49033 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s49033x0_1 : Sum (candidate 49033) 1 187 446 := checked (by decide +kernel)
private theorem p49033x0_1 : Sum (page 49033) 0 32 18735 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49033x1_2 : Sum (page 49033) 32 32 (-15147) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49033x0_2 : Sum (page 49033) 0 64 3588 := join (a:=0) (n:=32) (m:=32) (z:=18735) (w:=(-15147)) p49033x0_1 p49033x1_2
private theorem p49033x2_3 : Sum (page 49033) 64 32 (-19228) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49033x3_4 : Sum (page 49033) 96 10 14073 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49033x2_4 : Sum (page 49033) 64 42 (-5155) := join (a:=64) (n:=32) (m:=10) (z:=(-19228)) (w:=14073) p49033x2_3 p49033x3_4
private theorem p49033x0_4 : Sum (page 49033) 0 106 (-1567) := join (a:=0) (n:=64) (m:=42) (z:=3588) (w:=(-5155)) p49033x0_2 p49033x2_4
private theorem r49033 : Mixed 49033 49034 := rect_one (certify (K:=187) (blocks:=106) (s:=446) (t:=(-1567)) (by decide +kernel) s49033x0_1 p49033x0_4 (by decide +kernel))
private theorem g49033 : Mixed 49034 49037 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s49037x0_1 : Sum (candidate 49037) 1 187 459 := checked (by decide +kernel)
private theorem p49037x0_1 : Sum (page 49037) 0 32 18769 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49037x1_2 : Sum (page 49037) 32 32 (-15215) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49037x0_2 : Sum (page 49037) 0 64 3554 := join (a:=0) (n:=32) (m:=32) (z:=18769) (w:=(-15215)) p49037x0_1 p49037x1_2
private theorem p49037x2_3 : Sum (page 49037) 64 32 (-19206) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49037x3_4 : Sum (page 49037) 96 10 14072 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49037x2_4 : Sum (page 49037) 64 42 (-5134) := join (a:=64) (n:=32) (m:=10) (z:=(-19206)) (w:=14072) p49037x2_3 p49037x3_4
private theorem p49037x0_4 : Sum (page 49037) 0 106 (-1580) := join (a:=0) (n:=64) (m:=42) (z:=3554) (w:=(-5134)) p49037x0_2 p49037x2_4
private theorem r49037 : Mixed 49037 49038 := rect_one (certify (K:=187) (blocks:=106) (s:=459) (t:=(-1580)) (by decide +kernel) s49037x0_1 p49037x0_4 (by decide +kernel))
private theorem g49037 : Mixed 49038 49043 := from_sparse (skip_interval (n:=5) (w:=0x2048402602) (by decide +kernel))
private theorem s49043x0_1 : Sum (candidate 49043) 1 187 402 := checked (by decide +kernel)
private theorem p49043x0_1 : Sum (page 49043) 0 32 18763 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49043x1_2 : Sum (page 49043) 32 32 (-15147) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49043x0_2 : Sum (page 49043) 0 64 3616 := join (a:=0) (n:=32) (m:=32) (z:=18763) (w:=(-15147)) p49043x0_1 p49043x1_2
private theorem p49043x2_3 : Sum (page 49043) 64 32 (-19217) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49043x3_4 : Sum (page 49043) 96 10 14078 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49043x2_4 : Sum (page 49043) 64 42 (-5139) := join (a:=64) (n:=32) (m:=10) (z:=(-19217)) (w:=14078) p49043x2_3 p49043x3_4
private theorem p49043x0_4 : Sum (page 49043) 0 106 (-1523) := join (a:=0) (n:=64) (m:=42) (z:=3616) (w:=(-5139)) p49043x0_2 p49043x2_4
private theorem r49043 : Mixed 49043 49044 := rect_one (certify (K:=187) (blocks:=106) (s:=402) (t:=(-1523)) (by decide +kernel) s49043x0_1 p49043x0_4 (by decide +kernel))
private theorem g49043 : Mixed 49044 49057 := from_sparse (skip_interval (n:=13) (w:=0x200280806045a8091e08018080a04) (by decide +kernel))
private theorem s49057x0_1 : Sum (candidate 49057) 1 187 397 := checked (by decide +kernel)
private theorem p49057x0_1 : Sum (page 49057) 0 32 18769 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49057x1_2 : Sum (page 49057) 32 32 (-15128) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49057x0_2 : Sum (page 49057) 0 64 3641 := join (a:=0) (n:=32) (m:=32) (z:=18769) (w:=(-15128)) p49057x0_1 p49057x1_2
private theorem p49057x2_3 : Sum (page 49057) 64 32 (-19221) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49057x3_4 : Sum (page 49057) 96 10 14062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49057x2_4 : Sum (page 49057) 64 42 (-5159) := join (a:=64) (n:=32) (m:=10) (z:=(-19221)) (w:=14062) p49057x2_3 p49057x3_4
private theorem p49057x0_4 : Sum (page 49057) 0 106 (-1518) := join (a:=0) (n:=64) (m:=42) (z:=3641) (w:=(-5159)) p49057x0_2 p49057x2_4
private theorem r49057 : Mixed 49057 49058 := rect_one (certify (K:=187) (blocks:=106) (s:=397) (t:=(-1518)) (by decide +kernel) s49057x0_1 p49057x0_4 (by decide +kernel))
private theorem g49057 : Mixed 49058 49069 := from_sparse (skip_interval (n:=11) (w:=0x111602018200e02238103602) (by decide +kernel))
private theorem s49069x0_1 : Sum (candidate 49069) 1 187 431 := checked (by decide +kernel)
private theorem p49069x0_1 : Sum (page 49069) 0 32 18752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49069x1_2 : Sum (page 49069) 32 32 (-15150) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49069x0_2 : Sum (page 49069) 0 64 3602 := join (a:=0) (n:=32) (m:=32) (z:=18752) (w:=(-15150)) p49069x0_1 p49069x1_2
private theorem p49069x2_3 : Sum (page 49069) 64 32 (-19210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49069x3_4 : Sum (page 49069) 96 10 14056 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49069x2_4 : Sum (page 49069) 64 42 (-5154) := join (a:=64) (n:=32) (m:=10) (z:=(-19210)) (w:=14056) p49069x2_3 p49069x3_4
private theorem p49069x0_4 : Sum (page 49069) 0 106 (-1552) := join (a:=0) (n:=64) (m:=42) (z:=3602) (w:=(-5154)) p49069x0_2 p49069x2_4
private theorem r49069 : Mixed 49069 49070 := rect_one (certify (K:=187) (blocks:=106) (s:=431) (t:=(-1552)) (by decide +kernel) s49069x0_1 p49069x0_4 (by decide +kernel))
private theorem g49069 : Mixed 49070 49081 := from_sparse (skip_interval (n:=11) (w:=0x2022020481032020f8400602) (by decide +kernel))
private theorem s49081x0_1 : Sum (candidate 49081) 1 187 489 := checked (by decide +kernel)
private theorem p49081x0_1 : Sum (page 49081) 0 32 18762 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49081x1_2 : Sum (page 49081) 32 32 (-15173) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49081x0_2 : Sum (page 49081) 0 64 3589 := join (a:=0) (n:=32) (m:=32) (z:=18762) (w:=(-15173)) p49081x0_1 p49081x1_2
private theorem p49081x2_3 : Sum (page 49081) 64 32 (-19268) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49081x3_4 : Sum (page 49081) 96 10 14069 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49081x2_4 : Sum (page 49081) 64 42 (-5199) := join (a:=64) (n:=32) (m:=10) (z:=(-19268)) (w:=14069) p49081x2_3 p49081x3_4
private theorem p49081x0_4 : Sum (page 49081) 0 106 (-1610) := join (a:=0) (n:=64) (m:=42) (z:=3589) (w:=(-5199)) p49081x0_2 p49081x2_4
private theorem r49081 : Mixed 49081 49082 := rect_one (certify (K:=187) (blocks:=106) (s:=489) (t:=(-1610)) (by decide +kernel) s49081x0_1 p49081x0_4 (by decide +kernel))
private theorem g49081 : Mixed 49082 49103 := from_sparse (skip_interval (n:=21) (w:=0x2018104a020e8201202058100e02019017e02028100602) (by decide +kernel))
private theorem s49103x0_1 : Sum (candidate 49103) 1 187 491 := checked (by decide +kernel)
private theorem p49103x0_1 : Sum (page 49103) 0 32 18770 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49103x1_2 : Sum (page 49103) 32 32 (-15081) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49103x0_2 : Sum (page 49103) 0 64 3689 := join (a:=0) (n:=32) (m:=32) (z:=18770) (w:=(-15081)) p49103x0_1 p49103x1_2
private theorem p49103x2_3 : Sum (page 49103) 64 32 (-19359) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49103x3_4 : Sum (page 49103) 96 10 14058 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49103x2_4 : Sum (page 49103) 64 42 (-5301) := join (a:=64) (n:=32) (m:=10) (z:=(-19359)) (w:=14058) p49103x2_3 p49103x3_4
private theorem p49103x0_4 : Sum (page 49103) 0 106 (-1612) := join (a:=0) (n:=64) (m:=42) (z:=3689) (w:=(-5301)) p49103x0_2 p49103x2_4
private theorem r49103 : Mixed 49103 49104 := rect_one (certify (K:=187) (blocks:=106) (s:=491) (t:=(-1612)) (by decide +kernel) s49103x0_1 p49103x0_4 (by decide +kernel))
private theorem g49103 : Mixed 49104 49109 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s49109x0_1 : Sum (candidate 49109) 1 187 494 := checked (by decide +kernel)
private theorem p49109x0_1 : Sum (page 49109) 0 32 18740 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49109x1_2 : Sum (page 49109) 32 32 (-15053) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49109x0_2 : Sum (page 49109) 0 64 3687 := join (a:=0) (n:=32) (m:=32) (z:=18740) (w:=(-15053)) p49109x0_1 p49109x1_2
private theorem p49109x2_3 : Sum (page 49109) 64 32 (-19352) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49109x3_4 : Sum (page 49109) 96 10 14050 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49109x2_4 : Sum (page 49109) 64 42 (-5302) := join (a:=64) (n:=32) (m:=10) (z:=(-19352)) (w:=14050) p49109x2_3 p49109x3_4
private theorem p49109x0_4 : Sum (page 49109) 0 106 (-1615) := join (a:=0) (n:=64) (m:=42) (z:=3687) (w:=(-5302)) p49109x0_2 p49109x2_4
private theorem r49109 : Mixed 49109 49110 := rect_one (certify (K:=187) (blocks:=106) (s:=494) (t:=(-1615)) (by decide +kernel) s49109x0_1 p49109x0_4 (by decide +kernel))
private theorem g49109 : Mixed 49110 49117 := from_sparse (skip_interval (n:=7) (w:=0x100a020d8208602) (by decide +kernel))
private theorem s49117x0_1 : Sum (candidate 49117) 1 187 541 := checked (by decide +kernel)
private theorem p49117x0_1 : Sum (page 49117) 0 32 18676 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49117x1_2 : Sum (page 49117) 32 32 (-15070) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49117x0_2 : Sum (page 49117) 0 64 3606 := join (a:=0) (n:=32) (m:=32) (z:=18676) (w:=(-15070)) p49117x0_1 p49117x1_2
private theorem p49117x2_3 : Sum (page 49117) 64 32 (-19320) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49117x3_4 : Sum (page 49117) 96 10 14052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49117x2_4 : Sum (page 49117) 64 42 (-5268) := join (a:=64) (n:=32) (m:=10) (z:=(-19320)) (w:=14052) p49117x2_3 p49117x3_4
private theorem p49117x0_4 : Sum (page 49117) 0 106 (-1662) := join (a:=0) (n:=64) (m:=42) (z:=3606) (w:=(-5268)) p49117x0_2 p49117x2_4
private theorem r49117 : Mixed 49117 49118 := rect_one (certify (K:=187) (blocks:=106) (s:=541) (t:=(-1662)) (by decide +kernel) s49117x0_1 p49117x0_4 (by decide +kernel))
private theorem g49117 : Mixed 49118 49121 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s49121x0_1 : Sum (candidate 49121) 1 187 527 := checked (by decide +kernel)
private theorem p49121x0_1 : Sum (page 49121) 0 32 18681 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49121x1_2 : Sum (page 49121) 32 32 (-15035) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49121x0_2 : Sum (page 49121) 0 64 3646 := join (a:=0) (n:=32) (m:=32) (z:=18681) (w:=(-15035)) p49121x0_1 p49121x1_2
private theorem p49121x2_3 : Sum (page 49121) 64 32 (-19339) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49121x3_4 : Sum (page 49121) 96 10 14045 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49121x2_4 : Sum (page 49121) 64 42 (-5294) := join (a:=64) (n:=32) (m:=10) (z:=(-19339)) (w:=14045) p49121x2_3 p49121x3_4
private theorem p49121x0_4 : Sum (page 49121) 0 106 (-1648) := join (a:=0) (n:=64) (m:=42) (z:=3646) (w:=(-5294)) p49121x0_2 p49121x2_4
private theorem r49121 : Mixed 49121 49122 := rect_one (certify (K:=187) (blocks:=106) (s:=527) (t:=(-1648)) (by decide +kernel) s49121x0_1 p49121x0_4 (by decide +kernel))
private theorem g49121 : Mixed 49122 49123 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s49123x0_1 : Sum (candidate 49123) 1 187 542 := checked (by decide +kernel)
private theorem p49123x0_1 : Sum (page 49123) 0 32 18701 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49123x1_2 : Sum (page 49123) 32 32 (-15071) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49123x0_2 : Sum (page 49123) 0 64 3630 := join (a:=0) (n:=32) (m:=32) (z:=18701) (w:=(-15071)) p49123x0_1 p49123x1_2
private theorem p49123x2_3 : Sum (page 49123) 64 32 (-19336) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49123x3_4 : Sum (page 49123) 96 10 14043 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49123x2_4 : Sum (page 49123) 64 42 (-5293) := join (a:=64) (n:=32) (m:=10) (z:=(-19336)) (w:=14043) p49123x2_3 p49123x3_4
private theorem p49123x0_4 : Sum (page 49123) 0 106 (-1663) := join (a:=0) (n:=64) (m:=42) (z:=3630) (w:=(-5293)) p49123x0_2 p49123x2_4
private theorem r49123 : Mixed 49123 49124 := rect_one (certify (K:=187) (blocks:=106) (s:=542) (t:=(-1663)) (by decide +kernel) s49123x0_1 p49123x0_4 (by decide +kernel))
private theorem g49123 : Mixed 49124 49139 := from_sparse (skip_interval (n:=15) (w:=0x80610028080e04048089208068080604) (by decide +kernel))
private theorem s49139x0_1 : Sum (candidate 49139) 1 187 552 := checked (by decide +kernel)
private theorem p49139x0_1 : Sum (page 49139) 0 32 18790 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49139x1_2 : Sum (page 49139) 32 32 (-15118) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49139x0_2 : Sum (page 49139) 0 64 3672 := join (a:=0) (n:=32) (m:=32) (z:=18790) (w:=(-15118)) p49139x0_1 p49139x1_2
private theorem p49139x2_3 : Sum (page 49139) 64 32 (-19362) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49139x3_4 : Sum (page 49139) 96 10 14017 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49139x2_4 : Sum (page 49139) 64 42 (-5345) := join (a:=64) (n:=32) (m:=10) (z:=(-19362)) (w:=14017) p49139x2_3 p49139x3_4
private theorem p49139x0_4 : Sum (page 49139) 0 106 (-1673) := join (a:=0) (n:=64) (m:=42) (z:=3672) (w:=(-5345)) p49139x0_2 p49139x2_4
private theorem r49139 : Mixed 49139 49140 := rect_one (certify (K:=187) (blocks:=106) (s:=552) (t:=(-1673)) (by decide +kernel) s49139x0_1 p49139x0_4 (by decide +kernel))
private theorem g49139 : Mixed 49140 49157 := from_sparse (skip_interval (n:=17) (w:=0x4018081a030b8081204188080a08018093a04) (by decide +kernel))
private theorem s49157x0_1 : Sum (candidate 49157) 1 187 564 := checked (by decide +kernel)
private theorem p49157x0_1 : Sum (page 49157) 0 32 18740 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49157x1_2 : Sum (page 49157) 32 32 (-15134) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49157x0_2 : Sum (page 49157) 0 64 3606 := join (a:=0) (n:=32) (m:=32) (z:=18740) (w:=(-15134)) p49157x0_1 p49157x1_2
private theorem p49157x2_3 : Sum (page 49157) 64 32 (-19279) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49157x3_4 : Sum (page 49157) 96 10 13988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49157x2_4 : Sum (page 49157) 64 42 (-5291) := join (a:=64) (n:=32) (m:=10) (z:=(-19279)) (w:=13988) p49157x2_3 p49157x3_4
private theorem p49157x0_4 : Sum (page 49157) 0 106 (-1685) := join (a:=0) (n:=64) (m:=42) (z:=3606) (w:=(-5291)) p49157x0_2 p49157x2_4
private theorem r49157 : Mixed 49157 49158 := rect_one (certify (K:=187) (blocks:=106) (s:=564) (t:=(-1685)) (by decide +kernel) s49157x0_1 p49157x0_4 (by decide +kernel))
private theorem g49157 : Mixed 49158 49169 := from_sparse (skip_interval (n:=11) (w:=0x40a20202811a602018201602) (by decide +kernel))
private theorem s49169x0_1 : Sum (candidate 49169) 1 187 576 := checked (by decide +kernel)
private theorem p49169x0_1 : Sum (page 49169) 0 32 18725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49169x1_2 : Sum (page 49169) 32 32 (-15132) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49169x0_2 : Sum (page 49169) 0 64 3593 := join (a:=0) (n:=32) (m:=32) (z:=18725) (w:=(-15132)) p49169x0_1 p49169x1_2
private theorem p49169x2_3 : Sum (page 49169) 64 32 (-19263) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49169x3_4 : Sum (page 49169) 96 10 13973 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49169x2_4 : Sum (page 49169) 64 42 (-5290) := join (a:=64) (n:=32) (m:=10) (z:=(-19263)) (w:=13973) p49169x2_3 p49169x3_4
private theorem p49169x0_4 : Sum (page 49169) 0 106 (-1697) := join (a:=0) (n:=64) (m:=42) (z:=3593) (w:=(-5290)) p49169x0_2 p49169x2_4
private theorem r49169 : Mixed 49169 49170 := rect_one (certify (K:=187) (blocks:=106) (s:=576) (t:=(-1697)) (by decide +kernel) s49169x0_1 p49169x0_4 (by decide +kernel))
private theorem g49169 : Mixed 49170 49171 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem h0_1 : Mixed 48673 48674 := r48673
private theorem h1_2 : Mixed 48674 48677 := g48673
private theorem h2_3 : Mixed 48677 48678 := r48677
private theorem h1_3 : Mixed 48674 48678 := mixed_join (b:=48677) h1_2 h2_3
private theorem h0_3 : Mixed 48673 48678 := mixed_join (b:=48674) h0_1 h1_3
private theorem h3_4 : Mixed 48678 48679 := g48677
private theorem h4_5 : Mixed 48679 48680 := r48679
private theorem h5_6 : Mixed 48680 48731 := g48679
private theorem h4_6 : Mixed 48679 48731 := mixed_join (b:=48680) h4_5 h5_6
private theorem h3_6 : Mixed 48678 48731 := mixed_join (b:=48679) h3_4 h4_6
private theorem h0_6 : Mixed 48673 48731 := mixed_join (b:=48678) h0_3 h3_6
private theorem h6_7 : Mixed 48731 48732 := r48731
private theorem h7_8 : Mixed 48732 48733 := g48731
private theorem h8_9 : Mixed 48733 48734 := r48733
private theorem h7_9 : Mixed 48732 48734 := mixed_join (b:=48733) h7_8 h8_9
private theorem h6_9 : Mixed 48731 48734 := mixed_join (b:=48732) h6_7 h7_9
private theorem h9_10 : Mixed 48734 48751 := g48733
private theorem h10_11 : Mixed 48751 48752 := r48751
private theorem h11_12 : Mixed 48752 48757 := g48751
private theorem h10_12 : Mixed 48751 48757 := mixed_join (b:=48752) h10_11 h11_12
private theorem h9_12 : Mixed 48734 48757 := mixed_join (b:=48751) h9_10 h10_12
private theorem h6_12 : Mixed 48731 48757 := mixed_join (b:=48734) h6_9 h9_12
private theorem h0_12 : Mixed 48673 48757 := mixed_join (b:=48731) h0_6 h6_12
private theorem h12_13 : Mixed 48757 48758 := r48757
private theorem h13_14 : Mixed 48758 48761 := g48757
private theorem h14_15 : Mixed 48761 48762 := r48761
private theorem h13_15 : Mixed 48758 48762 := mixed_join (b:=48761) h13_14 h14_15
private theorem h12_15 : Mixed 48757 48762 := mixed_join (b:=48758) h12_13 h13_15
private theorem h15_16 : Mixed 48762 48767 := g48761
private theorem h16_17 : Mixed 48767 48768 := r48767
private theorem h17_18 : Mixed 48768 48779 := g48767
private theorem h16_18 : Mixed 48767 48779 := mixed_join (b:=48768) h16_17 h17_18
private theorem h15_18 : Mixed 48762 48779 := mixed_join (b:=48767) h15_16 h16_18
private theorem h12_18 : Mixed 48757 48779 := mixed_join (b:=48762) h12_15 h15_18
private theorem h18_19 : Mixed 48779 48780 := r48779
private theorem h19_20 : Mixed 48780 48781 := g48779
private theorem h20_21 : Mixed 48781 48782 := r48781
private theorem h19_21 : Mixed 48780 48782 := mixed_join (b:=48781) h19_20 h20_21
private theorem h18_21 : Mixed 48779 48782 := mixed_join (b:=48780) h18_19 h19_21
private theorem h21_22 : Mixed 48782 48787 := g48781
private theorem h22_23 : Mixed 48787 48788 := r48787
private theorem h23_24 : Mixed 48788 48799 := g48787
private theorem h22_24 : Mixed 48787 48799 := mixed_join (b:=48788) h22_23 h23_24
private theorem h21_24 : Mixed 48782 48799 := mixed_join (b:=48787) h21_22 h22_24
private theorem h18_24 : Mixed 48779 48799 := mixed_join (b:=48782) h18_21 h21_24
private theorem h12_24 : Mixed 48757 48799 := mixed_join (b:=48779) h12_18 h18_24
private theorem h0_24 : Mixed 48673 48799 := mixed_join (b:=48757) h0_12 h12_24
private theorem h24_25 : Mixed 48799 48800 := r48799
private theorem h25_26 : Mixed 48800 48809 := g48799
private theorem h26_27 : Mixed 48809 48810 := r48809
private theorem h25_27 : Mixed 48800 48810 := mixed_join (b:=48809) h25_26 h26_27
private theorem h24_27 : Mixed 48799 48810 := mixed_join (b:=48800) h24_25 h25_27
private theorem h27_28 : Mixed 48810 48817 := g48809
private theorem h28_29 : Mixed 48817 48818 := r48817
private theorem h29_30 : Mixed 48818 48821 := g48817
private theorem h28_30 : Mixed 48817 48821 := mixed_join (b:=48818) h28_29 h29_30
private theorem h27_30 : Mixed 48810 48821 := mixed_join (b:=48817) h27_28 h28_30
private theorem h24_30 : Mixed 48799 48821 := mixed_join (b:=48810) h24_27 h27_30
private theorem h30_31 : Mixed 48821 48822 := r48821
private theorem h31_32 : Mixed 48822 48823 := g48821
private theorem h32_33 : Mixed 48823 48824 := r48823
private theorem h31_33 : Mixed 48822 48824 := mixed_join (b:=48823) h31_32 h32_33
private theorem h30_33 : Mixed 48821 48824 := mixed_join (b:=48822) h30_31 h31_33
private theorem h33_34 : Mixed 48824 48847 := g48823
private theorem h34_35 : Mixed 48847 48848 := r48847
private theorem h35_36 : Mixed 48848 48857 := g48847
private theorem h34_36 : Mixed 48847 48857 := mixed_join (b:=48848) h34_35 h35_36
private theorem h33_36 : Mixed 48824 48857 := mixed_join (b:=48847) h33_34 h34_36
private theorem h30_36 : Mixed 48821 48857 := mixed_join (b:=48824) h30_33 h33_36
private theorem h24_36 : Mixed 48799 48857 := mixed_join (b:=48821) h24_30 h30_36
private theorem h36_37 : Mixed 48857 48858 := r48857
private theorem h37_38 : Mixed 48858 48859 := g48857
private theorem h38_39 : Mixed 48859 48860 := r48859
private theorem h37_39 : Mixed 48858 48860 := mixed_join (b:=48859) h37_38 h38_39
private theorem h36_39 : Mixed 48857 48860 := mixed_join (b:=48858) h36_37 h37_39
private theorem h39_40 : Mixed 48860 48869 := g48859
private theorem h40_41 : Mixed 48869 48870 := r48869
private theorem h41_42 : Mixed 48870 48871 := g48869
private theorem h40_42 : Mixed 48869 48871 := mixed_join (b:=48870) h40_41 h41_42
private theorem h39_42 : Mixed 48860 48871 := mixed_join (b:=48869) h39_40 h40_42
private theorem h36_42 : Mixed 48857 48871 := mixed_join (b:=48860) h36_39 h39_42
private theorem h42_43 : Mixed 48871 48872 := r48871
private theorem h43_44 : Mixed 48872 48883 := g48871
private theorem h44_45 : Mixed 48883 48884 := r48883
private theorem h43_45 : Mixed 48872 48884 := mixed_join (b:=48883) h43_44 h44_45
private theorem h42_45 : Mixed 48871 48884 := mixed_join (b:=48872) h42_43 h43_45
private theorem h45_46 : Mixed 48884 48889 := g48883
private theorem h46_47 : Mixed 48889 48890 := r48889
private theorem h47_48 : Mixed 48890 48907 := g48889
private theorem h46_48 : Mixed 48889 48907 := mixed_join (b:=48890) h46_47 h47_48
private theorem h45_48 : Mixed 48884 48907 := mixed_join (b:=48889) h45_46 h46_48
private theorem h42_48 : Mixed 48871 48907 := mixed_join (b:=48884) h42_45 h45_48
private theorem h36_48 : Mixed 48857 48907 := mixed_join (b:=48871) h36_42 h42_48
private theorem h24_48 : Mixed 48799 48907 := mixed_join (b:=48857) h24_36 h36_48
private theorem h0_48 : Mixed 48673 48907 := mixed_join (b:=48799) h0_24 h24_48
private theorem h48_49 : Mixed 48907 48908 := r48907
private theorem h49_50 : Mixed 48908 48947 := g48907
private theorem h50_51 : Mixed 48947 48948 := r48947
private theorem h49_51 : Mixed 48908 48948 := mixed_join (b:=48947) h49_50 h50_51
private theorem h48_51 : Mixed 48907 48948 := mixed_join (b:=48908) h48_49 h49_51
private theorem h51_52 : Mixed 48948 48953 := g48947
private theorem h52_53 : Mixed 48953 48954 := r48953
private theorem h53_54 : Mixed 48954 48973 := g48953
private theorem h52_54 : Mixed 48953 48973 := mixed_join (b:=48954) h52_53 h53_54
private theorem h51_54 : Mixed 48948 48973 := mixed_join (b:=48953) h51_52 h52_54
private theorem h48_54 : Mixed 48907 48973 := mixed_join (b:=48948) h48_51 h51_54
private theorem h54_55 : Mixed 48973 48974 := r48973
private theorem h55_56 : Mixed 48974 48989 := g48973
private theorem h56_57 : Mixed 48989 48990 := r48989
private theorem h55_57 : Mixed 48974 48990 := mixed_join (b:=48989) h55_56 h56_57
private theorem h54_57 : Mixed 48973 48990 := mixed_join (b:=48974) h54_55 h55_57
private theorem h57_58 : Mixed 48990 48991 := g48989
private theorem h58_59 : Mixed 48991 48992 := r48991
private theorem h59_60 : Mixed 48992 49003 := g48991
private theorem h58_60 : Mixed 48991 49003 := mixed_join (b:=48992) h58_59 h59_60
private theorem h57_60 : Mixed 48990 49003 := mixed_join (b:=48991) h57_58 h58_60
private theorem h54_60 : Mixed 48973 49003 := mixed_join (b:=48990) h54_57 h57_60
private theorem h48_60 : Mixed 48907 49003 := mixed_join (b:=48973) h48_54 h54_60
private theorem h60_61 : Mixed 49003 49004 := r49003
private theorem h61_62 : Mixed 49004 49009 := g49003
private theorem h62_63 : Mixed 49009 49010 := r49009
private theorem h61_63 : Mixed 49004 49010 := mixed_join (b:=49009) h61_62 h62_63
private theorem h60_63 : Mixed 49003 49010 := mixed_join (b:=49004) h60_61 h61_63
private theorem h63_64 : Mixed 49010 49019 := g49009
private theorem h64_65 : Mixed 49019 49020 := r49019
private theorem h65_66 : Mixed 49020 49031 := g49019
private theorem h64_66 : Mixed 49019 49031 := mixed_join (b:=49020) h64_65 h65_66
private theorem h63_66 : Mixed 49010 49031 := mixed_join (b:=49019) h63_64 h64_66
private theorem h60_66 : Mixed 49003 49031 := mixed_join (b:=49010) h60_63 h63_66
private theorem h66_67 : Mixed 49031 49032 := r49031
private theorem h67_68 : Mixed 49032 49033 := g49031
private theorem h68_69 : Mixed 49033 49034 := r49033
private theorem h67_69 : Mixed 49032 49034 := mixed_join (b:=49033) h67_68 h68_69
private theorem h66_69 : Mixed 49031 49034 := mixed_join (b:=49032) h66_67 h67_69
private theorem h69_70 : Mixed 49034 49037 := g49033
private theorem h70_71 : Mixed 49037 49038 := r49037
private theorem h71_72 : Mixed 49038 49043 := g49037
private theorem h70_72 : Mixed 49037 49043 := mixed_join (b:=49038) h70_71 h71_72
private theorem h69_72 : Mixed 49034 49043 := mixed_join (b:=49037) h69_70 h70_72
private theorem h66_72 : Mixed 49031 49043 := mixed_join (b:=49034) h66_69 h69_72
private theorem h60_72 : Mixed 49003 49043 := mixed_join (b:=49031) h60_66 h66_72
private theorem h48_72 : Mixed 48907 49043 := mixed_join (b:=49003) h48_60 h60_72
private theorem h72_73 : Mixed 49043 49044 := r49043
private theorem h73_74 : Mixed 49044 49057 := g49043
private theorem h74_75 : Mixed 49057 49058 := r49057
private theorem h73_75 : Mixed 49044 49058 := mixed_join (b:=49057) h73_74 h74_75
private theorem h72_75 : Mixed 49043 49058 := mixed_join (b:=49044) h72_73 h73_75
private theorem h75_76 : Mixed 49058 49069 := g49057
private theorem h76_77 : Mixed 49069 49070 := r49069
private theorem h77_78 : Mixed 49070 49081 := g49069
private theorem h76_78 : Mixed 49069 49081 := mixed_join (b:=49070) h76_77 h77_78
private theorem h75_78 : Mixed 49058 49081 := mixed_join (b:=49069) h75_76 h76_78
private theorem h72_78 : Mixed 49043 49081 := mixed_join (b:=49058) h72_75 h75_78
private theorem h78_79 : Mixed 49081 49082 := r49081
private theorem h79_80 : Mixed 49082 49103 := g49081
private theorem h80_81 : Mixed 49103 49104 := r49103
private theorem h79_81 : Mixed 49082 49104 := mixed_join (b:=49103) h79_80 h80_81
private theorem h78_81 : Mixed 49081 49104 := mixed_join (b:=49082) h78_79 h79_81
private theorem h81_82 : Mixed 49104 49109 := g49103
private theorem h82_83 : Mixed 49109 49110 := r49109
private theorem h83_84 : Mixed 49110 49117 := g49109
private theorem h82_84 : Mixed 49109 49117 := mixed_join (b:=49110) h82_83 h83_84
private theorem h81_84 : Mixed 49104 49117 := mixed_join (b:=49109) h81_82 h82_84
private theorem h78_84 : Mixed 49081 49117 := mixed_join (b:=49104) h78_81 h81_84
private theorem h72_84 : Mixed 49043 49117 := mixed_join (b:=49081) h72_78 h78_84
private theorem h84_85 : Mixed 49117 49118 := r49117
private theorem h85_86 : Mixed 49118 49121 := g49117
private theorem h86_87 : Mixed 49121 49122 := r49121
private theorem h85_87 : Mixed 49118 49122 := mixed_join (b:=49121) h85_86 h86_87
private theorem h84_87 : Mixed 49117 49122 := mixed_join (b:=49118) h84_85 h85_87
private theorem h87_88 : Mixed 49122 49123 := g49121
private theorem h88_89 : Mixed 49123 49124 := r49123
private theorem h89_90 : Mixed 49124 49139 := g49123
private theorem h88_90 : Mixed 49123 49139 := mixed_join (b:=49124) h88_89 h89_90
private theorem h87_90 : Mixed 49122 49139 := mixed_join (b:=49123) h87_88 h88_90
private theorem h84_90 : Mixed 49117 49139 := mixed_join (b:=49122) h84_87 h87_90
private theorem h90_91 : Mixed 49139 49140 := r49139
private theorem h91_92 : Mixed 49140 49157 := g49139
private theorem h92_93 : Mixed 49157 49158 := r49157
private theorem h91_93 : Mixed 49140 49158 := mixed_join (b:=49157) h91_92 h92_93
private theorem h90_93 : Mixed 49139 49158 := mixed_join (b:=49140) h90_91 h91_93
private theorem h93_94 : Mixed 49158 49169 := g49157
private theorem h94_95 : Mixed 49169 49170 := r49169
private theorem h95_96 : Mixed 49170 49171 := g49169
private theorem h94_96 : Mixed 49169 49171 := mixed_join (b:=49170) h94_95 h95_96
private theorem h93_96 : Mixed 49158 49171 := mixed_join (b:=49169) h93_94 h94_96
private theorem h90_96 : Mixed 49139 49171 := mixed_join (b:=49158) h90_93 h93_96
private theorem h84_96 : Mixed 49117 49171 := mixed_join (b:=49139) h84_90 h90_96
private theorem h72_96 : Mixed 49043 49171 := mixed_join (b:=49117) h72_84 h84_96
private theorem h48_96 : Mixed 48907 49171 := mixed_join (b:=49043) h48_72 h72_96
private theorem h0_96 : Mixed 48673 49171 := mixed_join (b:=48907) h0_48 h48_96
public theorem rows : Mixed 48673 49171 := h0_96
end ButheNumeric.Rect.RectGroup106
