module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup205
private theorem s101611x0_1 : Sum (candidate 101611) 1 129 (-523) := checked (by decide +kernel)
private theorem p101611x0_1 : Sum (page 101611) 0 32 9062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101611x1_2 : Sum (page 101611) 32 32 (-7254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101611x2_3 : Sum (page 101611) 64 10 (-1026) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101611x1_3 : Sum (page 101611) 32 42 (-8280) := join (a:=32) (n:=32) (m:=10) (z:=(-7254)) (w:=(-1026)) p101611x1_2 p101611x2_3
private theorem p101611x0_3 : Sum (page 101611) 0 74 782 := join (a:=0) (n:=32) (m:=42) (z:=9062) (w:=(-8280)) p101611x0_1 p101611x1_3
private theorem r101611 : Mixed 101611 101612 := rect_one (certify (K:=129) (blocks:=74) (s:=(-523)) (t:=782) (by decide +kernel) s101611x0_1 p101611x0_3 (by decide +kernel))
private theorem g101611 : Mixed 101612 101627 := from_sparse (skip_interval (n:=15) (w:=0x806084b8081a040480a6610028080604) (by decide +kernel))
private theorem s101627x0_1 : Sum (candidate 101627) 1 129 (-487) := checked (by decide +kernel)
private theorem p101627x0_1 : Sum (page 101627) 0 32 9075 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101627x1_2 : Sum (page 101627) 32 32 (-7296) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101627x2_3 : Sum (page 101627) 64 10 (-1033) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101627x1_3 : Sum (page 101627) 32 42 (-8329) := join (a:=32) (n:=32) (m:=10) (z:=(-7296)) (w:=(-1033)) p101627x1_2 p101627x2_3
private theorem p101627x0_3 : Sum (page 101627) 0 74 746 := join (a:=0) (n:=32) (m:=42) (z:=9075) (w:=(-8329)) p101627x0_1 p101627x1_3
private theorem r101627 : Mixed 101627 101628 := rect_one (certify (K:=129) (blocks:=74) (s:=(-487)) (t:=746) (by decide +kernel) s101627x0_1 p101627x0_3 (by decide +kernel))
private theorem g101627 : Mixed 101628 101641 := from_sparse (skip_interval (n:=13) (w:=0x8128081204028080f00018081604) (by decide +kernel))
private theorem s101641x0_1 : Sum (candidate 101641) 1 129 (-481) := checked (by decide +kernel)
private theorem p101641x0_1 : Sum (page 101641) 0 32 9084 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101641x1_2 : Sum (page 101641) 32 32 (-7304) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101641x2_3 : Sum (page 101641) 64 10 (-1040) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101641x1_3 : Sum (page 101641) 32 42 (-8344) := join (a:=32) (n:=32) (m:=10) (z:=(-7304)) (w:=(-1040)) p101641x1_2 p101641x2_3
private theorem p101641x0_3 : Sum (page 101641) 0 74 740 := join (a:=0) (n:=32) (m:=42) (z:=9084) (w:=(-8344)) p101641x0_1 p101641x1_3
private theorem r101641 : Mixed 101641 101642 := rect_one (certify (K:=129) (blocks:=74) (s:=(-481)) (t:=740) (by decide +kernel) s101641x0_1 p101641x0_3 (by decide +kernel))
private theorem g101641 : Mixed 101642 101653 := from_sparse (skip_interval (n:=11) (w:=0x101602018400e02028100602) (by decide +kernel))
private theorem s101653x0_1 : Sum (candidate 101653) 1 129 (-478) := checked (by decide +kernel)
private theorem p101653x0_1 : Sum (page 101653) 0 32 9081 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101653x1_2 : Sum (page 101653) 32 32 (-7305) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101653x2_3 : Sum (page 101653) 64 10 (-1039) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101653x1_3 : Sum (page 101653) 32 42 (-8344) := join (a:=32) (n:=32) (m:=10) (z:=(-7305)) (w:=(-1039)) p101653x1_2 p101653x2_3
private theorem p101653x0_3 : Sum (page 101653) 0 74 737 := join (a:=0) (n:=32) (m:=42) (z:=9081) (w:=(-8344)) p101653x0_1 p101653x1_3
private theorem r101653 : Mixed 101653 101654 := rect_one (certify (K:=129) (blocks:=74) (s:=(-478)) (t:=737) (by decide +kernel) s101653x0_1 p101653x0_3 (by decide +kernel))
private theorem g101653 : Mixed 101654 101663 := from_sparse (skip_interval (n:=9) (w:=0x2018122a021d820a202) (by decide +kernel))
private theorem s101663x0_1 : Sum (candidate 101663) 1 129 (-482) := checked (by decide +kernel)
private theorem p101663x0_1 : Sum (page 101663) 0 32 9085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101663x1_2 : Sum (page 101663) 32 32 (-7307) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101663x2_3 : Sum (page 101663) 64 10 (-1037) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101663x1_3 : Sum (page 101663) 32 42 (-8344) := join (a:=32) (n:=32) (m:=10) (z:=(-7307)) (w:=(-1037)) p101663x1_2 p101663x2_3
private theorem p101663x0_3 : Sum (page 101663) 0 74 741 := join (a:=0) (n:=32) (m:=42) (z:=9085) (w:=(-8344)) p101663x0_1 p101663x1_3
private theorem r101663 : Mixed 101663 101664 := rect_one (certify (K:=129) (blocks:=74) (s:=(-482)) (t:=741) (by decide +kernel) s101663x0_1 p101663x0_3 (by decide +kernel))
private theorem g101663 : Mixed 101664 101681 := from_sparse (skip_interval (n:=17) (w:=0x100180822040c8081208928082604018080a20) (by decide +kernel))
private theorem s101681x0_1 : Sum (candidate 101681) 1 129 (-440) := checked (by decide +kernel)
private theorem p101681x0_1 : Sum (page 101681) 0 32 9015 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101681x1_2 : Sum (page 101681) 32 32 (-7270) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101681x2_3 : Sum (page 101681) 64 10 (-1046) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101681x1_3 : Sum (page 101681) 32 42 (-8316) := join (a:=32) (n:=32) (m:=10) (z:=(-7270)) (w:=(-1046)) p101681x1_2 p101681x2_3
private theorem p101681x0_3 : Sum (page 101681) 0 74 699 := join (a:=0) (n:=32) (m:=42) (z:=9015) (w:=(-8316)) p101681x0_1 p101681x1_3
private theorem r101681 : Mixed 101681 101682 := rect_one (certify (K:=129) (blocks:=74) (s:=(-440)) (t:=699) (by decide +kernel) s101681x0_1 p101681x0_3 (by decide +kernel))
private theorem g101681 : Mixed 101682 101693 := from_sparse (skip_interval (n:=11) (w:=0x101202038207a02018102e02) (by decide +kernel))
private theorem s101693x0_1 : Sum (candidate 101693) 1 129 (-447) := checked (by decide +kernel)
private theorem p101693x0_1 : Sum (page 101693) 0 32 9034 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101693x1_2 : Sum (page 101693) 32 32 (-7274) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101693x2_3 : Sum (page 101693) 64 10 (-1054) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101693x1_3 : Sum (page 101693) 32 42 (-8328) := join (a:=32) (n:=32) (m:=10) (z:=(-7274)) (w:=(-1054)) p101693x1_2 p101693x2_3
private theorem p101693x0_3 : Sum (page 101693) 0 74 706 := join (a:=0) (n:=32) (m:=42) (z:=9034) (w:=(-8328)) p101693x0_1 p101693x1_3
private theorem r101693 : Mixed 101693 101694 := rect_one (certify (K:=129) (blocks:=74) (s:=(-447)) (t:=706) (by decide +kernel) s101693x0_1 p101693x0_3 (by decide +kernel))
private theorem g101693 : Mixed 101694 101701 := from_sparse (skip_interval (n:=7) (w:=0x101a02019000a02) (by decide +kernel))
private theorem s101701x0_1 : Sum (candidate 101701) 1 129 (-460) := checked (by decide +kernel)
private theorem p101701x0_1 : Sum (page 101701) 0 32 9034 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101701x1_2 : Sum (page 101701) 32 32 (-7266) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101701x2_3 : Sum (page 101701) 64 10 (-1049) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101701x1_3 : Sum (page 101701) 32 42 (-8315) := join (a:=32) (n:=32) (m:=10) (z:=(-7266)) (w:=(-1049)) p101701x1_2 p101701x2_3
private theorem p101701x0_3 : Sum (page 101701) 0 74 719 := join (a:=0) (n:=32) (m:=42) (z:=9034) (w:=(-8315)) p101701x0_1 p101701x1_3
private theorem r101701 : Mixed 101701 101702 := rect_one (certify (K:=129) (blocks:=74) (s:=(-460)) (t:=719) (by decide +kernel) s101701x0_1 p101701x0_3 (by decide +kernel))
private theorem g101701 : Mixed 101702 101719 := from_sparse (skip_interval (n:=17) (w:=0x20381006021284022020d8102602028200602) (by decide +kernel))
private theorem s101719x0_1 : Sum (candidate 101719) 1 129 (-446) := checked (by decide +kernel)
private theorem p101719x0_1 : Sum (page 101719) 0 32 9014 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101719x1_2 : Sum (page 101719) 32 32 (-7285) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101719x2_3 : Sum (page 101719) 64 10 (-1024) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101719x1_3 : Sum (page 101719) 32 42 (-8309) := join (a:=32) (n:=32) (m:=10) (z:=(-7285)) (w:=(-1024)) p101719x1_2 p101719x2_3
private theorem p101719x0_3 : Sum (page 101719) 0 74 705 := join (a:=0) (n:=32) (m:=42) (z:=9014) (w:=(-8309)) p101719x0_1 p101719x1_3
private theorem r101719 : Mixed 101719 101720 := rect_one (certify (K:=129) (blocks:=74) (s:=(-446)) (t:=705) (by decide +kernel) s101719x0_1 p101719x0_3 (by decide +kernel))
private theorem g101719 : Mixed 101720 101723 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s101723x0_1 : Sum (candidate 101723) 1 129 (-453) := checked (by decide +kernel)
private theorem p101723x0_1 : Sum (page 101723) 0 32 9012 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101723x1_2 : Sum (page 101723) 32 32 (-7278) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101723x2_3 : Sum (page 101723) 64 10 (-1022) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101723x1_3 : Sum (page 101723) 32 42 (-8300) := join (a:=32) (n:=32) (m:=10) (z:=(-7278)) (w:=(-1022)) p101723x1_2 p101723x2_3
private theorem p101723x0_3 : Sum (page 101723) 0 74 712 := join (a:=0) (n:=32) (m:=42) (z:=9012) (w:=(-8300)) p101723x0_1 p101723x1_3
private theorem r101723 : Mixed 101723 101724 := rect_one (certify (K:=129) (blocks:=74) (s:=(-453)) (t:=712) (by decide +kernel) s101723x0_1 p101723x0_3 (by decide +kernel))
private theorem g101723 : Mixed 101724 101737 := from_sparse (skip_interval (n:=13) (w:=0x8028080604038082e20048083204) (by decide +kernel))
private theorem s101737x0_1 : Sum (candidate 101737) 1 129 (-456) := checked (by decide +kernel)
private theorem p101737x0_1 : Sum (page 101737) 0 32 9022 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101737x1_2 : Sum (page 101737) 32 32 (-7289) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101737x2_3 : Sum (page 101737) 64 10 (-1018) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101737x1_3 : Sum (page 101737) 32 42 (-8307) := join (a:=32) (n:=32) (m:=10) (z:=(-7289)) (w:=(-1018)) p101737x1_2 p101737x2_3
private theorem p101737x0_3 : Sum (page 101737) 0 74 715 := join (a:=0) (n:=32) (m:=42) (z:=9022) (w:=(-8307)) p101737x0_1 p101737x1_3
private theorem r101737 : Mixed 101737 101738 := rect_one (certify (K:=129) (blocks:=74) (s:=(-456)) (t:=715) (by decide +kernel) s101737x0_1 p101737x0_3 (by decide +kernel))
private theorem g101737 : Mixed 101738 101741 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s101741x0_1 : Sum (candidate 101741) 1 129 (-445) := checked (by decide +kernel)
private theorem p101741x0_1 : Sum (page 101741) 0 32 9026 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101741x1_2 : Sum (page 101741) 32 32 (-7310) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101741x2_3 : Sum (page 101741) 64 10 (-1012) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101741x1_3 : Sum (page 101741) 32 42 (-8322) := join (a:=32) (n:=32) (m:=10) (z:=(-7310)) (w:=(-1012)) p101741x1_2 p101741x2_3
private theorem p101741x0_3 : Sum (page 101741) 0 74 704 := join (a:=0) (n:=32) (m:=42) (z:=9026) (w:=(-8322)) p101741x0_1 p101741x1_3
private theorem r101741 : Mixed 101741 101742 := rect_one (certify (K:=129) (blocks:=74) (s:=(-445)) (t:=704) (by decide +kernel) s101741x0_1 p101741x0_3 (by decide +kernel))
private theorem g101741 : Mixed 101742 101747 := from_sparse (skip_interval (n:=5) (w:=0x2048408e02) (by decide +kernel))
private theorem s101747x0_1 : Sum (candidate 101747) 1 129 (-463) := checked (by decide +kernel)
private theorem p101747x0_1 : Sum (page 101747) 0 32 9021 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101747x1_2 : Sum (page 101747) 32 32 (-7294) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101747x2_3 : Sum (page 101747) 64 10 (-1005) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101747x1_3 : Sum (page 101747) 32 42 (-8299) := join (a:=32) (n:=32) (m:=10) (z:=(-7294)) (w:=(-1005)) p101747x1_2 p101747x2_3
private theorem p101747x0_3 : Sum (page 101747) 0 74 722 := join (a:=0) (n:=32) (m:=42) (z:=9021) (w:=(-8299)) p101747x0_1 p101747x1_3
private theorem r101747 : Mixed 101747 101748 := rect_one (certify (K:=129) (blocks:=74) (s:=(-463)) (t:=722) (by decide +kernel) s101747x0_1 p101747x0_3 (by decide +kernel))
private theorem g101747 : Mixed 101748 101749 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s101749x0_1 : Sum (candidate 101749) 1 129 (-461) := checked (by decide +kernel)
private theorem p101749x0_1 : Sum (page 101749) 0 32 9012 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101749x1_2 : Sum (page 101749) 32 32 (-7289) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101749x2_3 : Sum (page 101749) 64 10 (-1003) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101749x1_3 : Sum (page 101749) 32 42 (-8292) := join (a:=32) (n:=32) (m:=10) (z:=(-7289)) (w:=(-1003)) p101749x1_2 p101749x2_3
private theorem p101749x0_3 : Sum (page 101749) 0 74 720 := join (a:=0) (n:=32) (m:=42) (z:=9012) (w:=(-8292)) p101749x0_1 p101749x1_3
private theorem r101749 : Mixed 101749 101750 := rect_one (certify (K:=129) (blocks:=74) (s:=(-461)) (t:=720) (by decide +kernel) s101749x0_1 p101749x0_3 (by decide +kernel))
private theorem g101749 : Mixed 101750 101771 := from_sparse (skip_interval (n:=21) (w:=0x2018212a020281036023ca000e02018100a02308200602) (by decide +kernel))
private theorem s101771x0_1 : Sum (candidate 101771) 1 129 (-468) := checked (by decide +kernel)
private theorem p101771x0_1 : Sum (page 101771) 0 32 9016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101771x1_2 : Sum (page 101771) 32 32 (-7258) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101771x2_3 : Sum (page 101771) 64 10 (-1031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101771x1_3 : Sum (page 101771) 32 42 (-8289) := join (a:=32) (n:=32) (m:=10) (z:=(-7258)) (w:=(-1031)) p101771x1_2 p101771x2_3
private theorem p101771x0_3 : Sum (page 101771) 0 74 727 := join (a:=0) (n:=32) (m:=42) (z:=9016) (w:=(-8289)) p101771x0_1 p101771x1_3
private theorem r101771 : Mixed 101771 101772 := rect_one (certify (K:=129) (blocks:=74) (s:=(-468)) (t:=727) (by decide +kernel) s101771x0_1 p101771x0_3 (by decide +kernel))
private theorem g101771 : Mixed 101772 101789 := from_sparse (skip_interval (n:=17) (w:=0x4018080a08058081204088081a10018086204) (by decide +kernel))
private theorem s101789x0_1 : Sum (candidate 101789) 1 129 (-461) := checked (by decide +kernel)
private theorem p101789x0_1 : Sum (page 101789) 0 32 9006 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101789x1_2 : Sum (page 101789) 32 32 (-7255) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101789x2_3 : Sum (page 101789) 64 10 (-1031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101789x1_3 : Sum (page 101789) 32 42 (-8286) := join (a:=32) (n:=32) (m:=10) (z:=(-7255)) (w:=(-1031)) p101789x1_2 p101789x2_3
private theorem p101789x0_3 : Sum (page 101789) 0 74 720 := join (a:=0) (n:=32) (m:=42) (z:=9006) (w:=(-8286)) p101789x0_1 p101789x1_3
private theorem r101789 : Mixed 101789 101790 := rect_one (certify (K:=129) (blocks:=74) (s:=(-461)) (t:=720) (by decide +kernel) s101789x0_1 p101789x0_3 (by decide +kernel))
private theorem g101789 : Mixed 101790 101797 := from_sparse (skip_interval (n:=7) (w:=0x100a02018811202) (by decide +kernel))
private theorem s101797x0_1 : Sum (candidate 101797) 1 129 (-486) := checked (by decide +kernel)
private theorem p101797x0_1 : Sum (page 101797) 0 32 9018 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101797x1_2 : Sum (page 101797) 32 32 (-7230) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101797x2_3 : Sum (page 101797) 64 10 (-1043) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101797x1_3 : Sum (page 101797) 32 42 (-8273) := join (a:=32) (n:=32) (m:=10) (z:=(-7230)) (w:=(-1043)) p101797x1_2 p101797x2_3
private theorem p101797x0_3 : Sum (page 101797) 0 74 745 := join (a:=0) (n:=32) (m:=42) (z:=9018) (w:=(-8273)) p101797x0_1 p101797x1_3
private theorem r101797 : Mixed 101797 101798 := rect_one (certify (K:=129) (blocks:=74) (s:=(-486)) (t:=745) (by decide +kernel) s101797x0_1 p101797x0_3 (by decide +kernel))
private theorem g101797 : Mixed 101798 101807 := from_sparse (skip_interval (n:=9) (w:=0x2018101a02038201202) (by decide +kernel))
private theorem s101807x0_1 : Sum (candidate 101807) 1 129 (-494) := checked (by decide +kernel)
private theorem p101807x0_1 : Sum (page 101807) 0 32 9028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101807x1_2 : Sum (page 101807) 32 32 (-7231) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101807x2_3 : Sum (page 101807) 64 10 (-1044) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101807x1_3 : Sum (page 101807) 32 42 (-8275) := join (a:=32) (n:=32) (m:=10) (z:=(-7231)) (w:=(-1044)) p101807x1_2 p101807x2_3
private theorem p101807x0_3 : Sum (page 101807) 0 74 753 := join (a:=0) (n:=32) (m:=42) (z:=9028) (w:=(-8275)) p101807x0_1 p101807x1_3
private theorem r101807 : Mixed 101807 101808 := rect_one (certify (K:=129) (blocks:=74) (s:=(-494)) (t:=753) (by decide +kernel) s101807x0_1 p101807x0_3 (by decide +kernel))
private theorem g101807 : Mixed 101808 101833 := from_sparse (skip_interval (n:=25) (w:=0x82780806040580832400180826040e809e608028082204018087a10) (by decide +kernel))
private theorem s101833x0_1 : Sum (candidate 101833) 1 129 (-523) := checked (by decide +kernel)
private theorem p101833x0_1 : Sum (page 101833) 0 32 9066 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101833x1_2 : Sum (page 101833) 32 32 (-7255) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101833x2_3 : Sum (page 101833) 64 10 (-1029) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101833x1_3 : Sum (page 101833) 32 42 (-8284) := join (a:=32) (n:=32) (m:=10) (z:=(-7255)) (w:=(-1029)) p101833x1_2 p101833x2_3
private theorem p101833x0_3 : Sum (page 101833) 0 74 782 := join (a:=0) (n:=32) (m:=42) (z:=9066) (w:=(-8284)) p101833x0_1 p101833x1_3
private theorem r101833 : Mixed 101833 101834 := rect_one (certify (K:=129) (blocks:=74) (s:=(-523)) (t:=782) (by decide +kernel) s101833x0_1 p101833x0_3 (by decide +kernel))
private theorem g101833 : Mixed 101834 101837 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s101837x0_1 : Sum (candidate 101837) 1 129 (-505) := checked (by decide +kernel)
private theorem p101837x0_1 : Sum (page 101837) 0 32 9063 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101837x1_2 : Sum (page 101837) 32 32 (-7275) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101837x2_3 : Sum (page 101837) 64 10 (-1024) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101837x1_3 : Sum (page 101837) 32 42 (-8299) := join (a:=32) (n:=32) (m:=10) (z:=(-7275)) (w:=(-1024)) p101837x1_2 p101837x2_3
private theorem p101837x0_3 : Sum (page 101837) 0 74 764 := join (a:=0) (n:=32) (m:=42) (z:=9063) (w:=(-8299)) p101837x0_1 p101837x1_3
private theorem r101837 : Mixed 101837 101838 := rect_one (certify (K:=129) (blocks:=74) (s:=(-505)) (t:=764) (by decide +kernel) s101837x0_1 p101837x0_3 (by decide +kernel))
private theorem g101837 : Mixed 101838 101839 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s101839x0_1 : Sum (candidate 101839) 1 129 (-501) := checked (by decide +kernel)
private theorem p101839x0_1 : Sum (page 101839) 0 32 9083 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101839x1_2 : Sum (page 101839) 32 32 (-7298) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101839x2_3 : Sum (page 101839) 64 10 (-1025) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101839x1_3 : Sum (page 101839) 32 42 (-8323) := join (a:=32) (n:=32) (m:=10) (z:=(-7298)) (w:=(-1025)) p101839x1_2 p101839x2_3
private theorem p101839x0_3 : Sum (page 101839) 0 74 760 := join (a:=0) (n:=32) (m:=42) (z:=9083) (w:=(-8323)) p101839x0_1 p101839x1_3
private theorem r101839 : Mixed 101839 101840 := rect_one (certify (K:=129) (blocks:=74) (s:=(-501)) (t:=760) (by decide +kernel) s101839x0_1 p101839x0_3 (by decide +kernel))
private theorem g101839 : Mixed 101840 101863 := from_sparse (skip_interval (n:=23) (w:=0x84a04018080e20028081204598081608018080a04038080610) (by decide +kernel))
private theorem s101863x0_1 : Sum (candidate 101863) 1 129 (-439) := checked (by decide +kernel)
private theorem p101863x0_1 : Sum (page 101863) 0 32 9045 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101863x1_2 : Sum (page 101863) 32 32 (-7335) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101863x2_3 : Sum (page 101863) 64 10 (-1012) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101863x1_3 : Sum (page 101863) 32 42 (-8347) := join (a:=32) (n:=32) (m:=10) (z:=(-7335)) (w:=(-1012)) p101863x1_2 p101863x2_3
private theorem p101863x0_3 : Sum (page 101863) 0 74 698 := join (a:=0) (n:=32) (m:=42) (z:=9045) (w:=(-8347)) p101863x0_1 p101863x1_3
private theorem r101863 : Mixed 101863 101864 := rect_one (certify (K:=129) (blocks:=74) (s:=(-439)) (t:=698) (by decide +kernel) s101863x0_1 p101863x0_3 (by decide +kernel))
private theorem g101863 : Mixed 101864 101869 := from_sparse (skip_interval (n:=5) (w:=0x40b8080608) (by decide +kernel))
private theorem s101869x0_1 : Sum (candidate 101869) 1 129 (-442) := checked (by decide +kernel)
private theorem p101869x0_1 : Sum (page 101869) 0 32 9036 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101869x1_2 : Sum (page 101869) 32 32 (-7315) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101869x2_3 : Sum (page 101869) 64 10 (-1020) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101869x1_3 : Sum (page 101869) 32 42 (-8335) := join (a:=32) (n:=32) (m:=10) (z:=(-7315)) (w:=(-1020)) p101869x1_2 p101869x2_3
private theorem p101869x0_3 : Sum (page 101869) 0 74 701 := join (a:=0) (n:=32) (m:=42) (z:=9036) (w:=(-8335)) p101869x0_1 p101869x1_3
private theorem r101869 : Mixed 101869 101870 := rect_one (certify (K:=129) (blocks:=74) (s:=(-442)) (t:=701) (by decide +kernel) s101869x0_1 p101869x0_3 (by decide +kernel))
private theorem g101869 : Mixed 101870 101873 := from_sparse (skip_interval (n:=3) (w:=0x403602) (by decide +kernel))
private theorem s101873x0_1 : Sum (candidate 101873) 1 129 (-445) := checked (by decide +kernel)
private theorem p101873x0_1 : Sum (page 101873) 0 32 9039 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101873x1_2 : Sum (page 101873) 32 32 (-7312) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101873x2_3 : Sum (page 101873) 64 10 (-1023) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101873x1_3 : Sum (page 101873) 32 42 (-8335) := join (a:=32) (n:=32) (m:=10) (z:=(-7312)) (w:=(-1023)) p101873x1_2 p101873x2_3
private theorem p101873x0_3 : Sum (page 101873) 0 74 704 := join (a:=0) (n:=32) (m:=42) (z:=9039) (w:=(-8335)) p101873x0_1 p101873x1_3
private theorem r101873 : Mixed 101873 101874 := rect_one (certify (K:=129) (blocks:=74) (s:=(-445)) (t:=704) (by decide +kernel) s101873x0_1 p101873x0_3 (by decide +kernel))
private theorem g101873 : Mixed 101874 101879 := from_sparse (skip_interval (n:=5) (w:=0x2018114602) (by decide +kernel))
private theorem s101879x0_1 : Sum (candidate 101879) 1 129 (-449) := checked (by decide +kernel)
private theorem p101879x0_1 : Sum (page 101879) 0 32 9022 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101879x1_2 : Sum (page 101879) 32 32 (-7283) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101879x2_3 : Sum (page 101879) 64 10 (-1031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101879x1_3 : Sum (page 101879) 32 42 (-8314) := join (a:=32) (n:=32) (m:=10) (z:=(-7283)) (w:=(-1031)) p101879x1_2 p101879x2_3
private theorem p101879x0_3 : Sum (page 101879) 0 74 708 := join (a:=0) (n:=32) (m:=42) (z:=9022) (w:=(-8314)) p101879x0_1 p101879x1_3
private theorem r101879 : Mixed 101879 101880 := rect_one (certify (K:=129) (blocks:=74) (s:=(-449)) (t:=708) (by decide +kernel) s101879x0_1 p101879x0_3 (by decide +kernel))
private theorem g101879 : Mixed 101880 101891 := from_sparse (skip_interval (n:=11) (w:=0x812c7458080a04018081a08) (by decide +kernel))
private theorem s101891x0_1 : Sum (candidate 101891) 1 129 (-407) := checked (by decide +kernel)
private theorem p101891x0_1 : Sum (page 101891) 0 32 8986 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101891x1_2 : Sum (page 101891) 32 32 (-7275) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101891x2_3 : Sum (page 101891) 64 10 (-1045) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101891x1_3 : Sum (page 101891) 32 42 (-8320) := join (a:=32) (n:=32) (m:=10) (z:=(-7275)) (w:=(-1045)) p101891x1_2 p101891x2_3
private theorem p101891x0_3 : Sum (page 101891) 0 74 666 := join (a:=0) (n:=32) (m:=42) (z:=8986) (w:=(-8320)) p101891x0_1 p101891x1_3
private theorem r101891 : Mixed 101891 101892 := rect_one (certify (K:=129) (blocks:=74) (s:=(-407)) (t:=666) (by decide +kernel) s101891x0_1 p101891x0_3 (by decide +kernel))
private theorem g101891 : Mixed 101892 101917 := from_sparse (skip_interval (n:=25) (w:=0x40280806086f808ca04048080a105a8080604038082608018081604) (by decide +kernel))
private theorem s101917x0_1 : Sum (candidate 101917) 1 129 (-417) := checked (by decide +kernel)
private theorem p101917x0_1 : Sum (page 101917) 0 32 9012 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101917x1_2 : Sum (page 101917) 32 32 (-7273) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101917x2_3 : Sum (page 101917) 64 10 (-1063) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101917x1_3 : Sum (page 101917) 32 42 (-8336) := join (a:=32) (n:=32) (m:=10) (z:=(-7273)) (w:=(-1063)) p101917x1_2 p101917x2_3
private theorem p101917x0_3 : Sum (page 101917) 0 74 676 := join (a:=0) (n:=32) (m:=42) (z:=9012) (w:=(-8336)) p101917x0_1 p101917x1_3
private theorem r101917 : Mixed 101917 101918 := rect_one (certify (K:=129) (blocks:=74) (s:=(-417)) (t:=676) (by decide +kernel) s101917x0_1 p101917x0_3 (by decide +kernel))
private theorem g101917 : Mixed 101918 101921 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s101921x0_1 : Sum (candidate 101921) 1 129 (-400) := checked (by decide +kernel)
private theorem p101921x0_1 : Sum (page 101921) 0 32 9005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101921x1_2 : Sum (page 101921) 32 32 (-7286) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101921x2_3 : Sum (page 101921) 64 10 (-1060) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101921x1_3 : Sum (page 101921) 32 42 (-8346) := join (a:=32) (n:=32) (m:=10) (z:=(-7286)) (w:=(-1060)) p101921x1_2 p101921x2_3
private theorem p101921x0_3 : Sum (page 101921) 0 74 659 := join (a:=0) (n:=32) (m:=42) (z:=9005) (w:=(-8346)) p101921x0_1 p101921x1_3
private theorem r101921 : Mixed 101921 101922 := rect_one (certify (K:=129) (blocks:=74) (s:=(-400)) (t:=659) (by decide +kernel) s101921x0_1 p101921x0_3 (by decide +kernel))
private theorem g101921 : Mixed 101922 101929 := from_sparse (skip_interval (n:=7) (w:=0x200e020d811c602) (by decide +kernel))
private theorem s101929x0_1 : Sum (candidate 101929) 1 129 (-408) := checked (by decide +kernel)
private theorem p101929x0_1 : Sum (page 101929) 0 32 9028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101929x1_2 : Sum (page 101929) 32 32 (-7311) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101929x2_3 : Sum (page 101929) 64 10 (-1050) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101929x1_3 : Sum (page 101929) 32 42 (-8361) := join (a:=32) (n:=32) (m:=10) (z:=(-7311)) (w:=(-1050)) p101929x1_2 p101929x2_3
private theorem p101929x0_3 : Sum (page 101929) 0 74 667 := join (a:=0) (n:=32) (m:=42) (z:=9028) (w:=(-8361)) p101929x0_1 p101929x1_3
private theorem r101929 : Mixed 101929 101930 := rect_one (certify (K:=129) (blocks:=74) (s:=(-408)) (t:=667) (by decide +kernel) s101929x0_1 p101929x0_3 (by decide +kernel))
private theorem g101929 : Mixed 101930 101939 := from_sparse (skip_interval (n:=9) (w:=0x2018400a02068100602) (by decide +kernel))
private theorem s101939x0_1 : Sum (candidate 101939) 1 129 (-382) := checked (by decide +kernel)
private theorem p101939x0_1 : Sum (page 101939) 0 32 9021 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101939x1_2 : Sum (page 101939) 32 32 (-7325) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101939x2_3 : Sum (page 101939) 64 10 (-1055) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101939x1_3 : Sum (page 101939) 32 42 (-8380) := join (a:=32) (n:=32) (m:=10) (z:=(-7325)) (w:=(-1055)) p101939x1_2 p101939x2_3
private theorem p101939x0_3 : Sum (page 101939) 0 74 641 := join (a:=0) (n:=32) (m:=42) (z:=9021) (w:=(-8380)) p101939x0_1 p101939x1_3
private theorem r101939 : Mixed 101939 101940 := rect_one (certify (K:=129) (blocks:=74) (s:=(-382)) (t:=641) (by decide +kernel) s101939x0_1 p101939x0_3 (by decide +kernel))
private theorem g101939 : Mixed 101940 101957 := from_sparse (skip_interval (n:=17) (w:=0x4018085640868080604308080a08048080e04) (by decide +kernel))
private theorem s101957x0_1 : Sum (candidate 101957) 1 129 (-421) := checked (by decide +kernel)
private theorem p101957x0_1 : Sum (page 101957) 0 32 9072 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101957x1_2 : Sum (page 101957) 32 32 (-7348) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101957x2_3 : Sum (page 101957) 64 10 (-1044) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101957x1_3 : Sum (page 101957) 32 42 (-8392) := join (a:=32) (n:=32) (m:=10) (z:=(-7348)) (w:=(-1044)) p101957x1_2 p101957x2_3
private theorem p101957x0_3 : Sum (page 101957) 0 74 680 := join (a:=0) (n:=32) (m:=42) (z:=9072) (w:=(-8392)) p101957x0_1 p101957x1_3
private theorem r101957 : Mixed 101957 101958 := rect_one (certify (K:=129) (blocks:=74) (s:=(-421)) (t:=680) (by decide +kernel) s101957x0_1 p101957x0_3 (by decide +kernel))
private theorem g101957 : Mixed 101958 101963 := from_sparse (skip_interval (n:=5) (w:=0x2048201602) (by decide +kernel))
private theorem s101963x0_1 : Sum (candidate 101963) 1 129 (-408) := checked (by decide +kernel)
private theorem p101963x0_1 : Sum (page 101963) 0 32 9051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101963x1_2 : Sum (page 101963) 32 32 (-7346) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101963x2_3 : Sum (page 101963) 64 10 (-1038) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101963x1_3 : Sum (page 101963) 32 42 (-8384) := join (a:=32) (n:=32) (m:=10) (z:=(-7346)) (w:=(-1038)) p101963x1_2 p101963x2_3
private theorem p101963x0_3 : Sum (page 101963) 0 74 667 := join (a:=0) (n:=32) (m:=42) (z:=9051) (w:=(-8384)) p101963x0_1 p101963x1_3
private theorem r101963 : Mixed 101963 101964 := rect_one (certify (K:=129) (blocks:=74) (s:=(-408)) (t:=667) (by decide +kernel) s101963x0_1 p101963x0_3 (by decide +kernel))
private theorem g101963 : Mixed 101964 101977 := from_sparse (skip_interval (n:=13) (w:=0x80c8080604358086210018080a04) (by decide +kernel))
private theorem s101977x0_1 : Sum (candidate 101977) 1 129 (-432) := checked (by decide +kernel)
private theorem p101977x0_1 : Sum (page 101977) 0 32 9034 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101977x1_2 : Sum (page 101977) 32 32 (-7313) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101977x2_3 : Sum (page 101977) 64 10 (-1030) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101977x1_3 : Sum (page 101977) 32 42 (-8343) := join (a:=32) (n:=32) (m:=10) (z:=(-7313)) (w:=(-1030)) p101977x1_2 p101977x2_3
private theorem p101977x0_3 : Sum (page 101977) 0 74 691 := join (a:=0) (n:=32) (m:=42) (z:=9034) (w:=(-8343)) p101977x0_1 p101977x1_3
private theorem r101977 : Mixed 101977 101978 := rect_one (certify (K:=129) (blocks:=74) (s:=(-432)) (t:=691) (by decide +kernel) s101977x0_1 p101977x0_3 (by decide +kernel))
private theorem g101977 : Mixed 101978 101987 := from_sparse (skip_interval (n:=9) (w:=0x2018800e0205810a202) (by decide +kernel))
private theorem s101987x0_1 : Sum (candidate 101987) 1 129 (-418) := checked (by decide +kernel)
private theorem p101987x0_1 : Sum (page 101987) 0 32 8987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101987x1_2 : Sum (page 101987) 32 32 (-7265) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101987x2_3 : Sum (page 101987) 64 10 (-1045) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101987x1_3 : Sum (page 101987) 32 42 (-8310) := join (a:=32) (n:=32) (m:=10) (z:=(-7265)) (w:=(-1045)) p101987x1_2 p101987x2_3
private theorem p101987x0_3 : Sum (page 101987) 0 74 677 := join (a:=0) (n:=32) (m:=42) (z:=8987) (w:=(-8310)) p101987x0_1 p101987x1_3
private theorem r101987 : Mixed 101987 101988 := rect_one (certify (K:=129) (blocks:=74) (s:=(-418)) (t:=677) (by decide +kernel) s101987x0_1 p101987x0_3 (by decide +kernel))
private theorem g101987 : Mixed 101988 101999 := from_sparse (skip_interval (n:=11) (w:=0x81204028083a08018089e04) (by decide +kernel))
private theorem s101999x0_1 : Sum (candidate 101999) 1 129 (-441) := checked (by decide +kernel)
private theorem p101999x0_1 : Sum (page 101999) 0 32 8992 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101999x1_2 : Sum (page 101999) 32 32 (-7238) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101999x2_3 : Sum (page 101999) 64 10 (-1054) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101999x1_3 : Sum (page 101999) 32 42 (-8292) := join (a:=32) (n:=32) (m:=10) (z:=(-7238)) (w:=(-1054)) p101999x1_2 p101999x2_3
private theorem p101999x0_3 : Sum (page 101999) 0 74 700 := join (a:=0) (n:=32) (m:=42) (z:=8992) (w:=(-8292)) p101999x0_1 p101999x1_3
private theorem r101999 : Mixed 101999 102000 := rect_one (certify (K:=129) (blocks:=74) (s:=(-441)) (t:=700) (by decide +kernel) s101999x0_1 p101999x0_3 (by decide +kernel))
private theorem g101999 : Mixed 102000 102001 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s102001x0_1 : Sum (candidate 102001) 1 129 (-432) := checked (by decide +kernel)
private theorem p102001x0_1 : Sum (page 102001) 0 32 8991 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102001x1_2 : Sum (page 102001) 32 32 (-7239) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102001x2_3 : Sum (page 102001) 64 10 (-1061) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102001x1_3 : Sum (page 102001) 32 42 (-8300) := join (a:=32) (n:=32) (m:=10) (z:=(-7239)) (w:=(-1061)) p102001x1_2 p102001x2_3
private theorem p102001x0_3 : Sum (page 102001) 0 74 691 := join (a:=0) (n:=32) (m:=42) (z:=8991) (w:=(-8300)) p102001x0_1 p102001x1_3
private theorem r102001 : Mixed 102001 102002 := rect_one (certify (K:=129) (blocks:=74) (s:=(-432)) (t:=691) (by decide +kernel) s102001x0_1 p102001x0_3 (by decide +kernel))
private theorem g102001 : Mixed 102002 102013 := from_sparse (skip_interval (n:=11) (w:=0x100e0201820a602028100602) (by decide +kernel))
private theorem s102013x0_1 : Sum (candidate 102013) 1 129 (-466) := checked (by decide +kernel)
private theorem p102013x0_1 : Sum (page 102013) 0 32 9028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102013x1_2 : Sum (page 102013) 32 32 (-7227) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102013x2_3 : Sum (page 102013) 64 10 (-1076) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102013x1_3 : Sum (page 102013) 32 42 (-8303) := join (a:=32) (n:=32) (m:=10) (z:=(-7227)) (w:=(-1076)) p102013x1_2 p102013x2_3
private theorem p102013x0_3 : Sum (page 102013) 0 74 725 := join (a:=0) (n:=32) (m:=42) (z:=9028) (w:=(-8303)) p102013x0_1 p102013x1_3
private theorem r102013 : Mixed 102013 102014 := rect_one (certify (K:=129) (blocks:=74) (s:=(-466)) (t:=725) (by decide +kernel) s102013x0_1 p102013x0_3 (by decide +kernel))
private theorem g102013 : Mixed 102014 102019 := from_sparse (skip_interval (n:=5) (w:=0x290a001202) (by decide +kernel))
private theorem s102019x0_1 : Sum (candidate 102019) 1 129 (-469) := checked (by decide +kernel)
private theorem p102019x0_1 : Sum (page 102019) 0 32 9030 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102019x1_2 : Sum (page 102019) 32 32 (-7230) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102019x2_3 : Sum (page 102019) 64 10 (-1072) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102019x1_3 : Sum (page 102019) 32 42 (-8302) := join (a:=32) (n:=32) (m:=10) (z:=(-7230)) (w:=(-1072)) p102019x1_2 p102019x2_3
private theorem p102019x0_3 : Sum (page 102019) 0 74 728 := join (a:=0) (n:=32) (m:=42) (z:=9030) (w:=(-8302)) p102019x0_1 p102019x1_3
private theorem r102019 : Mixed 102019 102020 := rect_one (certify (K:=129) (blocks:=74) (s:=(-469)) (t:=728) (by decide +kernel) s102019x0_1 p102019x0_3 (by decide +kernel))
private theorem g102019 : Mixed 102020 102023 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s102023x0_1 : Sum (candidate 102023) 1 129 (-454) := checked (by decide +kernel)
private theorem p102023x0_1 : Sum (page 102023) 0 32 9038 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102023x1_2 : Sum (page 102023) 32 32 (-7247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102023x2_3 : Sum (page 102023) 64 10 (-1078) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102023x1_3 : Sum (page 102023) 32 42 (-8325) := join (a:=32) (n:=32) (m:=10) (z:=(-7247)) (w:=(-1078)) p102023x1_2 p102023x2_3
private theorem p102023x0_3 : Sum (page 102023) 0 74 713 := join (a:=0) (n:=32) (m:=42) (z:=9038) (w:=(-8325)) p102023x0_1 p102023x1_3
private theorem r102023 : Mixed 102023 102024 := rect_one (certify (K:=129) (blocks:=74) (s:=(-454)) (t:=713) (by decide +kernel) s102023x0_1 p102023x0_3 (by decide +kernel))
private theorem g102023 : Mixed 102024 102031 := from_sparse (skip_interval (n:=7) (w:=0xa0204018083208) (by decide +kernel))
private theorem s102031x0_1 : Sum (candidate 102031) 1 129 (-443) := checked (by decide +kernel)
private theorem p102031x0_1 : Sum (page 102031) 0 32 9041 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102031x1_2 : Sum (page 102031) 32 32 (-7245) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102031x2_3 : Sum (page 102031) 64 10 (-1094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102031x1_3 : Sum (page 102031) 32 42 (-8339) := join (a:=32) (n:=32) (m:=10) (z:=(-7245)) (w:=(-1094)) p102031x1_2 p102031x2_3
private theorem p102031x0_3 : Sum (page 102031) 0 74 702 := join (a:=0) (n:=32) (m:=42) (z:=9041) (w:=(-8339)) p102031x0_1 p102031x1_3
private theorem r102031 : Mixed 102031 102032 := rect_one (certify (K:=129) (blocks:=74) (s:=(-443)) (t:=702) (by decide +kernel) s102031x0_1 p102031x0_3 (by decide +kernel))
private theorem g102031 : Mixed 102032 102043 := from_sparse (skip_interval (n:=11) (w:=0x88608018081a04028083610) (by decide +kernel))
private theorem s102043x0_1 : Sum (candidate 102043) 1 129 (-426) := checked (by decide +kernel)
private theorem p102043x0_1 : Sum (page 102043) 0 32 9041 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102043x1_2 : Sum (page 102043) 32 32 (-7259) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102043x2_3 : Sum (page 102043) 64 10 (-1097) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102043x1_3 : Sum (page 102043) 32 42 (-8356) := join (a:=32) (n:=32) (m:=10) (z:=(-7259)) (w:=(-1097)) p102043x1_2 p102043x2_3
private theorem p102043x0_3 : Sum (page 102043) 0 74 685 := join (a:=0) (n:=32) (m:=42) (z:=9041) (w:=(-8356)) p102043x0_1 p102043x1_3
private theorem r102043 : Mixed 102043 102044 := rect_one (certify (K:=129) (blocks:=74) (s:=(-426)) (t:=685) (by decide +kernel) s102043x0_1 p102043x0_3 (by decide +kernel))
private theorem g102043 : Mixed 102044 102059 := from_sparse (skip_interval (n:=15) (w:=0x80608028080e04048082620058080604) (by decide +kernel))
private theorem s102059x0_1 : Sum (candidate 102059) 1 129 (-415) := checked (by decide +kernel)
private theorem p102059x0_1 : Sum (page 102059) 0 32 9017 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102059x1_2 : Sum (page 102059) 32 32 (-7249) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102059x2_3 : Sum (page 102059) 64 10 (-1094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102059x1_3 : Sum (page 102059) 32 42 (-8343) := join (a:=32) (n:=32) (m:=10) (z:=(-7249)) (w:=(-1094)) p102059x1_2 p102059x2_3
private theorem p102059x0_3 : Sum (page 102059) 0 74 674 := join (a:=0) (n:=32) (m:=42) (z:=9017) (w:=(-8343)) p102059x0_1 p102059x1_3
private theorem r102059 : Mixed 102059 102060 := rect_one (certify (K:=129) (blocks:=74) (s:=(-415)) (t:=674) (by decide +kernel) s102059x0_1 p102059x0_3 (by decide +kernel))
private theorem g102059 : Mixed 102060 102061 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s102061x0_1 : Sum (candidate 102061) 1 129 (-414) := checked (by decide +kernel)
private theorem p102061x0_1 : Sum (page 102061) 0 32 9009 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102061x1_2 : Sum (page 102061) 32 32 (-7248) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102061x2_3 : Sum (page 102061) 64 10 (-1088) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102061x1_3 : Sum (page 102061) 32 42 (-8336) := join (a:=32) (n:=32) (m:=10) (z:=(-7248)) (w:=(-1088)) p102061x1_2 p102061x2_3
private theorem p102061x0_3 : Sum (page 102061) 0 74 673 := join (a:=0) (n:=32) (m:=42) (z:=9009) (w:=(-8336)) p102061x0_1 p102061x1_3
private theorem r102061 : Mixed 102061 102062 := rect_one (certify (K:=129) (blocks:=74) (s:=(-414)) (t:=673) (by decide +kernel) s102061x0_1 p102061x0_3 (by decide +kernel))
private theorem g102061 : Mixed 102062 102071 := from_sparse (skip_interval (n:=9) (w:=0x2048106202028400602) (by decide +kernel))
private theorem s102071x0_1 : Sum (candidate 102071) 1 129 (-394) := checked (by decide +kernel)
private theorem p102071x0_1 : Sum (page 102071) 0 32 8951 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102071x1_2 : Sum (page 102071) 32 32 (-7199) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102071x2_3 : Sum (page 102071) 64 10 (-1099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102071x1_3 : Sum (page 102071) 32 42 (-8298) := join (a:=32) (n:=32) (m:=10) (z:=(-7199)) (w:=(-1099)) p102071x1_2 p102071x2_3
private theorem p102071x0_3 : Sum (page 102071) 0 74 653 := join (a:=0) (n:=32) (m:=42) (z:=8951) (w:=(-8298)) p102071x0_1 p102071x1_3
private theorem r102071 : Mixed 102071 102072 := rect_one (certify (K:=129) (blocks:=74) (s:=(-394)) (t:=653) (by decide +kernel) s102071x0_1 p102071x0_3 (by decide +kernel))
private theorem g102071 : Mixed 102072 102077 := from_sparse (skip_interval (n:=5) (w:=0x401808ce08) (by decide +kernel))
private theorem s102077x0_1 : Sum (candidate 102077) 1 129 (-418) := checked (by decide +kernel)
private theorem p102077x0_1 : Sum (page 102077) 0 32 8986 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102077x1_2 : Sum (page 102077) 32 32 (-7218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102077x2_3 : Sum (page 102077) 64 10 (-1091) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102077x1_3 : Sum (page 102077) 32 42 (-8309) := join (a:=32) (n:=32) (m:=10) (z:=(-7218)) (w:=(-1091)) p102077x1_2 p102077x2_3
private theorem p102077x0_3 : Sum (page 102077) 0 74 677 := join (a:=0) (n:=32) (m:=42) (z:=8986) (w:=(-8309)) p102077x0_1 p102077x1_3
private theorem r102077 : Mixed 102077 102078 := rect_one (certify (K:=129) (blocks:=74) (s:=(-418)) (t:=677) (by decide +kernel) s102077x0_1 p102077x0_3 (by decide +kernel))
private theorem g102077 : Mixed 102078 102079 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s102079x0_1 : Sum (candidate 102079) 1 129 (-403) := checked (by decide +kernel)
private theorem p102079x0_1 : Sum (page 102079) 0 32 8974 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102079x1_2 : Sum (page 102079) 32 32 (-7218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102079x2_3 : Sum (page 102079) 64 10 (-1094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102079x1_3 : Sum (page 102079) 32 42 (-8312) := join (a:=32) (n:=32) (m:=10) (z:=(-7218)) (w:=(-1094)) p102079x1_2 p102079x2_3
private theorem p102079x0_3 : Sum (page 102079) 0 74 662 := join (a:=0) (n:=32) (m:=42) (z:=8974) (w:=(-8312)) p102079x0_1 p102079x1_3
private theorem r102079 : Mixed 102079 102080 := rect_one (certify (K:=129) (blocks:=74) (s:=(-403)) (t:=662) (by decide +kernel) s102079x0_1 p102079x0_3 (by decide +kernel))
private theorem g102079 : Mixed 102080 102101 := from_sparse (skip_interval (n:=21) (w:=0x4018098210028080604058081a080d8080a040f8080640) (by decide +kernel))
private theorem s102101x0_1 : Sum (candidate 102101) 1 129 (-411) := checked (by decide +kernel)
private theorem p102101x0_1 : Sum (page 102101) 0 32 9045 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102101x1_2 : Sum (page 102101) 32 32 (-7261) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102101x2_3 : Sum (page 102101) 64 10 (-1114) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102101x1_3 : Sum (page 102101) 32 42 (-8375) := join (a:=32) (n:=32) (m:=10) (z:=(-7261)) (w:=(-1114)) p102101x1_2 p102101x2_3
private theorem p102101x0_3 : Sum (page 102101) 0 74 670 := join (a:=0) (n:=32) (m:=42) (z:=9045) (w:=(-8375)) p102101x0_1 p102101x1_3
private theorem r102101 : Mixed 102101 102102 := rect_one (certify (K:=129) (blocks:=74) (s:=(-411)) (t:=670) (by decide +kernel) s102101x0_1 p102101x0_3 (by decide +kernel))
private theorem g102101 : Mixed 102102 102103 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s102103x0_1 : Sum (candidate 102103) 1 129 (-407) := checked (by decide +kernel)
private theorem p102103x0_1 : Sum (page 102103) 0 32 9026 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102103x1_2 : Sum (page 102103) 32 32 (-7251) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102103x2_3 : Sum (page 102103) 64 10 (-1109) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102103x1_3 : Sum (page 102103) 32 42 (-8360) := join (a:=32) (n:=32) (m:=10) (z:=(-7251)) (w:=(-1109)) p102103x1_2 p102103x2_3
private theorem p102103x0_3 : Sum (page 102103) 0 74 666 := join (a:=0) (n:=32) (m:=42) (z:=9026) (w:=(-8360)) p102103x0_1 p102103x1_3
private theorem r102103 : Mixed 102103 102104 := rect_one (certify (K:=129) (blocks:=74) (s:=(-407)) (t:=666) (by decide +kernel) s102103x0_1 p102103x0_3 (by decide +kernel))
private theorem g102103 : Mixed 102104 102107 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem h0_1 : Mixed 101611 101612 := r101611
private theorem h1_2 : Mixed 101612 101627 := g101611
private theorem h2_3 : Mixed 101627 101628 := r101627
private theorem h1_3 : Mixed 101612 101628 := mixed_join (b:=101627) h1_2 h2_3
private theorem h0_3 : Mixed 101611 101628 := mixed_join (b:=101612) h0_1 h1_3
private theorem h3_4 : Mixed 101628 101641 := g101627
private theorem h4_5 : Mixed 101641 101642 := r101641
private theorem h5_6 : Mixed 101642 101653 := g101641
private theorem h4_6 : Mixed 101641 101653 := mixed_join (b:=101642) h4_5 h5_6
private theorem h3_6 : Mixed 101628 101653 := mixed_join (b:=101641) h3_4 h4_6
private theorem h0_6 : Mixed 101611 101653 := mixed_join (b:=101628) h0_3 h3_6
private theorem h6_7 : Mixed 101653 101654 := r101653
private theorem h7_8 : Mixed 101654 101663 := g101653
private theorem h8_9 : Mixed 101663 101664 := r101663
private theorem h7_9 : Mixed 101654 101664 := mixed_join (b:=101663) h7_8 h8_9
private theorem h6_9 : Mixed 101653 101664 := mixed_join (b:=101654) h6_7 h7_9
private theorem h9_10 : Mixed 101664 101681 := g101663
private theorem h10_11 : Mixed 101681 101682 := r101681
private theorem h11_12 : Mixed 101682 101693 := g101681
private theorem h10_12 : Mixed 101681 101693 := mixed_join (b:=101682) h10_11 h11_12
private theorem h9_12 : Mixed 101664 101693 := mixed_join (b:=101681) h9_10 h10_12
private theorem h6_12 : Mixed 101653 101693 := mixed_join (b:=101664) h6_9 h9_12
private theorem h0_12 : Mixed 101611 101693 := mixed_join (b:=101653) h0_6 h6_12
private theorem h12_13 : Mixed 101693 101694 := r101693
private theorem h13_14 : Mixed 101694 101701 := g101693
private theorem h14_15 : Mixed 101701 101702 := r101701
private theorem h13_15 : Mixed 101694 101702 := mixed_join (b:=101701) h13_14 h14_15
private theorem h12_15 : Mixed 101693 101702 := mixed_join (b:=101694) h12_13 h13_15
private theorem h15_16 : Mixed 101702 101719 := g101701
private theorem h16_17 : Mixed 101719 101720 := r101719
private theorem h17_18 : Mixed 101720 101723 := g101719
private theorem h16_18 : Mixed 101719 101723 := mixed_join (b:=101720) h16_17 h17_18
private theorem h15_18 : Mixed 101702 101723 := mixed_join (b:=101719) h15_16 h16_18
private theorem h12_18 : Mixed 101693 101723 := mixed_join (b:=101702) h12_15 h15_18
private theorem h18_19 : Mixed 101723 101724 := r101723
private theorem h19_20 : Mixed 101724 101737 := g101723
private theorem h20_21 : Mixed 101737 101738 := r101737
private theorem h19_21 : Mixed 101724 101738 := mixed_join (b:=101737) h19_20 h20_21
private theorem h18_21 : Mixed 101723 101738 := mixed_join (b:=101724) h18_19 h19_21
private theorem h21_22 : Mixed 101738 101741 := g101737
private theorem h22_23 : Mixed 101741 101742 := r101741
private theorem h23_24 : Mixed 101742 101747 := g101741
private theorem h22_24 : Mixed 101741 101747 := mixed_join (b:=101742) h22_23 h23_24
private theorem h21_24 : Mixed 101738 101747 := mixed_join (b:=101741) h21_22 h22_24
private theorem h18_24 : Mixed 101723 101747 := mixed_join (b:=101738) h18_21 h21_24
private theorem h12_24 : Mixed 101693 101747 := mixed_join (b:=101723) h12_18 h18_24
private theorem h0_24 : Mixed 101611 101747 := mixed_join (b:=101693) h0_12 h12_24
private theorem h24_25 : Mixed 101747 101748 := r101747
private theorem h25_26 : Mixed 101748 101749 := g101747
private theorem h26_27 : Mixed 101749 101750 := r101749
private theorem h25_27 : Mixed 101748 101750 := mixed_join (b:=101749) h25_26 h26_27
private theorem h24_27 : Mixed 101747 101750 := mixed_join (b:=101748) h24_25 h25_27
private theorem h27_28 : Mixed 101750 101771 := g101749
private theorem h28_29 : Mixed 101771 101772 := r101771
private theorem h29_30 : Mixed 101772 101789 := g101771
private theorem h28_30 : Mixed 101771 101789 := mixed_join (b:=101772) h28_29 h29_30
private theorem h27_30 : Mixed 101750 101789 := mixed_join (b:=101771) h27_28 h28_30
private theorem h24_30 : Mixed 101747 101789 := mixed_join (b:=101750) h24_27 h27_30
private theorem h30_31 : Mixed 101789 101790 := r101789
private theorem h31_32 : Mixed 101790 101797 := g101789
private theorem h32_33 : Mixed 101797 101798 := r101797
private theorem h31_33 : Mixed 101790 101798 := mixed_join (b:=101797) h31_32 h32_33
private theorem h30_33 : Mixed 101789 101798 := mixed_join (b:=101790) h30_31 h31_33
private theorem h33_34 : Mixed 101798 101807 := g101797
private theorem h34_35 : Mixed 101807 101808 := r101807
private theorem h35_36 : Mixed 101808 101833 := g101807
private theorem h34_36 : Mixed 101807 101833 := mixed_join (b:=101808) h34_35 h35_36
private theorem h33_36 : Mixed 101798 101833 := mixed_join (b:=101807) h33_34 h34_36
private theorem h30_36 : Mixed 101789 101833 := mixed_join (b:=101798) h30_33 h33_36
private theorem h24_36 : Mixed 101747 101833 := mixed_join (b:=101789) h24_30 h30_36
private theorem h36_37 : Mixed 101833 101834 := r101833
private theorem h37_38 : Mixed 101834 101837 := g101833
private theorem h38_39 : Mixed 101837 101838 := r101837
private theorem h37_39 : Mixed 101834 101838 := mixed_join (b:=101837) h37_38 h38_39
private theorem h36_39 : Mixed 101833 101838 := mixed_join (b:=101834) h36_37 h37_39
private theorem h39_40 : Mixed 101838 101839 := g101837
private theorem h40_41 : Mixed 101839 101840 := r101839
private theorem h41_42 : Mixed 101840 101863 := g101839
private theorem h40_42 : Mixed 101839 101863 := mixed_join (b:=101840) h40_41 h41_42
private theorem h39_42 : Mixed 101838 101863 := mixed_join (b:=101839) h39_40 h40_42
private theorem h36_42 : Mixed 101833 101863 := mixed_join (b:=101838) h36_39 h39_42
private theorem h42_43 : Mixed 101863 101864 := r101863
private theorem h43_44 : Mixed 101864 101869 := g101863
private theorem h44_45 : Mixed 101869 101870 := r101869
private theorem h43_45 : Mixed 101864 101870 := mixed_join (b:=101869) h43_44 h44_45
private theorem h42_45 : Mixed 101863 101870 := mixed_join (b:=101864) h42_43 h43_45
private theorem h45_46 : Mixed 101870 101873 := g101869
private theorem h46_47 : Mixed 101873 101874 := r101873
private theorem h47_48 : Mixed 101874 101879 := g101873
private theorem h46_48 : Mixed 101873 101879 := mixed_join (b:=101874) h46_47 h47_48
private theorem h45_48 : Mixed 101870 101879 := mixed_join (b:=101873) h45_46 h46_48
private theorem h42_48 : Mixed 101863 101879 := mixed_join (b:=101870) h42_45 h45_48
private theorem h36_48 : Mixed 101833 101879 := mixed_join (b:=101863) h36_42 h42_48
private theorem h24_48 : Mixed 101747 101879 := mixed_join (b:=101833) h24_36 h36_48
private theorem h0_48 : Mixed 101611 101879 := mixed_join (b:=101747) h0_24 h24_48
private theorem h48_49 : Mixed 101879 101880 := r101879
private theorem h49_50 : Mixed 101880 101891 := g101879
private theorem h50_51 : Mixed 101891 101892 := r101891
private theorem h49_51 : Mixed 101880 101892 := mixed_join (b:=101891) h49_50 h50_51
private theorem h48_51 : Mixed 101879 101892 := mixed_join (b:=101880) h48_49 h49_51
private theorem h51_52 : Mixed 101892 101917 := g101891
private theorem h52_53 : Mixed 101917 101918 := r101917
private theorem h53_54 : Mixed 101918 101921 := g101917
private theorem h52_54 : Mixed 101917 101921 := mixed_join (b:=101918) h52_53 h53_54
private theorem h51_54 : Mixed 101892 101921 := mixed_join (b:=101917) h51_52 h52_54
private theorem h48_54 : Mixed 101879 101921 := mixed_join (b:=101892) h48_51 h51_54
private theorem h54_55 : Mixed 101921 101922 := r101921
private theorem h55_56 : Mixed 101922 101929 := g101921
private theorem h56_57 : Mixed 101929 101930 := r101929
private theorem h55_57 : Mixed 101922 101930 := mixed_join (b:=101929) h55_56 h56_57
private theorem h54_57 : Mixed 101921 101930 := mixed_join (b:=101922) h54_55 h55_57
private theorem h57_58 : Mixed 101930 101939 := g101929
private theorem h58_59 : Mixed 101939 101940 := r101939
private theorem h59_60 : Mixed 101940 101957 := g101939
private theorem h58_60 : Mixed 101939 101957 := mixed_join (b:=101940) h58_59 h59_60
private theorem h57_60 : Mixed 101930 101957 := mixed_join (b:=101939) h57_58 h58_60
private theorem h54_60 : Mixed 101921 101957 := mixed_join (b:=101930) h54_57 h57_60
private theorem h48_60 : Mixed 101879 101957 := mixed_join (b:=101921) h48_54 h54_60
private theorem h60_61 : Mixed 101957 101958 := r101957
private theorem h61_62 : Mixed 101958 101963 := g101957
private theorem h62_63 : Mixed 101963 101964 := r101963
private theorem h61_63 : Mixed 101958 101964 := mixed_join (b:=101963) h61_62 h62_63
private theorem h60_63 : Mixed 101957 101964 := mixed_join (b:=101958) h60_61 h61_63
private theorem h63_64 : Mixed 101964 101977 := g101963
private theorem h64_65 : Mixed 101977 101978 := r101977
private theorem h65_66 : Mixed 101978 101987 := g101977
private theorem h64_66 : Mixed 101977 101987 := mixed_join (b:=101978) h64_65 h65_66
private theorem h63_66 : Mixed 101964 101987 := mixed_join (b:=101977) h63_64 h64_66
private theorem h60_66 : Mixed 101957 101987 := mixed_join (b:=101964) h60_63 h63_66
private theorem h66_67 : Mixed 101987 101988 := r101987
private theorem h67_68 : Mixed 101988 101999 := g101987
private theorem h68_69 : Mixed 101999 102000 := r101999
private theorem h67_69 : Mixed 101988 102000 := mixed_join (b:=101999) h67_68 h68_69
private theorem h66_69 : Mixed 101987 102000 := mixed_join (b:=101988) h66_67 h67_69
private theorem h69_70 : Mixed 102000 102001 := g101999
private theorem h70_71 : Mixed 102001 102002 := r102001
private theorem h71_72 : Mixed 102002 102013 := g102001
private theorem h70_72 : Mixed 102001 102013 := mixed_join (b:=102002) h70_71 h71_72
private theorem h69_72 : Mixed 102000 102013 := mixed_join (b:=102001) h69_70 h70_72
private theorem h66_72 : Mixed 101987 102013 := mixed_join (b:=102000) h66_69 h69_72
private theorem h60_72 : Mixed 101957 102013 := mixed_join (b:=101987) h60_66 h66_72
private theorem h48_72 : Mixed 101879 102013 := mixed_join (b:=101957) h48_60 h60_72
private theorem h72_73 : Mixed 102013 102014 := r102013
private theorem h73_74 : Mixed 102014 102019 := g102013
private theorem h74_75 : Mixed 102019 102020 := r102019
private theorem h73_75 : Mixed 102014 102020 := mixed_join (b:=102019) h73_74 h74_75
private theorem h72_75 : Mixed 102013 102020 := mixed_join (b:=102014) h72_73 h73_75
private theorem h75_76 : Mixed 102020 102023 := g102019
private theorem h76_77 : Mixed 102023 102024 := r102023
private theorem h77_78 : Mixed 102024 102031 := g102023
private theorem h76_78 : Mixed 102023 102031 := mixed_join (b:=102024) h76_77 h77_78
private theorem h75_78 : Mixed 102020 102031 := mixed_join (b:=102023) h75_76 h76_78
private theorem h72_78 : Mixed 102013 102031 := mixed_join (b:=102020) h72_75 h75_78
private theorem h78_79 : Mixed 102031 102032 := r102031
private theorem h79_80 : Mixed 102032 102043 := g102031
private theorem h80_81 : Mixed 102043 102044 := r102043
private theorem h79_81 : Mixed 102032 102044 := mixed_join (b:=102043) h79_80 h80_81
private theorem h78_81 : Mixed 102031 102044 := mixed_join (b:=102032) h78_79 h79_81
private theorem h81_82 : Mixed 102044 102059 := g102043
private theorem h82_83 : Mixed 102059 102060 := r102059
private theorem h83_84 : Mixed 102060 102061 := g102059
private theorem h82_84 : Mixed 102059 102061 := mixed_join (b:=102060) h82_83 h83_84
private theorem h81_84 : Mixed 102044 102061 := mixed_join (b:=102059) h81_82 h82_84
private theorem h78_84 : Mixed 102031 102061 := mixed_join (b:=102044) h78_81 h81_84
private theorem h72_84 : Mixed 102013 102061 := mixed_join (b:=102031) h72_78 h78_84
private theorem h84_85 : Mixed 102061 102062 := r102061
private theorem h85_86 : Mixed 102062 102071 := g102061
private theorem h86_87 : Mixed 102071 102072 := r102071
private theorem h85_87 : Mixed 102062 102072 := mixed_join (b:=102071) h85_86 h86_87
private theorem h84_87 : Mixed 102061 102072 := mixed_join (b:=102062) h84_85 h85_87
private theorem h87_88 : Mixed 102072 102077 := g102071
private theorem h88_89 : Mixed 102077 102078 := r102077
private theorem h89_90 : Mixed 102078 102079 := g102077
private theorem h88_90 : Mixed 102077 102079 := mixed_join (b:=102078) h88_89 h89_90
private theorem h87_90 : Mixed 102072 102079 := mixed_join (b:=102077) h87_88 h88_90
private theorem h84_90 : Mixed 102061 102079 := mixed_join (b:=102072) h84_87 h87_90
private theorem h90_91 : Mixed 102079 102080 := r102079
private theorem h91_92 : Mixed 102080 102101 := g102079
private theorem h92_93 : Mixed 102101 102102 := r102101
private theorem h91_93 : Mixed 102080 102102 := mixed_join (b:=102101) h91_92 h92_93
private theorem h90_93 : Mixed 102079 102102 := mixed_join (b:=102080) h90_91 h91_93
private theorem h93_94 : Mixed 102102 102103 := g102101
private theorem h94_95 : Mixed 102103 102104 := r102103
private theorem h95_96 : Mixed 102104 102107 := g102103
private theorem h94_96 : Mixed 102103 102107 := mixed_join (b:=102104) h94_95 h95_96
private theorem h93_96 : Mixed 102102 102107 := mixed_join (b:=102103) h93_94 h94_96
private theorem h90_96 : Mixed 102079 102107 := mixed_join (b:=102102) h90_93 h93_96
private theorem h84_96 : Mixed 102061 102107 := mixed_join (b:=102079) h84_90 h90_96
private theorem h72_96 : Mixed 102013 102107 := mixed_join (b:=102061) h72_84 h84_96
private theorem h48_96 : Mixed 101879 102107 := mixed_join (b:=102013) h48_72 h72_96
private theorem h0_96 : Mixed 101611 102107 := mixed_join (b:=101879) h0_48 h48_96
public theorem rows : Mixed 101611 102107 := h0_96
end ButheNumeric.Rect.RectGroup205
