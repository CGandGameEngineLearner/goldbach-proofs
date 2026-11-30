module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup230
private theorem s115679x0_1 : Sum (candidate 115679) 1 122 (-91) := checked (by decide +kernel)
private theorem p115679x0_1 : Sum (page 115679) 0 32 7937 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115679x1_2 : Sum (page 115679) 32 32 (-6395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115679x2_3 : Sum (page 115679) 64 5 4406 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115679x1_3 : Sum (page 115679) 32 37 (-1989) := join (a:=32) (n:=32) (m:=5) (z:=(-6395)) (w:=4406) p115679x1_2 p115679x2_3
private theorem p115679x0_3 : Sum (page 115679) 0 69 5948 := join (a:=0) (n:=32) (m:=37) (z:=7937) (w:=(-1989)) p115679x0_1 p115679x1_3
private theorem r115679 : Mixed 115679 115680 := rect_one (certify (K:=122) (blocks:=69) (s:=(-91)) (t:=5948) (by decide +kernel) s115679x0_1 p115679x0_3 (by decide +kernel))
private theorem g115679 : Mixed 115680 115693 := from_sparse (skip_interval (n:=13) (w:=0x4098080608058080a04018083a20) (by decide +kernel))
private theorem s115693x0_1 : Sum (candidate 115693) 1 122 (-78) := checked (by decide +kernel)
private theorem p115693x0_1 : Sum (page 115693) 0 32 7949 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115693x1_2 : Sum (page 115693) 32 32 (-6415) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115693x2_3 : Sum (page 115693) 64 5 4401 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115693x1_3 : Sum (page 115693) 32 37 (-2014) := join (a:=32) (n:=32) (m:=5) (z:=(-6415)) (w:=4401) p115693x1_2 p115693x2_3
private theorem p115693x0_3 : Sum (page 115693) 0 69 5935 := join (a:=0) (n:=32) (m:=37) (z:=7949) (w:=(-2014)) p115693x0_1 p115693x1_3
private theorem r115693 : Mixed 115693 115694 := rect_one (certify (K:=122) (blocks:=69) (s:=(-78)) (t:=5935) (by decide +kernel) s115693x0_1 p115693x0_3 (by decide +kernel))
private theorem g115693 : Mixed 115694 115727 := from_sparse (skip_interval (n:=33) (w:=0x2018103e02308200602038100a02049c5f602058100602028200e02018104a023f8403602) (by decide +kernel))
private theorem s115727x0_1 : Sum (candidate 115727) 1 122 (-47) := checked (by decide +kernel)
private theorem p115727x0_1 : Sum (page 115727) 0 32 7982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115727x1_2 : Sum (page 115727) 32 32 (-6462) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115727x2_3 : Sum (page 115727) 64 5 4384 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115727x1_3 : Sum (page 115727) 32 37 (-2078) := join (a:=32) (n:=32) (m:=5) (z:=(-6462)) (w:=4384) p115727x1_2 p115727x2_3
private theorem p115727x0_3 : Sum (page 115727) 0 69 5904 := join (a:=0) (n:=32) (m:=37) (z:=7982) (w:=(-2078)) p115727x0_1 p115727x1_3
private theorem r115727 : Mixed 115727 115728 := rect_one (certify (K:=122) (blocks:=69) (s:=(-47)) (t:=5904) (by decide +kernel) s115727x0_1 p115727x0_3 (by decide +kernel))
private theorem g115727 : Mixed 115728 115733 := from_sparse (skip_interval (n:=5) (w:=0x4048082610) (by decide +kernel))
private theorem s115733x0_1 : Sum (candidate 115733) 1 122 (-56) := checked (by decide +kernel)
private theorem p115733x0_1 : Sum (page 115733) 0 32 8008 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115733x1_2 : Sum (page 115733) 32 32 (-6477) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115733x2_3 : Sum (page 115733) 64 5 4382 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115733x1_3 : Sum (page 115733) 32 37 (-2095) := join (a:=32) (n:=32) (m:=5) (z:=(-6477)) (w:=4382) p115733x1_2 p115733x2_3
private theorem p115733x0_3 : Sum (page 115733) 0 69 5913 := join (a:=0) (n:=32) (m:=37) (z:=8008) (w:=(-2095)) p115733x0_1 p115733x1_3
private theorem r115733 : Mixed 115733 115734 := rect_one (certify (K:=122) (blocks:=69) (s:=(-56)) (t:=5913) (by decide +kernel) s115733x0_1 p115733x0_3 (by decide +kernel))
private theorem g115733 : Mixed 115734 115741 := from_sparse (skip_interval (n:=7) (w:=0x101a02018200a02) (by decide +kernel))
private theorem s115741x0_1 : Sum (candidate 115741) 1 122 (-53) := checked (by decide +kernel)
private theorem p115741x0_1 : Sum (page 115741) 0 32 8023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115741x1_2 : Sum (page 115741) 32 32 (-6490) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115741x2_3 : Sum (page 115741) 64 5 4377 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115741x1_3 : Sum (page 115741) 32 37 (-2113) := join (a:=32) (n:=32) (m:=5) (z:=(-6490)) (w:=4377) p115741x1_2 p115741x2_3
private theorem p115741x0_3 : Sum (page 115741) 0 69 5910 := join (a:=0) (n:=32) (m:=37) (z:=8023) (w:=(-2113)) p115741x0_1 p115741x1_3
private theorem r115741 : Mixed 115741 115742 := rect_one (certify (K:=122) (blocks:=69) (s:=(-53)) (t:=5910) (by decide +kernel) s115741x0_1 p115741x0_3 (by decide +kernel))
private theorem g115741 : Mixed 115742 115751 := from_sparse (skip_interval (n:=9) (w:=0x2288123602028800602) (by decide +kernel))
private theorem s115751x0_1 : Sum (candidate 115751) 1 122 (-51) := checked (by decide +kernel)
private theorem p115751x0_1 : Sum (page 115751) 0 32 7998 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115751x1_2 : Sum (page 115751) 32 32 (-6465) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115751x2_3 : Sum (page 115751) 64 5 4375 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115751x1_3 : Sum (page 115751) 32 37 (-2090) := join (a:=32) (n:=32) (m:=5) (z:=(-6465)) (w:=4375) p115751x1_2 p115751x2_3
private theorem p115751x0_3 : Sum (page 115751) 0 69 5908 := join (a:=0) (n:=32) (m:=37) (z:=7998) (w:=(-2090)) p115751x0_1 p115751x1_3
private theorem r115751 : Mixed 115751 115752 := rect_one (certify (K:=122) (blocks:=69) (s:=(-51)) (t:=5908) (by decide +kernel) s115751x0_1 p115751x0_3 (by decide +kernel))
private theorem g115751 : Mixed 115752 115757 := from_sparse (skip_interval (n:=5) (w:=0x4018081608) (by decide +kernel))
private theorem s115757x0_1 : Sum (candidate 115757) 1 122 (-52) := checked (by decide +kernel)
private theorem p115757x0_1 : Sum (page 115757) 0 32 7984 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115757x1_2 : Sum (page 115757) 32 32 (-6454) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115757x2_3 : Sum (page 115757) 64 5 4379 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115757x1_3 : Sum (page 115757) 32 37 (-2075) := join (a:=32) (n:=32) (m:=5) (z:=(-6454)) (w:=4379) p115757x1_2 p115757x2_3
private theorem p115757x0_3 : Sum (page 115757) 0 69 5909 := join (a:=0) (n:=32) (m:=37) (z:=7984) (w:=(-2075)) p115757x0_1 p115757x1_3
private theorem r115757 : Mixed 115757 115758 := rect_one (certify (K:=122) (blocks:=69) (s:=(-52)) (t:=5909) (by decide +kernel) s115757x0_1 p115757x0_3 (by decide +kernel))
private theorem g115757 : Mixed 115758 115763 := from_sparse (skip_interval (n:=5) (w:=0x2018400e02) (by decide +kernel))
private theorem s115763x0_1 : Sum (candidate 115763) 1 122 (-58) := checked (by decide +kernel)
private theorem p115763x0_1 : Sum (page 115763) 0 32 7992 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115763x1_2 : Sum (page 115763) 32 32 (-6457) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115763x2_3 : Sum (page 115763) 64 5 4380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115763x1_3 : Sum (page 115763) 32 37 (-2077) := join (a:=32) (n:=32) (m:=5) (z:=(-6457)) (w:=4380) p115763x1_2 p115763x2_3
private theorem p115763x0_3 : Sum (page 115763) 0 69 5915 := join (a:=0) (n:=32) (m:=37) (z:=7992) (w:=(-2077)) p115763x0_1 p115763x1_3
private theorem r115763 : Mixed 115763 115764 := rect_one (certify (K:=122) (blocks:=69) (s:=(-58)) (t:=5915) (by decide +kernel) s115763x0_1 p115763x0_3 (by decide +kernel))
private theorem g115763 : Mixed 115764 115769 := from_sparse (skip_interval (n:=5) (w:=0x8048080a04) (by decide +kernel))
private theorem s115769x0_1 : Sum (candidate 115769) 1 122 (-24) := checked (by decide +kernel)
private theorem p115769x0_1 : Sum (page 115769) 0 32 7981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115769x1_2 : Sum (page 115769) 32 32 (-6480) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115769x2_3 : Sum (page 115769) 64 5 4380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115769x1_3 : Sum (page 115769) 32 37 (-2100) := join (a:=32) (n:=32) (m:=5) (z:=(-6480)) (w:=4380) p115769x1_2 p115769x2_3
private theorem p115769x0_3 : Sum (page 115769) 0 69 5881 := join (a:=0) (n:=32) (m:=37) (z:=7981) (w:=(-2100)) p115769x0_1 p115769x1_3
private theorem r115769 : Mixed 115769 115770 := rect_one (certify (K:=122) (blocks:=69) (s:=(-24)) (t:=5881) (by decide +kernel) s115769x0_1 p115769x0_3 (by decide +kernel))
private theorem g115769 : Mixed 115770 115771 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s115771x0_1 : Sum (candidate 115771) 1 122 (-24) := checked (by decide +kernel)
private theorem p115771x0_1 : Sum (page 115771) 0 32 7989 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115771x1_2 : Sum (page 115771) 32 32 (-6490) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115771x2_3 : Sum (page 115771) 64 5 4382 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115771x1_3 : Sum (page 115771) 32 37 (-2108) := join (a:=32) (n:=32) (m:=5) (z:=(-6490)) (w:=4382) p115771x1_2 p115771x2_3
private theorem p115771x0_3 : Sum (page 115771) 0 69 5881 := join (a:=0) (n:=32) (m:=37) (z:=7989) (w:=(-2108)) p115771x0_1 p115771x1_3
private theorem r115771 : Mixed 115771 115772 := rect_one (certify (K:=122) (blocks:=69) (s:=(-24)) (t:=5881) (by decide +kernel) s115771x0_1 p115771x0_3 (by decide +kernel))
private theorem g115771 : Mixed 115772 115777 := from_sparse (skip_interval (n:=5) (w:=0x400c8080604) (by decide +kernel))
private theorem s115777x0_1 : Sum (candidate 115777) 1 122 (-30) := checked (by decide +kernel)
private theorem p115777x0_1 : Sum (page 115777) 0 32 7985 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115777x1_2 : Sum (page 115777) 32 32 (-6481) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115777x2_3 : Sum (page 115777) 64 5 4383 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115777x1_3 : Sum (page 115777) 32 37 (-2098) := join (a:=32) (n:=32) (m:=5) (z:=(-6481)) (w:=4383) p115777x1_2 p115777x2_3
private theorem p115777x0_3 : Sum (page 115777) 0 69 5887 := join (a:=0) (n:=32) (m:=37) (z:=7985) (w:=(-2098)) p115777x0_1 p115777x1_3
private theorem r115777 : Mixed 115777 115778 := rect_one (certify (K:=122) (blocks:=69) (s:=(-30)) (t:=5887) (by decide +kernel) s115777x0_1 p115777x0_3 (by decide +kernel))
private theorem g115777 : Mixed 115778 115781 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s115781x0_1 : Sum (candidate 115781) 1 122 (-10) := checked (by decide +kernel)
private theorem p115781x0_1 : Sum (page 115781) 0 32 7964 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115781x1_2 : Sum (page 115781) 32 32 (-6477) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115781x2_3 : Sum (page 115781) 64 5 4380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115781x1_3 : Sum (page 115781) 32 37 (-2097) := join (a:=32) (n:=32) (m:=5) (z:=(-6477)) (w:=4380) p115781x1_2 p115781x2_3
private theorem p115781x0_3 : Sum (page 115781) 0 69 5867 := join (a:=0) (n:=32) (m:=37) (z:=7964) (w:=(-2097)) p115781x0_1 p115781x1_3
private theorem r115781 : Mixed 115781 115782 := rect_one (certify (K:=122) (blocks:=69) (s:=(-10)) (t:=5867) (by decide +kernel) s115781x0_1 p115781x0_3 (by decide +kernel))
private theorem g115781 : Mixed 115782 115783 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s115783x0_1 : Sum (candidate 115783) 1 122 (-7) := checked (by decide +kernel)
private theorem p115783x0_1 : Sum (page 115783) 0 32 7953 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115783x1_2 : Sum (page 115783) 32 32 (-6472) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115783x2_3 : Sum (page 115783) 64 5 4383 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115783x1_3 : Sum (page 115783) 32 37 (-2089) := join (a:=32) (n:=32) (m:=5) (z:=(-6472)) (w:=4383) p115783x1_2 p115783x2_3
private theorem p115783x0_3 : Sum (page 115783) 0 69 5864 := join (a:=0) (n:=32) (m:=37) (z:=7953) (w:=(-2089)) p115783x0_1 p115783x1_3
private theorem r115783 : Mixed 115783 115784 := rect_one (certify (K:=122) (blocks:=69) (s:=(-7)) (t:=5864) (by decide +kernel) s115783x0_1 p115783x0_3 (by decide +kernel))
private theorem g115783 : Mixed 115784 115793 := from_sparse (skip_interval (n:=9) (w:=0x1001808b204188081208) (by decide +kernel))
private theorem s115793x0_1 : Sum (candidate 115793) 1 122 (-15) := checked (by decide +kernel)
private theorem p115793x0_1 : Sum (page 115793) 0 32 7966 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115793x1_2 : Sum (page 115793) 32 32 (-6476) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115793x2_3 : Sum (page 115793) 64 5 4382 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115793x1_3 : Sum (page 115793) 32 37 (-2094) := join (a:=32) (n:=32) (m:=5) (z:=(-6476)) (w:=4382) p115793x1_2 p115793x2_3
private theorem p115793x0_3 : Sum (page 115793) 0 69 5872 := join (a:=0) (n:=32) (m:=37) (z:=7966) (w:=(-2094)) p115793x0_1 p115793x1_3
private theorem r115793 : Mixed 115793 115794 := rect_one (certify (K:=122) (blocks:=69) (s:=(-15)) (t:=5872) (by decide +kernel) s115793x0_1 p115793x0_3 (by decide +kernel))
private theorem g115793 : Mixed 115794 115807 := from_sparse (skip_interval (n:=13) (w:=0x2028103602038205602018100a02) (by decide +kernel))
private theorem s115807x0_1 : Sum (candidate 115807) 1 122 (-31) := checked (by decide +kernel)
private theorem p115807x0_1 : Sum (page 115807) 0 32 7918 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115807x1_2 : Sum (page 115807) 32 32 (-6421) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115807x2_3 : Sum (page 115807) 64 5 4391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115807x1_3 : Sum (page 115807) 32 37 (-2030) := join (a:=32) (n:=32) (m:=5) (z:=(-6421)) (w:=4391) p115807x1_2 p115807x2_3
private theorem p115807x0_3 : Sum (page 115807) 0 69 5888 := join (a:=0) (n:=32) (m:=37) (z:=7918) (w:=(-2030)) p115807x0_1 p115807x1_3
private theorem r115807 : Mixed 115807 115808 := rect_one (certify (K:=122) (blocks:=69) (s:=(-31)) (t:=5888) (by decide +kernel) s115807x0_1 p115807x0_3 (by decide +kernel))
private theorem g115807 : Mixed 115808 115811 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s115811x0_1 : Sum (candidate 115811) 1 122 (-29) := checked (by decide +kernel)
private theorem p115811x0_1 : Sum (page 115811) 0 32 7909 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115811x1_2 : Sum (page 115811) 32 32 (-6417) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115811x2_3 : Sum (page 115811) 64 5 4394 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115811x1_3 : Sum (page 115811) 32 37 (-2023) := join (a:=32) (n:=32) (m:=5) (z:=(-6417)) (w:=4394) p115811x1_2 p115811x2_3
private theorem p115811x0_3 : Sum (page 115811) 0 69 5886 := join (a:=0) (n:=32) (m:=37) (z:=7909) (w:=(-2023)) p115811x0_1 p115811x1_3
private theorem r115811 : Mixed 115811 115812 := rect_one (certify (K:=122) (blocks:=69) (s:=(-29)) (t:=5886) (by decide +kernel) s115811x0_1 p115811x0_3 (by decide +kernel))
private theorem g115811 : Mixed 115812 115823 := from_sparse (skip_interval (n:=11) (w:=0x81204058081a08018096604) (by decide +kernel))
private theorem s115823x0_1 : Sum (candidate 115823) 1 122 (-38) := checked (by decide +kernel)
private theorem p115823x0_1 : Sum (page 115823) 0 32 7890 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115823x1_2 : Sum (page 115823) 32 32 (-6395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115823x2_3 : Sum (page 115823) 64 5 4400 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115823x1_3 : Sum (page 115823) 32 37 (-1995) := join (a:=32) (n:=32) (m:=5) (z:=(-6395)) (w:=4400) p115823x1_2 p115823x2_3
private theorem p115823x0_3 : Sum (page 115823) 0 69 5895 := join (a:=0) (n:=32) (m:=37) (z:=7890) (w:=(-1995)) p115823x0_1 p115823x1_3
private theorem r115823 : Mixed 115823 115824 := rect_one (certify (K:=122) (blocks:=69) (s:=(-38)) (t:=5895) (by decide +kernel) s115823x0_1 p115823x0_3 (by decide +kernel))
private theorem g115823 : Mixed 115824 115831 := from_sparse (skip_interval (n:=7) (w:=0x80e04018083210) (by decide +kernel))
private theorem s115831x0_1 : Sum (candidate 115831) 1 122 (-43) := checked (by decide +kernel)
private theorem p115831x0_1 : Sum (page 115831) 0 32 7899 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115831x1_2 : Sum (page 115831) 32 32 (-6403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115831x2_3 : Sum (page 115831) 64 5 4404 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115831x1_3 : Sum (page 115831) 32 37 (-1999) := join (a:=32) (n:=32) (m:=5) (z:=(-6403)) (w:=4404) p115831x1_2 p115831x2_3
private theorem p115831x0_3 : Sum (page 115831) 0 69 5900 := join (a:=0) (n:=32) (m:=37) (z:=7899) (w:=(-1999)) p115831x0_1 p115831x1_3
private theorem r115831 : Mixed 115831 115832 := rect_one (certify (K:=122) (blocks:=69) (s:=(-43)) (t:=5900) (by decide +kernel) s115831x0_1 p115831x0_3 (by decide +kernel))
private theorem g115831 : Mixed 115832 115837 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s115837x0_1 : Sum (candidate 115837) 1 122 (-50) := checked (by decide +kernel)
private theorem p115837x0_1 : Sum (page 115837) 0 32 7894 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115837x1_2 : Sum (page 115837) 32 32 (-6399) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115837x2_3 : Sum (page 115837) 64 5 4412 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115837x1_3 : Sum (page 115837) 32 37 (-1987) := join (a:=32) (n:=32) (m:=5) (z:=(-6399)) (w:=4412) p115837x1_2 p115837x2_3
private theorem p115837x0_3 : Sum (page 115837) 0 69 5907 := join (a:=0) (n:=32) (m:=37) (z:=7894) (w:=(-1987)) p115837x0_1 p115837x1_3
private theorem r115837 : Mixed 115837 115838 := rect_one (certify (K:=122) (blocks:=69) (s:=(-50)) (t:=5907) (by decide +kernel) s115837x0_1 p115837x0_3 (by decide +kernel))
private theorem g115837 : Mixed 115838 115849 := from_sparse (skip_interval (n:=11) (w:=0x203e02018100e0205a001202) (by decide +kernel))
private theorem s115849x0_1 : Sum (candidate 115849) 1 122 (-38) := checked (by decide +kernel)
private theorem p115849x0_1 : Sum (page 115849) 0 32 7887 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115849x1_2 : Sum (page 115849) 32 32 (-6397) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115849x2_3 : Sum (page 115849) 64 5 4405 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115849x1_3 : Sum (page 115849) 32 37 (-1992) := join (a:=32) (n:=32) (m:=5) (z:=(-6397)) (w:=4405) p115849x1_2 p115849x2_3
private theorem p115849x0_3 : Sum (page 115849) 0 69 5895 := join (a:=0) (n:=32) (m:=37) (z:=7887) (w:=(-1992)) p115849x0_1 p115849x1_3
private theorem r115849 : Mixed 115849 115850 := rect_one (certify (K:=122) (blocks:=69) (s:=(-38)) (t:=5895) (by decide +kernel) s115849x0_1 p115849x0_3 (by decide +kernel))
private theorem g115849 : Mixed 115850 115853 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s115853x0_1 : Sum (candidate 115853) 1 122 (-35) := checked (by decide +kernel)
private theorem p115853x0_1 : Sum (page 115853) 0 32 7898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115853x1_2 : Sum (page 115853) 32 32 (-6409) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115853x2_3 : Sum (page 115853) 64 5 4403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115853x1_3 : Sum (page 115853) 32 37 (-2006) := join (a:=32) (n:=32) (m:=5) (z:=(-6409)) (w:=4403) p115853x1_2 p115853x2_3
private theorem p115853x0_3 : Sum (page 115853) 0 69 5892 := join (a:=0) (n:=32) (m:=37) (z:=7898) (w:=(-2006)) p115853x0_1 p115853x1_3
private theorem r115853 : Mixed 115853 115854 := rect_one (certify (K:=122) (blocks:=69) (s:=(-35)) (t:=5892) (by decide +kernel) s115853x0_1 p115853x0_3 (by decide +kernel))
private theorem g115853 : Mixed 115854 115859 := from_sparse (skip_interval (n:=5) (w:=0x20d8400a02) (by decide +kernel))
private theorem s115859x0_1 : Sum (candidate 115859) 1 122 (-29) := checked (by decide +kernel)
private theorem p115859x0_1 : Sum (page 115859) 0 32 7905 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115859x1_2 : Sum (page 115859) 32 32 (-6416) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115859x2_3 : Sum (page 115859) 64 5 4397 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115859x1_3 : Sum (page 115859) 32 37 (-2019) := join (a:=32) (n:=32) (m:=5) (z:=(-6416)) (w:=4397) p115859x1_2 p115859x2_3
private theorem p115859x0_3 : Sum (page 115859) 0 69 5886 := join (a:=0) (n:=32) (m:=37) (z:=7905) (w:=(-2019)) p115859x0_1 p115859x1_3
private theorem r115859 : Mixed 115859 115860 := rect_one (certify (K:=122) (blocks:=69) (s:=(-29)) (t:=5886) (by decide +kernel) s115859x0_1 p115859x0_3 (by decide +kernel))
private theorem g115859 : Mixed 115860 115861 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s115861x0_1 : Sum (candidate 115861) 1 122 (-33) := checked (by decide +kernel)
private theorem p115861x0_1 : Sum (page 115861) 0 32 7908 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115861x1_2 : Sum (page 115861) 32 32 (-6412) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115861x2_3 : Sum (page 115861) 64 5 4394 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115861x1_3 : Sum (page 115861) 32 37 (-2018) := join (a:=32) (n:=32) (m:=5) (z:=(-6412)) (w:=4394) p115861x1_2 p115861x2_3
private theorem p115861x0_3 : Sum (page 115861) 0 69 5890 := join (a:=0) (n:=32) (m:=37) (z:=7908) (w:=(-2018)) p115861x0_1 p115861x1_3
private theorem r115861 : Mixed 115861 115862 := rect_one (certify (K:=122) (blocks:=69) (s:=(-33)) (t:=5890) (by decide +kernel) s115861x0_1 p115861x0_3 (by decide +kernel))
private theorem g115861 : Mixed 115862 115873 := from_sparse (skip_interval (n:=11) (w:=0x800e0201810da02028200602) (by decide +kernel))
private theorem s115873x0_1 : Sum (candidate 115873) 1 122 (-52) := checked (by decide +kernel)
private theorem p115873x0_1 : Sum (page 115873) 0 32 7942 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115873x1_2 : Sum (page 115873) 32 32 (-6420) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115873x2_3 : Sum (page 115873) 64 5 4387 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115873x1_3 : Sum (page 115873) 32 37 (-2033) := join (a:=32) (n:=32) (m:=5) (z:=(-6420)) (w:=4387) p115873x1_2 p115873x2_3
private theorem p115873x0_3 : Sum (page 115873) 0 69 5909 := join (a:=0) (n:=32) (m:=37) (z:=7942) (w:=(-2033)) p115873x0_1 p115873x1_3
private theorem r115873 : Mixed 115873 115874 := rect_one (certify (K:=122) (blocks:=69) (s:=(-52)) (t:=5909) (by decide +kernel) s115873x0_1 p115873x0_3 (by decide +kernel))
private theorem g115873 : Mixed 115874 115877 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s115877x0_1 : Sum (candidate 115877) 1 122 (-54) := checked (by decide +kernel)
private theorem p115877x0_1 : Sum (page 115877) 0 32 7947 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115877x1_2 : Sum (page 115877) 32 32 (-6422) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115877x2_3 : Sum (page 115877) 64 5 4386 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115877x1_3 : Sum (page 115877) 32 37 (-2036) := join (a:=32) (n:=32) (m:=5) (z:=(-6422)) (w:=4386) p115877x1_2 p115877x2_3
private theorem p115877x0_3 : Sum (page 115877) 0 69 5911 := join (a:=0) (n:=32) (m:=37) (z:=7947) (w:=(-2036)) p115877x0_1 p115877x1_3
private theorem r115877 : Mixed 115877 115878 := rect_one (certify (K:=122) (blocks:=69) (s:=(-54)) (t:=5911) (by decide +kernel) s115877x0_1 p115877x0_3 (by decide +kernel))
private theorem g115877 : Mixed 115878 115879 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s115879x0_1 : Sum (candidate 115879) 1 122 (-62) := checked (by decide +kernel)
private theorem p115879x0_1 : Sum (page 115879) 0 32 7957 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115879x1_2 : Sum (page 115879) 32 32 (-6423) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115879x2_3 : Sum (page 115879) 64 5 4385 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115879x1_3 : Sum (page 115879) 32 37 (-2038) := join (a:=32) (n:=32) (m:=5) (z:=(-6423)) (w:=4385) p115879x1_2 p115879x2_3
private theorem p115879x0_3 : Sum (page 115879) 0 69 5919 := join (a:=0) (n:=32) (m:=37) (z:=7957) (w:=(-2038)) p115879x0_1 p115879x1_3
private theorem r115879 : Mixed 115879 115880 := rect_one (certify (K:=122) (blocks:=69) (s:=(-62)) (t:=5919) (by decide +kernel) s115879x0_1 p115879x0_3 (by decide +kernel))
private theorem g115879 : Mixed 115880 115883 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s115883x0_1 : Sum (candidate 115883) 1 122 (-71) := checked (by decide +kernel)
private theorem p115883x0_1 : Sum (page 115883) 0 32 7954 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115883x1_2 : Sum (page 115883) 32 32 (-6413) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115883x2_3 : Sum (page 115883) 64 5 4387 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115883x1_3 : Sum (page 115883) 32 37 (-2026) := join (a:=32) (n:=32) (m:=5) (z:=(-6413)) (w:=4387) p115883x1_2 p115883x2_3
private theorem p115883x0_3 : Sum (page 115883) 0 69 5928 := join (a:=0) (n:=32) (m:=37) (z:=7954) (w:=(-2026)) p115883x0_1 p115883x1_3
private theorem r115883 : Mixed 115883 115884 := rect_one (certify (K:=122) (blocks:=69) (s:=(-71)) (t:=5928) (by decide +kernel) s115883x0_1 p115883x0_3 (by decide +kernel))
private theorem g115883 : Mixed 115884 115891 := from_sparse (skip_interval (n:=7) (w:=0xa4210018080a04) (by decide +kernel))
private theorem s115891x0_1 : Sum (candidate 115891) 1 122 (-76) := checked (by decide +kernel)
private theorem p115891x0_1 : Sum (page 115891) 0 32 7963 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115891x1_2 : Sum (page 115891) 32 32 (-6424) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115891x2_3 : Sum (page 115891) 64 5 4394 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115891x1_3 : Sum (page 115891) 32 37 (-2030) := join (a:=32) (n:=32) (m:=5) (z:=(-6424)) (w:=4394) p115891x1_2 p115891x2_3
private theorem p115891x0_3 : Sum (page 115891) 0 69 5933 := join (a:=0) (n:=32) (m:=37) (z:=7963) (w:=(-2030)) p115891x0_1 p115891x1_3
private theorem r115891 : Mixed 115891 115892 := rect_one (certify (K:=122) (blocks:=69) (s:=(-76)) (t:=5933) (by decide +kernel) s115891x0_1 p115891x0_3 (by decide +kernel))
private theorem g115891 : Mixed 115892 115901 := from_sparse (skip_interval (n:=9) (w:=0x4018082e08028081204) (by decide +kernel))
private theorem s115901x0_1 : Sum (candidate 115901) 1 122 (-98) := checked (by decide +kernel)
private theorem p115901x0_1 : Sum (page 115901) 0 32 7978 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115901x1_2 : Sum (page 115901) 32 32 (-6425) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115901x2_3 : Sum (page 115901) 64 5 4402 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115901x1_3 : Sum (page 115901) 32 37 (-2023) := join (a:=32) (n:=32) (m:=5) (z:=(-6425)) (w:=4402) p115901x1_2 p115901x2_3
private theorem p115901x0_3 : Sum (page 115901) 0 69 5955 := join (a:=0) (n:=32) (m:=37) (z:=7978) (w:=(-2023)) p115901x0_1 p115901x1_3
private theorem r115901 : Mixed 115901 115902 := rect_one (certify (K:=122) (blocks:=69) (s:=(-98)) (t:=5955) (by decide +kernel) s115901x0_1 p115901x0_3 (by decide +kernel))
private theorem g115901 : Mixed 115902 115903 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s115903x0_1 : Sum (candidate 115903) 1 122 (-96) := checked (by decide +kernel)
private theorem p115903x0_1 : Sum (page 115903) 0 32 7972 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115903x1_2 : Sum (page 115903) 32 32 (-6418) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115903x2_3 : Sum (page 115903) 64 5 4399 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115903x1_3 : Sum (page 115903) 32 37 (-2019) := join (a:=32) (n:=32) (m:=5) (z:=(-6418)) (w:=4399) p115903x1_2 p115903x2_3
private theorem p115903x0_3 : Sum (page 115903) 0 69 5953 := join (a:=0) (n:=32) (m:=37) (z:=7972) (w:=(-2019)) p115903x0_1 p115903x1_3
private theorem r115903 : Mixed 115903 115904 := rect_one (certify (K:=122) (blocks:=69) (s:=(-96)) (t:=5953) (by decide +kernel) s115903x0_1 p115903x0_3 (by decide +kernel))
private theorem g115903 : Mixed 115904 115931 := from_sparse (skip_interval (n:=27) (w:=0x81208038083204018081a10098080604028080e081a8083e04058080640) (by decide +kernel))
private theorem s115931x0_1 : Sum (candidate 115931) 1 122 (-51) := checked (by decide +kernel)
private theorem p115931x0_1 : Sum (page 115931) 0 32 7938 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115931x1_2 : Sum (page 115931) 32 32 (-6431) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115931x2_3 : Sum (page 115931) 64 5 4401 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115931x1_3 : Sum (page 115931) 32 37 (-2030) := join (a:=32) (n:=32) (m:=5) (z:=(-6431)) (w:=4401) p115931x1_2 p115931x2_3
private theorem p115931x0_3 : Sum (page 115931) 0 69 5908 := join (a:=0) (n:=32) (m:=37) (z:=7938) (w:=(-2030)) p115931x0_1 p115931x1_3
private theorem r115931 : Mixed 115931 115932 := rect_one (certify (K:=122) (blocks:=69) (s:=(-51)) (t:=5908) (by decide +kernel) s115931x0_1 p115931x0_3 (by decide +kernel))
private theorem g115931 : Mixed 115932 115933 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s115933x0_1 : Sum (candidate 115933) 1 122 (-67) := checked (by decide +kernel)
private theorem p115933x0_1 : Sum (page 115933) 0 32 7936 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115933x1_2 : Sum (page 115933) 32 32 (-6415) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115933x2_3 : Sum (page 115933) 64 5 4403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115933x1_3 : Sum (page 115933) 32 37 (-2012) := join (a:=32) (n:=32) (m:=5) (z:=(-6415)) (w:=4403) p115933x1_2 p115933x2_3
private theorem p115933x0_3 : Sum (page 115933) 0 69 5924 := join (a:=0) (n:=32) (m:=37) (z:=7936) (w:=(-2012)) p115933x0_1 p115933x1_3
private theorem r115933 : Mixed 115933 115934 := rect_one (certify (K:=122) (blocks:=69) (s:=(-67)) (t:=5924) (by decide +kernel) s115933x0_1 p115933x0_3 (by decide +kernel))
private theorem g115933 : Mixed 115934 115963 := from_sparse (skip_interval (n:=29) (w:=0x21e8200602088100a02018401602178101202028202e02018121a025f8800602) (by decide +kernel))
private theorem s115963x0_1 : Sum (candidate 115963) 1 122 (-58) := checked (by decide +kernel)
private theorem p115963x0_1 : Sum (page 115963) 0 32 7933 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115963x1_2 : Sum (page 115963) 32 32 (-6443) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115963x2_3 : Sum (page 115963) 64 5 4425 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115963x1_3 : Sum (page 115963) 32 37 (-2018) := join (a:=32) (n:=32) (m:=5) (z:=(-6443)) (w:=4425) p115963x1_2 p115963x2_3
private theorem p115963x0_3 : Sum (page 115963) 0 69 5915 := join (a:=0) (n:=32) (m:=37) (z:=7933) (w:=(-2018)) p115963x0_1 p115963x1_3
private theorem r115963 : Mixed 115963 115964 := rect_one (certify (K:=122) (blocks:=69) (s:=(-58)) (t:=5915) (by decide +kernel) s115963x0_1 p115963x0_3 (by decide +kernel))
private theorem g115963 : Mixed 115964 115979 := from_sparse (skip_interval (n:=15) (w:=0x806080c8081604018080f002c8083604) (by decide +kernel))
private theorem s115979x0_1 : Sum (candidate 115979) 1 122 (-75) := checked (by decide +kernel)
private theorem p115979x0_1 : Sum (page 115979) 0 32 7924 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115979x1_2 : Sum (page 115979) 32 32 (-6419) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115979x2_3 : Sum (page 115979) 64 5 4427 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115979x1_3 : Sum (page 115979) 32 37 (-1992) := join (a:=32) (n:=32) (m:=5) (z:=(-6419)) (w:=4427) p115979x1_2 p115979x2_3
private theorem p115979x0_3 : Sum (page 115979) 0 69 5932 := join (a:=0) (n:=32) (m:=37) (z:=7924) (w:=(-1992)) p115979x0_1 p115979x1_3
private theorem r115979 : Mixed 115979 115980 := rect_one (certify (K:=122) (blocks:=69) (s:=(-75)) (t:=5932) (by decide +kernel) s115979x0_1 p115979x0_3 (by decide +kernel))
private theorem g115979 : Mixed 115980 115981 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s115981x0_1 : Sum (candidate 115981) 1 122 (-76) := checked (by decide +kernel)
private theorem p115981x0_1 : Sum (page 115981) 0 32 7921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115981x1_2 : Sum (page 115981) 32 32 (-6412) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115981x2_3 : Sum (page 115981) 64 5 4424 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115981x1_3 : Sum (page 115981) 32 37 (-1988) := join (a:=32) (n:=32) (m:=5) (z:=(-6412)) (w:=4424) p115981x1_2 p115981x2_3
private theorem p115981x0_3 : Sum (page 115981) 0 69 5933 := join (a:=0) (n:=32) (m:=37) (z:=7921) (w:=(-1988)) p115981x0_1 p115981x1_3
private theorem r115981 : Mixed 115981 115982 := rect_one (certify (K:=122) (blocks:=69) (s:=(-76)) (t:=5933) (by decide +kernel) s115981x0_1 p115981x0_3 (by decide +kernel))
private theorem g115981 : Mixed 115982 115987 := from_sparse (skip_interval (n:=5) (w:=0x2028401202) (by decide +kernel))
private theorem s115987x0_1 : Sum (candidate 115987) 1 122 (-52) := checked (by decide +kernel)
private theorem p115987x0_1 : Sum (page 115987) 0 32 7905 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115987x1_2 : Sum (page 115987) 32 32 (-6406) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115987x2_3 : Sum (page 115987) 64 5 4410 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p115987x1_3 : Sum (page 115987) 32 37 (-1996) := join (a:=32) (n:=32) (m:=5) (z:=(-6406)) (w:=4410) p115987x1_2 p115987x2_3
private theorem p115987x0_3 : Sum (page 115987) 0 69 5909 := join (a:=0) (n:=32) (m:=37) (z:=7905) (w:=(-1996)) p115987x0_1 p115987x1_3
private theorem r115987 : Mixed 115987 115988 := rect_one (certify (K:=122) (blocks:=69) (s:=(-52)) (t:=5909) (by decide +kernel) s115987x0_1 p115987x0_3 (by decide +kernel))
private theorem g115987 : Mixed 115988 116009 := from_sparse (skip_interval (n:=21) (w:=0x8018080a049b8081220068080e04018098208088080604) (by decide +kernel))
private theorem s116009x0_1 : Sum (candidate 116009) 1 121 (-103) := checked (by decide +kernel)
private theorem p116009x0_1 : Sum (page 116009) 0 32 7888 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116009x1_2 : Sum (page 116009) 32 32 (-6370) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116009x2_3 : Sum (page 116009) 64 5 4394 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116009x1_3 : Sum (page 116009) 32 37 (-1976) := join (a:=32) (n:=32) (m:=5) (z:=(-6370)) (w:=4394) p116009x1_2 p116009x2_3
private theorem p116009x0_3 : Sum (page 116009) 0 69 5912 := join (a:=0) (n:=32) (m:=37) (z:=7888) (w:=(-1976)) p116009x0_1 p116009x1_3
private theorem r116009 : Mixed 116009 116010 := rect_one (certify (K:=121) (blocks:=69) (s:=(-103)) (t:=5912) (by decide +kernel) s116009x0_1 p116009x0_3 (by decide +kernel))
private theorem g116009 : Mixed 116010 116027 := from_sparse (skip_interval (n:=17) (w:=0x2018213a025a8103602058400a02018100e02) (by decide +kernel))
private theorem s116027x0_1 : Sum (candidate 116027) 1 121 (-110) := checked (by decide +kernel)
private theorem p116027x0_1 : Sum (page 116027) 0 32 7898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116027x1_2 : Sum (page 116027) 32 32 (-6365) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116027x2_3 : Sum (page 116027) 64 5 4386 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116027x1_3 : Sum (page 116027) 32 37 (-1979) := join (a:=32) (n:=32) (m:=5) (z:=(-6365)) (w:=4386) p116027x1_2 p116027x2_3
private theorem p116027x0_3 : Sum (page 116027) 0 69 5919 := join (a:=0) (n:=32) (m:=37) (z:=7898) (w:=(-1979)) p116027x0_1 p116027x1_3
private theorem r116027 : Mixed 116027 116028 := rect_one (certify (K:=121) (blocks:=69) (s:=(-110)) (t:=5919) (by decide +kernel) s116027x0_1 p116027x0_3 (by decide +kernel))
private theorem g116027 : Mixed 116028 116041 := from_sparse (skip_interval (n:=13) (w:=0x8038081204028082640018083a04) (by decide +kernel))
private theorem s116041x0_1 : Sum (candidate 116041) 1 121 (-125) := checked (by decide +kernel)
private theorem p116041x0_1 : Sum (page 116041) 0 32 7913 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116041x1_2 : Sum (page 116041) 32 32 (-6357) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116041x2_3 : Sum (page 116041) 64 5 4378 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116041x1_3 : Sum (page 116041) 32 37 (-1979) := join (a:=32) (n:=32) (m:=5) (z:=(-6357)) (w:=4378) p116041x1_2 p116041x2_3
private theorem p116041x0_3 : Sum (page 116041) 0 69 5934 := join (a:=0) (n:=32) (m:=37) (z:=7913) (w:=(-1979)) p116041x0_1 p116041x1_3
private theorem r116041 : Mixed 116041 116042 := rect_one (certify (K:=121) (blocks:=69) (s:=(-125)) (t:=5934) (by decide +kernel) s116041x0_1 p116041x0_3 (by decide +kernel))
private theorem g116041 : Mixed 116042 116047 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s116047x0_1 : Sum (candidate 116047) 1 121 (-111) := checked (by decide +kernel)
private theorem p116047x0_1 : Sum (page 116047) 0 32 7936 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116047x1_2 : Sum (page 116047) 32 32 (-6390) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116047x2_3 : Sum (page 116047) 64 5 4374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116047x1_3 : Sum (page 116047) 32 37 (-2016) := join (a:=32) (n:=32) (m:=5) (z:=(-6390)) (w:=4374) p116047x1_2 p116047x2_3
private theorem p116047x0_3 : Sum (page 116047) 0 69 5920 := join (a:=0) (n:=32) (m:=37) (z:=7936) (w:=(-2016)) p116047x0_1 p116047x1_3
private theorem r116047 : Mixed 116047 116048 := rect_one (certify (K:=121) (blocks:=69) (s:=(-111)) (t:=5920) (by decide +kernel) s116047x0_1 p116047x0_3 (by decide +kernel))
private theorem g116047 : Mixed 116048 116089 := from_sparse (skip_interval (n:=41) (w:=0x80e8080604058086210018081a040c808a208098084a04018080a208a8080604088085608048080e04068080610) (by decide +kernel))
private theorem s116089x0_1 : Sum (candidate 116089) 1 121 (-103) := checked (by decide +kernel)
private theorem p116089x0_1 : Sum (page 116089) 0 32 7950 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116089x1_2 : Sum (page 116089) 32 32 (-6419) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116089x2_3 : Sum (page 116089) 64 5 4381 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116089x1_3 : Sum (page 116089) 32 37 (-2038) := join (a:=32) (n:=32) (m:=5) (z:=(-6419)) (w:=4381) p116089x1_2 p116089x2_3
private theorem p116089x0_3 : Sum (page 116089) 0 69 5912 := join (a:=0) (n:=32) (m:=37) (z:=7950) (w:=(-2038)) p116089x0_1 p116089x1_3
private theorem r116089 : Mixed 116089 116090 := rect_one (certify (K:=121) (blocks:=69) (s:=(-103)) (t:=5912) (by decide +kernel) s116089x0_1 p116089x0_3 (by decide +kernel))
private theorem g116089 : Mixed 116090 116099 := from_sparse (skip_interval (n:=9) (w:=0x201a000a02088101202) (by decide +kernel))
private theorem s116099x0_1 : Sum (candidate 116099) 1 121 (-133) := checked (by decide +kernel)
private theorem p116099x0_1 : Sum (page 116099) 0 32 7958 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116099x1_2 : Sum (page 116099) 32 32 (-6388) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116099x2_3 : Sum (page 116099) 64 5 4372 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116099x1_3 : Sum (page 116099) 32 37 (-2016) := join (a:=32) (n:=32) (m:=5) (z:=(-6388)) (w:=4372) p116099x1_2 p116099x2_3
private theorem p116099x0_3 : Sum (page 116099) 0 69 5942 := join (a:=0) (n:=32) (m:=37) (z:=7958) (w:=(-2016)) p116099x0_1 p116099x1_3
private theorem r116099 : Mixed 116099 116100 := rect_one (certify (K:=121) (blocks:=69) (s:=(-133)) (t:=5942) (by decide +kernel) s116099x0_1 p116099x0_3 (by decide +kernel))
private theorem g116099 : Mixed 116100 116101 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s116101x0_1 : Sum (candidate 116101) 1 121 (-145) := checked (by decide +kernel)
private theorem p116101x0_1 : Sum (page 116101) 0 32 7963 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116101x1_2 : Sum (page 116101) 32 32 (-6374) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116101x2_3 : Sum (page 116101) 64 5 4365 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116101x1_3 : Sum (page 116101) 32 37 (-2009) := join (a:=32) (n:=32) (m:=5) (z:=(-6374)) (w:=4365) p116101x1_2 p116101x2_3
private theorem p116101x0_3 : Sum (page 116101) 0 69 5954 := join (a:=0) (n:=32) (m:=37) (z:=7963) (w:=(-2009)) p116101x0_1 p116101x1_3
private theorem r116101 : Mixed 116101 116102 := rect_one (certify (K:=121) (blocks:=69) (s:=(-145)) (t:=5954) (by decide +kernel) s116101x0_1 p116101x0_3 (by decide +kernel))
private theorem g116101 : Mixed 116102 116107 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s116107x0_1 : Sum (candidate 116107) 1 121 (-143) := checked (by decide +kernel)
private theorem p116107x0_1 : Sum (page 116107) 0 32 7945 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116107x1_2 : Sum (page 116107) 32 32 (-6357) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116107x2_3 : Sum (page 116107) 64 5 4364 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116107x1_3 : Sum (page 116107) 32 37 (-1993) := join (a:=32) (n:=32) (m:=5) (z:=(-6357)) (w:=4364) p116107x1_2 p116107x2_3
private theorem p116107x0_3 : Sum (page 116107) 0 69 5952 := join (a:=0) (n:=32) (m:=37) (z:=7945) (w:=(-1993)) p116107x0_1 p116107x1_3
private theorem r116107 : Mixed 116107 116108 := rect_one (certify (K:=121) (blocks:=69) (s:=(-143)) (t:=5952) (by decide +kernel) s116107x0_1 p116107x0_3 (by decide +kernel))
private theorem g116107 : Mixed 116108 116113 := from_sparse (skip_interval (n:=5) (w:=0x10218081204) (by decide +kernel))
private theorem s116113x0_1 : Sum (candidate 116113) 1 121 (-137) := checked (by decide +kernel)
private theorem p116113x0_1 : Sum (page 116113) 0 32 7953 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116113x1_2 : Sum (page 116113) 32 32 (-6377) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116113x2_3 : Sum (page 116113) 64 5 4370 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116113x1_3 : Sum (page 116113) 32 37 (-2007) := join (a:=32) (n:=32) (m:=5) (z:=(-6377)) (w:=4370) p116113x1_2 p116113x2_3
private theorem p116113x0_3 : Sum (page 116113) 0 69 5946 := join (a:=0) (n:=32) (m:=37) (z:=7953) (w:=(-2007)) p116113x0_1 p116113x1_3
private theorem r116113 : Mixed 116113 116114 := rect_one (certify (K:=121) (blocks:=69) (s:=(-137)) (t:=5946) (by decide +kernel) s116113x0_1 p116113x0_3 (by decide +kernel))
private theorem g116113 : Mixed 116114 116131 := from_sparse (skip_interval (n:=17) (w:=0x20688036023e8100e02018212e02298100602) (by decide +kernel))
private theorem s116131x0_1 : Sum (candidate 116131) 1 121 (-114) := checked (by decide +kernel)
private theorem p116131x0_1 : Sum (page 116131) 0 32 7950 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116131x1_2 : Sum (page 116131) 32 32 (-6395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116131x2_3 : Sum (page 116131) 64 5 4368 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116131x1_3 : Sum (page 116131) 32 37 (-2027) := join (a:=32) (n:=32) (m:=5) (z:=(-6395)) (w:=4368) p116131x1_2 p116131x2_3
private theorem p116131x0_3 : Sum (page 116131) 0 69 5923 := join (a:=0) (n:=32) (m:=37) (z:=7950) (w:=(-2027)) p116131x0_1 p116131x1_3
private theorem r116131 : Mixed 116131 116132 := rect_one (certify (K:=121) (blocks:=69) (s:=(-114)) (t:=5923) (by decide +kernel) s116131x0_1 p116131x0_3 (by decide +kernel))
private theorem g116131 : Mixed 116132 116141 := from_sparse (skip_interval (n:=9) (w:=0x4018080e08028080604) (by decide +kernel))
private theorem s116141x0_1 : Sum (candidate 116141) 1 121 (-97) := checked (by decide +kernel)
private theorem p116141x0_1 : Sum (page 116141) 0 32 7926 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116141x1_2 : Sum (page 116141) 32 32 (-6399) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116141x2_3 : Sum (page 116141) 64 5 4379 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116141x1_3 : Sum (page 116141) 32 37 (-2020) := join (a:=32) (n:=32) (m:=5) (z:=(-6399)) (w:=4379) p116141x1_2 p116141x2_3
private theorem p116141x0_3 : Sum (page 116141) 0 69 5906 := join (a:=0) (n:=32) (m:=37) (z:=7926) (w:=(-2020)) p116141x0_1 p116141x1_3
private theorem r116141 : Mixed 116141 116142 := rect_one (certify (K:=121) (blocks:=69) (s:=(-97)) (t:=5906) (by decide +kernel) s116141x0_1 p116141x0_3 (by decide +kernel))
private theorem g116141 : Mixed 116142 116159 := from_sparse (skip_interval (n:=17) (w:=0x2018100a02148200602058102602048404a02) (by decide +kernel))
private theorem s116159x0_1 : Sum (candidate 116159) 1 121 (-79) := checked (by decide +kernel)
private theorem p116159x0_1 : Sum (page 116159) 0 32 7893 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116159x1_2 : Sum (page 116159) 32 32 (-6392) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116159x2_3 : Sum (page 116159) 64 5 4387 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p116159x1_3 : Sum (page 116159) 32 37 (-2005) := join (a:=32) (n:=32) (m:=5) (z:=(-6392)) (w:=4387) p116159x1_2 p116159x2_3
private theorem p116159x0_3 : Sum (page 116159) 0 69 5888 := join (a:=0) (n:=32) (m:=37) (z:=7893) (w:=(-2005)) p116159x0_1 p116159x1_3
private theorem r116159 : Mixed 116159 116160 := rect_one (certify (K:=121) (blocks:=69) (s:=(-79)) (t:=5888) (by decide +kernel) s116159x0_1 p116159x0_3 (by decide +kernel))
private theorem g116159 : Mixed 116160 116167 := from_sparse (skip_interval (n:=7) (w:=0x80a04048082240) (by decide +kernel))
private theorem h0_1 : Mixed 115679 115680 := r115679
private theorem h1_2 : Mixed 115680 115693 := g115679
private theorem h2_3 : Mixed 115693 115694 := r115693
private theorem h1_3 : Mixed 115680 115694 := mixed_join (b:=115693) h1_2 h2_3
private theorem h0_3 : Mixed 115679 115694 := mixed_join (b:=115680) h0_1 h1_3
private theorem h3_4 : Mixed 115694 115727 := g115693
private theorem h4_5 : Mixed 115727 115728 := r115727
private theorem h5_6 : Mixed 115728 115733 := g115727
private theorem h4_6 : Mixed 115727 115733 := mixed_join (b:=115728) h4_5 h5_6
private theorem h3_6 : Mixed 115694 115733 := mixed_join (b:=115727) h3_4 h4_6
private theorem h0_6 : Mixed 115679 115733 := mixed_join (b:=115694) h0_3 h3_6
private theorem h6_7 : Mixed 115733 115734 := r115733
private theorem h7_8 : Mixed 115734 115741 := g115733
private theorem h8_9 : Mixed 115741 115742 := r115741
private theorem h7_9 : Mixed 115734 115742 := mixed_join (b:=115741) h7_8 h8_9
private theorem h6_9 : Mixed 115733 115742 := mixed_join (b:=115734) h6_7 h7_9
private theorem h9_10 : Mixed 115742 115751 := g115741
private theorem h10_11 : Mixed 115751 115752 := r115751
private theorem h11_12 : Mixed 115752 115757 := g115751
private theorem h10_12 : Mixed 115751 115757 := mixed_join (b:=115752) h10_11 h11_12
private theorem h9_12 : Mixed 115742 115757 := mixed_join (b:=115751) h9_10 h10_12
private theorem h6_12 : Mixed 115733 115757 := mixed_join (b:=115742) h6_9 h9_12
private theorem h0_12 : Mixed 115679 115757 := mixed_join (b:=115733) h0_6 h6_12
private theorem h12_13 : Mixed 115757 115758 := r115757
private theorem h13_14 : Mixed 115758 115763 := g115757
private theorem h14_15 : Mixed 115763 115764 := r115763
private theorem h13_15 : Mixed 115758 115764 := mixed_join (b:=115763) h13_14 h14_15
private theorem h12_15 : Mixed 115757 115764 := mixed_join (b:=115758) h12_13 h13_15
private theorem h15_16 : Mixed 115764 115769 := g115763
private theorem h16_17 : Mixed 115769 115770 := r115769
private theorem h17_18 : Mixed 115770 115771 := g115769
private theorem h16_18 : Mixed 115769 115771 := mixed_join (b:=115770) h16_17 h17_18
private theorem h15_18 : Mixed 115764 115771 := mixed_join (b:=115769) h15_16 h16_18
private theorem h12_18 : Mixed 115757 115771 := mixed_join (b:=115764) h12_15 h15_18
private theorem h18_19 : Mixed 115771 115772 := r115771
private theorem h19_20 : Mixed 115772 115777 := g115771
private theorem h20_21 : Mixed 115777 115778 := r115777
private theorem h19_21 : Mixed 115772 115778 := mixed_join (b:=115777) h19_20 h20_21
private theorem h18_21 : Mixed 115771 115778 := mixed_join (b:=115772) h18_19 h19_21
private theorem h21_22 : Mixed 115778 115781 := g115777
private theorem h22_23 : Mixed 115781 115782 := r115781
private theorem h23_24 : Mixed 115782 115783 := g115781
private theorem h22_24 : Mixed 115781 115783 := mixed_join (b:=115782) h22_23 h23_24
private theorem h21_24 : Mixed 115778 115783 := mixed_join (b:=115781) h21_22 h22_24
private theorem h18_24 : Mixed 115771 115783 := mixed_join (b:=115778) h18_21 h21_24
private theorem h12_24 : Mixed 115757 115783 := mixed_join (b:=115771) h12_18 h18_24
private theorem h0_24 : Mixed 115679 115783 := mixed_join (b:=115757) h0_12 h12_24
private theorem h24_25 : Mixed 115783 115784 := r115783
private theorem h25_26 : Mixed 115784 115793 := g115783
private theorem h26_27 : Mixed 115793 115794 := r115793
private theorem h25_27 : Mixed 115784 115794 := mixed_join (b:=115793) h25_26 h26_27
private theorem h24_27 : Mixed 115783 115794 := mixed_join (b:=115784) h24_25 h25_27
private theorem h27_28 : Mixed 115794 115807 := g115793
private theorem h28_29 : Mixed 115807 115808 := r115807
private theorem h29_30 : Mixed 115808 115811 := g115807
private theorem h28_30 : Mixed 115807 115811 := mixed_join (b:=115808) h28_29 h29_30
private theorem h27_30 : Mixed 115794 115811 := mixed_join (b:=115807) h27_28 h28_30
private theorem h24_30 : Mixed 115783 115811 := mixed_join (b:=115794) h24_27 h27_30
private theorem h30_31 : Mixed 115811 115812 := r115811
private theorem h31_32 : Mixed 115812 115823 := g115811
private theorem h32_33 : Mixed 115823 115824 := r115823
private theorem h31_33 : Mixed 115812 115824 := mixed_join (b:=115823) h31_32 h32_33
private theorem h30_33 : Mixed 115811 115824 := mixed_join (b:=115812) h30_31 h31_33
private theorem h33_34 : Mixed 115824 115831 := g115823
private theorem h34_35 : Mixed 115831 115832 := r115831
private theorem h35_36 : Mixed 115832 115837 := g115831
private theorem h34_36 : Mixed 115831 115837 := mixed_join (b:=115832) h34_35 h35_36
private theorem h33_36 : Mixed 115824 115837 := mixed_join (b:=115831) h33_34 h34_36
private theorem h30_36 : Mixed 115811 115837 := mixed_join (b:=115824) h30_33 h33_36
private theorem h24_36 : Mixed 115783 115837 := mixed_join (b:=115811) h24_30 h30_36
private theorem h36_37 : Mixed 115837 115838 := r115837
private theorem h37_38 : Mixed 115838 115849 := g115837
private theorem h38_39 : Mixed 115849 115850 := r115849
private theorem h37_39 : Mixed 115838 115850 := mixed_join (b:=115849) h37_38 h38_39
private theorem h36_39 : Mixed 115837 115850 := mixed_join (b:=115838) h36_37 h37_39
private theorem h39_40 : Mixed 115850 115853 := g115849
private theorem h40_41 : Mixed 115853 115854 := r115853
private theorem h41_42 : Mixed 115854 115859 := g115853
private theorem h40_42 : Mixed 115853 115859 := mixed_join (b:=115854) h40_41 h41_42
private theorem h39_42 : Mixed 115850 115859 := mixed_join (b:=115853) h39_40 h40_42
private theorem h36_42 : Mixed 115837 115859 := mixed_join (b:=115850) h36_39 h39_42
private theorem h42_43 : Mixed 115859 115860 := r115859
private theorem h43_44 : Mixed 115860 115861 := g115859
private theorem h44_45 : Mixed 115861 115862 := r115861
private theorem h43_45 : Mixed 115860 115862 := mixed_join (b:=115861) h43_44 h44_45
private theorem h42_45 : Mixed 115859 115862 := mixed_join (b:=115860) h42_43 h43_45
private theorem h45_46 : Mixed 115862 115873 := g115861
private theorem h46_47 : Mixed 115873 115874 := r115873
private theorem h47_48 : Mixed 115874 115877 := g115873
private theorem h46_48 : Mixed 115873 115877 := mixed_join (b:=115874) h46_47 h47_48
private theorem h45_48 : Mixed 115862 115877 := mixed_join (b:=115873) h45_46 h46_48
private theorem h42_48 : Mixed 115859 115877 := mixed_join (b:=115862) h42_45 h45_48
private theorem h36_48 : Mixed 115837 115877 := mixed_join (b:=115859) h36_42 h42_48
private theorem h24_48 : Mixed 115783 115877 := mixed_join (b:=115837) h24_36 h36_48
private theorem h0_48 : Mixed 115679 115877 := mixed_join (b:=115783) h0_24 h24_48
private theorem h48_49 : Mixed 115877 115878 := r115877
private theorem h49_50 : Mixed 115878 115879 := g115877
private theorem h50_51 : Mixed 115879 115880 := r115879
private theorem h49_51 : Mixed 115878 115880 := mixed_join (b:=115879) h49_50 h50_51
private theorem h48_51 : Mixed 115877 115880 := mixed_join (b:=115878) h48_49 h49_51
private theorem h51_52 : Mixed 115880 115883 := g115879
private theorem h52_53 : Mixed 115883 115884 := r115883
private theorem h53_54 : Mixed 115884 115891 := g115883
private theorem h52_54 : Mixed 115883 115891 := mixed_join (b:=115884) h52_53 h53_54
private theorem h51_54 : Mixed 115880 115891 := mixed_join (b:=115883) h51_52 h52_54
private theorem h48_54 : Mixed 115877 115891 := mixed_join (b:=115880) h48_51 h51_54
private theorem h54_55 : Mixed 115891 115892 := r115891
private theorem h55_56 : Mixed 115892 115901 := g115891
private theorem h56_57 : Mixed 115901 115902 := r115901
private theorem h55_57 : Mixed 115892 115902 := mixed_join (b:=115901) h55_56 h56_57
private theorem h54_57 : Mixed 115891 115902 := mixed_join (b:=115892) h54_55 h55_57
private theorem h57_58 : Mixed 115902 115903 := g115901
private theorem h58_59 : Mixed 115903 115904 := r115903
private theorem h59_60 : Mixed 115904 115931 := g115903
private theorem h58_60 : Mixed 115903 115931 := mixed_join (b:=115904) h58_59 h59_60
private theorem h57_60 : Mixed 115902 115931 := mixed_join (b:=115903) h57_58 h58_60
private theorem h54_60 : Mixed 115891 115931 := mixed_join (b:=115902) h54_57 h57_60
private theorem h48_60 : Mixed 115877 115931 := mixed_join (b:=115891) h48_54 h54_60
private theorem h60_61 : Mixed 115931 115932 := r115931
private theorem h61_62 : Mixed 115932 115933 := g115931
private theorem h62_63 : Mixed 115933 115934 := r115933
private theorem h61_63 : Mixed 115932 115934 := mixed_join (b:=115933) h61_62 h62_63
private theorem h60_63 : Mixed 115931 115934 := mixed_join (b:=115932) h60_61 h61_63
private theorem h63_64 : Mixed 115934 115963 := g115933
private theorem h64_65 : Mixed 115963 115964 := r115963
private theorem h65_66 : Mixed 115964 115979 := g115963
private theorem h64_66 : Mixed 115963 115979 := mixed_join (b:=115964) h64_65 h65_66
private theorem h63_66 : Mixed 115934 115979 := mixed_join (b:=115963) h63_64 h64_66
private theorem h60_66 : Mixed 115931 115979 := mixed_join (b:=115934) h60_63 h63_66
private theorem h66_67 : Mixed 115979 115980 := r115979
private theorem h67_68 : Mixed 115980 115981 := g115979
private theorem h68_69 : Mixed 115981 115982 := r115981
private theorem h67_69 : Mixed 115980 115982 := mixed_join (b:=115981) h67_68 h68_69
private theorem h66_69 : Mixed 115979 115982 := mixed_join (b:=115980) h66_67 h67_69
private theorem h69_70 : Mixed 115982 115987 := g115981
private theorem h70_71 : Mixed 115987 115988 := r115987
private theorem h71_72 : Mixed 115988 116009 := g115987
private theorem h70_72 : Mixed 115987 116009 := mixed_join (b:=115988) h70_71 h71_72
private theorem h69_72 : Mixed 115982 116009 := mixed_join (b:=115987) h69_70 h70_72
private theorem h66_72 : Mixed 115979 116009 := mixed_join (b:=115982) h66_69 h69_72
private theorem h60_72 : Mixed 115931 116009 := mixed_join (b:=115979) h60_66 h66_72
private theorem h48_72 : Mixed 115877 116009 := mixed_join (b:=115931) h48_60 h60_72
private theorem h72_73 : Mixed 116009 116010 := r116009
private theorem h73_74 : Mixed 116010 116027 := g116009
private theorem h74_75 : Mixed 116027 116028 := r116027
private theorem h73_75 : Mixed 116010 116028 := mixed_join (b:=116027) h73_74 h74_75
private theorem h72_75 : Mixed 116009 116028 := mixed_join (b:=116010) h72_73 h73_75
private theorem h75_76 : Mixed 116028 116041 := g116027
private theorem h76_77 : Mixed 116041 116042 := r116041
private theorem h77_78 : Mixed 116042 116047 := g116041
private theorem h76_78 : Mixed 116041 116047 := mixed_join (b:=116042) h76_77 h77_78
private theorem h75_78 : Mixed 116028 116047 := mixed_join (b:=116041) h75_76 h76_78
private theorem h72_78 : Mixed 116009 116047 := mixed_join (b:=116028) h72_75 h75_78
private theorem h78_79 : Mixed 116047 116048 := r116047
private theorem h79_80 : Mixed 116048 116089 := g116047
private theorem h80_81 : Mixed 116089 116090 := r116089
private theorem h79_81 : Mixed 116048 116090 := mixed_join (b:=116089) h79_80 h80_81
private theorem h78_81 : Mixed 116047 116090 := mixed_join (b:=116048) h78_79 h79_81
private theorem h81_82 : Mixed 116090 116099 := g116089
private theorem h82_83 : Mixed 116099 116100 := r116099
private theorem h83_84 : Mixed 116100 116101 := g116099
private theorem h82_84 : Mixed 116099 116101 := mixed_join (b:=116100) h82_83 h83_84
private theorem h81_84 : Mixed 116090 116101 := mixed_join (b:=116099) h81_82 h82_84
private theorem h78_84 : Mixed 116047 116101 := mixed_join (b:=116090) h78_81 h81_84
private theorem h72_84 : Mixed 116009 116101 := mixed_join (b:=116047) h72_78 h78_84
private theorem h84_85 : Mixed 116101 116102 := r116101
private theorem h85_86 : Mixed 116102 116107 := g116101
private theorem h86_87 : Mixed 116107 116108 := r116107
private theorem h85_87 : Mixed 116102 116108 := mixed_join (b:=116107) h85_86 h86_87
private theorem h84_87 : Mixed 116101 116108 := mixed_join (b:=116102) h84_85 h85_87
private theorem h87_88 : Mixed 116108 116113 := g116107
private theorem h88_89 : Mixed 116113 116114 := r116113
private theorem h89_90 : Mixed 116114 116131 := g116113
private theorem h88_90 : Mixed 116113 116131 := mixed_join (b:=116114) h88_89 h89_90
private theorem h87_90 : Mixed 116108 116131 := mixed_join (b:=116113) h87_88 h88_90
private theorem h84_90 : Mixed 116101 116131 := mixed_join (b:=116108) h84_87 h87_90
private theorem h90_91 : Mixed 116131 116132 := r116131
private theorem h91_92 : Mixed 116132 116141 := g116131
private theorem h92_93 : Mixed 116141 116142 := r116141
private theorem h91_93 : Mixed 116132 116142 := mixed_join (b:=116141) h91_92 h92_93
private theorem h90_93 : Mixed 116131 116142 := mixed_join (b:=116132) h90_91 h91_93
private theorem h93_94 : Mixed 116142 116159 := g116141
private theorem h94_95 : Mixed 116159 116160 := r116159
private theorem h95_96 : Mixed 116160 116167 := g116159
private theorem h94_96 : Mixed 116159 116167 := mixed_join (b:=116160) h94_95 h95_96
private theorem h93_96 : Mixed 116142 116167 := mixed_join (b:=116159) h93_94 h94_96
private theorem h90_96 : Mixed 116131 116167 := mixed_join (b:=116142) h90_93 h93_96
private theorem h84_96 : Mixed 116101 116167 := mixed_join (b:=116131) h84_90 h90_96
private theorem h72_96 : Mixed 116009 116167 := mixed_join (b:=116101) h72_84 h84_96
private theorem h48_96 : Mixed 115877 116167 := mixed_join (b:=116009) h48_72 h72_96
private theorem h0_96 : Mixed 115679 116167 := mixed_join (b:=115877) h0_48 h48_96
public theorem rows : Mixed 115679 116167 := h0_96
end ButheNumeric.Rect.RectGroup230
