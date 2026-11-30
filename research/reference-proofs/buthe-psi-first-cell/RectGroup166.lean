module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup166
private theorem s80329x0_1 : Sum (candidate 80329) 1 146 (-395) := checked (by decide +kernel)
private theorem p80329x0_1 : Sum (page 80329) 0 32 11453 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80329x1_2 : Sum (page 80329) 32 32 (-9270) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80329x2_3 : Sum (page 80329) 64 19 1863 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80329x1_3 : Sum (page 80329) 32 51 (-7407) := join (a:=32) (n:=32) (m:=19) (z:=(-9270)) (w:=1863) p80329x1_2 p80329x2_3
private theorem p80329x0_3 : Sum (page 80329) 0 83 4046 := join (a:=0) (n:=32) (m:=51) (z:=11453) (w:=(-7407)) p80329x0_1 p80329x1_3
private theorem r80329 : Mixed 80329 80330 := rect_one (certify (K:=146) (blocks:=83) (s:=(-395)) (t:=4046) (by decide +kernel) s80329x0_1 p80329x0_3 (by decide +kernel))
private theorem g80329 : Mixed 80330 80341 := from_sparse (skip_interval (n:=11) (w:=0x100e02018400a02058100602) (by decide +kernel))
private theorem s80341x0_1 : Sum (candidate 80341) 1 146 (-415) := checked (by decide +kernel)
private theorem p80341x0_1 : Sum (page 80341) 0 32 11486 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80341x1_2 : Sum (page 80341) 32 32 (-9275) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80341x2_3 : Sum (page 80341) 64 19 1855 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80341x1_3 : Sum (page 80341) 32 51 (-7420) := join (a:=32) (n:=32) (m:=19) (z:=(-9275)) (w:=1855) p80341x1_2 p80341x2_3
private theorem p80341x0_3 : Sum (page 80341) 0 83 4066 := join (a:=0) (n:=32) (m:=51) (z:=11486) (w:=(-7420)) p80341x0_1 p80341x1_3
private theorem r80341 : Mixed 80341 80342 := rect_one (certify (K:=146) (blocks:=83) (s:=(-415)) (t:=4066) (by decide +kernel) s80341x0_1 p80341x0_3 (by decide +kernel))
private theorem g80341 : Mixed 80342 80347 := from_sparse (skip_interval (n:=5) (w:=0x2028201202) (by decide +kernel))
private theorem s80347x0_1 : Sum (candidate 80347) 1 146 (-412) := checked (by decide +kernel)
private theorem p80347x0_1 : Sum (page 80347) 0 32 11483 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80347x1_2 : Sum (page 80347) 32 32 (-9265) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80347x2_3 : Sum (page 80347) 64 19 1845 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80347x1_3 : Sum (page 80347) 32 51 (-7420) := join (a:=32) (n:=32) (m:=19) (z:=(-9265)) (w:=1845) p80347x1_2 p80347x2_3
private theorem p80347x0_3 : Sum (page 80347) 0 83 4063 := join (a:=0) (n:=32) (m:=51) (z:=11483) (w:=(-7420)) p80347x0_1 p80347x1_3
private theorem r80347 : Mixed 80347 80348 := rect_one (certify (K:=146) (blocks:=83) (s:=(-412)) (t:=4063) (by decide +kernel) s80347x0_1 p80347x0_3 (by decide +kernel))
private theorem g80347 : Mixed 80348 80363 := from_sparse (skip_interval (n:=15) (w:=0x8120808808d604018080e20098080604) (by decide +kernel))
private theorem s80363x0_1 : Sum (candidate 80363) 1 146 (-369) := checked (by decide +kernel)
private theorem p80363x0_1 : Sum (page 80363) 0 32 11467 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80363x1_2 : Sum (page 80363) 32 32 (-9293) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80363x2_3 : Sum (page 80363) 64 19 1846 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80363x1_3 : Sum (page 80363) 32 51 (-7447) := join (a:=32) (n:=32) (m:=19) (z:=(-9293)) (w:=1846) p80363x1_2 p80363x2_3
private theorem p80363x0_3 : Sum (page 80363) 0 83 4020 := join (a:=0) (n:=32) (m:=51) (z:=11467) (w:=(-7447)) p80363x0_1 p80363x1_3
private theorem r80363 : Mixed 80363 80364 := rect_one (certify (K:=146) (blocks:=83) (s:=(-369)) (t:=4020) (by decide +kernel) s80363x0_1 p80363x0_3 (by decide +kernel))
private theorem g80363 : Mixed 80364 80369 := from_sparse (skip_interval (n:=5) (w:=0x10018080a04) (by decide +kernel))
private theorem s80369x0_1 : Sum (candidate 80369) 1 146 (-331) := checked (by decide +kernel)
private theorem p80369x0_1 : Sum (page 80369) 0 32 11441 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80369x1_2 : Sum (page 80369) 32 32 (-9280) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80369x2_3 : Sum (page 80369) 64 19 1821 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80369x1_3 : Sum (page 80369) 32 51 (-7459) := join (a:=32) (n:=32) (m:=19) (z:=(-9280)) (w:=1821) p80369x1_2 p80369x2_3
private theorem p80369x0_3 : Sum (page 80369) 0 83 3982 := join (a:=0) (n:=32) (m:=51) (z:=11441) (w:=(-7459)) p80369x0_1 p80369x1_3
private theorem r80369 : Mixed 80369 80370 := rect_one (certify (K:=146) (blocks:=83) (s:=(-331)) (t:=3982) (by decide +kernel) s80369x0_1 p80369x0_3 (by decide +kernel))
private theorem g80369 : Mixed 80370 80387 := from_sparse (skip_interval (n:=17) (w:=0x201a743e0203810360205820fa02018116602) (by decide +kernel))
private theorem s80387x0_1 : Sum (candidate 80387) 1 146 (-308) := checked (by decide +kernel)
private theorem p80387x0_1 : Sum (page 80387) 0 32 11441 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80387x1_2 : Sum (page 80387) 32 32 (-9296) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80387x2_3 : Sum (page 80387) 64 19 1814 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80387x1_3 : Sum (page 80387) 32 51 (-7482) := join (a:=32) (n:=32) (m:=19) (z:=(-9296)) (w:=1814) p80387x1_2 p80387x2_3
private theorem p80387x0_3 : Sum (page 80387) 0 83 3959 := join (a:=0) (n:=32) (m:=51) (z:=11441) (w:=(-7482)) p80387x0_1 p80387x1_3
private theorem r80387 : Mixed 80387 80388 := rect_one (certify (K:=146) (blocks:=83) (s:=(-308)) (t:=3959) (by decide +kernel) s80387x0_1 p80387x0_3 (by decide +kernel))
private theorem g80387 : Mixed 80388 80407 := from_sparse (skip_interval (n:=19) (w:=0x80a04018084a10058081204028082208018082604) (by decide +kernel))
private theorem s80407x0_1 : Sum (candidate 80407) 1 146 (-305) := checked (by decide +kernel)
private theorem p80407x0_1 : Sum (page 80407) 0 32 11458 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80407x1_2 : Sum (page 80407) 32 32 (-9282) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80407x2_3 : Sum (page 80407) 64 19 1780 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80407x1_3 : Sum (page 80407) 32 51 (-7502) := join (a:=32) (n:=32) (m:=19) (z:=(-9282)) (w:=1780) p80407x1_2 p80407x2_3
private theorem p80407x0_3 : Sum (page 80407) 0 83 3956 := join (a:=0) (n:=32) (m:=51) (z:=11458) (w:=(-7502)) p80407x0_1 p80407x1_3
private theorem r80407 : Mixed 80407 80408 := rect_one (certify (K:=146) (blocks:=83) (s:=(-305)) (t:=3956) (by decide +kernel) s80407x0_1 p80407x0_3 (by decide +kernel))
private theorem g80407 : Mixed 80408 80429 := from_sparse (skip_interval (n:=21) (w:=0x4018083208038080604448083a2004808c2045f8080608) (by decide +kernel))
private theorem s80429x0_1 : Sum (candidate 80429) 1 146 (-320) := checked (by decide +kernel)
private theorem p80429x0_1 : Sum (page 80429) 0 32 11411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80429x1_2 : Sum (page 80429) 32 32 (-9234) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80429x2_3 : Sum (page 80429) 64 19 1794 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80429x1_3 : Sum (page 80429) 32 51 (-7440) := join (a:=32) (n:=32) (m:=19) (z:=(-9234)) (w:=1794) p80429x1_2 p80429x2_3
private theorem p80429x0_3 : Sum (page 80429) 0 83 3971 := join (a:=0) (n:=32) (m:=51) (z:=11411) (w:=(-7440)) p80429x0_1 p80429x1_3
private theorem r80429 : Mixed 80429 80430 := rect_one (certify (K:=146) (blocks:=83) (s:=(-320)) (t:=3971) (by decide +kernel) s80429x0_1 p80429x0_3 (by decide +kernel))
private theorem g80429 : Mixed 80430 80447 := from_sparse (skip_interval (n:=17) (w:=0x2018101602808200602038100a02798401a02) (by decide +kernel))
private theorem s80447x0_1 : Sum (candidate 80447) 1 146 (-394) := checked (by decide +kernel)
private theorem p80447x0_1 : Sum (page 80447) 0 32 11444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80447x1_2 : Sum (page 80447) 32 32 (-9186) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80447x2_3 : Sum (page 80447) 64 19 1787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80447x1_3 : Sum (page 80447) 32 51 (-7399) := join (a:=32) (n:=32) (m:=19) (z:=(-9186)) (w:=1787) p80447x1_2 p80447x2_3
private theorem p80447x0_3 : Sum (page 80447) 0 83 4045 := join (a:=0) (n:=32) (m:=51) (z:=11444) (w:=(-7399)) p80447x0_1 p80447x1_3
private theorem r80447 : Mixed 80447 80448 := rect_one (certify (K:=146) (blocks:=83) (s:=(-394)) (t:=4045) (by decide +kernel) s80447x0_1 p80447x0_3 (by decide +kernel))
private theorem g80447 : Mixed 80448 80449 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s80449x0_1 : Sum (candidate 80449) 1 146 (-387) := checked (by decide +kernel)
private theorem p80449x0_1 : Sum (page 80449) 0 32 11449 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80449x1_2 : Sum (page 80449) 32 32 (-9196) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80449x2_3 : Sum (page 80449) 64 19 1785 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80449x1_3 : Sum (page 80449) 32 51 (-7411) := join (a:=32) (n:=32) (m:=19) (z:=(-9196)) (w:=1785) p80449x1_2 p80449x2_3
private theorem p80449x0_3 : Sum (page 80449) 0 83 4038 := join (a:=0) (n:=32) (m:=51) (z:=11449) (w:=(-7411)) p80449x0_1 p80449x1_3
private theorem r80449 : Mixed 80449 80450 := rect_one (certify (K:=146) (blocks:=83) (s:=(-387)) (t:=4038) (by decide +kernel) s80449x0_1 p80449x0_3 (by decide +kernel))
private theorem g80449 : Mixed 80450 80471 := from_sparse (skip_interval (n:=21) (w:=0x2048108602028400602088107a02018200a02158101202) (by decide +kernel))
private theorem s80471x0_1 : Sum (candidate 80471) 1 146 (-441) := checked (by decide +kernel)
private theorem p80471x0_1 : Sum (page 80471) 0 32 11456 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80471x1_2 : Sum (page 80471) 32 32 (-9164) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80471x2_3 : Sum (page 80471) 64 19 1800 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80471x1_3 : Sum (page 80471) 32 51 (-7364) := join (a:=32) (n:=32) (m:=19) (z:=(-9164)) (w:=1800) p80471x1_2 p80471x2_3
private theorem p80471x0_3 : Sum (page 80471) 0 83 4092 := join (a:=0) (n:=32) (m:=51) (z:=11456) (w:=(-7364)) p80471x0_1 p80471x1_3
private theorem r80471 : Mixed 80471 80472 := rect_one (certify (K:=146) (blocks:=83) (s:=(-441)) (t:=4092) (by decide +kernel) s80471x0_1 p80471x0_3 (by decide +kernel))
private theorem g80471 : Mixed 80472 80473 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s80473x0_1 : Sum (candidate 80473) 1 146 (-437) := checked (by decide +kernel)
private theorem p80473x0_1 : Sum (page 80473) 0 32 11438 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80473x1_2 : Sum (page 80473) 32 32 (-9160) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80473x2_3 : Sum (page 80473) 64 19 1810 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80473x1_3 : Sum (page 80473) 32 51 (-7350) := join (a:=32) (n:=32) (m:=19) (z:=(-9160)) (w:=1810) p80473x1_2 p80473x2_3
private theorem p80473x0_3 : Sum (page 80473) 0 83 4088 := join (a:=0) (n:=32) (m:=51) (z:=11438) (w:=(-7350)) p80473x0_1 p80473x1_3
private theorem r80473 : Mixed 80473 80474 := rect_one (certify (K:=146) (blocks:=83) (s:=(-437)) (t:=4088) (by decide +kernel) s80473x0_1 p80473x0_3 (by decide +kernel))
private theorem g80473 : Mixed 80474 80489 := from_sparse (skip_interval (n:=15) (w:=0x203602028101a02018800e020b8100602) (by decide +kernel))
private theorem s80489x0_1 : Sum (candidate 80489) 1 146 (-458) := checked (by decide +kernel)
private theorem p80489x0_1 : Sum (page 80489) 0 32 11444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80489x1_2 : Sum (page 80489) 32 32 (-9172) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80489x2_3 : Sum (page 80489) 64 19 1837 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80489x1_3 : Sum (page 80489) 32 51 (-7335) := join (a:=32) (n:=32) (m:=19) (z:=(-9172)) (w:=1837) p80489x1_2 p80489x2_3
private theorem p80489x0_3 : Sum (page 80489) 0 83 4109 := join (a:=0) (n:=32) (m:=51) (z:=11444) (w:=(-7335)) p80489x0_1 p80489x1_3
private theorem r80489 : Mixed 80489 80490 := rect_one (certify (K:=146) (blocks:=83) (s:=(-458)) (t:=4109) (by decide +kernel) s80489x0_1 p80489x0_3 (by decide +kernel))
private theorem g80489 : Mixed 80490 80491 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s80491x0_1 : Sum (candidate 80491) 1 146 (-450) := checked (by decide +kernel)
private theorem p80491x0_1 : Sum (page 80491) 0 32 11444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80491x1_2 : Sum (page 80491) 32 32 (-9183) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80491x2_3 : Sum (page 80491) 64 19 1840 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80491x1_3 : Sum (page 80491) 32 51 (-7343) := join (a:=32) (n:=32) (m:=19) (z:=(-9183)) (w:=1840) p80491x1_2 p80491x2_3
private theorem p80491x0_3 : Sum (page 80491) 0 83 4101 := join (a:=0) (n:=32) (m:=51) (z:=11444) (w:=(-7343)) p80491x0_1 p80491x1_3
private theorem r80491 : Mixed 80491 80492 := rect_one (certify (K:=146) (blocks:=83) (s:=(-450)) (t:=4101) (by decide +kernel) s80491x0_1 p80491x0_3 (by decide +kernel))
private theorem g80491 : Mixed 80492 80513 := from_sparse (skip_interval (n:=21) (w:=0x800180816041880812086f8089e0401808ca10028080604) (by decide +kernel))
private theorem s80513x0_1 : Sum (candidate 80513) 1 146 (-497) := checked (by decide +kernel)
private theorem p80513x0_1 : Sum (page 80513) 0 32 11468 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80513x1_2 : Sum (page 80513) 32 32 (-9160) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80513x2_3 : Sum (page 80513) 64 19 1840 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80513x1_3 : Sum (page 80513) 32 51 (-7320) := join (a:=32) (n:=32) (m:=19) (z:=(-9160)) (w:=1840) p80513x1_2 p80513x2_3
private theorem p80513x0_3 : Sum (page 80513) 0 83 4148 := join (a:=0) (n:=32) (m:=51) (z:=11468) (w:=(-7320)) p80513x0_1 p80513x1_3
private theorem r80513 : Mixed 80513 80514 := rect_one (certify (K:=146) (blocks:=83) (s:=(-497)) (t:=4148) (by decide +kernel) s80513x0_1 p80513x0_3 (by decide +kernel))
private theorem g80513 : Mixed 80514 80527 := from_sparse (skip_interval (n:=13) (w:=0x20c8101202038209202018100a02) (by decide +kernel))
private theorem s80527x0_1 : Sum (candidate 80527) 1 146 (-458) := checked (by decide +kernel)
private theorem p80527x0_1 : Sum (page 80527) 0 32 11405 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80527x1_2 : Sum (page 80527) 32 32 (-9123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80527x2_3 : Sum (page 80527) 64 19 1827 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80527x1_3 : Sum (page 80527) 32 51 (-7296) := join (a:=32) (n:=32) (m:=19) (z:=(-9123)) (w:=1827) p80527x1_2 p80527x2_3
private theorem p80527x0_3 : Sum (page 80527) 0 83 4109 := join (a:=0) (n:=32) (m:=51) (z:=11405) (w:=(-7296)) p80527x0_1 p80527x1_3
private theorem r80527 : Mixed 80527 80528 := rect_one (certify (K:=146) (blocks:=83) (s:=(-458)) (t:=4109) (by decide +kernel) s80527x0_1 p80527x0_3 (by decide +kernel))
private theorem g80527 : Mixed 80528 80537 := from_sparse (skip_interval (n:=9) (w:=0x8018083a04058080610) (by decide +kernel))
private theorem s80537x0_1 : Sum (candidate 80537) 1 146 (-486) := checked (by decide +kernel)
private theorem p80537x0_1 : Sum (page 80537) 0 32 11382 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80537x1_2 : Sum (page 80537) 32 32 (-9106) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80537x2_3 : Sum (page 80537) 64 19 1861 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80537x1_3 : Sum (page 80537) 32 51 (-7245) := join (a:=32) (n:=32) (m:=19) (z:=(-9106)) (w:=1861) p80537x1_2 p80537x2_3
private theorem p80537x0_3 : Sum (page 80537) 0 83 4137 := join (a:=0) (n:=32) (m:=51) (z:=11382) (w:=(-7245)) p80537x0_1 p80537x1_3
private theorem r80537 : Mixed 80537 80538 := rect_one (certify (K:=146) (blocks:=83) (s:=(-486)) (t:=4137) (by decide +kernel) s80537x0_1 p80537x0_3 (by decide +kernel))
private theorem g80537 : Mixed 80538 80557 := from_sparse (skip_interval (n:=19) (w:=0x100a0201820da0203810060202881de020d8105602) (by decide +kernel))
private theorem s80557x0_1 : Sum (candidate 80557) 1 146 (-482) := checked (by decide +kernel)
private theorem p80557x0_1 : Sum (page 80557) 0 32 11391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80557x1_2 : Sum (page 80557) 32 32 (-9116) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80557x2_3 : Sum (page 80557) 64 19 1858 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80557x1_3 : Sum (page 80557) 32 51 (-7258) := join (a:=32) (n:=32) (m:=19) (z:=(-9116)) (w:=1858) p80557x1_2 p80557x2_3
private theorem p80557x0_3 : Sum (page 80557) 0 83 4133 := join (a:=0) (n:=32) (m:=51) (z:=11391) (w:=(-7258)) p80557x0_1 p80557x1_3
private theorem r80557 : Mixed 80557 80558 := rect_one (certify (K:=146) (blocks:=83) (s:=(-482)) (t:=4133) (by decide +kernel) s80557x0_1 p80557x0_3 (by decide +kernel))
private theorem g80557 : Mixed 80558 80567 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02068401202) (by decide +kernel))
private theorem s80567x0_1 : Sum (candidate 80567) 1 146 (-475) := checked (by decide +kernel)
private theorem p80567x0_1 : Sum (page 80567) 0 32 11413 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80567x1_2 : Sum (page 80567) 32 32 (-9155) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80567x2_3 : Sum (page 80567) 64 19 1868 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80567x1_3 : Sum (page 80567) 32 51 (-7287) := join (a:=32) (n:=32) (m:=19) (z:=(-9155)) (w:=1868) p80567x1_2 p80567x2_3
private theorem p80567x0_3 : Sum (page 80567) 0 83 4126 := join (a:=0) (n:=32) (m:=51) (z:=11413) (w:=(-7287)) p80567x0_1 p80567x1_3
private theorem r80567 : Mixed 80567 80568 := rect_one (certify (K:=146) (blocks:=83) (s:=(-475)) (t:=4126) (by decide +kernel) s80567x0_1 p80567x0_3 (by decide +kernel))
private theorem g80567 : Mixed 80568 80599 := from_sparse (skip_interval (n:=31) (w:=0x8160428808a610038080604068080a08018087a040980812400c8098a04018082e08) (by decide +kernel))
private theorem s80599x0_1 : Sum (candidate 80599) 1 145 (-510) := checked (by decide +kernel)
private theorem p80599x0_1 : Sum (page 80599) 0 32 11414 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80599x1_2 : Sum (page 80599) 32 32 (-9192) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80599x2_3 : Sum (page 80599) 64 19 1914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80599x1_3 : Sum (page 80599) 32 51 (-7278) := join (a:=32) (n:=32) (m:=19) (z:=(-9192)) (w:=1914) p80599x1_2 p80599x2_3
private theorem p80599x0_3 : Sum (page 80599) 0 83 4136 := join (a:=0) (n:=32) (m:=51) (z:=11414) (w:=(-7278)) p80599x0_1 p80599x1_3
private theorem r80599 : Mixed 80599 80600 := rect_one (certify (K:=145) (blocks:=83) (s:=(-510)) (t:=4136) (by decide +kernel) s80599x0_1 p80599x0_3 (by decide +kernel))
private theorem g80599 : Mixed 80600 80603 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s80603x0_1 : Sum (candidate 80603) 1 145 (-488) := checked (by decide +kernel)
private theorem p80603x0_1 : Sum (page 80603) 0 32 11395 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80603x1_2 : Sum (page 80603) 32 32 (-9200) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80603x2_3 : Sum (page 80603) 64 19 1919 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80603x1_3 : Sum (page 80603) 32 51 (-7281) := join (a:=32) (n:=32) (m:=19) (z:=(-9200)) (w:=1919) p80603x1_2 p80603x2_3
private theorem p80603x0_3 : Sum (page 80603) 0 83 4114 := join (a:=0) (n:=32) (m:=51) (z:=11395) (w:=(-7281)) p80603x0_1 p80603x1_3
private theorem r80603 : Mixed 80603 80604 := rect_one (certify (K:=145) (blocks:=83) (s:=(-488)) (t:=4114) (by decide +kernel) s80603x0_1 p80603x0_3 (by decide +kernel))
private theorem g80603 : Mixed 80604 80611 := from_sparse (skip_interval (n:=7) (w:=0x92a20018080a04) (by decide +kernel))
private theorem s80611x0_1 : Sum (candidate 80611) 1 145 (-488) := checked (by decide +kernel)
private theorem p80611x0_1 : Sum (page 80611) 0 32 11422 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80611x1_2 : Sum (page 80611) 32 32 (-9231) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80611x2_3 : Sum (page 80611) 64 19 1923 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80611x1_3 : Sum (page 80611) 32 51 (-7308) := join (a:=32) (n:=32) (m:=19) (z:=(-9231)) (w:=1923) p80611x1_2 p80611x2_3
private theorem p80611x0_3 : Sum (page 80611) 0 83 4114 := join (a:=0) (n:=32) (m:=51) (z:=11422) (w:=(-7308)) p80611x0_1 p80611x1_3
private theorem r80611 : Mixed 80611 80612 := rect_one (certify (K:=145) (blocks:=83) (s:=(-488)) (t:=4114) (by decide +kernel) s80611x0_1 p80611x0_3 (by decide +kernel))
private theorem g80611 : Mixed 80612 80621 := from_sparse (skip_interval (n:=9) (w:=0x4018082608028081204) (by decide +kernel))
private theorem s80621x0_1 : Sum (candidate 80621) 1 145 (-489) := checked (by decide +kernel)
private theorem p80621x0_1 : Sum (page 80621) 0 32 11438 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80621x1_2 : Sum (page 80621) 32 32 (-9260) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80621x2_3 : Sum (page 80621) 64 19 1937 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80621x1_3 : Sum (page 80621) 32 51 (-7323) := join (a:=32) (n:=32) (m:=19) (z:=(-9260)) (w:=1937) p80621x1_2 p80621x2_3
private theorem p80621x0_3 : Sum (page 80621) 0 83 4115 := join (a:=0) (n:=32) (m:=51) (z:=11438) (w:=(-7323)) p80621x0_1 p80621x1_3
private theorem r80621 : Mixed 80621 80622 := rect_one (certify (K:=145) (blocks:=83) (s:=(-489)) (t:=4115) (by decide +kernel) s80621x0_1 p80621x0_3 (by decide +kernel))
private theorem g80621 : Mixed 80622 80627 := from_sparse (skip_interval (n:=5) (w:=0x2018404a02) (by decide +kernel))
private theorem s80627x0_1 : Sum (candidate 80627) 1 145 (-484) := checked (by decide +kernel)
private theorem p80627x0_1 : Sum (page 80627) 0 32 11441 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80627x1_2 : Sum (page 80627) 32 32 (-9264) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80627x2_3 : Sum (page 80627) 64 19 1933 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80627x1_3 : Sum (page 80627) 32 51 (-7331) := join (a:=32) (n:=32) (m:=19) (z:=(-9264)) (w:=1933) p80627x1_2 p80627x2_3
private theorem p80627x0_3 : Sum (page 80627) 0 83 4110 := join (a:=0) (n:=32) (m:=51) (z:=11441) (w:=(-7331)) p80627x0_1 p80627x1_3
private theorem r80627 : Mixed 80627 80628 := rect_one (certify (K:=145) (blocks:=83) (s:=(-484)) (t:=4110) (by decide +kernel) s80627x0_1 p80627x0_3 (by decide +kernel))
private theorem g80627 : Mixed 80628 80629 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s80629x0_1 : Sum (candidate 80629) 1 145 (-476) := checked (by decide +kernel)
private theorem p80629x0_1 : Sum (page 80629) 0 32 11440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80629x1_2 : Sum (page 80629) 32 32 (-9266) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80629x2_3 : Sum (page 80629) 64 19 1928 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80629x1_3 : Sum (page 80629) 32 51 (-7338) := join (a:=32) (n:=32) (m:=19) (z:=(-9266)) (w:=1928) p80629x1_2 p80629x2_3
private theorem p80629x0_3 : Sum (page 80629) 0 83 4102 := join (a:=0) (n:=32) (m:=51) (z:=11440) (w:=(-7338)) p80629x0_1 p80629x1_3
private theorem r80629 : Mixed 80629 80630 := rect_one (certify (K:=145) (blocks:=83) (s:=(-476)) (t:=4102) (by decide +kernel) s80629x0_1 p80629x0_3 (by decide +kernel))
private theorem g80629 : Mixed 80630 80651 := from_sparse (skip_interval (n:=21) (w:=0x20d8200e0202810060205c001a02018100a02038201202) (by decide +kernel))
private theorem s80651x0_1 : Sum (candidate 80651) 1 145 (-460) := checked (by decide +kernel)
private theorem p80651x0_1 : Sum (page 80651) 0 32 11403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80651x1_2 : Sum (page 80651) 32 32 (-9249) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80651x2_3 : Sum (page 80651) 64 19 1932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80651x1_3 : Sum (page 80651) 32 51 (-7317) := join (a:=32) (n:=32) (m:=19) (z:=(-9249)) (w:=1932) p80651x1_2 p80651x2_3
private theorem p80651x0_3 : Sum (page 80651) 0 83 4086 := join (a:=0) (n:=32) (m:=51) (z:=11403) (w:=(-7317)) p80651x0_1 p80651x1_3
private theorem r80651 : Mixed 80651 80652 := rect_one (certify (K:=145) (blocks:=83) (s:=(-460)) (t:=4086) (by decide +kernel) s80651x0_1 p80651x0_3 (by decide +kernel))
private theorem g80651 : Mixed 80652 80657 := from_sparse (skip_interval (n:=5) (w:=0x10018087604) (by decide +kernel))
private theorem s80657x0_1 : Sum (candidate 80657) 1 145 (-450) := checked (by decide +kernel)
private theorem p80657x0_1 : Sum (page 80657) 0 32 11410 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80657x1_2 : Sum (page 80657) 32 32 (-9268) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80657x2_3 : Sum (page 80657) 64 19 1934 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80657x1_3 : Sum (page 80657) 32 51 (-7334) := join (a:=32) (n:=32) (m:=19) (z:=(-9268)) (w:=1934) p80657x1_2 p80657x2_3
private theorem p80657x0_3 : Sum (page 80657) 0 83 4076 := join (a:=0) (n:=32) (m:=51) (z:=11410) (w:=(-7334)) p80657x0_1 p80657x1_3
private theorem r80657 : Mixed 80657 80658 := rect_one (certify (K:=145) (blocks:=83) (s:=(-450)) (t:=4076) (by decide +kernel) s80657x0_1 p80657x0_3 (by decide +kernel))
private theorem g80657 : Mixed 80658 80669 := from_sparse (skip_interval (n:=11) (w:=0x101202028201602018109e02) (by decide +kernel))
private theorem s80669x0_1 : Sum (candidate 80669) 1 145 (-461) := checked (by decide +kernel)
private theorem p80669x0_1 : Sum (page 80669) 0 32 11435 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80669x1_2 : Sum (page 80669) 32 32 (-9277) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80669x2_3 : Sum (page 80669) 64 19 1929 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80669x1_3 : Sum (page 80669) 32 51 (-7348) := join (a:=32) (n:=32) (m:=19) (z:=(-9277)) (w:=1929) p80669x1_2 p80669x2_3
private theorem p80669x0_3 : Sum (page 80669) 0 83 4087 := join (a:=0) (n:=32) (m:=51) (z:=11435) (w:=(-7348)) p80669x0_1 p80669x1_3
private theorem r80669 : Mixed 80669 80670 := rect_one (certify (K:=145) (blocks:=83) (s:=(-461)) (t:=4087) (by decide +kernel) s80669x0_1 p80669x0_3 (by decide +kernel))
private theorem g80669 : Mixed 80670 80671 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s80671x0_1 : Sum (candidate 80671) 1 145 (-451) := checked (by decide +kernel)
private theorem p80671x0_1 : Sum (page 80671) 0 32 11431 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80671x1_2 : Sum (page 80671) 32 32 (-9296) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80671x2_3 : Sum (page 80671) 64 19 1942 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80671x1_3 : Sum (page 80671) 32 51 (-7354) := join (a:=32) (n:=32) (m:=19) (z:=(-9296)) (w:=1942) p80671x1_2 p80671x2_3
private theorem p80671x0_3 : Sum (page 80671) 0 83 4077 := join (a:=0) (n:=32) (m:=51) (z:=11431) (w:=(-7354)) p80671x0_1 p80671x1_3
private theorem r80671 : Mixed 80671 80672 := rect_one (certify (K:=145) (blocks:=83) (s:=(-451)) (t:=4077) (by decide +kernel) s80671x0_1 p80671x0_3 (by decide +kernel))
private theorem g80671 : Mixed 80672 80677 := from_sparse (skip_interval (n:=5) (w:=0x40c8080620) (by decide +kernel))
private theorem s80677x0_1 : Sum (candidate 80677) 1 145 (-460) := checked (by decide +kernel)
private theorem p80677x0_1 : Sum (page 80677) 0 32 11405 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80677x1_2 : Sum (page 80677) 32 32 (-9251) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80677x2_3 : Sum (page 80677) 64 19 1932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80677x1_3 : Sum (page 80677) 32 51 (-7319) := join (a:=32) (n:=32) (m:=19) (z:=(-9251)) (w:=1932) p80677x1_2 p80677x2_3
private theorem p80677x0_3 : Sum (page 80677) 0 83 4086 := join (a:=0) (n:=32) (m:=51) (z:=11405) (w:=(-7319)) p80677x0_1 p80677x1_3
private theorem r80677 : Mixed 80677 80678 := rect_one (certify (K:=145) (blocks:=83) (s:=(-460)) (t:=4086) (by decide +kernel) s80677x0_1 p80677x0_3 (by decide +kernel))
private theorem g80677 : Mixed 80678 80681 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s80681x0_1 : Sum (candidate 80681) 1 145 (-468) := checked (by decide +kernel)
private theorem p80681x0_1 : Sum (page 80681) 0 32 11394 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80681x1_2 : Sum (page 80681) 32 32 (-9242) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80681x2_3 : Sum (page 80681) 64 19 1942 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80681x1_3 : Sum (page 80681) 32 51 (-7300) := join (a:=32) (n:=32) (m:=19) (z:=(-9242)) (w:=1942) p80681x1_2 p80681x2_3
private theorem p80681x0_3 : Sum (page 80681) 0 83 4094 := join (a:=0) (n:=32) (m:=51) (z:=11394) (w:=(-7300)) p80681x0_1 p80681x1_3
private theorem r80681 : Mixed 80681 80682 := rect_one (certify (K:=145) (blocks:=83) (s:=(-468)) (t:=4094) (by decide +kernel) s80681x0_1 p80681x0_3 (by decide +kernel))
private theorem g80681 : Mixed 80682 80683 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s80683x0_1 : Sum (candidate 80683) 1 145 (-480) := checked (by decide +kernel)
private theorem p80683x0_1 : Sum (page 80683) 0 32 11402 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80683x1_2 : Sum (page 80683) 32 32 (-9241) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80683x2_3 : Sum (page 80683) 64 19 1945 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80683x1_3 : Sum (page 80683) 32 51 (-7296) := join (a:=32) (n:=32) (m:=19) (z:=(-9241)) (w:=1945) p80683x1_2 p80683x2_3
private theorem p80683x0_3 : Sum (page 80683) 0 83 4106 := join (a:=0) (n:=32) (m:=51) (z:=11402) (w:=(-7296)) p80683x0_1 p80683x1_3
private theorem r80683 : Mixed 80683 80684 := rect_one (certify (K:=145) (blocks:=83) (s:=(-480)) (t:=4106) (by decide +kernel) s80683x0_1 p80683x0_3 (by decide +kernel))
private theorem g80683 : Mixed 80684 80687 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s80687x0_1 : Sum (candidate 80687) 1 145 (-488) := checked (by decide +kernel)
private theorem p80687x0_1 : Sum (page 80687) 0 32 11417 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80687x1_2 : Sum (page 80687) 32 32 (-9227) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80687x2_3 : Sum (page 80687) 64 19 1924 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80687x1_3 : Sum (page 80687) 32 51 (-7303) := join (a:=32) (n:=32) (m:=19) (z:=(-9227)) (w:=1924) p80687x1_2 p80687x2_3
private theorem p80687x0_3 : Sum (page 80687) 0 83 4114 := join (a:=0) (n:=32) (m:=51) (z:=11417) (w:=(-7303)) p80687x0_1 p80687x1_3
private theorem r80687 : Mixed 80687 80688 := rect_one (certify (K:=145) (blocks:=83) (s:=(-488)) (t:=4114) (by decide +kernel) s80687x0_1 p80687x0_3 (by decide +kernel))
private theorem g80687 : Mixed 80688 80701 := from_sparse (skip_interval (n:=13) (w:=0x4088080608028082604018080e10) (by decide +kernel))
private theorem s80701x0_1 : Sum (candidate 80701) 1 145 (-455) := checked (by decide +kernel)
private theorem p80701x0_1 : Sum (page 80701) 0 32 11342 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80701x1_2 : Sum (page 80701) 32 32 (-9166) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80701x2_3 : Sum (page 80701) 64 19 1905 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80701x1_3 : Sum (page 80701) 32 51 (-7261) := join (a:=32) (n:=32) (m:=19) (z:=(-9166)) (w:=1905) p80701x1_2 p80701x2_3
private theorem p80701x0_3 : Sum (page 80701) 0 83 4081 := join (a:=0) (n:=32) (m:=51) (z:=11342) (w:=(-7261)) p80701x0_1 p80701x1_3
private theorem r80701 : Mixed 80701 80702 := rect_one (certify (K:=145) (blocks:=83) (s:=(-455)) (t:=4081) (by decide +kernel) s80701x0_1 p80701x0_3 (by decide +kernel))
private theorem g80701 : Mixed 80702 80713 := from_sparse (skip_interval (n:=11) (w:=0x20560201810f202029003602) (by decide +kernel))
private theorem s80713x0_1 : Sum (candidate 80713) 1 145 (-443) := checked (by decide +kernel)
private theorem p80713x0_1 : Sum (page 80713) 0 32 11378 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80713x1_2 : Sum (page 80713) 32 32 (-9209) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80713x2_3 : Sum (page 80713) 64 19 1900 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80713x1_3 : Sum (page 80713) 32 51 (-7309) := join (a:=32) (n:=32) (m:=19) (z:=(-9209)) (w:=1900) p80713x1_2 p80713x2_3
private theorem p80713x0_3 : Sum (page 80713) 0 83 4069 := join (a:=0) (n:=32) (m:=51) (z:=11378) (w:=(-7309)) p80713x0_1 p80713x1_3
private theorem r80713 : Mixed 80713 80714 := rect_one (certify (K:=145) (blocks:=83) (s:=(-443)) (t:=4069) (by decide +kernel) s80713x0_1 p80713x0_3 (by decide +kernel))
private theorem g80713 : Mixed 80714 80737 := from_sparse (skip_interval (n:=23) (w:=0x800a02018100e020582006020c810b202048406a02038100602) (by decide +kernel))
private theorem s80737x0_1 : Sum (candidate 80737) 1 145 (-487) := checked (by decide +kernel)
private theorem p80737x0_1 : Sum (page 80737) 0 32 11471 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80737x1_2 : Sum (page 80737) 32 32 (-9249) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80737x2_3 : Sum (page 80737) 64 19 1891 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80737x1_3 : Sum (page 80737) 32 51 (-7358) := join (a:=32) (n:=32) (m:=19) (z:=(-9249)) (w:=1891) p80737x1_2 p80737x2_3
private theorem p80737x0_3 : Sum (page 80737) 0 83 4113 := join (a:=0) (n:=32) (m:=51) (z:=11471) (w:=(-7358)) p80737x0_1 p80737x1_3
private theorem r80737 : Mixed 80737 80738 := rect_one (certify (K:=145) (blocks:=83) (s:=(-487)) (t:=4113) (by decide +kernel) s80737x0_1 p80737x0_3 (by decide +kernel))
private theorem g80737 : Mixed 80738 80747 := from_sparse (skip_interval (n:=9) (w:=0x2018201a02838101202) (by decide +kernel))
private theorem s80747x0_1 : Sum (candidate 80747) 1 145 (-468) := checked (by decide +kernel)
private theorem p80747x0_1 : Sum (page 80747) 0 32 11431 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80747x1_2 : Sum (page 80747) 32 32 (-9216) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80747x2_3 : Sum (page 80747) 64 19 1879 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80747x1_3 : Sum (page 80747) 32 51 (-7337) := join (a:=32) (n:=32) (m:=19) (z:=(-9216)) (w:=1879) p80747x1_2 p80747x2_3
private theorem p80747x0_3 : Sum (page 80747) 0 83 4094 := join (a:=0) (n:=32) (m:=51) (z:=11431) (w:=(-7337)) p80747x0_1 p80747x1_3
private theorem r80747 : Mixed 80747 80748 := rect_one (certify (K:=145) (blocks:=83) (s:=(-468)) (t:=4094) (by decide +kernel) s80747x0_1 p80747x0_3 (by decide +kernel))
private theorem g80747 : Mixed 80748 80749 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s80749x0_1 : Sum (candidate 80749) 1 145 (-457) := checked (by decide +kernel)
private theorem p80749x0_1 : Sum (page 80749) 0 32 11413 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80749x1_2 : Sum (page 80749) 32 32 (-9209) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80749x2_3 : Sum (page 80749) 64 19 1879 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80749x1_3 : Sum (page 80749) 32 51 (-7330) := join (a:=32) (n:=32) (m:=19) (z:=(-9209)) (w:=1879) p80749x1_2 p80749x2_3
private theorem p80749x0_3 : Sum (page 80749) 0 83 4083 := join (a:=0) (n:=32) (m:=51) (z:=11413) (w:=(-7330)) p80749x0_1 p80749x1_3
private theorem r80749 : Mixed 80749 80750 := rect_one (certify (K:=145) (blocks:=83) (s:=(-457)) (t:=4083) (by decide +kernel) s80749x0_1 p80749x0_3 (by decide +kernel))
private theorem g80749 : Mixed 80750 80761 := from_sparse (skip_interval (n:=11) (w:=0x200e02288100a020b8400602) (by decide +kernel))
private theorem s80761x0_1 : Sum (candidate 80761) 1 145 (-445) := checked (by decide +kernel)
private theorem p80761x0_1 : Sum (page 80761) 0 32 11404 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80761x1_2 : Sum (page 80761) 32 32 (-9214) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80761x2_3 : Sum (page 80761) 64 19 1881 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80761x1_3 : Sum (page 80761) 32 51 (-7333) := join (a:=32) (n:=32) (m:=19) (z:=(-9214)) (w:=1881) p80761x1_2 p80761x2_3
private theorem p80761x0_3 : Sum (page 80761) 0 83 4071 := join (a:=0) (n:=32) (m:=51) (z:=11404) (w:=(-7333)) p80761x0_1 p80761x1_3
private theorem r80761 : Mixed 80761 80762 := rect_one (certify (K:=145) (blocks:=83) (s:=(-445)) (t:=4071) (by decide +kernel) s80761x0_1 p80761x0_3 (by decide +kernel))
private theorem g80761 : Mixed 80762 80777 := from_sparse (skip_interval (n:=15) (w:=0x20120203810760201a002202028100602) (by decide +kernel))
private theorem s80777x0_1 : Sum (candidate 80777) 1 145 (-390) := checked (by decide +kernel)
private theorem p80777x0_1 : Sum (page 80777) 0 32 11339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80777x1_2 : Sum (page 80777) 32 32 (-9211) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80777x2_3 : Sum (page 80777) 64 19 1888 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80777x1_3 : Sum (page 80777) 32 51 (-7323) := join (a:=32) (n:=32) (m:=19) (z:=(-9211)) (w:=1888) p80777x1_2 p80777x2_3
private theorem p80777x0_3 : Sum (page 80777) 0 83 4016 := join (a:=0) (n:=32) (m:=51) (z:=11339) (w:=(-7323)) p80777x0_1 p80777x1_3
private theorem r80777 : Mixed 80777 80778 := rect_one (certify (K:=145) (blocks:=83) (s:=(-390)) (t:=4016) (by decide +kernel) s80777x0_1 p80777x0_3 (by decide +kernel))
private theorem g80777 : Mixed 80778 80779 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s80779x0_1 : Sum (candidate 80779) 1 145 (-403) := checked (by decide +kernel)
private theorem p80779x0_1 : Sum (page 80779) 0 32 11361 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80779x1_2 : Sum (page 80779) 32 32 (-9220) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80779x2_3 : Sum (page 80779) 64 19 1888 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80779x1_3 : Sum (page 80779) 32 51 (-7332) := join (a:=32) (n:=32) (m:=19) (z:=(-9220)) (w:=1888) p80779x1_2 p80779x2_3
private theorem p80779x0_3 : Sum (page 80779) 0 83 4029 := join (a:=0) (n:=32) (m:=51) (z:=11361) (w:=(-7332)) p80779x0_1 p80779x1_3
private theorem r80779 : Mixed 80779 80780 := rect_one (certify (K:=145) (blocks:=83) (s:=(-403)) (t:=4029) (by decide +kernel) s80779x0_1 p80779x0_3 (by decide +kernel))
private theorem g80779 : Mixed 80780 80783 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s80783x0_1 : Sum (candidate 80783) 1 145 (-416) := checked (by decide +kernel)
private theorem p80783x0_1 : Sum (page 80783) 0 32 11387 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80783x1_2 : Sum (page 80783) 32 32 (-9237) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80783x2_3 : Sum (page 80783) 64 19 1892 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80783x1_3 : Sum (page 80783) 32 51 (-7345) := join (a:=32) (n:=32) (m:=19) (z:=(-9237)) (w:=1892) p80783x1_2 p80783x2_3
private theorem p80783x0_3 : Sum (page 80783) 0 83 4042 := join (a:=0) (n:=32) (m:=51) (z:=11387) (w:=(-7345)) p80783x0_1 p80783x1_3
private theorem r80783 : Mixed 80783 80784 := rect_one (certify (K:=145) (blocks:=83) (s:=(-416)) (t:=4042) (by decide +kernel) s80783x0_1 p80783x0_3 (by decide +kernel))
private theorem g80783 : Mixed 80784 80789 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s80789x0_1 : Sum (candidate 80789) 1 145 (-423) := checked (by decide +kernel)
private theorem p80789x0_1 : Sum (page 80789) 0 32 11374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80789x1_2 : Sum (page 80789) 32 32 (-9226) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80789x2_3 : Sum (page 80789) 64 19 1901 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80789x1_3 : Sum (page 80789) 32 51 (-7325) := join (a:=32) (n:=32) (m:=19) (z:=(-9226)) (w:=1901) p80789x1_2 p80789x2_3
private theorem p80789x0_3 : Sum (page 80789) 0 83 4049 := join (a:=0) (n:=32) (m:=51) (z:=11374) (w:=(-7325)) p80789x0_1 p80789x1_3
private theorem r80789 : Mixed 80789 80790 := rect_one (certify (K:=145) (blocks:=83) (s:=(-423)) (t:=4049) (by decide +kernel) s80789x0_1 p80789x0_3 (by decide +kernel))
private theorem g80789 : Mixed 80790 80803 := from_sparse (skip_interval (n:=13) (w:=0x2188800602158100a02048215a02) (by decide +kernel))
private theorem s80803x0_1 : Sum (candidate 80803) 1 145 (-417) := checked (by decide +kernel)
private theorem p80803x0_1 : Sum (page 80803) 0 32 11326 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80803x1_2 : Sum (page 80803) 32 32 (-9165) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80803x2_3 : Sum (page 80803) 64 19 1882 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80803x1_3 : Sum (page 80803) 32 51 (-7283) := join (a:=32) (n:=32) (m:=19) (z:=(-9165)) (w:=1882) p80803x1_2 p80803x2_3
private theorem p80803x0_3 : Sum (page 80803) 0 83 4043 := join (a:=0) (n:=32) (m:=51) (z:=11326) (w:=(-7283)) p80803x0_1 p80803x1_3
private theorem r80803 : Mixed 80803 80804 := rect_one (certify (K:=145) (blocks:=83) (s:=(-417)) (t:=4043) (by decide +kernel) s80803x0_1 p80803x0_3 (by decide +kernel))
private theorem g80803 : Mixed 80804 80809 := from_sparse (skip_interval (n:=5) (w:=0x8098080604) (by decide +kernel))
private theorem s80809x0_1 : Sum (candidate 80809) 1 145 (-453) := checked (by decide +kernel)
private theorem p80809x0_1 : Sum (page 80809) 0 32 11348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80809x1_2 : Sum (page 80809) 32 32 (-9155) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80809x2_3 : Sum (page 80809) 64 19 1886 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80809x1_3 : Sum (page 80809) 32 51 (-7269) := join (a:=32) (n:=32) (m:=19) (z:=(-9155)) (w:=1886) p80809x1_2 p80809x2_3
private theorem p80809x0_3 : Sum (page 80809) 0 83 4079 := join (a:=0) (n:=32) (m:=51) (z:=11348) (w:=(-7269)) p80809x0_1 p80809x1_3
private theorem r80809 : Mixed 80809 80810 := rect_one (certify (K:=145) (blocks:=83) (s:=(-453)) (t:=4079) (by decide +kernel) s80809x0_1 p80809x0_3 (by decide +kernel))
private theorem g80809 : Mixed 80810 80819 := from_sparse (skip_interval (n:=9) (w:=0x2018400a02698103602) (by decide +kernel))
private theorem s80819x0_1 : Sum (candidate 80819) 1 145 (-466) := checked (by decide +kernel)
private theorem p80819x0_1 : Sum (page 80819) 0 32 11363 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80819x1_2 : Sum (page 80819) 32 32 (-9139) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80819x2_3 : Sum (page 80819) 64 19 1868 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80819x1_3 : Sum (page 80819) 32 51 (-7271) := join (a:=32) (n:=32) (m:=19) (z:=(-9139)) (w:=1868) p80819x1_2 p80819x2_3
private theorem p80819x0_3 : Sum (page 80819) 0 83 4092 := join (a:=0) (n:=32) (m:=51) (z:=11363) (w:=(-7271)) p80819x0_1 p80819x1_3
private theorem r80819 : Mixed 80819 80820 := rect_one (certify (K:=145) (blocks:=83) (s:=(-466)) (t:=4092) (by decide +kernel) s80819x0_1 p80819x0_3 (by decide +kernel))
private theorem g80819 : Mixed 80820 80831 := from_sparse (skip_interval (n:=11) (w:=0x81204418083208018081a04) (by decide +kernel))
private theorem s80831x0_1 : Sum (candidate 80831) 1 145 (-486) := checked (by decide +kernel)
private theorem p80831x0_1 : Sum (page 80831) 0 32 11401 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80831x1_2 : Sum (page 80831) 32 32 (-9148) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80831x2_3 : Sum (page 80831) 64 19 1859 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80831x1_3 : Sum (page 80831) 32 51 (-7289) := join (a:=32) (n:=32) (m:=19) (z:=(-9148)) (w:=1859) p80831x1_2 p80831x2_3
private theorem p80831x0_3 : Sum (page 80831) 0 83 4112 := join (a:=0) (n:=32) (m:=51) (z:=11401) (w:=(-7289)) p80831x0_1 p80831x1_3
private theorem r80831 : Mixed 80831 80832 := rect_one (certify (K:=145) (blocks:=83) (s:=(-486)) (t:=4112) (by decide +kernel) s80831x0_1 p80831x0_3 (by decide +kernel))
private theorem g80831 : Mixed 80832 80833 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s80833x0_1 : Sum (candidate 80833) 1 145 (-476) := checked (by decide +kernel)
private theorem p80833x0_1 : Sum (page 80833) 0 32 11398 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80833x1_2 : Sum (page 80833) 32 32 (-9144) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80833x2_3 : Sum (page 80833) 64 19 1848 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p80833x1_3 : Sum (page 80833) 32 51 (-7296) := join (a:=32) (n:=32) (m:=19) (z:=(-9144)) (w:=1848) p80833x1_2 p80833x2_3
private theorem p80833x0_3 : Sum (page 80833) 0 83 4102 := join (a:=0) (n:=32) (m:=51) (z:=11398) (w:=(-7296)) p80833x0_1 p80833x1_3
private theorem r80833 : Mixed 80833 80834 := rect_one (certify (K:=145) (blocks:=83) (s:=(-476)) (t:=4102) (by decide +kernel) s80833x0_1 p80833x0_3 (by decide +kernel))
private theorem g80833 : Mixed 80834 80849 := from_sparse (skip_interval (n:=15) (w:=0x401202028100e02018201602728100602) (by decide +kernel))
private theorem h0_1 : Mixed 80329 80330 := r80329
private theorem h1_2 : Mixed 80330 80341 := g80329
private theorem h2_3 : Mixed 80341 80342 := r80341
private theorem h1_3 : Mixed 80330 80342 := mixed_join (b:=80341) h1_2 h2_3
private theorem h0_3 : Mixed 80329 80342 := mixed_join (b:=80330) h0_1 h1_3
private theorem h3_4 : Mixed 80342 80347 := g80341
private theorem h4_5 : Mixed 80347 80348 := r80347
private theorem h5_6 : Mixed 80348 80363 := g80347
private theorem h4_6 : Mixed 80347 80363 := mixed_join (b:=80348) h4_5 h5_6
private theorem h3_6 : Mixed 80342 80363 := mixed_join (b:=80347) h3_4 h4_6
private theorem h0_6 : Mixed 80329 80363 := mixed_join (b:=80342) h0_3 h3_6
private theorem h6_7 : Mixed 80363 80364 := r80363
private theorem h7_8 : Mixed 80364 80369 := g80363
private theorem h8_9 : Mixed 80369 80370 := r80369
private theorem h7_9 : Mixed 80364 80370 := mixed_join (b:=80369) h7_8 h8_9
private theorem h6_9 : Mixed 80363 80370 := mixed_join (b:=80364) h6_7 h7_9
private theorem h9_10 : Mixed 80370 80387 := g80369
private theorem h10_11 : Mixed 80387 80388 := r80387
private theorem h11_12 : Mixed 80388 80407 := g80387
private theorem h10_12 : Mixed 80387 80407 := mixed_join (b:=80388) h10_11 h11_12
private theorem h9_12 : Mixed 80370 80407 := mixed_join (b:=80387) h9_10 h10_12
private theorem h6_12 : Mixed 80363 80407 := mixed_join (b:=80370) h6_9 h9_12
private theorem h0_12 : Mixed 80329 80407 := mixed_join (b:=80363) h0_6 h6_12
private theorem h12_13 : Mixed 80407 80408 := r80407
private theorem h13_14 : Mixed 80408 80429 := g80407
private theorem h14_15 : Mixed 80429 80430 := r80429
private theorem h13_15 : Mixed 80408 80430 := mixed_join (b:=80429) h13_14 h14_15
private theorem h12_15 : Mixed 80407 80430 := mixed_join (b:=80408) h12_13 h13_15
private theorem h15_16 : Mixed 80430 80447 := g80429
private theorem h16_17 : Mixed 80447 80448 := r80447
private theorem h17_18 : Mixed 80448 80449 := g80447
private theorem h16_18 : Mixed 80447 80449 := mixed_join (b:=80448) h16_17 h17_18
private theorem h15_18 : Mixed 80430 80449 := mixed_join (b:=80447) h15_16 h16_18
private theorem h12_18 : Mixed 80407 80449 := mixed_join (b:=80430) h12_15 h15_18
private theorem h18_19 : Mixed 80449 80450 := r80449
private theorem h19_20 : Mixed 80450 80471 := g80449
private theorem h20_21 : Mixed 80471 80472 := r80471
private theorem h19_21 : Mixed 80450 80472 := mixed_join (b:=80471) h19_20 h20_21
private theorem h18_21 : Mixed 80449 80472 := mixed_join (b:=80450) h18_19 h19_21
private theorem h21_22 : Mixed 80472 80473 := g80471
private theorem h22_23 : Mixed 80473 80474 := r80473
private theorem h23_24 : Mixed 80474 80489 := g80473
private theorem h22_24 : Mixed 80473 80489 := mixed_join (b:=80474) h22_23 h23_24
private theorem h21_24 : Mixed 80472 80489 := mixed_join (b:=80473) h21_22 h22_24
private theorem h18_24 : Mixed 80449 80489 := mixed_join (b:=80472) h18_21 h21_24
private theorem h12_24 : Mixed 80407 80489 := mixed_join (b:=80449) h12_18 h18_24
private theorem h0_24 : Mixed 80329 80489 := mixed_join (b:=80407) h0_12 h12_24
private theorem h24_25 : Mixed 80489 80490 := r80489
private theorem h25_26 : Mixed 80490 80491 := g80489
private theorem h26_27 : Mixed 80491 80492 := r80491
private theorem h25_27 : Mixed 80490 80492 := mixed_join (b:=80491) h25_26 h26_27
private theorem h24_27 : Mixed 80489 80492 := mixed_join (b:=80490) h24_25 h25_27
private theorem h27_28 : Mixed 80492 80513 := g80491
private theorem h28_29 : Mixed 80513 80514 := r80513
private theorem h29_30 : Mixed 80514 80527 := g80513
private theorem h28_30 : Mixed 80513 80527 := mixed_join (b:=80514) h28_29 h29_30
private theorem h27_30 : Mixed 80492 80527 := mixed_join (b:=80513) h27_28 h28_30
private theorem h24_30 : Mixed 80489 80527 := mixed_join (b:=80492) h24_27 h27_30
private theorem h30_31 : Mixed 80527 80528 := r80527
private theorem h31_32 : Mixed 80528 80537 := g80527
private theorem h32_33 : Mixed 80537 80538 := r80537
private theorem h31_33 : Mixed 80528 80538 := mixed_join (b:=80537) h31_32 h32_33
private theorem h30_33 : Mixed 80527 80538 := mixed_join (b:=80528) h30_31 h31_33
private theorem h33_34 : Mixed 80538 80557 := g80537
private theorem h34_35 : Mixed 80557 80558 := r80557
private theorem h35_36 : Mixed 80558 80567 := g80557
private theorem h34_36 : Mixed 80557 80567 := mixed_join (b:=80558) h34_35 h35_36
private theorem h33_36 : Mixed 80538 80567 := mixed_join (b:=80557) h33_34 h34_36
private theorem h30_36 : Mixed 80527 80567 := mixed_join (b:=80538) h30_33 h33_36
private theorem h24_36 : Mixed 80489 80567 := mixed_join (b:=80527) h24_30 h30_36
private theorem h36_37 : Mixed 80567 80568 := r80567
private theorem h37_38 : Mixed 80568 80599 := g80567
private theorem h38_39 : Mixed 80599 80600 := r80599
private theorem h37_39 : Mixed 80568 80600 := mixed_join (b:=80599) h37_38 h38_39
private theorem h36_39 : Mixed 80567 80600 := mixed_join (b:=80568) h36_37 h37_39
private theorem h39_40 : Mixed 80600 80603 := g80599
private theorem h40_41 : Mixed 80603 80604 := r80603
private theorem h41_42 : Mixed 80604 80611 := g80603
private theorem h40_42 : Mixed 80603 80611 := mixed_join (b:=80604) h40_41 h41_42
private theorem h39_42 : Mixed 80600 80611 := mixed_join (b:=80603) h39_40 h40_42
private theorem h36_42 : Mixed 80567 80611 := mixed_join (b:=80600) h36_39 h39_42
private theorem h42_43 : Mixed 80611 80612 := r80611
private theorem h43_44 : Mixed 80612 80621 := g80611
private theorem h44_45 : Mixed 80621 80622 := r80621
private theorem h43_45 : Mixed 80612 80622 := mixed_join (b:=80621) h43_44 h44_45
private theorem h42_45 : Mixed 80611 80622 := mixed_join (b:=80612) h42_43 h43_45
private theorem h45_46 : Mixed 80622 80627 := g80621
private theorem h46_47 : Mixed 80627 80628 := r80627
private theorem h47_48 : Mixed 80628 80629 := g80627
private theorem h46_48 : Mixed 80627 80629 := mixed_join (b:=80628) h46_47 h47_48
private theorem h45_48 : Mixed 80622 80629 := mixed_join (b:=80627) h45_46 h46_48
private theorem h42_48 : Mixed 80611 80629 := mixed_join (b:=80622) h42_45 h45_48
private theorem h36_48 : Mixed 80567 80629 := mixed_join (b:=80611) h36_42 h42_48
private theorem h24_48 : Mixed 80489 80629 := mixed_join (b:=80567) h24_36 h36_48
private theorem h0_48 : Mixed 80329 80629 := mixed_join (b:=80489) h0_24 h24_48
private theorem h48_49 : Mixed 80629 80630 := r80629
private theorem h49_50 : Mixed 80630 80651 := g80629
private theorem h50_51 : Mixed 80651 80652 := r80651
private theorem h49_51 : Mixed 80630 80652 := mixed_join (b:=80651) h49_50 h50_51
private theorem h48_51 : Mixed 80629 80652 := mixed_join (b:=80630) h48_49 h49_51
private theorem h51_52 : Mixed 80652 80657 := g80651
private theorem h52_53 : Mixed 80657 80658 := r80657
private theorem h53_54 : Mixed 80658 80669 := g80657
private theorem h52_54 : Mixed 80657 80669 := mixed_join (b:=80658) h52_53 h53_54
private theorem h51_54 : Mixed 80652 80669 := mixed_join (b:=80657) h51_52 h52_54
private theorem h48_54 : Mixed 80629 80669 := mixed_join (b:=80652) h48_51 h51_54
private theorem h54_55 : Mixed 80669 80670 := r80669
private theorem h55_56 : Mixed 80670 80671 := g80669
private theorem h56_57 : Mixed 80671 80672 := r80671
private theorem h55_57 : Mixed 80670 80672 := mixed_join (b:=80671) h55_56 h56_57
private theorem h54_57 : Mixed 80669 80672 := mixed_join (b:=80670) h54_55 h55_57
private theorem h57_58 : Mixed 80672 80677 := g80671
private theorem h58_59 : Mixed 80677 80678 := r80677
private theorem h59_60 : Mixed 80678 80681 := g80677
private theorem h58_60 : Mixed 80677 80681 := mixed_join (b:=80678) h58_59 h59_60
private theorem h57_60 : Mixed 80672 80681 := mixed_join (b:=80677) h57_58 h58_60
private theorem h54_60 : Mixed 80669 80681 := mixed_join (b:=80672) h54_57 h57_60
private theorem h48_60 : Mixed 80629 80681 := mixed_join (b:=80669) h48_54 h54_60
private theorem h60_61 : Mixed 80681 80682 := r80681
private theorem h61_62 : Mixed 80682 80683 := g80681
private theorem h62_63 : Mixed 80683 80684 := r80683
private theorem h61_63 : Mixed 80682 80684 := mixed_join (b:=80683) h61_62 h62_63
private theorem h60_63 : Mixed 80681 80684 := mixed_join (b:=80682) h60_61 h61_63
private theorem h63_64 : Mixed 80684 80687 := g80683
private theorem h64_65 : Mixed 80687 80688 := r80687
private theorem h65_66 : Mixed 80688 80701 := g80687
private theorem h64_66 : Mixed 80687 80701 := mixed_join (b:=80688) h64_65 h65_66
private theorem h63_66 : Mixed 80684 80701 := mixed_join (b:=80687) h63_64 h64_66
private theorem h60_66 : Mixed 80681 80701 := mixed_join (b:=80684) h60_63 h63_66
private theorem h66_67 : Mixed 80701 80702 := r80701
private theorem h67_68 : Mixed 80702 80713 := g80701
private theorem h68_69 : Mixed 80713 80714 := r80713
private theorem h67_69 : Mixed 80702 80714 := mixed_join (b:=80713) h67_68 h68_69
private theorem h66_69 : Mixed 80701 80714 := mixed_join (b:=80702) h66_67 h67_69
private theorem h69_70 : Mixed 80714 80737 := g80713
private theorem h70_71 : Mixed 80737 80738 := r80737
private theorem h71_72 : Mixed 80738 80747 := g80737
private theorem h70_72 : Mixed 80737 80747 := mixed_join (b:=80738) h70_71 h71_72
private theorem h69_72 : Mixed 80714 80747 := mixed_join (b:=80737) h69_70 h70_72
private theorem h66_72 : Mixed 80701 80747 := mixed_join (b:=80714) h66_69 h69_72
private theorem h60_72 : Mixed 80681 80747 := mixed_join (b:=80701) h60_66 h66_72
private theorem h48_72 : Mixed 80629 80747 := mixed_join (b:=80681) h48_60 h60_72
private theorem h72_73 : Mixed 80747 80748 := r80747
private theorem h73_74 : Mixed 80748 80749 := g80747
private theorem h74_75 : Mixed 80749 80750 := r80749
private theorem h73_75 : Mixed 80748 80750 := mixed_join (b:=80749) h73_74 h74_75
private theorem h72_75 : Mixed 80747 80750 := mixed_join (b:=80748) h72_73 h73_75
private theorem h75_76 : Mixed 80750 80761 := g80749
private theorem h76_77 : Mixed 80761 80762 := r80761
private theorem h77_78 : Mixed 80762 80777 := g80761
private theorem h76_78 : Mixed 80761 80777 := mixed_join (b:=80762) h76_77 h77_78
private theorem h75_78 : Mixed 80750 80777 := mixed_join (b:=80761) h75_76 h76_78
private theorem h72_78 : Mixed 80747 80777 := mixed_join (b:=80750) h72_75 h75_78
private theorem h78_79 : Mixed 80777 80778 := r80777
private theorem h79_80 : Mixed 80778 80779 := g80777
private theorem h80_81 : Mixed 80779 80780 := r80779
private theorem h79_81 : Mixed 80778 80780 := mixed_join (b:=80779) h79_80 h80_81
private theorem h78_81 : Mixed 80777 80780 := mixed_join (b:=80778) h78_79 h79_81
private theorem h81_82 : Mixed 80780 80783 := g80779
private theorem h82_83 : Mixed 80783 80784 := r80783
private theorem h83_84 : Mixed 80784 80789 := g80783
private theorem h82_84 : Mixed 80783 80789 := mixed_join (b:=80784) h82_83 h83_84
private theorem h81_84 : Mixed 80780 80789 := mixed_join (b:=80783) h81_82 h82_84
private theorem h78_84 : Mixed 80777 80789 := mixed_join (b:=80780) h78_81 h81_84
private theorem h72_84 : Mixed 80747 80789 := mixed_join (b:=80777) h72_78 h78_84
private theorem h84_85 : Mixed 80789 80790 := r80789
private theorem h85_86 : Mixed 80790 80803 := g80789
private theorem h86_87 : Mixed 80803 80804 := r80803
private theorem h85_87 : Mixed 80790 80804 := mixed_join (b:=80803) h85_86 h86_87
private theorem h84_87 : Mixed 80789 80804 := mixed_join (b:=80790) h84_85 h85_87
private theorem h87_88 : Mixed 80804 80809 := g80803
private theorem h88_89 : Mixed 80809 80810 := r80809
private theorem h89_90 : Mixed 80810 80819 := g80809
private theorem h88_90 : Mixed 80809 80819 := mixed_join (b:=80810) h88_89 h89_90
private theorem h87_90 : Mixed 80804 80819 := mixed_join (b:=80809) h87_88 h88_90
private theorem h84_90 : Mixed 80789 80819 := mixed_join (b:=80804) h84_87 h87_90
private theorem h90_91 : Mixed 80819 80820 := r80819
private theorem h91_92 : Mixed 80820 80831 := g80819
private theorem h92_93 : Mixed 80831 80832 := r80831
private theorem h91_93 : Mixed 80820 80832 := mixed_join (b:=80831) h91_92 h92_93
private theorem h90_93 : Mixed 80819 80832 := mixed_join (b:=80820) h90_91 h91_93
private theorem h93_94 : Mixed 80832 80833 := g80831
private theorem h94_95 : Mixed 80833 80834 := r80833
private theorem h95_96 : Mixed 80834 80849 := g80833
private theorem h94_96 : Mixed 80833 80849 := mixed_join (b:=80834) h94_95 h95_96
private theorem h93_96 : Mixed 80832 80849 := mixed_join (b:=80833) h93_94 h94_96
private theorem h90_96 : Mixed 80819 80849 := mixed_join (b:=80832) h90_93 h93_96
private theorem h84_96 : Mixed 80789 80849 := mixed_join (b:=80819) h84_90 h90_96
private theorem h72_96 : Mixed 80747 80849 := mixed_join (b:=80789) h72_84 h84_96
private theorem h48_96 : Mixed 80629 80849 := mixed_join (b:=80747) h48_72 h72_96
private theorem h0_96 : Mixed 80329 80849 := mixed_join (b:=80629) h0_48 h48_96
public theorem rows : Mixed 80329 80849 := h0_96
end ButheNumeric.Rect.RectGroup166
