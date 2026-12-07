module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup073
private theorem s31973x0_1 : Sum (candidate 31973) 1 192 923 := checked (by decide +kernel)
private theorem s31973x1_2 : Sum (candidate 31973) 193 39 (-2457) := checked (by decide +kernel)
private theorem s31973x0_2 : Sum (candidate 31973) 1 231 (-1534) := join (a:=1) (n:=192) (m:=39) (z:=923) (w:=(-2457)) s31973x0_1 s31973x1_2
private theorem p31973x0_1 : Sum (page 31973) 0 32 28756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31973x1_2 : Sum (page 31973) 32 32 (-23242) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31973x0_2 : Sum (page 31973) 0 64 5514 := join (a:=0) (n:=32) (m:=32) (z:=28756) (w:=(-23242)) p31973x0_1 p31973x1_2
private theorem p31973x2_3 : Sum (page 31973) 64 32 (-29621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31973x3_4 : Sum (page 31973) 96 32 20991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31973x4_5 : Sum (page 31973) 128 4 5806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31973x3_5 : Sum (page 31973) 96 36 26797 := join (a:=96) (n:=32) (m:=4) (z:=20991) (w:=5806) p31973x3_4 p31973x4_5
private theorem p31973x2_5 : Sum (page 31973) 64 68 (-2824) := join (a:=64) (n:=32) (m:=36) (z:=(-29621)) (w:=26797) p31973x2_3 p31973x3_5
private theorem p31973x0_5 : Sum (page 31973) 0 132 2690 := join (a:=0) (n:=64) (m:=68) (z:=5514) (w:=(-2824)) p31973x0_2 p31973x2_5
private theorem r31973 : Mixed 31973 31974 := rect_one (certify (K:=231) (blocks:=132) (s:=(-1534)) (t:=2690) (by decide +kernel) s31973x0_2 p31973x0_5 (by decide +kernel))
private theorem g31973 : Mixed 31974 31981 := from_sparse (skip_interval (n:=7) (w:=0x10e202048203202) (by decide +kernel))
private theorem s31981x0_1 : Sum (candidate 31981) 1 192 909 := checked (by decide +kernel)
private theorem s31981x1_2 : Sum (candidate 31981) 193 39 (-2449) := checked (by decide +kernel)
private theorem s31981x0_2 : Sum (candidate 31981) 1 231 (-1540) := join (a:=1) (n:=192) (m:=39) (z:=909) (w:=(-2449)) s31981x0_1 s31981x1_2
private theorem p31981x0_1 : Sum (page 31981) 0 32 28848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31981x1_2 : Sum (page 31981) 32 32 (-23316) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31981x0_2 : Sum (page 31981) 0 64 5532 := join (a:=0) (n:=32) (m:=32) (z:=28848) (w:=(-23316)) p31981x0_1 p31981x1_2
private theorem p31981x2_3 : Sum (page 31981) 64 32 (-29645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31981x3_4 : Sum (page 31981) 96 32 21006 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31981x4_5 : Sum (page 31981) 128 4 5803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31981x3_5 : Sum (page 31981) 96 36 26809 := join (a:=96) (n:=32) (m:=4) (z:=21006) (w:=5803) p31981x3_4 p31981x4_5
private theorem p31981x2_5 : Sum (page 31981) 64 68 (-2836) := join (a:=64) (n:=32) (m:=36) (z:=(-29645)) (w:=26809) p31981x2_3 p31981x3_5
private theorem p31981x0_5 : Sum (page 31981) 0 132 2696 := join (a:=0) (n:=64) (m:=68) (z:=5532) (w:=(-2836)) p31981x0_2 p31981x2_5
private theorem r31981 : Mixed 31981 31982 := rect_one (certify (K:=231) (blocks:=132) (s:=(-1540)) (t:=2696) (by decide +kernel) s31981x0_2 p31981x0_5 (by decide +kernel))
private theorem g31981 : Mixed 31982 31991 := from_sparse (skip_interval (n:=9) (w:=0x2018103a02028400602) (by decide +kernel))
private theorem s31991x0_1 : Sum (candidate 31991) 1 192 873 := checked (by decide +kernel)
private theorem s31991x1_2 : Sum (candidate 31991) 193 39 (-2454) := checked (by decide +kernel)
private theorem s31991x0_2 : Sum (candidate 31991) 1 231 (-1581) := join (a:=1) (n:=192) (m:=39) (z:=873) (w:=(-2454)) s31991x0_1 s31991x1_2
private theorem p31991x0_1 : Sum (page 31991) 0 32 28759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31991x1_2 : Sum (page 31991) 32 32 (-23222) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31991x0_2 : Sum (page 31991) 0 64 5537 := join (a:=0) (n:=32) (m:=32) (z:=28759) (w:=(-23222)) p31991x0_1 p31991x1_2
private theorem p31991x2_3 : Sum (page 31991) 64 32 (-29595) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31991x3_4 : Sum (page 31991) 96 32 20993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31991x4_5 : Sum (page 31991) 128 4 5802 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31991x3_5 : Sum (page 31991) 96 36 26795 := join (a:=96) (n:=32) (m:=4) (z:=20993) (w:=5802) p31991x3_4 p31991x4_5
private theorem p31991x2_5 : Sum (page 31991) 64 68 (-2800) := join (a:=64) (n:=32) (m:=36) (z:=(-29595)) (w:=26795) p31991x2_3 p31991x3_5
private theorem p31991x0_5 : Sum (page 31991) 0 132 2737 := join (a:=0) (n:=64) (m:=68) (z:=5537) (w:=(-2800)) p31991x0_2 p31991x2_5
private theorem r31991 : Mixed 31991 31992 := rect_one (certify (K:=231) (blocks:=132) (s:=(-1581)) (t:=2737) (by decide +kernel) s31991x0_2 p31991x0_5 (by decide +kernel))
private theorem g31991 : Mixed 31992 32003 := from_sparse (skip_interval (n:=11) (w:=0x8067d058086204288081a08) (by decide +kernel))
private theorem s32003x0_1 : Sum (candidate 32003) 1 192 798 := checked (by decide +kernel)
private theorem s32003x1_2 : Sum (candidate 32003) 193 40 (-2534) := checked (by decide +kernel)
private theorem s32003x0_2 : Sum (candidate 32003) 1 232 (-1736) := join (a:=1) (n:=192) (m:=40) (z:=798) (w:=(-2534)) s32003x0_1 s32003x1_2
private theorem p32003x0_1 : Sum (page 32003) 0 32 28829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32003x1_2 : Sum (page 32003) 32 32 (-23116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32003x0_2 : Sum (page 32003) 0 64 5713 := join (a:=0) (n:=32) (m:=32) (z:=28829) (w:=(-23116)) p32003x0_1 p32003x1_2
private theorem p32003x2_3 : Sum (page 32003) 64 32 (-29645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32003x3_4 : Sum (page 32003) 96 32 21015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32003x4_5 : Sum (page 32003) 128 3 2334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32003x3_5 : Sum (page 32003) 96 35 23349 := join (a:=96) (n:=32) (m:=3) (z:=21015) (w:=2334) p32003x3_4 p32003x4_5
private theorem p32003x2_5 : Sum (page 32003) 64 67 (-6296) := join (a:=64) (n:=32) (m:=35) (z:=(-29645)) (w:=23349) p32003x2_3 p32003x3_5
private theorem p32003x0_5 : Sum (page 32003) 0 131 (-583) := join (a:=0) (n:=64) (m:=67) (z:=5713) (w:=(-6296)) p32003x0_2 p32003x2_5
private theorem r32003 : Mixed 32003 32004 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1736)) (t:=(-583)) (by decide +kernel) s32003x0_2 p32003x0_5 (by decide +kernel))
private theorem g32003 : Mixed 32004 32009 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s32009x0_1 : Sum (candidate 32009) 1 192 779 := checked (by decide +kernel)
private theorem s32009x1_2 : Sum (candidate 32009) 193 40 (-2480) := checked (by decide +kernel)
private theorem s32009x0_2 : Sum (candidate 32009) 1 232 (-1701) := join (a:=1) (n:=192) (m:=40) (z:=779) (w:=(-2480)) s32009x0_1 s32009x1_2
private theorem p32009x0_1 : Sum (page 32009) 0 32 28798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32009x1_2 : Sum (page 32009) 32 32 (-23113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32009x0_2 : Sum (page 32009) 0 64 5685 := join (a:=0) (n:=32) (m:=32) (z:=28798) (w:=(-23113)) p32009x0_1 p32009x1_2
private theorem p32009x2_3 : Sum (page 32009) 64 32 (-29637) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32009x3_4 : Sum (page 32009) 96 32 21000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32009x4_5 : Sum (page 32009) 128 3 2334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32009x3_5 : Sum (page 32009) 96 35 23334 := join (a:=96) (n:=32) (m:=3) (z:=21000) (w:=2334) p32009x3_4 p32009x4_5
private theorem p32009x2_5 : Sum (page 32009) 64 67 (-6303) := join (a:=64) (n:=32) (m:=35) (z:=(-29637)) (w:=23334) p32009x2_3 p32009x3_5
private theorem p32009x0_5 : Sum (page 32009) 0 131 (-618) := join (a:=0) (n:=64) (m:=67) (z:=5685) (w:=(-6303)) p32009x0_2 p32009x2_5
private theorem r32009 : Mixed 32009 32010 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1701)) (t:=(-618)) (by decide +kernel) s32009x0_2 p32009x0_5 (by decide +kernel))
private theorem g32009 : Mixed 32010 32027 := from_sparse (skip_interval (n:=17) (w:=0x2018203e02058100602328400a02048100e02) (by decide +kernel))
private theorem s32027x0_1 : Sum (candidate 32027) 1 192 839 := checked (by decide +kernel)
private theorem s32027x1_2 : Sum (candidate 32027) 193 40 (-2525) := checked (by decide +kernel)
private theorem s32027x0_2 : Sum (candidate 32027) 1 232 (-1686) := join (a:=1) (n:=192) (m:=40) (z:=839) (w:=(-2525)) s32027x0_1 s32027x1_2
private theorem p32027x0_1 : Sum (page 32027) 0 32 28746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32027x1_2 : Sum (page 32027) 32 32 (-23221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32027x0_2 : Sum (page 32027) 0 64 5525 := join (a:=0) (n:=32) (m:=32) (z:=28746) (w:=(-23221)) p32027x0_1 p32027x1_2
private theorem p32027x2_3 : Sum (page 32027) 64 32 (-29491) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32027x3_4 : Sum (page 32027) 96 32 20988 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32027x4_5 : Sum (page 32027) 128 3 2345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32027x3_5 : Sum (page 32027) 96 35 23333 := join (a:=96) (n:=32) (m:=3) (z:=20988) (w:=2345) p32027x3_4 p32027x4_5
private theorem p32027x2_5 : Sum (page 32027) 64 67 (-6158) := join (a:=64) (n:=32) (m:=35) (z:=(-29491)) (w:=23333) p32027x2_3 p32027x3_5
private theorem p32027x0_5 : Sum (page 32027) 0 131 (-633) := join (a:=0) (n:=64) (m:=67) (z:=5525) (w:=(-6158)) p32027x0_2 p32027x2_5
private theorem r32027 : Mixed 32027 32028 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1686)) (t:=(-633)) (by decide +kernel) s32027x0_2 p32027x0_5 (by decide +kernel))
private theorem g32027 : Mixed 32028 32029 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s32029x0_1 : Sum (candidate 32029) 1 192 850 := checked (by decide +kernel)
private theorem s32029x1_2 : Sum (candidate 32029) 193 40 (-2495) := checked (by decide +kernel)
private theorem s32029x0_2 : Sum (candidate 32029) 1 232 (-1645) := join (a:=1) (n:=192) (m:=40) (z:=850) (w:=(-2495)) s32029x0_1 s32029x1_2
private theorem p32029x0_1 : Sum (page 32029) 0 32 28753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32029x1_2 : Sum (page 32029) 32 32 (-23259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32029x0_2 : Sum (page 32029) 0 64 5494 := join (a:=0) (n:=32) (m:=32) (z:=28753) (w:=(-23259)) p32029x0_1 p32029x1_2
private theorem p32029x2_3 : Sum (page 32029) 64 32 (-29496) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32029x3_4 : Sum (page 32029) 96 32 20982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32029x4_5 : Sum (page 32029) 128 3 2346 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32029x3_5 : Sum (page 32029) 96 35 23328 := join (a:=96) (n:=32) (m:=3) (z:=20982) (w:=2346) p32029x3_4 p32029x4_5
private theorem p32029x2_5 : Sum (page 32029) 64 67 (-6168) := join (a:=64) (n:=32) (m:=35) (z:=(-29496)) (w:=23328) p32029x2_3 p32029x3_5
private theorem p32029x0_5 : Sum (page 32029) 0 131 (-674) := join (a:=0) (n:=64) (m:=67) (z:=5494) (w:=(-6168)) p32029x0_2 p32029x2_5
private theorem r32029 : Mixed 32029 32030 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1645)) (t:=(-674)) (by decide +kernel) s32029x0_2 p32029x0_5 (by decide +kernel))
private theorem g32029 : Mixed 32030 32041 := from_sparse (skip_interval (n:=11) (w:=0x200e02018100a02338801202) (by decide +kernel))
private theorem s32041x0_1 : Sum (candidate 32041) 1 192 807 := checked (by decide +kernel)
private theorem s32041x1_2 : Sum (candidate 32041) 193 40 (-2518) := checked (by decide +kernel)
private theorem s32041x0_2 : Sum (candidate 32041) 1 232 (-1711) := join (a:=1) (n:=192) (m:=40) (z:=807) (w:=(-2518)) s32041x0_1 s32041x1_2
private theorem p32041x0_1 : Sum (page 32041) 0 32 28772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32041x1_2 : Sum (page 32041) 32 32 (-23125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32041x0_2 : Sum (page 32041) 0 64 5647 := join (a:=0) (n:=32) (m:=32) (z:=28772) (w:=(-23125)) p32041x0_1 p32041x1_2
private theorem p32041x2_3 : Sum (page 32041) 64 32 (-29564) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32041x3_4 : Sum (page 32041) 96 32 20963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32041x4_5 : Sum (page 32041) 128 3 2346 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32041x3_5 : Sum (page 32041) 96 35 23309 := join (a:=96) (n:=32) (m:=3) (z:=20963) (w:=2346) p32041x3_4 p32041x4_5
private theorem p32041x2_5 : Sum (page 32041) 64 67 (-6255) := join (a:=64) (n:=32) (m:=35) (z:=(-29564)) (w:=23309) p32041x2_3 p32041x3_5
private theorem p32041x0_5 : Sum (page 32041) 0 131 (-608) := join (a:=0) (n:=64) (m:=67) (z:=5647) (w:=(-6255)) p32041x0_2 p32041x2_5
private theorem r32041 : Mixed 32041 32042 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1711)) (t:=(-608)) (by decide +kernel) s32041x0_2 p32041x0_5 (by decide +kernel))
private theorem g32041 : Mixed 32042 32051 := from_sparse (skip_interval (n:=9) (w:=0x20d8409202028100602) (by decide +kernel))
private theorem s32051x0_1 : Sum (candidate 32051) 1 192 830 := checked (by decide +kernel)
private theorem s32051x1_2 : Sum (candidate 32051) 193 40 (-2467) := checked (by decide +kernel)
private theorem s32051x0_2 : Sum (candidate 32051) 1 232 (-1637) := join (a:=1) (n:=192) (m:=40) (z:=830) (w:=(-2467)) s32051x0_1 s32051x1_2
private theorem p32051x0_1 : Sum (page 32051) 0 32 28696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32051x1_2 : Sum (page 32051) 32 32 (-23121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32051x0_2 : Sum (page 32051) 0 64 5575 := join (a:=0) (n:=32) (m:=32) (z:=28696) (w:=(-23121)) p32051x0_1 p32051x1_2
private theorem p32051x2_3 : Sum (page 32051) 64 32 (-29542) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32051x3_4 : Sum (page 32051) 96 32 20955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32051x4_5 : Sum (page 32051) 128 3 2330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32051x3_5 : Sum (page 32051) 96 35 23285 := join (a:=96) (n:=32) (m:=3) (z:=20955) (w:=2330) p32051x3_4 p32051x4_5
private theorem p32051x2_5 : Sum (page 32051) 64 67 (-6257) := join (a:=64) (n:=32) (m:=35) (z:=(-29542)) (w:=23285) p32051x2_3 p32051x3_5
private theorem p32051x0_5 : Sum (page 32051) 0 131 (-682) := join (a:=0) (n:=64) (m:=67) (z:=5575) (w:=(-6257)) p32051x0_2 p32051x2_5
private theorem r32051 : Mixed 32051 32052 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1637)) (t:=(-682)) (by decide +kernel) s32051x0_2 p32051x0_5 (by decide +kernel))
private theorem g32051 : Mixed 32052 32057 := from_sparse (skip_interval (n:=5) (w:=0x8018080e04) (by decide +kernel))
private theorem s32057x0_1 : Sum (candidate 32057) 1 192 793 := checked (by decide +kernel)
private theorem s32057x1_2 : Sum (candidate 32057) 193 40 (-2458) := checked (by decide +kernel)
private theorem s32057x0_2 : Sum (candidate 32057) 1 232 (-1665) := join (a:=1) (n:=192) (m:=40) (z:=793) (w:=(-2458)) s32057x0_1 s32057x1_2
private theorem p32057x0_1 : Sum (page 32057) 0 32 28746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32057x1_2 : Sum (page 32057) 32 32 (-23094) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32057x0_2 : Sum (page 32057) 0 64 5652 := join (a:=0) (n:=32) (m:=32) (z:=28746) (w:=(-23094)) p32057x0_1 p32057x1_2
private theorem p32057x2_3 : Sum (page 32057) 64 32 (-29558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32057x3_4 : Sum (page 32057) 96 32 20931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32057x4_5 : Sum (page 32057) 128 3 2321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32057x3_5 : Sum (page 32057) 96 35 23252 := join (a:=96) (n:=32) (m:=3) (z:=20931) (w:=2321) p32057x3_4 p32057x4_5
private theorem p32057x2_5 : Sum (page 32057) 64 67 (-6306) := join (a:=64) (n:=32) (m:=35) (z:=(-29558)) (w:=23252) p32057x2_3 p32057x3_5
private theorem p32057x0_5 : Sum (page 32057) 0 131 (-654) := join (a:=0) (n:=64) (m:=67) (z:=5652) (w:=(-6306)) p32057x0_2 p32057x2_5
private theorem r32057 : Mixed 32057 32058 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1665)) (t:=(-654)) (by decide +kernel) s32057x0_2 p32057x0_5 (by decide +kernel))
private theorem g32057 : Mixed 32058 32059 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s32059x0_1 : Sum (candidate 32059) 1 192 826 := checked (by decide +kernel)
private theorem s32059x1_2 : Sum (candidate 32059) 193 40 (-2467) := checked (by decide +kernel)
private theorem s32059x0_2 : Sum (candidate 32059) 1 232 (-1641) := join (a:=1) (n:=192) (m:=40) (z:=826) (w:=(-2467)) s32059x0_1 s32059x1_2
private theorem p32059x0_1 : Sum (page 32059) 0 32 28782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32059x1_2 : Sum (page 32059) 32 32 (-23136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32059x0_2 : Sum (page 32059) 0 64 5646 := join (a:=0) (n:=32) (m:=32) (z:=28782) (w:=(-23136)) p32059x0_1 p32059x1_2
private theorem p32059x2_3 : Sum (page 32059) 64 32 (-29567) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32059x3_4 : Sum (page 32059) 96 32 20922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32059x4_5 : Sum (page 32059) 128 3 2321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32059x3_5 : Sum (page 32059) 96 35 23243 := join (a:=96) (n:=32) (m:=3) (z:=20922) (w:=2321) p32059x3_4 p32059x4_5
private theorem p32059x2_5 : Sum (page 32059) 64 67 (-6324) := join (a:=64) (n:=32) (m:=35) (z:=(-29567)) (w:=23243) p32059x2_3 p32059x3_5
private theorem p32059x0_5 : Sum (page 32059) 0 131 (-678) := join (a:=0) (n:=64) (m:=67) (z:=5646) (w:=(-6324)) p32059x0_2 p32059x2_5
private theorem r32059 : Mixed 32059 32060 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1641)) (t:=(-678)) (by decide +kernel) s32059x0_2 p32059x0_5 (by decide +kernel))
private theorem g32059 : Mixed 32060 32063 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s32063x0_1 : Sum (candidate 32063) 1 192 905 := checked (by decide +kernel)
private theorem s32063x1_2 : Sum (candidate 32063) 193 40 (-2514) := checked (by decide +kernel)
private theorem s32063x0_2 : Sum (candidate 32063) 1 232 (-1609) := join (a:=1) (n:=192) (m:=40) (z:=905) (w:=(-2514)) s32063x0_1 s32063x1_2
private theorem p32063x0_1 : Sum (page 32063) 0 32 28671 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32063x1_2 : Sum (page 32063) 32 32 (-23125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32063x0_2 : Sum (page 32063) 0 64 5546 := join (a:=0) (n:=32) (m:=32) (z:=28671) (w:=(-23125)) p32063x0_1 p32063x1_2
private theorem p32063x2_3 : Sum (page 32063) 64 32 (-29515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32063x3_4 : Sum (page 32063) 96 32 20940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32063x4_5 : Sum (page 32063) 128 3 2319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32063x3_5 : Sum (page 32063) 96 35 23259 := join (a:=96) (n:=32) (m:=3) (z:=20940) (w:=2319) p32063x3_4 p32063x4_5
private theorem p32063x2_5 : Sum (page 32063) 64 67 (-6256) := join (a:=64) (n:=32) (m:=35) (z:=(-29515)) (w:=23259) p32063x2_3 p32063x3_5
private theorem p32063x0_5 : Sum (page 32063) 0 131 (-710) := join (a:=0) (n:=64) (m:=67) (z:=5546) (w:=(-6256)) p32063x0_2 p32063x2_5
private theorem r32063 : Mixed 32063 32064 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1609)) (t:=(-710)) (by decide +kernel) s32063x0_2 p32063x0_5 (by decide +kernel))
private theorem g32063 : Mixed 32064 32069 := from_sparse (skip_interval (n:=5) (w:=0x4048080a40) (by decide +kernel))
private theorem s32069x0_1 : Sum (candidate 32069) 1 192 957 := checked (by decide +kernel)
private theorem s32069x1_2 : Sum (candidate 32069) 193 40 (-2512) := checked (by decide +kernel)
private theorem s32069x0_2 : Sum (candidate 32069) 1 232 (-1555) := join (a:=1) (n:=192) (m:=40) (z:=957) (w:=(-2512)) s32069x0_1 s32069x1_2
private theorem p32069x0_1 : Sum (page 32069) 0 32 28669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32069x1_2 : Sum (page 32069) 32 32 (-23190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32069x0_2 : Sum (page 32069) 0 64 5479 := join (a:=0) (n:=32) (m:=32) (z:=28669) (w:=(-23190)) p32069x0_1 p32069x1_2
private theorem p32069x2_3 : Sum (page 32069) 64 32 (-29518) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32069x3_4 : Sum (page 32069) 96 32 20943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32069x4_5 : Sum (page 32069) 128 3 2332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32069x3_5 : Sum (page 32069) 96 35 23275 := join (a:=96) (n:=32) (m:=3) (z:=20943) (w:=2332) p32069x3_4 p32069x4_5
private theorem p32069x2_5 : Sum (page 32069) 64 67 (-6243) := join (a:=64) (n:=32) (m:=35) (z:=(-29518)) (w:=23275) p32069x2_3 p32069x3_5
private theorem p32069x0_5 : Sum (page 32069) 0 131 (-764) := join (a:=0) (n:=64) (m:=67) (z:=5479) (w:=(-6243)) p32069x0_2 p32069x2_5
private theorem r32069 : Mixed 32069 32070 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1555)) (t:=(-764)) (by decide +kernel) s32069x0_2 p32069x0_5 (by decide +kernel))
private theorem g32069 : Mixed 32070 32077 := from_sparse (skip_interval (n:=7) (w:=0x103202018201a02) (by decide +kernel))
private theorem s32077x0_1 : Sum (candidate 32077) 1 192 923 := checked (by decide +kernel)
private theorem s32077x1_2 : Sum (candidate 32077) 193 40 (-2482) := checked (by decide +kernel)
private theorem s32077x0_2 : Sum (candidate 32077) 1 232 (-1559) := join (a:=1) (n:=192) (m:=40) (z:=923) (w:=(-2482)) s32077x0_1 s32077x1_2
private theorem p32077x0_1 : Sum (page 32077) 0 32 28733 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32077x1_2 : Sum (page 32077) 32 32 (-23184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32077x0_2 : Sum (page 32077) 0 64 5549 := join (a:=0) (n:=32) (m:=32) (z:=28733) (w:=(-23184)) p32077x0_1 p32077x1_2
private theorem p32077x2_3 : Sum (page 32077) 64 32 (-29562) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32077x3_4 : Sum (page 32077) 96 32 20919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32077x4_5 : Sum (page 32077) 128 3 2334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32077x3_5 : Sum (page 32077) 96 35 23253 := join (a:=96) (n:=32) (m:=3) (z:=20919) (w:=2334) p32077x3_4 p32077x4_5
private theorem p32077x2_5 : Sum (page 32077) 64 67 (-6309) := join (a:=64) (n:=32) (m:=35) (z:=(-29562)) (w:=23253) p32077x2_3 p32077x3_5
private theorem p32077x0_5 : Sum (page 32077) 0 131 (-760) := join (a:=0) (n:=64) (m:=67) (z:=5549) (w:=(-6309)) p32077x0_2 p32077x2_5
private theorem r32077 : Mixed 32077 32078 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1559)) (t:=(-760)) (by decide +kernel) s32077x0_2 p32077x0_5 (by decide +kernel))
private theorem g32077 : Mixed 32078 32083 := from_sparse (skip_interval (n:=5) (w:=0x2038400602) (by decide +kernel))
private theorem s32083x0_1 : Sum (candidate 32083) 1 192 870 := checked (by decide +kernel)
private theorem s32083x1_2 : Sum (candidate 32083) 193 40 (-2439) := checked (by decide +kernel)
private theorem s32083x0_2 : Sum (candidate 32083) 1 232 (-1569) := join (a:=1) (n:=192) (m:=40) (z:=870) (w:=(-2439)) s32083x0_1 s32083x1_2
private theorem p32083x0_1 : Sum (page 32083) 0 32 28697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32083x1_2 : Sum (page 32083) 32 32 (-23166) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32083x0_2 : Sum (page 32083) 0 64 5531 := join (a:=0) (n:=32) (m:=32) (z:=28697) (w:=(-23166)) p32083x0_1 p32083x1_2
private theorem p32083x2_3 : Sum (page 32083) 64 32 (-29551) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32083x3_4 : Sum (page 32083) 96 32 20942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32083x4_5 : Sum (page 32083) 128 3 2328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32083x3_5 : Sum (page 32083) 96 35 23270 := join (a:=96) (n:=32) (m:=3) (z:=20942) (w:=2328) p32083x3_4 p32083x4_5
private theorem p32083x2_5 : Sum (page 32083) 64 67 (-6281) := join (a:=64) (n:=32) (m:=35) (z:=(-29551)) (w:=23270) p32083x2_3 p32083x3_5
private theorem p32083x0_5 : Sum (page 32083) 0 131 (-750) := join (a:=0) (n:=64) (m:=67) (z:=5531) (w:=(-6281)) p32083x0_2 p32083x2_5
private theorem r32083 : Mixed 32083 32084 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1569)) (t:=(-750)) (by decide +kernel) s32083x0_2 p32083x0_5 (by decide +kernel))
private theorem g32083 : Mixed 32084 32089 := from_sparse (skip_interval (n:=5) (w:=0x8058081204) (by decide +kernel))
private theorem s32089x0_1 : Sum (candidate 32089) 1 192 788 := checked (by decide +kernel)
private theorem s32089x1_2 : Sum (candidate 32089) 193 40 (-2387) := checked (by decide +kernel)
private theorem s32089x0_2 : Sum (candidate 32089) 1 232 (-1599) := join (a:=1) (n:=192) (m:=40) (z:=788) (w:=(-2387)) s32089x0_1 s32089x1_2
private theorem p32089x0_1 : Sum (page 32089) 0 32 28707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32089x1_2 : Sum (page 32089) 32 32 (-23186) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32089x0_2 : Sum (page 32089) 0 64 5521 := join (a:=0) (n:=32) (m:=32) (z:=28707) (w:=(-23186)) p32089x0_1 p32089x1_2
private theorem p32089x2_3 : Sum (page 32089) 64 32 (-29508) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32089x3_4 : Sum (page 32089) 96 32 20941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32089x4_5 : Sum (page 32089) 128 3 2326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32089x3_5 : Sum (page 32089) 96 35 23267 := join (a:=96) (n:=32) (m:=3) (z:=20941) (w:=2326) p32089x3_4 p32089x4_5
private theorem p32089x2_5 : Sum (page 32089) 64 67 (-6241) := join (a:=64) (n:=32) (m:=35) (z:=(-29508)) (w:=23267) p32089x2_3 p32089x3_5
private theorem p32089x0_5 : Sum (page 32089) 0 131 (-720) := join (a:=0) (n:=64) (m:=67) (z:=5521) (w:=(-6241)) p32089x0_2 p32089x2_5
private theorem r32089 : Mixed 32089 32090 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1599)) (t:=(-720)) (by decide +kernel) s32089x0_2 p32089x0_5 (by decide +kernel))
private theorem g32089 : Mixed 32090 32099 := from_sparse (skip_interval (n:=9) (w:=0x2018800a02218100602) (by decide +kernel))
private theorem s32099x0_1 : Sum (candidate 32099) 1 192 791 := checked (by decide +kernel)
private theorem s32099x1_2 : Sum (candidate 32099) 193 40 (-2427) := checked (by decide +kernel)
private theorem s32099x0_2 : Sum (candidate 32099) 1 232 (-1636) := join (a:=1) (n:=192) (m:=40) (z:=791) (w:=(-2427)) s32099x0_1 s32099x1_2
private theorem p32099x0_1 : Sum (page 32099) 0 32 28622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32099x1_2 : Sum (page 32099) 32 32 (-23041) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32099x0_2 : Sum (page 32099) 0 64 5581 := join (a:=0) (n:=32) (m:=32) (z:=28622) (w:=(-23041)) p32099x0_1 p32099x1_2
private theorem p32099x2_3 : Sum (page 32099) 64 32 (-29518) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32099x3_4 : Sum (page 32099) 96 32 20923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32099x4_5 : Sum (page 32099) 128 3 2331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32099x3_5 : Sum (page 32099) 96 35 23254 := join (a:=96) (n:=32) (m:=3) (z:=20923) (w:=2331) p32099x3_4 p32099x4_5
private theorem p32099x2_5 : Sum (page 32099) 64 67 (-6264) := join (a:=64) (n:=32) (m:=35) (z:=(-29518)) (w:=23254) p32099x2_3 p32099x3_5
private theorem p32099x0_5 : Sum (page 32099) 0 131 (-683) := join (a:=0) (n:=64) (m:=67) (z:=5581) (w:=(-6264)) p32099x0_2 p32099x2_5
private theorem r32099 : Mixed 32099 32100 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1636)) (t:=(-683)) (by decide +kernel) s32099x0_2 p32099x0_5 (by decide +kernel))
private theorem g32099 : Mixed 32100 32117 := from_sparse (skip_interval (n:=17) (w:=0x4018082210518080604308080a080d8085e04) (by decide +kernel))
private theorem s32117x0_1 : Sum (candidate 32117) 1 192 775 := checked (by decide +kernel)
private theorem s32117x1_2 : Sum (candidate 32117) 193 40 (-2466) := checked (by decide +kernel)
private theorem s32117x0_2 : Sum (candidate 32117) 1 232 (-1691) := join (a:=1) (n:=192) (m:=40) (z:=775) (w:=(-2466)) s32117x0_1 s32117x1_2
private theorem p32117x0_1 : Sum (page 32117) 0 32 28661 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32117x1_2 : Sum (page 32117) 32 32 (-23095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32117x0_2 : Sum (page 32117) 0 64 5566 := join (a:=0) (n:=32) (m:=32) (z:=28661) (w:=(-23095)) p32117x0_1 p32117x1_2
private theorem p32117x2_3 : Sum (page 32117) 64 32 (-29487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32117x3_4 : Sum (page 32117) 96 32 20962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32117x4_5 : Sum (page 32117) 128 3 2331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32117x3_5 : Sum (page 32117) 96 35 23293 := join (a:=96) (n:=32) (m:=3) (z:=20962) (w:=2331) p32117x3_4 p32117x4_5
private theorem p32117x2_5 : Sum (page 32117) 64 67 (-6194) := join (a:=64) (n:=32) (m:=35) (z:=(-29487)) (w:=23293) p32117x2_3 p32117x3_5
private theorem p32117x0_5 : Sum (page 32117) 0 131 (-628) := join (a:=0) (n:=64) (m:=67) (z:=5566) (w:=(-6194)) p32117x0_2 p32117x2_5
private theorem r32117 : Mixed 32117 32118 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1691)) (t:=(-628)) (by decide +kernel) s32117x0_2 p32117x0_5 (by decide +kernel))
private theorem g32117 : Mixed 32118 32119 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s32119x0_1 : Sum (candidate 32119) 1 192 784 := checked (by decide +kernel)
private theorem s32119x1_2 : Sum (candidate 32119) 193 40 (-2468) := checked (by decide +kernel)
private theorem s32119x0_2 : Sum (candidate 32119) 1 232 (-1684) := join (a:=1) (n:=192) (m:=40) (z:=784) (w:=(-2468)) s32119x0_1 s32119x1_2
private theorem p32119x0_1 : Sum (page 32119) 0 32 28596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32119x1_2 : Sum (page 32119) 32 32 (-23088) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32119x0_2 : Sum (page 32119) 0 64 5508 := join (a:=0) (n:=32) (m:=32) (z:=28596) (w:=(-23088)) p32119x0_1 p32119x1_2
private theorem p32119x2_3 : Sum (page 32119) 64 32 (-29447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32119x3_4 : Sum (page 32119) 96 32 20967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32119x4_5 : Sum (page 32119) 128 3 2337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32119x3_5 : Sum (page 32119) 96 35 23304 := join (a:=96) (n:=32) (m:=3) (z:=20967) (w:=2337) p32119x3_4 p32119x4_5
private theorem p32119x2_5 : Sum (page 32119) 64 67 (-6143) := join (a:=64) (n:=32) (m:=35) (z:=(-29447)) (w:=23304) p32119x2_3 p32119x3_5
private theorem p32119x0_5 : Sum (page 32119) 0 131 (-635) := join (a:=0) (n:=64) (m:=67) (z:=5508) (w:=(-6143)) p32119x0_2 p32119x2_5
private theorem r32119 : Mixed 32119 32120 := rect_one (certify (K:=232) (blocks:=131) (s:=(-1684)) (t:=(-635)) (by decide +kernel) s32119x0_2 p32119x0_5 (by decide +kernel))
private theorem g32119 : Mixed 32120 32141 := from_sparse (skip_interval (n:=21) (w:=0x4048080e0802808060405808b28001808fa04038081208) (by decide +kernel))
private theorem s32141x0_1 : Sum (candidate 32141) 1 192 875 := checked (by decide +kernel)
private theorem s32141x1_2 : Sum (candidate 32141) 193 39 (-2457) := checked (by decide +kernel)
private theorem s32141x0_2 : Sum (candidate 32141) 1 231 (-1582) := join (a:=1) (n:=192) (m:=39) (z:=875) (w:=(-2457)) s32141x0_1 s32141x1_2
private theorem p32141x0_1 : Sum (page 32141) 0 32 28657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32141x1_2 : Sum (page 32141) 32 32 (-23147) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32141x0_2 : Sum (page 32141) 0 64 5510 := join (a:=0) (n:=32) (m:=32) (z:=28657) (w:=(-23147)) p32141x0_1 p32141x1_2
private theorem p32141x2_3 : Sum (page 32141) 64 32 (-29458) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32141x3_4 : Sum (page 32141) 96 32 20896 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32141x4_5 : Sum (page 32141) 128 3 2325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32141x3_5 : Sum (page 32141) 96 35 23221 := join (a:=96) (n:=32) (m:=3) (z:=20896) (w:=2325) p32141x3_4 p32141x4_5
private theorem p32141x2_5 : Sum (page 32141) 64 67 (-6237) := join (a:=64) (n:=32) (m:=35) (z:=(-29458)) (w:=23221) p32141x2_3 p32141x3_5
private theorem p32141x0_5 : Sum (page 32141) 0 131 (-727) := join (a:=0) (n:=64) (m:=67) (z:=5510) (w:=(-6237)) p32141x0_2 p32141x2_5
private theorem r32141 : Mixed 32141 32142 := rect_one (certify (K:=231) (blocks:=131) (s:=(-1582)) (t:=(-727)) (by decide +kernel) s32141x0_2 p32141x0_5 (by decide +kernel))
private theorem g32141 : Mixed 32142 32143 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s32143x0_1 : Sum (candidate 32143) 1 192 883 := checked (by decide +kernel)
private theorem s32143x1_2 : Sum (candidate 32143) 193 39 (-2440) := checked (by decide +kernel)
private theorem s32143x0_2 : Sum (candidate 32143) 1 231 (-1557) := join (a:=1) (n:=192) (m:=39) (z:=883) (w:=(-2440)) s32143x0_1 s32143x1_2
private theorem p32143x0_1 : Sum (page 32143) 0 32 28575 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32143x1_2 : Sum (page 32143) 32 32 (-23116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32143x0_2 : Sum (page 32143) 0 64 5459 := join (a:=0) (n:=32) (m:=32) (z:=28575) (w:=(-23116)) p32143x0_1 p32143x1_2
private theorem p32143x2_3 : Sum (page 32143) 64 32 (-29435) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32143x3_4 : Sum (page 32143) 96 32 20901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32143x4_5 : Sum (page 32143) 128 3 2323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32143x3_5 : Sum (page 32143) 96 35 23224 := join (a:=96) (n:=32) (m:=3) (z:=20901) (w:=2323) p32143x3_4 p32143x4_5
private theorem p32143x2_5 : Sum (page 32143) 64 67 (-6211) := join (a:=64) (n:=32) (m:=35) (z:=(-29435)) (w:=23224) p32143x2_3 p32143x3_5
private theorem p32143x0_5 : Sum (page 32143) 0 131 (-752) := join (a:=0) (n:=64) (m:=67) (z:=5459) (w:=(-6211)) p32143x0_2 p32143x2_5
private theorem r32143 : Mixed 32143 32144 := rect_one (certify (K:=231) (blocks:=131) (s:=(-1557)) (t:=(-752)) (by decide +kernel) s32143x0_2 p32143x0_5 (by decide +kernel))
private theorem g32143 : Mixed 32144 32159 := from_sparse (skip_interval (n:=15) (w:=0x8a204028081608018081a04088080610) (by decide +kernel))
private theorem s32159x0_1 : Sum (candidate 32159) 1 192 797 := checked (by decide +kernel)
private theorem s32159x1_2 : Sum (candidate 32159) 193 39 (-2478) := checked (by decide +kernel)
private theorem s32159x0_2 : Sum (candidate 32159) 1 231 (-1681) := join (a:=1) (n:=192) (m:=39) (z:=797) (w:=(-2478)) s32159x0_1 s32159x1_2
private theorem p32159x0_1 : Sum (page 32159) 0 32 28641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32159x1_2 : Sum (page 32159) 32 32 (-23047) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32159x0_2 : Sum (page 32159) 0 64 5594 := join (a:=0) (n:=32) (m:=32) (z:=28641) (w:=(-23047)) p32159x0_1 p32159x1_2
private theorem p32159x2_3 : Sum (page 32159) 64 32 (-29430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32159x3_4 : Sum (page 32159) 96 32 20883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32159x4_5 : Sum (page 32159) 128 3 2325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32159x3_5 : Sum (page 32159) 96 35 23208 := join (a:=96) (n:=32) (m:=3) (z:=20883) (w:=2325) p32159x3_4 p32159x4_5
private theorem p32159x2_5 : Sum (page 32159) 64 67 (-6222) := join (a:=64) (n:=32) (m:=35) (z:=(-29430)) (w:=23208) p32159x2_3 p32159x3_5
private theorem p32159x0_5 : Sum (page 32159) 0 131 (-628) := join (a:=0) (n:=64) (m:=67) (z:=5594) (w:=(-6222)) p32159x0_2 p32159x2_5
private theorem r32159 : Mixed 32159 32160 := rect_one (certify (K:=231) (blocks:=131) (s:=(-1681)) (t:=(-628)) (by decide +kernel) s32159x0_2 p32159x0_5 (by decide +kernel))
private theorem g32159 : Mixed 32160 32173 := from_sparse (skip_interval (n:=13) (w:=0x41a8080608098080a04018083a20) (by decide +kernel))
private theorem s32173x0_1 : Sum (candidate 32173) 1 192 797 := checked (by decide +kernel)
private theorem s32173x1_2 : Sum (candidate 32173) 193 39 (-2407) := checked (by decide +kernel)
private theorem s32173x0_2 : Sum (candidate 32173) 1 231 (-1610) := join (a:=1) (n:=192) (m:=39) (z:=797) (w:=(-2407)) s32173x0_1 s32173x1_2
private theorem p32173x0_1 : Sum (page 32173) 0 32 28613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32173x1_2 : Sum (page 32173) 32 32 (-22976) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32173x0_2 : Sum (page 32173) 0 64 5637 := join (a:=0) (n:=32) (m:=32) (z:=28613) (w:=(-22976)) p32173x0_1 p32173x1_2
private theorem p32173x2_3 : Sum (page 32173) 64 32 (-29501) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32173x3_4 : Sum (page 32173) 96 32 20836 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32173x4_5 : Sum (page 32173) 128 3 2329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32173x3_5 : Sum (page 32173) 96 35 23165 := join (a:=96) (n:=32) (m:=3) (z:=20836) (w:=2329) p32173x3_4 p32173x4_5
private theorem p32173x2_5 : Sum (page 32173) 64 67 (-6336) := join (a:=64) (n:=32) (m:=35) (z:=(-29501)) (w:=23165) p32173x2_3 p32173x3_5
private theorem p32173x0_5 : Sum (page 32173) 0 131 (-699) := join (a:=0) (n:=64) (m:=67) (z:=5637) (w:=(-6336)) p32173x0_2 p32173x2_5
private theorem r32173 : Mixed 32173 32174 := rect_one (certify (K:=231) (blocks:=131) (s:=(-1610)) (t:=(-699)) (by decide +kernel) s32173x0_2 p32173x0_5 (by decide +kernel))
private theorem g32173 : Mixed 32174 32183 := from_sparse (skip_interval (n:=9) (w:=0x2018100e020b8401202) (by decide +kernel))
private theorem s32183x0_1 : Sum (candidate 32183) 1 192 862 := checked (by decide +kernel)
private theorem s32183x1_2 : Sum (candidate 32183) 193 39 (-2444) := checked (by decide +kernel)
private theorem s32183x0_2 : Sum (candidate 32183) 1 231 (-1582) := join (a:=1) (n:=192) (m:=39) (z:=862) (w:=(-2444)) s32183x0_1 s32183x1_2
private theorem p32183x0_1 : Sum (page 32183) 0 32 28612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32183x1_2 : Sum (page 32183) 32 32 (-23039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32183x0_2 : Sum (page 32183) 0 64 5573 := join (a:=0) (n:=32) (m:=32) (z:=28612) (w:=(-23039)) p32183x0_1 p32183x1_2
private theorem p32183x2_3 : Sum (page 32183) 64 32 (-29467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32183x3_4 : Sum (page 32183) 96 32 20838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32183x4_5 : Sum (page 32183) 128 3 2329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32183x3_5 : Sum (page 32183) 96 35 23167 := join (a:=96) (n:=32) (m:=3) (z:=20838) (w:=2329) p32183x3_4 p32183x4_5
private theorem p32183x2_5 : Sum (page 32183) 64 67 (-6300) := join (a:=64) (n:=32) (m:=35) (z:=(-29467)) (w:=23167) p32183x2_3 p32183x3_5
private theorem p32183x0_5 : Sum (page 32183) 0 131 (-727) := join (a:=0) (n:=64) (m:=67) (z:=5573) (w:=(-6300)) p32183x0_2 p32183x2_5
private theorem r32183 : Mixed 32183 32184 := rect_one (certify (K:=231) (blocks:=131) (s:=(-1582)) (t:=(-727)) (by decide +kernel) s32183x0_2 p32183x0_5 (by decide +kernel))
private theorem g32183 : Mixed 32184 32189 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s32189x0_1 : Sum (candidate 32189) 1 192 880 := checked (by decide +kernel)
private theorem s32189x1_2 : Sum (candidate 32189) 193 39 (-2415) := checked (by decide +kernel)
private theorem s32189x0_2 : Sum (candidate 32189) 1 231 (-1535) := join (a:=1) (n:=192) (m:=39) (z:=880) (w:=(-2415)) s32189x0_1 s32189x1_2
private theorem p32189x0_1 : Sum (page 32189) 0 32 28616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32189x1_2 : Sum (page 32189) 32 32 (-23152) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32189x0_2 : Sum (page 32189) 0 64 5464 := join (a:=0) (n:=32) (m:=32) (z:=28616) (w:=(-23152)) p32189x0_1 p32189x1_2
private theorem p32189x2_3 : Sum (page 32189) 64 32 (-29437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32189x3_4 : Sum (page 32189) 96 32 20878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32189x4_5 : Sum (page 32189) 128 3 2321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32189x3_5 : Sum (page 32189) 96 35 23199 := join (a:=96) (n:=32) (m:=3) (z:=20878) (w:=2321) p32189x3_4 p32189x4_5
private theorem p32189x2_5 : Sum (page 32189) 64 67 (-6238) := join (a:=64) (n:=32) (m:=35) (z:=(-29437)) (w:=23199) p32189x2_3 p32189x3_5
private theorem p32189x0_5 : Sum (page 32189) 0 131 (-774) := join (a:=0) (n:=64) (m:=67) (z:=5464) (w:=(-6238)) p32189x0_2 p32189x2_5
private theorem r32189 : Mixed 32189 32190 := rect_one (certify (K:=231) (blocks:=131) (s:=(-1535)) (t:=(-774)) (by decide +kernel) s32189x0_2 p32189x0_5 (by decide +kernel))
private theorem g32189 : Mixed 32190 32191 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s32191x0_1 : Sum (candidate 32191) 1 192 864 := checked (by decide +kernel)
private theorem s32191x1_2 : Sum (candidate 32191) 193 39 (-2438) := checked (by decide +kernel)
private theorem s32191x0_2 : Sum (candidate 32191) 1 231 (-1574) := join (a:=1) (n:=192) (m:=39) (z:=864) (w:=(-2438)) s32191x0_1 s32191x1_2
private theorem p32191x0_1 : Sum (page 32191) 0 32 28610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32191x1_2 : Sum (page 32191) 32 32 (-23128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32191x0_2 : Sum (page 32191) 0 64 5482 := join (a:=0) (n:=32) (m:=32) (z:=28610) (w:=(-23128)) p32191x0_1 p32191x1_2
private theorem p32191x2_3 : Sum (page 32191) 64 32 (-29426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32191x3_4 : Sum (page 32191) 96 32 20891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32191x4_5 : Sum (page 32191) 128 3 2318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32191x3_5 : Sum (page 32191) 96 35 23209 := join (a:=96) (n:=32) (m:=3) (z:=20891) (w:=2318) p32191x3_4 p32191x4_5
private theorem p32191x2_5 : Sum (page 32191) 64 67 (-6217) := join (a:=64) (n:=32) (m:=35) (z:=(-29426)) (w:=23209) p32191x2_3 p32191x3_5
private theorem p32191x0_5 : Sum (page 32191) 0 131 (-735) := join (a:=0) (n:=64) (m:=67) (z:=5482) (w:=(-6217)) p32191x0_2 p32191x2_5
private theorem r32191 : Mixed 32191 32192 := rect_one (certify (K:=231) (blocks:=131) (s:=(-1574)) (t:=(-735)) (by decide +kernel) s32191x0_2 p32191x0_5 (by decide +kernel))
private theorem g32191 : Mixed 32192 32203 := from_sparse (skip_interval (n:=11) (w:=0x81a08018081604028081240) (by decide +kernel))
private theorem s32203x0_1 : Sum (candidate 32203) 1 192 891 := checked (by decide +kernel)
private theorem s32203x1_2 : Sum (candidate 32203) 193 39 (-2428) := checked (by decide +kernel)
private theorem s32203x0_2 : Sum (candidate 32203) 1 231 (-1537) := join (a:=1) (n:=192) (m:=39) (z:=891) (w:=(-2428)) s32203x0_1 s32203x1_2
private theorem p32203x0_1 : Sum (page 32203) 0 32 28601 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32203x1_2 : Sum (page 32203) 32 32 (-23100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32203x0_2 : Sum (page 32203) 0 64 5501 := join (a:=0) (n:=32) (m:=32) (z:=28601) (w:=(-23100)) p32203x0_1 p32203x1_2
private theorem p32203x2_3 : Sum (page 32203) 64 32 (-29451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32203x3_4 : Sum (page 32203) 96 32 20861 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32203x4_5 : Sum (page 32203) 128 3 2317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32203x3_5 : Sum (page 32203) 96 35 23178 := join (a:=96) (n:=32) (m:=3) (z:=20861) (w:=2317) p32203x3_4 p32203x4_5
private theorem p32203x2_5 : Sum (page 32203) 64 67 (-6273) := join (a:=64) (n:=32) (m:=35) (z:=(-29451)) (w:=23178) p32203x2_3 p32203x3_5
private theorem p32203x0_5 : Sum (page 32203) 0 131 (-772) := join (a:=0) (n:=64) (m:=67) (z:=5501) (w:=(-6273)) p32203x0_2 p32203x2_5
private theorem r32203 : Mixed 32203 32204 := rect_one (certify (K:=231) (blocks:=131) (s:=(-1537)) (t:=(-772)) (by decide +kernel) s32203x0_2 p32203x0_5 (by decide +kernel))
private theorem g32203 : Mixed 32204 32213 := from_sparse (skip_interval (n:=9) (w:=0x40d8083e10038080604) (by decide +kernel))
private theorem s32213x0_1 : Sum (candidate 32213) 1 192 727 := checked (by decide +kernel)
private theorem s32213x1_2 : Sum (candidate 32213) 193 39 (-2418) := checked (by decide +kernel)
private theorem s32213x0_2 : Sum (candidate 32213) 1 231 (-1691) := join (a:=1) (n:=192) (m:=39) (z:=727) (w:=(-2418)) s32213x0_1 s32213x1_2
private theorem p32213x0_1 : Sum (page 32213) 0 32 28633 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32213x1_2 : Sum (page 32213) 32 32 (-22970) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32213x0_2 : Sum (page 32213) 0 64 5663 := join (a:=0) (n:=32) (m:=32) (z:=28633) (w:=(-22970)) p32213x0_1 p32213x1_2
private theorem p32213x2_3 : Sum (page 32213) 64 32 (-29463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32213x3_4 : Sum (page 32213) 96 32 20861 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32213x4_5 : Sum (page 32213) 128 3 2321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32213x3_5 : Sum (page 32213) 96 35 23182 := join (a:=96) (n:=32) (m:=3) (z:=20861) (w:=2321) p32213x3_4 p32213x4_5
private theorem p32213x2_5 : Sum (page 32213) 64 67 (-6281) := join (a:=64) (n:=32) (m:=35) (z:=(-29463)) (w:=23182) p32213x2_3 p32213x3_5
private theorem p32213x0_5 : Sum (page 32213) 0 131 (-618) := join (a:=0) (n:=64) (m:=67) (z:=5663) (w:=(-6281)) p32213x0_2 p32213x2_5
private theorem r32213 : Mixed 32213 32214 := rect_one (certify (K:=231) (blocks:=131) (s:=(-1691)) (t:=(-618)) (by decide +kernel) s32213x0_2 p32213x0_5 (by decide +kernel))
private theorem g32213 : Mixed 32214 32233 := from_sparse (skip_interval (n:=19) (w:=0x214e02048101a020c8800602038101602018200a02) (by decide +kernel))
private theorem s32233x0_1 : Sum (candidate 32233) 1 192 713 := checked (by decide +kernel)
private theorem s32233x1_2 : Sum (candidate 32233) 193 39 (-2425) := checked (by decide +kernel)
private theorem s32233x0_2 : Sum (candidate 32233) 1 231 (-1712) := join (a:=1) (n:=192) (m:=39) (z:=713) (w:=(-2425)) s32233x0_1 s32233x1_2
private theorem p32233x0_1 : Sum (page 32233) 0 32 28568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32233x1_2 : Sum (page 32233) 32 32 (-23042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32233x0_2 : Sum (page 32233) 0 64 5526 := join (a:=0) (n:=32) (m:=32) (z:=28568) (w:=(-23042)) p32233x0_1 p32233x1_2
private theorem p32233x2_3 : Sum (page 32233) 64 32 (-29312) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32233x3_4 : Sum (page 32233) 96 32 20866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32233x4_5 : Sum (page 32233) 128 3 2323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32233x3_5 : Sum (page 32233) 96 35 23189 := join (a:=96) (n:=32) (m:=3) (z:=20866) (w:=2323) p32233x3_4 p32233x4_5
private theorem p32233x2_5 : Sum (page 32233) 64 67 (-6123) := join (a:=64) (n:=32) (m:=35) (z:=(-29312)) (w:=23189) p32233x2_3 p32233x3_5
private theorem p32233x0_5 : Sum (page 32233) 0 131 (-597) := join (a:=0) (n:=64) (m:=67) (z:=5526) (w:=(-6123)) p32233x0_2 p32233x2_5
private theorem r32233 : Mixed 32233 32234 := rect_one (certify (K:=231) (blocks:=131) (s:=(-1712)) (t:=(-597)) (by decide +kernel) s32233x0_2 p32233x0_5 (by decide +kernel))
private theorem g32233 : Mixed 32234 32237 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s32237x0_1 : Sum (candidate 32237) 1 192 670 := checked (by decide +kernel)
private theorem s32237x1_2 : Sum (candidate 32237) 193 39 (-2403) := checked (by decide +kernel)
private theorem s32237x0_2 : Sum (candidate 32237) 1 231 (-1733) := join (a:=1) (n:=192) (m:=39) (z:=670) (w:=(-2403)) s32237x0_1 s32237x1_2
private theorem p32237x0_1 : Sum (page 32237) 0 32 28574 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32237x1_2 : Sum (page 32237) 32 32 (-23045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32237x0_2 : Sum (page 32237) 0 64 5529 := join (a:=0) (n:=32) (m:=32) (z:=28574) (w:=(-23045)) p32237x0_1 p32237x1_2
private theorem p32237x2_3 : Sum (page 32237) 64 32 (-29318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32237x3_4 : Sum (page 32237) 96 32 20895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32237x4_5 : Sum (page 32237) 128 3 2318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32237x3_5 : Sum (page 32237) 96 35 23213 := join (a:=96) (n:=32) (m:=3) (z:=20895) (w:=2318) p32237x3_4 p32237x4_5
private theorem p32237x2_5 : Sum (page 32237) 64 67 (-6105) := join (a:=64) (n:=32) (m:=35) (z:=(-29318)) (w:=23213) p32237x2_3 p32237x3_5
private theorem p32237x0_5 : Sum (page 32237) 0 131 (-576) := join (a:=0) (n:=64) (m:=67) (z:=5529) (w:=(-6105)) p32237x0_2 p32237x2_5
private theorem r32237 : Mixed 32237 32238 := rect_one (certify (K:=231) (blocks:=131) (s:=(-1733)) (t:=(-576)) (by decide +kernel) s32237x0_2 p32237x0_5 (by decide +kernel))
private theorem g32237 : Mixed 32238 32251 := from_sparse (skip_interval (n:=13) (w:=0x203820120202810260201840ce02) (by decide +kernel))
private theorem s32251x0_1 : Sum (candidate 32251) 1 192 819 := checked (by decide +kernel)
private theorem s32251x1_2 : Sum (candidate 32251) 193 39 (-2382) := checked (by decide +kernel)
private theorem s32251x0_2 : Sum (candidate 32251) 1 231 (-1563) := join (a:=1) (n:=192) (m:=39) (z:=819) (w:=(-2382)) s32251x0_1 s32251x1_2
private theorem p32251x0_1 : Sum (page 32251) 0 32 28551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32251x1_2 : Sum (page 32251) 32 32 (-23022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32251x0_2 : Sum (page 32251) 0 64 5529 := join (a:=0) (n:=32) (m:=32) (z:=28551) (w:=(-23022)) p32251x0_1 p32251x1_2
private theorem p32251x2_3 : Sum (page 32251) 64 32 (-29402) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32251x3_4 : Sum (page 32251) 96 32 20801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32251x4_5 : Sum (page 32251) 128 3 2326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32251x3_5 : Sum (page 32251) 96 35 23127 := join (a:=96) (n:=32) (m:=3) (z:=20801) (w:=2326) p32251x3_4 p32251x4_5
private theorem p32251x2_5 : Sum (page 32251) 64 67 (-6275) := join (a:=64) (n:=32) (m:=35) (z:=(-29402)) (w:=23127) p32251x2_3 p32251x3_5
private theorem p32251x0_5 : Sum (page 32251) 0 131 (-746) := join (a:=0) (n:=64) (m:=67) (z:=5529) (w:=(-6275)) p32251x0_2 p32251x2_5
private theorem r32251 : Mixed 32251 32252 := rect_one (certify (K:=231) (blocks:=131) (s:=(-1563)) (t:=(-746)) (by decide +kernel) s32251x0_2 p32251x0_5 (by decide +kernel))
private theorem g32251 : Mixed 32252 32257 := from_sparse (skip_interval (n:=5) (w:=0x3f028080604) (by decide +kernel))
private theorem s32257x0_1 : Sum (candidate 32257) 1 192 817 := checked (by decide +kernel)
private theorem s32257x1_2 : Sum (candidate 32257) 193 39 (-2396) := checked (by decide +kernel)
private theorem s32257x0_2 : Sum (candidate 32257) 1 231 (-1579) := join (a:=1) (n:=192) (m:=39) (z:=817) (w:=(-2396)) s32257x0_1 s32257x1_2
private theorem p32257x0_1 : Sum (page 32257) 0 32 28509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32257x1_2 : Sum (page 32257) 32 32 (-22964) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32257x0_2 : Sum (page 32257) 0 64 5545 := join (a:=0) (n:=32) (m:=32) (z:=28509) (w:=(-22964)) p32257x0_1 p32257x1_2
private theorem p32257x2_3 : Sum (page 32257) 64 32 (-29423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32257x3_4 : Sum (page 32257) 96 32 20825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32257x4_5 : Sum (page 32257) 128 3 2323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32257x3_5 : Sum (page 32257) 96 35 23148 := join (a:=96) (n:=32) (m:=3) (z:=20825) (w:=2323) p32257x3_4 p32257x4_5
private theorem p32257x2_5 : Sum (page 32257) 64 67 (-6275) := join (a:=64) (n:=32) (m:=35) (z:=(-29423)) (w:=23148) p32257x2_3 p32257x3_5
private theorem p32257x0_5 : Sum (page 32257) 0 131 (-730) := join (a:=0) (n:=64) (m:=67) (z:=5545) (w:=(-6275)) p32257x0_2 p32257x2_5
private theorem r32257 : Mixed 32257 32258 := rect_one (certify (K:=231) (blocks:=131) (s:=(-1579)) (t:=(-730)) (by decide +kernel) s32257x0_2 p32257x0_5 (by decide +kernel))
private theorem g32257 : Mixed 32258 32261 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s32261x0_1 : Sum (candidate 32261) 1 192 847 := checked (by decide +kernel)
private theorem s32261x1_2 : Sum (candidate 32261) 193 39 (-2411) := checked (by decide +kernel)
private theorem s32261x0_2 : Sum (candidate 32261) 1 231 (-1564) := join (a:=1) (n:=192) (m:=39) (z:=847) (w:=(-2411)) s32261x0_1 s32261x1_2
private theorem p32261x0_1 : Sum (page 32261) 0 32 28504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32261x1_2 : Sum (page 32261) 32 32 (-22947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32261x0_2 : Sum (page 32261) 0 64 5557 := join (a:=0) (n:=32) (m:=32) (z:=28504) (w:=(-22947)) p32261x0_1 p32261x1_2
private theorem p32261x2_3 : Sum (page 32261) 64 32 (-29430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32261x3_4 : Sum (page 32261) 96 32 20816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32261x4_5 : Sum (page 32261) 128 3 2312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32261x3_5 : Sum (page 32261) 96 35 23128 := join (a:=96) (n:=32) (m:=3) (z:=20816) (w:=2312) p32261x3_4 p32261x4_5
private theorem p32261x2_5 : Sum (page 32261) 64 67 (-6302) := join (a:=64) (n:=32) (m:=35) (z:=(-29430)) (w:=23128) p32261x2_3 p32261x3_5
private theorem p32261x0_5 : Sum (page 32261) 0 131 (-745) := join (a:=0) (n:=64) (m:=67) (z:=5557) (w:=(-6302)) p32261x0_2 p32261x2_5
private theorem r32261 : Mixed 32261 32262 := rect_one (certify (K:=231) (blocks:=131) (s:=(-1564)) (t:=(-745)) (by decide +kernel) s32261x0_2 p32261x0_5 (by decide +kernel))
private theorem g32261 : Mixed 32262 32297 := from_sparse (skip_interval (n:=35) (w:=0x20060215810620201880a6020281012020982152020181032021d84006021e81052020d8200e02) (by decide +kernel))
private theorem s32297x0_1 : Sum (candidate 32297) 1 192 790 := checked (by decide +kernel)
private theorem s32297x1_2 : Sum (candidate 32297) 193 38 (-2410) := checked (by decide +kernel)
private theorem s32297x0_2 : Sum (candidate 32297) 1 230 (-1620) := join (a:=1) (n:=192) (m:=38) (z:=790) (w:=(-2410)) s32297x0_1 s32297x1_2
private theorem p32297x0_1 : Sum (page 32297) 0 32 28523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32297x1_2 : Sum (page 32297) 32 32 (-22913) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32297x0_2 : Sum (page 32297) 0 64 5610 := join (a:=0) (n:=32) (m:=32) (z:=28523) (w:=(-22913)) p32297x0_1 p32297x1_2
private theorem p32297x2_3 : Sum (page 32297) 64 32 (-29346) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32297x3_4 : Sum (page 32297) 96 32 20740 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32297x4_5 : Sum (page 32297) 128 3 2317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32297x3_5 : Sum (page 32297) 96 35 23057 := join (a:=96) (n:=32) (m:=3) (z:=20740) (w:=2317) p32297x3_4 p32297x4_5
private theorem p32297x2_5 : Sum (page 32297) 64 67 (-6289) := join (a:=64) (n:=32) (m:=35) (z:=(-29346)) (w:=23057) p32297x2_3 p32297x3_5
private theorem p32297x0_5 : Sum (page 32297) 0 131 (-679) := join (a:=0) (n:=64) (m:=67) (z:=5610) (w:=(-6289)) p32297x0_2 p32297x2_5
private theorem r32297 : Mixed 32297 32298 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1620)) (t:=(-679)) (by decide +kernel) s32297x0_2 p32297x0_5 (by decide +kernel))
private theorem g32297 : Mixed 32298 32299 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s32299x0_1 : Sum (candidate 32299) 1 192 780 := checked (by decide +kernel)
private theorem s32299x1_2 : Sum (candidate 32299) 193 38 (-2421) := checked (by decide +kernel)
private theorem s32299x0_2 : Sum (candidate 32299) 1 230 (-1641) := join (a:=1) (n:=192) (m:=38) (z:=780) (w:=(-2421)) s32299x0_1 s32299x1_2
private theorem p32299x0_1 : Sum (page 32299) 0 32 28535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32299x1_2 : Sum (page 32299) 32 32 (-22908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32299x0_2 : Sum (page 32299) 0 64 5627 := join (a:=0) (n:=32) (m:=32) (z:=28535) (w:=(-22908)) p32299x0_1 p32299x1_2
private theorem p32299x2_3 : Sum (page 32299) 64 32 (-29341) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32299x3_4 : Sum (page 32299) 96 32 20739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32299x4_5 : Sum (page 32299) 128 3 2317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32299x3_5 : Sum (page 32299) 96 35 23056 := join (a:=96) (n:=32) (m:=3) (z:=20739) (w:=2317) p32299x3_4 p32299x4_5
private theorem p32299x2_5 : Sum (page 32299) 64 67 (-6285) := join (a:=64) (n:=32) (m:=35) (z:=(-29341)) (w:=23056) p32299x2_3 p32299x3_5
private theorem p32299x0_5 : Sum (page 32299) 0 131 (-658) := join (a:=0) (n:=64) (m:=67) (z:=5627) (w:=(-6285)) p32299x0_2 p32299x2_5
private theorem r32299 : Mixed 32299 32300 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1641)) (t:=(-658)) (by decide +kernel) s32299x0_2 p32299x0_5 (by decide +kernel))
private theorem g32299 : Mixed 32300 32303 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s32303x0_1 : Sum (candidate 32303) 1 192 805 := checked (by decide +kernel)
private theorem s32303x1_2 : Sum (candidate 32303) 193 38 (-2438) := checked (by decide +kernel)
private theorem s32303x0_2 : Sum (candidate 32303) 1 230 (-1633) := join (a:=1) (n:=192) (m:=38) (z:=805) (w:=(-2438)) s32303x0_1 s32303x1_2
private theorem p32303x0_1 : Sum (page 32303) 0 32 28574 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32303x1_2 : Sum (page 32303) 32 32 (-22921) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32303x0_2 : Sum (page 32303) 0 64 5653 := join (a:=0) (n:=32) (m:=32) (z:=28574) (w:=(-22921)) p32303x0_1 p32303x1_2
private theorem p32303x2_3 : Sum (page 32303) 64 32 (-29362) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32303x3_4 : Sum (page 32303) 96 32 20723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32303x4_5 : Sum (page 32303) 128 3 2320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32303x3_5 : Sum (page 32303) 96 35 23043 := join (a:=96) (n:=32) (m:=3) (z:=20723) (w:=2320) p32303x3_4 p32303x4_5
private theorem p32303x2_5 : Sum (page 32303) 64 67 (-6319) := join (a:=64) (n:=32) (m:=35) (z:=(-29362)) (w:=23043) p32303x2_3 p32303x3_5
private theorem p32303x0_5 : Sum (page 32303) 0 131 (-666) := join (a:=0) (n:=64) (m:=67) (z:=5653) (w:=(-6319)) p32303x0_2 p32303x2_5
private theorem r32303 : Mixed 32303 32304 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1633)) (t:=(-666)) (by decide +kernel) s32303x0_2 p32303x0_5 (by decide +kernel))
private theorem g32303 : Mixed 32304 32309 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s32309x0_1 : Sum (candidate 32309) 1 192 780 := checked (by decide +kernel)
private theorem s32309x1_2 : Sum (candidate 32309) 193 38 (-2414) := checked (by decide +kernel)
private theorem s32309x0_2 : Sum (candidate 32309) 1 230 (-1634) := join (a:=1) (n:=192) (m:=38) (z:=780) (w:=(-2414)) s32309x0_1 s32309x1_2
private theorem p32309x0_1 : Sum (page 32309) 0 32 28460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32309x1_2 : Sum (page 32309) 32 32 (-22954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32309x0_2 : Sum (page 32309) 0 64 5506 := join (a:=0) (n:=32) (m:=32) (z:=28460) (w:=(-22954)) p32309x0_1 p32309x1_2
private theorem p32309x2_3 : Sum (page 32309) 64 32 (-29291) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32309x3_4 : Sum (page 32309) 96 32 20797 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32309x4_5 : Sum (page 32309) 128 3 2323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32309x3_5 : Sum (page 32309) 96 35 23120 := join (a:=96) (n:=32) (m:=3) (z:=20797) (w:=2323) p32309x3_4 p32309x4_5
private theorem p32309x2_5 : Sum (page 32309) 64 67 (-6171) := join (a:=64) (n:=32) (m:=35) (z:=(-29291)) (w:=23120) p32309x2_3 p32309x3_5
private theorem p32309x0_5 : Sum (page 32309) 0 131 (-665) := join (a:=0) (n:=64) (m:=67) (z:=5506) (w:=(-6171)) p32309x0_2 p32309x2_5
private theorem r32309 : Mixed 32309 32310 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1634)) (t:=(-665)) (by decide +kernel) s32309x0_2 p32309x0_5 (by decide +kernel))
private theorem g32309 : Mixed 32310 32321 := from_sparse (skip_interval (n:=11) (w:=0x1010a02088100a02018209e02) (by decide +kernel))
private theorem s32321x0_1 : Sum (candidate 32321) 1 192 749 := checked (by decide +kernel)
private theorem s32321x1_2 : Sum (candidate 32321) 193 38 (-2366) := checked (by decide +kernel)
private theorem s32321x0_2 : Sum (candidate 32321) 1 230 (-1617) := join (a:=1) (n:=192) (m:=38) (z:=749) (w:=(-2366)) s32321x0_1 s32321x1_2
private theorem p32321x0_1 : Sum (page 32321) 0 32 28470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32321x1_2 : Sum (page 32321) 32 32 (-23046) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32321x0_2 : Sum (page 32321) 0 64 5424 := join (a:=0) (n:=32) (m:=32) (z:=28470) (w:=(-23046)) p32321x0_1 p32321x1_2
private theorem p32321x2_3 : Sum (page 32321) 64 32 (-29250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32321x3_4 : Sum (page 32321) 96 32 20825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32321x4_5 : Sum (page 32321) 128 3 2319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32321x3_5 : Sum (page 32321) 96 35 23144 := join (a:=96) (n:=32) (m:=3) (z:=20825) (w:=2319) p32321x3_4 p32321x4_5
private theorem p32321x2_5 : Sum (page 32321) 64 67 (-6106) := join (a:=64) (n:=32) (m:=35) (z:=(-29250)) (w:=23144) p32321x2_3 p32321x3_5
private theorem p32321x0_5 : Sum (page 32321) 0 131 (-682) := join (a:=0) (n:=64) (m:=67) (z:=5424) (w:=(-6106)) p32321x0_2 p32321x2_5
private theorem r32321 : Mixed 32321 32322 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1617)) (t:=(-682)) (by decide +kernel) s32321x0_2 p32321x0_5 (by decide +kernel))
private theorem g32321 : Mixed 32322 32323 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s32323x0_1 : Sum (candidate 32323) 1 192 707 := checked (by decide +kernel)
private theorem s32323x1_2 : Sum (candidate 32323) 193 38 (-2368) := checked (by decide +kernel)
private theorem s32323x0_2 : Sum (candidate 32323) 1 230 (-1661) := join (a:=1) (n:=192) (m:=38) (z:=707) (w:=(-2368)) s32323x0_1 s32323x1_2
private theorem p32323x0_1 : Sum (page 32323) 0 32 28497 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32323x1_2 : Sum (page 32323) 32 32 (-23062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32323x0_2 : Sum (page 32323) 0 64 5435 := join (a:=0) (n:=32) (m:=32) (z:=28497) (w:=(-23062)) p32323x0_1 p32323x1_2
private theorem p32323x2_3 : Sum (page 32323) 64 32 (-29217) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32323x3_4 : Sum (page 32323) 96 32 20832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32323x4_5 : Sum (page 32323) 128 3 2312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32323x3_5 : Sum (page 32323) 96 35 23144 := join (a:=96) (n:=32) (m:=3) (z:=20832) (w:=2312) p32323x3_4 p32323x4_5
private theorem p32323x2_5 : Sum (page 32323) 64 67 (-6073) := join (a:=64) (n:=32) (m:=35) (z:=(-29217)) (w:=23144) p32323x2_3 p32323x3_5
private theorem p32323x0_5 : Sum (page 32323) 0 131 (-638) := join (a:=0) (n:=64) (m:=67) (z:=5435) (w:=(-6073)) p32323x0_2 p32323x2_5
private theorem r32323 : Mixed 32323 32324 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1661)) (t:=(-638)) (by decide +kernel) s32323x0_2 p32323x0_5 (by decide +kernel))
private theorem g32323 : Mixed 32324 32327 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s32327x0_1 : Sum (candidate 32327) 1 192 736 := checked (by decide +kernel)
private theorem s32327x1_2 : Sum (candidate 32327) 193 38 (-2366) := checked (by decide +kernel)
private theorem s32327x0_2 : Sum (candidate 32327) 1 230 (-1630) := join (a:=1) (n:=192) (m:=38) (z:=736) (w:=(-2366)) s32327x0_1 s32327x1_2
private theorem p32327x0_1 : Sum (page 32327) 0 32 28525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32327x1_2 : Sum (page 32327) 32 32 (-23062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32327x0_2 : Sum (page 32327) 0 64 5463 := join (a:=0) (n:=32) (m:=32) (z:=28525) (w:=(-23062)) p32327x0_1 p32327x1_2
private theorem p32327x2_3 : Sum (page 32327) 64 32 (-29250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32327x3_4 : Sum (page 32327) 96 32 20806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32327x4_5 : Sum (page 32327) 128 3 2312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32327x3_5 : Sum (page 32327) 96 35 23118 := join (a:=96) (n:=32) (m:=3) (z:=20806) (w:=2312) p32327x3_4 p32327x4_5
private theorem p32327x2_5 : Sum (page 32327) 64 67 (-6132) := join (a:=64) (n:=32) (m:=35) (z:=(-29250)) (w:=23118) p32327x2_3 p32327x3_5
private theorem p32327x0_5 : Sum (page 32327) 0 131 (-669) := join (a:=0) (n:=64) (m:=67) (z:=5463) (w:=(-6132)) p32327x0_2 p32327x2_5
private theorem r32327 : Mixed 32327 32328 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1630)) (t:=(-669)) (by decide +kernel) s32327x0_2 p32327x0_5 (by decide +kernel))
private theorem g32327 : Mixed 32328 32341 := from_sparse (skip_interval (n:=13) (w:=0x4248081210028080e04018081608) (by decide +kernel))
private theorem s32341x0_1 : Sum (candidate 32341) 1 192 650 := checked (by decide +kernel)
private theorem s32341x1_2 : Sum (candidate 32341) 193 38 (-2347) := checked (by decide +kernel)
private theorem s32341x0_2 : Sum (candidate 32341) 1 230 (-1697) := join (a:=1) (n:=192) (m:=38) (z:=650) (w:=(-2347)) s32341x0_1 s32341x1_2
private theorem p32341x0_1 : Sum (page 32341) 0 32 28439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32341x1_2 : Sum (page 32341) 32 32 (-22838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32341x0_2 : Sum (page 32341) 0 64 5601 := join (a:=0) (n:=32) (m:=32) (z:=28439) (w:=(-22838)) p32341x0_1 p32341x1_2
private theorem p32341x2_3 : Sum (page 32341) 64 32 (-29300) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32341x3_4 : Sum (page 32341) 96 32 20790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32341x4_5 : Sum (page 32341) 128 3 2307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32341x3_5 : Sum (page 32341) 96 35 23097 := join (a:=96) (n:=32) (m:=3) (z:=20790) (w:=2307) p32341x3_4 p32341x4_5
private theorem p32341x2_5 : Sum (page 32341) 64 67 (-6203) := join (a:=64) (n:=32) (m:=35) (z:=(-29300)) (w:=23097) p32341x2_3 p32341x3_5
private theorem p32341x0_5 : Sum (page 32341) 0 131 (-602) := join (a:=0) (n:=64) (m:=67) (z:=5601) (w:=(-6203)) p32341x0_2 p32341x2_5
private theorem r32341 : Mixed 32341 32342 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1697)) (t:=(-602)) (by decide +kernel) s32341x0_2 p32341x0_5 (by decide +kernel))
private theorem g32341 : Mixed 32342 32353 := from_sparse (skip_interval (n:=11) (w:=0x801602018100e02028200602) (by decide +kernel))
private theorem s32353x0_1 : Sum (candidate 32353) 1 192 670 := checked (by decide +kernel)
private theorem s32353x1_2 : Sum (candidate 32353) 193 38 (-2355) := checked (by decide +kernel)
private theorem s32353x0_2 : Sum (candidate 32353) 1 230 (-1685) := join (a:=1) (n:=192) (m:=38) (z:=670) (w:=(-2355)) s32353x0_1 s32353x1_2
private theorem p32353x0_1 : Sum (page 32353) 0 32 28524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32353x1_2 : Sum (page 32353) 32 32 (-22877) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32353x0_2 : Sum (page 32353) 0 64 5647 := join (a:=0) (n:=32) (m:=32) (z:=28524) (w:=(-22877)) p32353x0_1 p32353x1_2
private theorem p32353x2_3 : Sum (page 32353) 64 32 (-29340) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32353x3_4 : Sum (page 32353) 96 32 20771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32353x4_5 : Sum (page 32353) 128 3 2308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32353x3_5 : Sum (page 32353) 96 35 23079 := join (a:=96) (n:=32) (m:=3) (z:=20771) (w:=2308) p32353x3_4 p32353x4_5
private theorem p32353x2_5 : Sum (page 32353) 64 67 (-6261) := join (a:=64) (n:=32) (m:=35) (z:=(-29340)) (w:=23079) p32353x2_3 p32353x3_5
private theorem p32353x0_5 : Sum (page 32353) 0 131 (-614) := join (a:=0) (n:=64) (m:=67) (z:=5647) (w:=(-6261)) p32353x0_2 p32353x2_5
private theorem r32353 : Mixed 32353 32354 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1685)) (t:=(-614)) (by decide +kernel) s32353x0_2 p32353x0_5 (by decide +kernel))
private theorem g32353 : Mixed 32354 32359 := from_sparse (skip_interval (n:=5) (w:=0x2068101202) (by decide +kernel))
private theorem s32359x0_1 : Sum (candidate 32359) 1 192 801 := checked (by decide +kernel)
private theorem s32359x1_2 : Sum (candidate 32359) 193 38 (-2363) := checked (by decide +kernel)
private theorem s32359x0_2 : Sum (candidate 32359) 1 230 (-1562) := join (a:=1) (n:=192) (m:=38) (z:=801) (w:=(-2363)) s32359x0_1 s32359x1_2
private theorem p32359x0_1 : Sum (page 32359) 0 32 28446 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32359x1_2 : Sum (page 32359) 32 32 (-22917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32359x0_2 : Sum (page 32359) 0 64 5529 := join (a:=0) (n:=32) (m:=32) (z:=28446) (w:=(-22917)) p32359x0_1 p32359x1_2
private theorem p32359x2_3 : Sum (page 32359) 64 32 (-29331) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32359x3_4 : Sum (page 32359) 96 32 20761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32359x4_5 : Sum (page 32359) 128 3 2304 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32359x3_5 : Sum (page 32359) 96 35 23065 := join (a:=96) (n:=32) (m:=3) (z:=20761) (w:=2304) p32359x3_4 p32359x4_5
private theorem p32359x2_5 : Sum (page 32359) 64 67 (-6266) := join (a:=64) (n:=32) (m:=35) (z:=(-29331)) (w:=23065) p32359x2_3 p32359x3_5
private theorem p32359x0_5 : Sum (page 32359) 0 131 (-737) := join (a:=0) (n:=64) (m:=67) (z:=5529) (w:=(-6266)) p32359x0_2 p32359x2_5
private theorem r32359 : Mixed 32359 32360 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1562)) (t:=(-737)) (by decide +kernel) s32359x0_2 p32359x0_5 (by decide +kernel))
private theorem g32359 : Mixed 32360 32363 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s32363x0_1 : Sum (candidate 32363) 1 192 812 := checked (by decide +kernel)
private theorem s32363x1_2 : Sum (candidate 32363) 193 38 (-2369) := checked (by decide +kernel)
private theorem s32363x0_2 : Sum (candidate 32363) 1 230 (-1557) := join (a:=1) (n:=192) (m:=38) (z:=812) (w:=(-2369)) s32363x0_1 s32363x1_2
private theorem p32363x0_1 : Sum (page 32363) 0 32 28428 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32363x1_2 : Sum (page 32363) 32 32 (-22961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32363x0_2 : Sum (page 32363) 0 64 5467 := join (a:=0) (n:=32) (m:=32) (z:=28428) (w:=(-22961)) p32363x0_1 p32363x1_2
private theorem p32363x2_3 : Sum (page 32363) 64 32 (-29295) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32363x3_4 : Sum (page 32363) 96 32 20776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32363x4_5 : Sum (page 32363) 128 3 2310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32363x3_5 : Sum (page 32363) 96 35 23086 := join (a:=96) (n:=32) (m:=3) (z:=20776) (w:=2310) p32363x3_4 p32363x4_5
private theorem p32363x2_5 : Sum (page 32363) 64 67 (-6209) := join (a:=64) (n:=32) (m:=35) (z:=(-29295)) (w:=23086) p32363x2_3 p32363x3_5
private theorem p32363x0_5 : Sum (page 32363) 0 131 (-742) := join (a:=0) (n:=64) (m:=67) (z:=5467) (w:=(-6209)) p32363x0_2 p32363x2_5
private theorem r32363 : Mixed 32363 32364 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1557)) (t:=(-742)) (by decide +kernel) s32363x0_2 p32363x0_5 (by decide +kernel))
private theorem g32363 : Mixed 32364 32369 := from_sparse (skip_interval (n:=5) (w:=0x10018080a04) (by decide +kernel))
private theorem s32369x0_1 : Sum (candidate 32369) 1 192 803 := checked (by decide +kernel)
private theorem s32369x1_2 : Sum (candidate 32369) 193 38 (-2380) := checked (by decide +kernel)
private theorem s32369x0_2 : Sum (candidate 32369) 1 230 (-1577) := join (a:=1) (n:=192) (m:=38) (z:=803) (w:=(-2380)) s32369x0_1 s32369x1_2
private theorem p32369x0_1 : Sum (page 32369) 0 32 28429 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32369x1_2 : Sum (page 32369) 32 32 (-22987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32369x0_2 : Sum (page 32369) 0 64 5442 := join (a:=0) (n:=32) (m:=32) (z:=28429) (w:=(-22987)) p32369x0_1 p32369x1_2
private theorem p32369x2_3 : Sum (page 32369) 64 32 (-29264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32369x3_4 : Sum (page 32369) 96 32 20785 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32369x4_5 : Sum (page 32369) 128 3 2315 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32369x3_5 : Sum (page 32369) 96 35 23100 := join (a:=96) (n:=32) (m:=3) (z:=20785) (w:=2315) p32369x3_4 p32369x4_5
private theorem p32369x2_5 : Sum (page 32369) 64 67 (-6164) := join (a:=64) (n:=32) (m:=35) (z:=(-29264)) (w:=23100) p32369x2_3 p32369x3_5
private theorem p32369x0_5 : Sum (page 32369) 0 131 (-722) := join (a:=0) (n:=64) (m:=67) (z:=5442) (w:=(-6164)) p32369x0_2 p32369x2_5
private theorem r32369 : Mixed 32369 32370 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1577)) (t:=(-722)) (by decide +kernel) s32369x0_2 p32369x0_5 (by decide +kernel))
private theorem g32369 : Mixed 32370 32371 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s32371x0_1 : Sum (candidate 32371) 1 192 765 := checked (by decide +kernel)
private theorem s32371x1_2 : Sum (candidate 32371) 193 38 (-2365) := checked (by decide +kernel)
private theorem s32371x0_2 : Sum (candidate 32371) 1 230 (-1600) := join (a:=1) (n:=192) (m:=38) (z:=765) (w:=(-2365)) s32371x0_1 s32371x1_2
private theorem p32371x0_1 : Sum (page 32371) 0 32 28431 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32371x1_2 : Sum (page 32371) 32 32 (-22983) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32371x0_2 : Sum (page 32371) 0 64 5448 := join (a:=0) (n:=32) (m:=32) (z:=28431) (w:=(-22983)) p32371x0_1 p32371x1_2
private theorem p32371x2_3 : Sum (page 32371) 64 32 (-29239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32371x3_4 : Sum (page 32371) 96 32 20776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32371x4_5 : Sum (page 32371) 128 3 2316 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32371x3_5 : Sum (page 32371) 96 35 23092 := join (a:=96) (n:=32) (m:=3) (z:=20776) (w:=2316) p32371x3_4 p32371x4_5
private theorem p32371x2_5 : Sum (page 32371) 64 67 (-6147) := join (a:=64) (n:=32) (m:=35) (z:=(-29239)) (w:=23092) p32371x2_3 p32371x3_5
private theorem p32371x0_5 : Sum (page 32371) 0 131 (-699) := join (a:=0) (n:=64) (m:=67) (z:=5448) (w:=(-6147)) p32371x0_2 p32371x2_5
private theorem r32371 : Mixed 32371 32372 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1600)) (t:=(-699)) (by decide +kernel) s32371x0_2 p32371x0_5 (by decide +kernel))
private theorem g32371 : Mixed 32372 32377 := from_sparse (skip_interval (n:=5) (w:=0x83e8083604) (by decide +kernel))
private theorem s32377x0_1 : Sum (candidate 32377) 1 192 762 := checked (by decide +kernel)
private theorem s32377x1_2 : Sum (candidate 32377) 193 38 (-2360) := checked (by decide +kernel)
private theorem s32377x0_2 : Sum (candidate 32377) 1 230 (-1598) := join (a:=1) (n:=192) (m:=38) (z:=762) (w:=(-2360)) s32377x0_1 s32377x1_2
private theorem p32377x0_1 : Sum (page 32377) 0 32 28445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32377x1_2 : Sum (page 32377) 32 32 (-22991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32377x0_2 : Sum (page 32377) 0 64 5454 := join (a:=0) (n:=32) (m:=32) (z:=28445) (w:=(-22991)) p32377x0_1 p32377x1_2
private theorem p32377x2_3 : Sum (page 32377) 64 32 (-29219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32377x3_4 : Sum (page 32377) 96 32 20748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32377x4_5 : Sum (page 32377) 128 3 2316 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32377x3_5 : Sum (page 32377) 96 35 23064 := join (a:=96) (n:=32) (m:=3) (z:=20748) (w:=2316) p32377x3_4 p32377x4_5
private theorem p32377x2_5 : Sum (page 32377) 64 67 (-6155) := join (a:=64) (n:=32) (m:=35) (z:=(-29219)) (w:=23064) p32377x2_3 p32377x3_5
private theorem p32377x0_5 : Sum (page 32377) 0 131 (-701) := join (a:=0) (n:=64) (m:=67) (z:=5454) (w:=(-6155)) p32377x0_2 p32377x2_5
private theorem r32377 : Mixed 32377 32378 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1598)) (t:=(-701)) (by decide +kernel) s32377x0_2 p32377x0_5 (by decide +kernel))
private theorem g32377 : Mixed 32378 32381 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s32381x0_1 : Sum (candidate 32381) 1 192 735 := checked (by decide +kernel)
private theorem s32381x1_2 : Sum (candidate 32381) 193 38 (-2370) := checked (by decide +kernel)
private theorem s32381x0_2 : Sum (candidate 32381) 1 230 (-1635) := join (a:=1) (n:=192) (m:=38) (z:=735) (w:=(-2370)) s32381x0_1 s32381x1_2
private theorem p32381x0_1 : Sum (page 32381) 0 32 28457 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32381x1_2 : Sum (page 32381) 32 32 (-22982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32381x0_2 : Sum (page 32381) 0 64 5475 := join (a:=0) (n:=32) (m:=32) (z:=28457) (w:=(-22982)) p32381x0_1 p32381x1_2
private theorem p32381x2_3 : Sum (page 32381) 64 32 (-29195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32381x3_4 : Sum (page 32381) 96 32 20743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32381x4_5 : Sum (page 32381) 128 3 2313 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32381x3_5 : Sum (page 32381) 96 35 23056 := join (a:=96) (n:=32) (m:=3) (z:=20743) (w:=2313) p32381x3_4 p32381x4_5
private theorem p32381x2_5 : Sum (page 32381) 64 67 (-6139) := join (a:=64) (n:=32) (m:=35) (z:=(-29195)) (w:=23056) p32381x2_3 p32381x3_5
private theorem p32381x0_5 : Sum (page 32381) 0 131 (-664) := join (a:=0) (n:=64) (m:=67) (z:=5475) (w:=(-6139)) p32381x0_2 p32381x2_5
private theorem r32381 : Mixed 32381 32382 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1635)) (t:=(-664)) (by decide +kernel) s32381x0_2 p32381x0_5 (by decide +kernel))
private theorem g32381 : Mixed 32382 32401 := from_sparse (skip_interval (n:=19) (w:=0x416602018100a020e820120218811160201a001a02) (by decide +kernel))
private theorem h0_1 : Mixed 31973 31974 := r31973
private theorem h1_2 : Mixed 31974 31981 := g31973
private theorem h2_3 : Mixed 31981 31982 := r31981
private theorem h1_3 : Mixed 31974 31982 := mixed_join (b:=31981) h1_2 h2_3
private theorem h0_3 : Mixed 31973 31982 := mixed_join (b:=31974) h0_1 h1_3
private theorem h3_4 : Mixed 31982 31991 := g31981
private theorem h4_5 : Mixed 31991 31992 := r31991
private theorem h5_6 : Mixed 31992 32003 := g31991
private theorem h4_6 : Mixed 31991 32003 := mixed_join (b:=31992) h4_5 h5_6
private theorem h3_6 : Mixed 31982 32003 := mixed_join (b:=31991) h3_4 h4_6
private theorem h0_6 : Mixed 31973 32003 := mixed_join (b:=31982) h0_3 h3_6
private theorem h6_7 : Mixed 32003 32004 := r32003
private theorem h7_8 : Mixed 32004 32009 := g32003
private theorem h8_9 : Mixed 32009 32010 := r32009
private theorem h7_9 : Mixed 32004 32010 := mixed_join (b:=32009) h7_8 h8_9
private theorem h6_9 : Mixed 32003 32010 := mixed_join (b:=32004) h6_7 h7_9
private theorem h9_10 : Mixed 32010 32027 := g32009
private theorem h10_11 : Mixed 32027 32028 := r32027
private theorem h11_12 : Mixed 32028 32029 := g32027
private theorem h10_12 : Mixed 32027 32029 := mixed_join (b:=32028) h10_11 h11_12
private theorem h9_12 : Mixed 32010 32029 := mixed_join (b:=32027) h9_10 h10_12
private theorem h6_12 : Mixed 32003 32029 := mixed_join (b:=32010) h6_9 h9_12
private theorem h0_12 : Mixed 31973 32029 := mixed_join (b:=32003) h0_6 h6_12
private theorem h12_13 : Mixed 32029 32030 := r32029
private theorem h13_14 : Mixed 32030 32041 := g32029
private theorem h14_15 : Mixed 32041 32042 := r32041
private theorem h13_15 : Mixed 32030 32042 := mixed_join (b:=32041) h13_14 h14_15
private theorem h12_15 : Mixed 32029 32042 := mixed_join (b:=32030) h12_13 h13_15
private theorem h15_16 : Mixed 32042 32051 := g32041
private theorem h16_17 : Mixed 32051 32052 := r32051
private theorem h17_18 : Mixed 32052 32057 := g32051
private theorem h16_18 : Mixed 32051 32057 := mixed_join (b:=32052) h16_17 h17_18
private theorem h15_18 : Mixed 32042 32057 := mixed_join (b:=32051) h15_16 h16_18
private theorem h12_18 : Mixed 32029 32057 := mixed_join (b:=32042) h12_15 h15_18
private theorem h18_19 : Mixed 32057 32058 := r32057
private theorem h19_20 : Mixed 32058 32059 := g32057
private theorem h20_21 : Mixed 32059 32060 := r32059
private theorem h19_21 : Mixed 32058 32060 := mixed_join (b:=32059) h19_20 h20_21
private theorem h18_21 : Mixed 32057 32060 := mixed_join (b:=32058) h18_19 h19_21
private theorem h21_22 : Mixed 32060 32063 := g32059
private theorem h22_23 : Mixed 32063 32064 := r32063
private theorem h23_24 : Mixed 32064 32069 := g32063
private theorem h22_24 : Mixed 32063 32069 := mixed_join (b:=32064) h22_23 h23_24
private theorem h21_24 : Mixed 32060 32069 := mixed_join (b:=32063) h21_22 h22_24
private theorem h18_24 : Mixed 32057 32069 := mixed_join (b:=32060) h18_21 h21_24
private theorem h12_24 : Mixed 32029 32069 := mixed_join (b:=32057) h12_18 h18_24
private theorem h0_24 : Mixed 31973 32069 := mixed_join (b:=32029) h0_12 h12_24
private theorem h24_25 : Mixed 32069 32070 := r32069
private theorem h25_26 : Mixed 32070 32077 := g32069
private theorem h26_27 : Mixed 32077 32078 := r32077
private theorem h25_27 : Mixed 32070 32078 := mixed_join (b:=32077) h25_26 h26_27
private theorem h24_27 : Mixed 32069 32078 := mixed_join (b:=32070) h24_25 h25_27
private theorem h27_28 : Mixed 32078 32083 := g32077
private theorem h28_29 : Mixed 32083 32084 := r32083
private theorem h29_30 : Mixed 32084 32089 := g32083
private theorem h28_30 : Mixed 32083 32089 := mixed_join (b:=32084) h28_29 h29_30
private theorem h27_30 : Mixed 32078 32089 := mixed_join (b:=32083) h27_28 h28_30
private theorem h24_30 : Mixed 32069 32089 := mixed_join (b:=32078) h24_27 h27_30
private theorem h30_31 : Mixed 32089 32090 := r32089
private theorem h31_32 : Mixed 32090 32099 := g32089
private theorem h32_33 : Mixed 32099 32100 := r32099
private theorem h31_33 : Mixed 32090 32100 := mixed_join (b:=32099) h31_32 h32_33
private theorem h30_33 : Mixed 32089 32100 := mixed_join (b:=32090) h30_31 h31_33
private theorem h33_34 : Mixed 32100 32117 := g32099
private theorem h34_35 : Mixed 32117 32118 := r32117
private theorem h35_36 : Mixed 32118 32119 := g32117
private theorem h34_36 : Mixed 32117 32119 := mixed_join (b:=32118) h34_35 h35_36
private theorem h33_36 : Mixed 32100 32119 := mixed_join (b:=32117) h33_34 h34_36
private theorem h30_36 : Mixed 32089 32119 := mixed_join (b:=32100) h30_33 h33_36
private theorem h24_36 : Mixed 32069 32119 := mixed_join (b:=32089) h24_30 h30_36
private theorem h36_37 : Mixed 32119 32120 := r32119
private theorem h37_38 : Mixed 32120 32141 := g32119
private theorem h38_39 : Mixed 32141 32142 := r32141
private theorem h37_39 : Mixed 32120 32142 := mixed_join (b:=32141) h37_38 h38_39
private theorem h36_39 : Mixed 32119 32142 := mixed_join (b:=32120) h36_37 h37_39
private theorem h39_40 : Mixed 32142 32143 := g32141
private theorem h40_41 : Mixed 32143 32144 := r32143
private theorem h41_42 : Mixed 32144 32159 := g32143
private theorem h40_42 : Mixed 32143 32159 := mixed_join (b:=32144) h40_41 h41_42
private theorem h39_42 : Mixed 32142 32159 := mixed_join (b:=32143) h39_40 h40_42
private theorem h36_42 : Mixed 32119 32159 := mixed_join (b:=32142) h36_39 h39_42
private theorem h42_43 : Mixed 32159 32160 := r32159
private theorem h43_44 : Mixed 32160 32173 := g32159
private theorem h44_45 : Mixed 32173 32174 := r32173
private theorem h43_45 : Mixed 32160 32174 := mixed_join (b:=32173) h43_44 h44_45
private theorem h42_45 : Mixed 32159 32174 := mixed_join (b:=32160) h42_43 h43_45
private theorem h45_46 : Mixed 32174 32183 := g32173
private theorem h46_47 : Mixed 32183 32184 := r32183
private theorem h47_48 : Mixed 32184 32189 := g32183
private theorem h46_48 : Mixed 32183 32189 := mixed_join (b:=32184) h46_47 h47_48
private theorem h45_48 : Mixed 32174 32189 := mixed_join (b:=32183) h45_46 h46_48
private theorem h42_48 : Mixed 32159 32189 := mixed_join (b:=32174) h42_45 h45_48
private theorem h36_48 : Mixed 32119 32189 := mixed_join (b:=32159) h36_42 h42_48
private theorem h24_48 : Mixed 32069 32189 := mixed_join (b:=32119) h24_36 h36_48
private theorem h0_48 : Mixed 31973 32189 := mixed_join (b:=32069) h0_24 h24_48
private theorem h48_49 : Mixed 32189 32190 := r32189
private theorem h49_50 : Mixed 32190 32191 := g32189
private theorem h50_51 : Mixed 32191 32192 := r32191
private theorem h49_51 : Mixed 32190 32192 := mixed_join (b:=32191) h49_50 h50_51
private theorem h48_51 : Mixed 32189 32192 := mixed_join (b:=32190) h48_49 h49_51
private theorem h51_52 : Mixed 32192 32203 := g32191
private theorem h52_53 : Mixed 32203 32204 := r32203
private theorem h53_54 : Mixed 32204 32213 := g32203
private theorem h52_54 : Mixed 32203 32213 := mixed_join (b:=32204) h52_53 h53_54
private theorem h51_54 : Mixed 32192 32213 := mixed_join (b:=32203) h51_52 h52_54
private theorem h48_54 : Mixed 32189 32213 := mixed_join (b:=32192) h48_51 h51_54
private theorem h54_55 : Mixed 32213 32214 := r32213
private theorem h55_56 : Mixed 32214 32233 := g32213
private theorem h56_57 : Mixed 32233 32234 := r32233
private theorem h55_57 : Mixed 32214 32234 := mixed_join (b:=32233) h55_56 h56_57
private theorem h54_57 : Mixed 32213 32234 := mixed_join (b:=32214) h54_55 h55_57
private theorem h57_58 : Mixed 32234 32237 := g32233
private theorem h58_59 : Mixed 32237 32238 := r32237
private theorem h59_60 : Mixed 32238 32251 := g32237
private theorem h58_60 : Mixed 32237 32251 := mixed_join (b:=32238) h58_59 h59_60
private theorem h57_60 : Mixed 32234 32251 := mixed_join (b:=32237) h57_58 h58_60
private theorem h54_60 : Mixed 32213 32251 := mixed_join (b:=32234) h54_57 h57_60
private theorem h48_60 : Mixed 32189 32251 := mixed_join (b:=32213) h48_54 h54_60
private theorem h60_61 : Mixed 32251 32252 := r32251
private theorem h61_62 : Mixed 32252 32257 := g32251
private theorem h62_63 : Mixed 32257 32258 := r32257
private theorem h61_63 : Mixed 32252 32258 := mixed_join (b:=32257) h61_62 h62_63
private theorem h60_63 : Mixed 32251 32258 := mixed_join (b:=32252) h60_61 h61_63
private theorem h63_64 : Mixed 32258 32261 := g32257
private theorem h64_65 : Mixed 32261 32262 := r32261
private theorem h65_66 : Mixed 32262 32297 := g32261
private theorem h64_66 : Mixed 32261 32297 := mixed_join (b:=32262) h64_65 h65_66
private theorem h63_66 : Mixed 32258 32297 := mixed_join (b:=32261) h63_64 h64_66
private theorem h60_66 : Mixed 32251 32297 := mixed_join (b:=32258) h60_63 h63_66
private theorem h66_67 : Mixed 32297 32298 := r32297
private theorem h67_68 : Mixed 32298 32299 := g32297
private theorem h68_69 : Mixed 32299 32300 := r32299
private theorem h67_69 : Mixed 32298 32300 := mixed_join (b:=32299) h67_68 h68_69
private theorem h66_69 : Mixed 32297 32300 := mixed_join (b:=32298) h66_67 h67_69
private theorem h69_70 : Mixed 32300 32303 := g32299
private theorem h70_71 : Mixed 32303 32304 := r32303
private theorem h71_72 : Mixed 32304 32309 := g32303
private theorem h70_72 : Mixed 32303 32309 := mixed_join (b:=32304) h70_71 h71_72
private theorem h69_72 : Mixed 32300 32309 := mixed_join (b:=32303) h69_70 h70_72
private theorem h66_72 : Mixed 32297 32309 := mixed_join (b:=32300) h66_69 h69_72
private theorem h60_72 : Mixed 32251 32309 := mixed_join (b:=32297) h60_66 h66_72
private theorem h48_72 : Mixed 32189 32309 := mixed_join (b:=32251) h48_60 h60_72
private theorem h72_73 : Mixed 32309 32310 := r32309
private theorem h73_74 : Mixed 32310 32321 := g32309
private theorem h74_75 : Mixed 32321 32322 := r32321
private theorem h73_75 : Mixed 32310 32322 := mixed_join (b:=32321) h73_74 h74_75
private theorem h72_75 : Mixed 32309 32322 := mixed_join (b:=32310) h72_73 h73_75
private theorem h75_76 : Mixed 32322 32323 := g32321
private theorem h76_77 : Mixed 32323 32324 := r32323
private theorem h77_78 : Mixed 32324 32327 := g32323
private theorem h76_78 : Mixed 32323 32327 := mixed_join (b:=32324) h76_77 h77_78
private theorem h75_78 : Mixed 32322 32327 := mixed_join (b:=32323) h75_76 h76_78
private theorem h72_78 : Mixed 32309 32327 := mixed_join (b:=32322) h72_75 h75_78
private theorem h78_79 : Mixed 32327 32328 := r32327
private theorem h79_80 : Mixed 32328 32341 := g32327
private theorem h80_81 : Mixed 32341 32342 := r32341
private theorem h79_81 : Mixed 32328 32342 := mixed_join (b:=32341) h79_80 h80_81
private theorem h78_81 : Mixed 32327 32342 := mixed_join (b:=32328) h78_79 h79_81
private theorem h81_82 : Mixed 32342 32353 := g32341
private theorem h82_83 : Mixed 32353 32354 := r32353
private theorem h83_84 : Mixed 32354 32359 := g32353
private theorem h82_84 : Mixed 32353 32359 := mixed_join (b:=32354) h82_83 h83_84
private theorem h81_84 : Mixed 32342 32359 := mixed_join (b:=32353) h81_82 h82_84
private theorem h78_84 : Mixed 32327 32359 := mixed_join (b:=32342) h78_81 h81_84
private theorem h72_84 : Mixed 32309 32359 := mixed_join (b:=32327) h72_78 h78_84
private theorem h84_85 : Mixed 32359 32360 := r32359
private theorem h85_86 : Mixed 32360 32363 := g32359
private theorem h86_87 : Mixed 32363 32364 := r32363
private theorem h85_87 : Mixed 32360 32364 := mixed_join (b:=32363) h85_86 h86_87
private theorem h84_87 : Mixed 32359 32364 := mixed_join (b:=32360) h84_85 h85_87
private theorem h87_88 : Mixed 32364 32369 := g32363
private theorem h88_89 : Mixed 32369 32370 := r32369
private theorem h89_90 : Mixed 32370 32371 := g32369
private theorem h88_90 : Mixed 32369 32371 := mixed_join (b:=32370) h88_89 h89_90
private theorem h87_90 : Mixed 32364 32371 := mixed_join (b:=32369) h87_88 h88_90
private theorem h84_90 : Mixed 32359 32371 := mixed_join (b:=32364) h84_87 h87_90
private theorem h90_91 : Mixed 32371 32372 := r32371
private theorem h91_92 : Mixed 32372 32377 := g32371
private theorem h92_93 : Mixed 32377 32378 := r32377
private theorem h91_93 : Mixed 32372 32378 := mixed_join (b:=32377) h91_92 h92_93
private theorem h90_93 : Mixed 32371 32378 := mixed_join (b:=32372) h90_91 h91_93
private theorem h93_94 : Mixed 32378 32381 := g32377
private theorem h94_95 : Mixed 32381 32382 := r32381
private theorem h95_96 : Mixed 32382 32401 := g32381
private theorem h94_96 : Mixed 32381 32401 := mixed_join (b:=32382) h94_95 h95_96
private theorem h93_96 : Mixed 32378 32401 := mixed_join (b:=32381) h93_94 h94_96
private theorem h90_96 : Mixed 32371 32401 := mixed_join (b:=32378) h90_93 h93_96
private theorem h84_96 : Mixed 32359 32401 := mixed_join (b:=32371) h84_90 h90_96
private theorem h72_96 : Mixed 32309 32401 := mixed_join (b:=32359) h72_84 h84_96
private theorem h48_96 : Mixed 32189 32401 := mixed_join (b:=32309) h48_72 h72_96
private theorem h0_96 : Mixed 31973 32401 := mixed_join (b:=32189) h0_48 h48_96
public theorem rows : Mixed 31973 32401 := h0_96
end ButheNumeric.Rect.RectGroup073
