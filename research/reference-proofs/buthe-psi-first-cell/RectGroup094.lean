module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup094
private theorem s42391x0_1 : Sum (candidate 42391) 1 192 (-894) := checked (by decide +kernel)
private theorem s42391x1_2 : Sum (candidate 42391) 193 10 937 := checked (by decide +kernel)
private theorem s42391x0_2 : Sum (candidate 42391) 1 202 43 := join (a:=1) (n:=192) (m:=10) (z:=(-894)) (w:=937) s42391x0_1 s42391x1_2
private theorem p42391x0_1 : Sum (page 42391) 0 32 21684 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42391x1_2 : Sum (page 42391) 32 32 (-17536) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42391x0_2 : Sum (page 42391) 0 64 4148 := join (a:=0) (n:=32) (m:=32) (z:=21684) (w:=(-17536)) p42391x0_1 p42391x1_2
private theorem p42391x2_3 : Sum (page 42391) 64 32 (-22405) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42391x3_4 : Sum (page 42391) 96 18 38415 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42391x2_4 : Sum (page 42391) 64 50 16010 := join (a:=64) (n:=32) (m:=18) (z:=(-22405)) (w:=38415) p42391x2_3 p42391x3_4
private theorem p42391x0_4 : Sum (page 42391) 0 114 20158 := join (a:=0) (n:=64) (m:=50) (z:=4148) (w:=16010) p42391x0_2 p42391x2_4
private theorem r42391 : Mixed 42391 42392 := rect_one (certify (K:=202) (blocks:=114) (s:=43) (t:=20158) (by decide +kernel) s42391x0_2 p42391x0_4 (by decide +kernel))
private theorem g42391 : Mixed 42392 42397 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s42397x0_1 : Sum (candidate 42397) 1 192 (-893) := checked (by decide +kernel)
private theorem s42397x1_2 : Sum (candidate 42397) 193 10 933 := checked (by decide +kernel)
private theorem s42397x0_2 : Sum (candidate 42397) 1 202 40 := join (a:=1) (n:=192) (m:=10) (z:=(-893)) (w:=933) s42397x0_1 s42397x1_2
private theorem p42397x0_1 : Sum (page 42397) 0 32 21670 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42397x1_2 : Sum (page 42397) 32 32 (-17512) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42397x0_2 : Sum (page 42397) 0 64 4158 := join (a:=0) (n:=32) (m:=32) (z:=21670) (w:=(-17512)) p42397x0_1 p42397x1_2
private theorem p42397x2_3 : Sum (page 42397) 64 32 (-22395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42397x3_4 : Sum (page 42397) 96 18 38398 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42397x2_4 : Sum (page 42397) 64 50 16003 := join (a:=64) (n:=32) (m:=18) (z:=(-22395)) (w:=38398) p42397x2_3 p42397x3_4
private theorem p42397x0_4 : Sum (page 42397) 0 114 20161 := join (a:=0) (n:=64) (m:=50) (z:=4158) (w:=16003) p42397x0_2 p42397x2_4
private theorem r42397 : Mixed 42397 42398 := rect_one (certify (K:=202) (blocks:=114) (s:=40) (t:=20161) (by decide +kernel) s42397x0_2 p42397x0_4 (by decide +kernel))
private theorem g42397 : Mixed 42398 42403 := from_sparse (skip_interval (n:=5) (w:=0x2368801202) (by decide +kernel))
private theorem s42403x0_1 : Sum (candidate 42403) 1 192 (-912) := checked (by decide +kernel)
private theorem s42403x1_2 : Sum (candidate 42403) 193 10 930 := checked (by decide +kernel)
private theorem s42403x0_2 : Sum (candidate 42403) 1 202 18 := join (a:=1) (n:=192) (m:=10) (z:=(-912)) (w:=930) s42403x0_1 s42403x1_2
private theorem p42403x0_1 : Sum (page 42403) 0 32 21745 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42403x1_2 : Sum (page 42403) 32 32 (-17586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42403x0_2 : Sum (page 42403) 0 64 4159 := join (a:=0) (n:=32) (m:=32) (z:=21745) (w:=(-17586)) p42403x0_1 p42403x1_2
private theorem p42403x2_3 : Sum (page 42403) 64 32 (-22351) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42403x3_4 : Sum (page 42403) 96 18 38375 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42403x2_4 : Sum (page 42403) 64 50 16024 := join (a:=64) (n:=32) (m:=18) (z:=(-22351)) (w:=38375) p42403x2_3 p42403x3_4
private theorem p42403x0_4 : Sum (page 42403) 0 114 20183 := join (a:=0) (n:=64) (m:=50) (z:=4159) (w:=16024) p42403x0_2 p42403x2_4
private theorem r42403 : Mixed 42403 42404 := rect_one (certify (K:=202) (blocks:=114) (s:=18) (t:=20183) (by decide +kernel) s42403x0_2 p42403x0_4 (by decide +kernel))
private theorem g42403 : Mixed 42404 42407 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s42407x0_1 : Sum (candidate 42407) 1 192 (-936) := checked (by decide +kernel)
private theorem s42407x1_2 : Sum (candidate 42407) 193 10 923 := checked (by decide +kernel)
private theorem s42407x0_2 : Sum (candidate 42407) 1 202 (-13) := join (a:=1) (n:=192) (m:=10) (z:=(-936)) (w:=923) s42407x0_1 s42407x1_2
private theorem p42407x0_1 : Sum (page 42407) 0 32 21770 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42407x1_2 : Sum (page 42407) 32 32 (-17586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42407x0_2 : Sum (page 42407) 0 64 4184 := join (a:=0) (n:=32) (m:=32) (z:=21770) (w:=(-17586)) p42407x0_1 p42407x1_2
private theorem p42407x2_3 : Sum (page 42407) 64 32 (-22350) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42407x3_4 : Sum (page 42407) 96 18 38380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42407x2_4 : Sum (page 42407) 64 50 16030 := join (a:=64) (n:=32) (m:=18) (z:=(-22350)) (w:=38380) p42407x2_3 p42407x3_4
private theorem p42407x0_4 : Sum (page 42407) 0 114 20214 := join (a:=0) (n:=64) (m:=50) (z:=4184) (w:=16030) p42407x0_2 p42407x2_4
private theorem r42407 : Mixed 42407 42408 := rect_one (certify (K:=202) (blocks:=114) (s:=(-13)) (t:=20214) (by decide +kernel) s42407x0_2 p42407x0_4 (by decide +kernel))
private theorem g42407 : Mixed 42408 42409 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s42409x0_1 : Sum (candidate 42409) 1 192 (-946) := checked (by decide +kernel)
private theorem s42409x1_2 : Sum (candidate 42409) 193 9 819 := checked (by decide +kernel)
private theorem s42409x0_2 : Sum (candidate 42409) 1 201 (-127) := join (a:=1) (n:=192) (m:=9) (z:=(-946)) (w:=819) s42409x0_1 s42409x1_2
private theorem p42409x0_1 : Sum (page 42409) 0 32 21764 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42409x1_2 : Sum (page 42409) 32 32 (-17570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42409x0_2 : Sum (page 42409) 0 64 4194 := join (a:=0) (n:=32) (m:=32) (z:=21764) (w:=(-17570)) p42409x0_1 p42409x1_2
private theorem p42409x2_3 : Sum (page 42409) 64 32 (-22355) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42409x3_4 : Sum (page 42409) 96 18 38389 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42409x2_4 : Sum (page 42409) 64 50 16034 := join (a:=64) (n:=32) (m:=18) (z:=(-22355)) (w:=38389) p42409x2_3 p42409x3_4
private theorem p42409x0_4 : Sum (page 42409) 0 114 20228 := join (a:=0) (n:=64) (m:=50) (z:=4194) (w:=16034) p42409x0_2 p42409x2_4
private theorem r42409 : Mixed 42409 42410 := rect_one (certify (K:=201) (blocks:=114) (s:=(-127)) (t:=20228) (by decide +kernel) s42409x0_2 p42409x0_4 (by decide +kernel))
private theorem g42409 : Mixed 42410 42433 := from_sparse (skip_interval (n:=23) (w:=0x1012e02018100e020c82006021d81152020d8400a02038100602) (by decide +kernel))
private theorem s42433x0_1 : Sum (candidate 42433) 1 192 (-966) := checked (by decide +kernel)
private theorem s42433x1_2 : Sum (candidate 42433) 193 9 858 := checked (by decide +kernel)
private theorem s42433x0_2 : Sum (candidate 42433) 1 201 (-108) := join (a:=1) (n:=192) (m:=9) (z:=(-966)) (w:=858) s42433x0_1 s42433x1_2
private theorem p42433x0_1 : Sum (page 42433) 0 32 21671 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42433x1_2 : Sum (page 42433) 32 32 (-17519) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42433x0_2 : Sum (page 42433) 0 64 4152 := join (a:=0) (n:=32) (m:=32) (z:=21671) (w:=(-17519)) p42433x0_1 p42433x1_2
private theorem p42433x2_3 : Sum (page 42433) 64 32 (-22265) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42433x3_4 : Sum (page 42433) 96 18 38322 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42433x2_4 : Sum (page 42433) 64 50 16057 := join (a:=64) (n:=32) (m:=18) (z:=(-22265)) (w:=38322) p42433x2_3 p42433x3_4
private theorem p42433x0_4 : Sum (page 42433) 0 114 20209 := join (a:=0) (n:=64) (m:=50) (z:=4152) (w:=16057) p42433x0_2 p42433x2_4
private theorem r42433 : Mixed 42433 42434 := rect_one (certify (K:=201) (blocks:=114) (s:=(-108)) (t:=20209) (by decide +kernel) s42433x0_2 p42433x0_4 (by decide +kernel))
private theorem g42433 : Mixed 42434 42437 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s42437x0_1 : Sum (candidate 42437) 1 192 (-1021) := checked (by decide +kernel)
private theorem s42437x1_2 : Sum (candidate 42437) 193 9 851 := checked (by decide +kernel)
private theorem s42437x0_2 : Sum (candidate 42437) 1 201 (-170) := join (a:=1) (n:=192) (m:=9) (z:=(-1021)) (w:=851) s42437x0_1 s42437x1_2
private theorem p42437x0_1 : Sum (page 42437) 0 32 21703 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42437x1_2 : Sum (page 42437) 32 32 (-17511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42437x0_2 : Sum (page 42437) 0 64 4192 := join (a:=0) (n:=32) (m:=32) (z:=21703) (w:=(-17511)) p42437x0_1 p42437x1_2
private theorem p42437x2_3 : Sum (page 42437) 64 32 (-22241) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42437x3_4 : Sum (page 42437) 96 18 38320 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42437x2_4 : Sum (page 42437) 64 50 16079 := join (a:=64) (n:=32) (m:=18) (z:=(-22241)) (w:=38320) p42437x2_3 p42437x3_4
private theorem p42437x0_4 : Sum (page 42437) 0 114 20271 := join (a:=0) (n:=64) (m:=50) (z:=4192) (w:=16079) p42437x0_2 p42437x2_4
private theorem r42437 : Mixed 42437 42438 := rect_one (certify (K:=201) (blocks:=114) (s:=(-170)) (t:=20271) (by decide +kernel) s42437x0_2 p42437x0_4 (by decide +kernel))
private theorem g42437 : Mixed 42438 42443 := from_sparse (skip_interval (n:=5) (w:=0x2018203e02) (by decide +kernel))
private theorem s42443x0_1 : Sum (candidate 42443) 1 192 (-1019) := checked (by decide +kernel)
private theorem s42443x1_2 : Sum (candidate 42443) 193 9 841 := checked (by decide +kernel)
private theorem s42443x0_2 : Sum (candidate 42443) 1 201 (-178) := join (a:=1) (n:=192) (m:=9) (z:=(-1019)) (w:=841) s42443x0_1 s42443x1_2
private theorem p42443x0_1 : Sum (page 42443) 0 32 21640 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42443x1_2 : Sum (page 42443) 32 32 (-17465) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42443x0_2 : Sum (page 42443) 0 64 4175 := join (a:=0) (n:=32) (m:=32) (z:=21640) (w:=(-17465)) p42443x0_1 p42443x1_2
private theorem p42443x2_3 : Sum (page 42443) 64 32 (-22205) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42443x3_4 : Sum (page 42443) 96 18 38309 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42443x2_4 : Sum (page 42443) 64 50 16104 := join (a:=64) (n:=32) (m:=18) (z:=(-22205)) (w:=38309) p42443x2_3 p42443x3_4
private theorem p42443x0_4 : Sum (page 42443) 0 114 20279 := join (a:=0) (n:=64) (m:=50) (z:=4175) (w:=16104) p42443x0_2 p42443x2_4
private theorem r42443 : Mixed 42443 42444 := rect_one (certify (K:=201) (blocks:=114) (s:=(-178)) (t:=20279) (by decide +kernel) s42443x0_2 p42443x0_4 (by decide +kernel))
private theorem g42443 : Mixed 42444 42451 := from_sparse (skip_interval (n:=7) (w:=0x81610018080a04) (by decide +kernel))
private theorem s42451x0_1 : Sum (candidate 42451) 1 192 (-1101) := checked (by decide +kernel)
private theorem s42451x1_2 : Sum (candidate 42451) 193 9 836 := checked (by decide +kernel)
private theorem s42451x0_2 : Sum (candidate 42451) 1 201 (-265) := join (a:=1) (n:=192) (m:=9) (z:=(-1101)) (w:=836) s42451x0_1 s42451x1_2
private theorem p42451x0_1 : Sum (page 42451) 0 32 21692 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42451x1_2 : Sum (page 42451) 32 32 (-17416) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42451x0_2 : Sum (page 42451) 0 64 4276 := join (a:=0) (n:=32) (m:=32) (z:=21692) (w:=(-17416)) p42451x0_1 p42451x1_2
private theorem p42451x2_3 : Sum (page 42451) 64 32 (-22194) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42451x3_4 : Sum (page 42451) 96 18 38284 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42451x2_4 : Sum (page 42451) 64 50 16090 := join (a:=64) (n:=32) (m:=18) (z:=(-22194)) (w:=38284) p42451x2_3 p42451x3_4
private theorem p42451x0_4 : Sum (page 42451) 0 114 20366 := join (a:=0) (n:=64) (m:=50) (z:=4276) (w:=16090) p42451x0_2 p42451x2_4
private theorem r42451 : Mixed 42451 42452 := rect_one (certify (K:=201) (blocks:=114) (s:=(-265)) (t:=20366) (by decide +kernel) s42451x0_2 p42451x0_4 (by decide +kernel))
private theorem g42451 : Mixed 42452 42457 := from_sparse (skip_interval (n:=5) (w:=0x8028081204) (by decide +kernel))
private theorem s42457x0_1 : Sum (candidate 42457) 1 192 (-1099) := checked (by decide +kernel)
private theorem s42457x1_2 : Sum (candidate 42457) 193 9 840 := checked (by decide +kernel)
private theorem s42457x0_2 : Sum (candidate 42457) 1 201 (-259) := join (a:=1) (n:=192) (m:=9) (z:=(-1099)) (w:=840) s42457x0_1 s42457x1_2
private theorem p42457x0_1 : Sum (page 42457) 0 32 21734 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42457x1_2 : Sum (page 42457) 32 32 (-17437) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42457x0_2 : Sum (page 42457) 0 64 4297 := join (a:=0) (n:=32) (m:=32) (z:=21734) (w:=(-17437)) p42457x0_1 p42457x1_2
private theorem p42457x2_3 : Sum (page 42457) 64 32 (-22210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42457x3_4 : Sum (page 42457) 96 18 38273 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42457x2_4 : Sum (page 42457) 64 50 16063 := join (a:=64) (n:=32) (m:=18) (z:=(-22210)) (w:=38273) p42457x2_3 p42457x3_4
private theorem p42457x0_4 : Sum (page 42457) 0 114 20360 := join (a:=0) (n:=64) (m:=50) (z:=4297) (w:=16063) p42457x0_2 p42457x2_4
private theorem r42457 : Mixed 42457 42458 := rect_one (certify (K:=201) (blocks:=114) (s:=(-259)) (t:=20360) (by decide +kernel) s42457x0_2 p42457x0_4 (by decide +kernel))
private theorem g42457 : Mixed 42458 42461 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s42461x0_1 : Sum (candidate 42461) 1 192 (-1141) := checked (by decide +kernel)
private theorem s42461x1_2 : Sum (candidate 42461) 193 9 844 := checked (by decide +kernel)
private theorem s42461x0_2 : Sum (candidate 42461) 1 201 (-297) := join (a:=1) (n:=192) (m:=9) (z:=(-1141)) (w:=844) s42461x0_1 s42461x1_2
private theorem p42461x0_1 : Sum (page 42461) 0 32 21706 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42461x1_2 : Sum (page 42461) 32 32 (-17376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42461x0_2 : Sum (page 42461) 0 64 4330 := join (a:=0) (n:=32) (m:=32) (z:=21706) (w:=(-17376)) p42461x0_1 p42461x1_2
private theorem p42461x2_3 : Sum (page 42461) 64 32 (-22224) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42461x3_4 : Sum (page 42461) 96 18 38292 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42461x2_4 : Sum (page 42461) 64 50 16068 := join (a:=64) (n:=32) (m:=18) (z:=(-22224)) (w:=38292) p42461x2_3 p42461x3_4
private theorem p42461x0_4 : Sum (page 42461) 0 114 20398 := join (a:=0) (n:=64) (m:=50) (z:=4330) (w:=16068) p42461x0_2 p42461x2_4
private theorem r42461 : Mixed 42461 42462 := rect_one (certify (K:=201) (blocks:=114) (s:=(-297)) (t:=20398) (by decide +kernel) s42461x0_2 p42461x0_4 (by decide +kernel))
private theorem g42461 : Mixed 42462 42463 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s42463x0_1 : Sum (candidate 42463) 1 192 (-1157) := checked (by decide +kernel)
private theorem s42463x1_2 : Sum (candidate 42463) 193 9 845 := checked (by decide +kernel)
private theorem s42463x0_2 : Sum (candidate 42463) 1 201 (-312) := join (a:=1) (n:=192) (m:=9) (z:=(-1157)) (w:=845) s42463x0_1 s42463x1_2
private theorem p42463x0_1 : Sum (page 42463) 0 32 21725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42463x1_2 : Sum (page 42463) 32 32 (-17344) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42463x0_2 : Sum (page 42463) 0 64 4381 := join (a:=0) (n:=32) (m:=32) (z:=21725) (w:=(-17344)) p42463x0_1 p42463x1_2
private theorem p42463x2_3 : Sum (page 42463) 64 32 (-22258) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42463x3_4 : Sum (page 42463) 96 18 38290 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42463x2_4 : Sum (page 42463) 64 50 16032 := join (a:=64) (n:=32) (m:=18) (z:=(-22258)) (w:=38290) p42463x2_3 p42463x3_4
private theorem p42463x0_4 : Sum (page 42463) 0 114 20413 := join (a:=0) (n:=64) (m:=50) (z:=4381) (w:=16032) p42463x0_2 p42463x2_4
private theorem r42463 : Mixed 42463 42464 := rect_one (certify (K:=201) (blocks:=114) (s:=(-312)) (t:=20413) (by decide +kernel) s42463x0_2 p42463x0_4 (by decide +kernel))
private theorem g42463 : Mixed 42464 42467 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s42467x0_1 : Sum (candidate 42467) 1 192 (-1081) := checked (by decide +kernel)
private theorem s42467x1_2 : Sum (candidate 42467) 193 9 828 := checked (by decide +kernel)
private theorem s42467x0_2 : Sum (candidate 42467) 1 201 (-253) := join (a:=1) (n:=192) (m:=9) (z:=(-1081)) (w:=828) s42467x0_1 s42467x1_2
private theorem p42467x0_1 : Sum (page 42467) 0 32 21711 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42467x1_2 : Sum (page 42467) 32 32 (-17411) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42467x0_2 : Sum (page 42467) 0 64 4300 := join (a:=0) (n:=32) (m:=32) (z:=21711) (w:=(-17411)) p42467x0_1 p42467x1_2
private theorem p42467x2_3 : Sum (page 42467) 64 32 (-22240) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42467x3_4 : Sum (page 42467) 96 18 38294 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42467x2_4 : Sum (page 42467) 64 50 16054 := join (a:=64) (n:=32) (m:=18) (z:=(-22240)) (w:=38294) p42467x2_3 p42467x3_4
private theorem p42467x0_4 : Sum (page 42467) 0 114 20354 := join (a:=0) (n:=64) (m:=50) (z:=4300) (w:=16054) p42467x0_2 p42467x2_4
private theorem r42467 : Mixed 42467 42468 := rect_one (certify (K:=201) (blocks:=114) (s:=(-253)) (t:=20354) (by decide +kernel) s42467x0_2 p42467x0_4 (by decide +kernel))
private theorem g42467 : Mixed 42468 42473 := from_sparse (skip_interval (n:=5) (w:=0x80d8080e04) (by decide +kernel))
private theorem s42473x0_1 : Sum (candidate 42473) 1 192 (-1052) := checked (by decide +kernel)
private theorem s42473x1_2 : Sum (candidate 42473) 193 9 841 := checked (by decide +kernel)
private theorem s42473x0_2 : Sum (candidate 42473) 1 201 (-211) := join (a:=1) (n:=192) (m:=9) (z:=(-1052)) (w:=841) s42473x0_1 s42473x1_2
private theorem p42473x0_1 : Sum (page 42473) 0 32 21697 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42473x1_2 : Sum (page 42473) 32 32 (-17424) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42473x0_2 : Sum (page 42473) 0 64 4273 := join (a:=0) (n:=32) (m:=32) (z:=21697) (w:=(-17424)) p42473x0_1 p42473x1_2
private theorem p42473x2_3 : Sum (page 42473) 64 32 (-22229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42473x3_4 : Sum (page 42473) 96 18 38268 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42473x2_4 : Sum (page 42473) 64 50 16039 := join (a:=64) (n:=32) (m:=18) (z:=(-22229)) (w:=38268) p42473x2_3 p42473x3_4
private theorem p42473x0_4 : Sum (page 42473) 0 114 20312 := join (a:=0) (n:=64) (m:=50) (z:=4273) (w:=16039) p42473x0_2 p42473x2_4
private theorem r42473 : Mixed 42473 42474 := rect_one (certify (K:=201) (blocks:=114) (s:=(-211)) (t:=20312) (by decide +kernel) s42473x0_2 p42473x0_4 (by decide +kernel))
private theorem g42473 : Mixed 42474 42487 := from_sparse (skip_interval (n:=13) (w:=0x20281006020b840d602018103202) (by decide +kernel))
private theorem s42487x0_1 : Sum (candidate 42487) 1 192 (-920) := checked (by decide +kernel)
private theorem s42487x1_2 : Sum (candidate 42487) 193 9 849 := checked (by decide +kernel)
private theorem s42487x0_2 : Sum (candidate 42487) 1 201 (-71) := join (a:=1) (n:=192) (m:=9) (z:=(-920)) (w:=849) s42487x0_1 s42487x1_2
private theorem p42487x0_1 : Sum (page 42487) 0 32 21656 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42487x1_2 : Sum (page 42487) 32 32 (-17461) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42487x0_2 : Sum (page 42487) 0 64 4195 := join (a:=0) (n:=32) (m:=32) (z:=21656) (w:=(-17461)) p42487x0_1 p42487x1_2
private theorem p42487x2_3 : Sum (page 42487) 64 32 (-22256) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42487x3_4 : Sum (page 42487) 96 18 38233 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42487x2_4 : Sum (page 42487) 64 50 15977 := join (a:=64) (n:=32) (m:=18) (z:=(-22256)) (w:=38233) p42487x2_3 p42487x3_4
private theorem p42487x0_4 : Sum (page 42487) 0 114 20172 := join (a:=0) (n:=64) (m:=50) (z:=4195) (w:=15977) p42487x0_2 p42487x2_4
private theorem r42487 : Mixed 42487 42488 := rect_one (certify (K:=201) (blocks:=114) (s:=(-71)) (t:=20172) (by decide +kernel) s42487x0_2 p42487x0_4 (by decide +kernel))
private theorem g42487 : Mixed 42488 42491 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s42491x0_1 : Sum (candidate 42491) 1 192 (-873) := checked (by decide +kernel)
private theorem s42491x1_2 : Sum (candidate 42491) 193 9 849 := checked (by decide +kernel)
private theorem s42491x0_2 : Sum (candidate 42491) 1 201 (-24) := join (a:=1) (n:=192) (m:=9) (z:=(-873)) (w:=849) s42491x0_1 s42491x1_2
private theorem p42491x0_1 : Sum (page 42491) 0 32 21652 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42491x1_2 : Sum (page 42491) 32 32 (-17501) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42491x0_2 : Sum (page 42491) 0 64 4151 := join (a:=0) (n:=32) (m:=32) (z:=21652) (w:=(-17501)) p42491x0_1 p42491x1_2
private theorem p42491x2_3 : Sum (page 42491) 64 32 (-22265) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42491x3_4 : Sum (page 42491) 96 18 38239 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42491x2_4 : Sum (page 42491) 64 50 15974 := join (a:=64) (n:=32) (m:=18) (z:=(-22265)) (w:=38239) p42491x2_3 p42491x3_4
private theorem p42491x0_4 : Sum (page 42491) 0 114 20125 := join (a:=0) (n:=64) (m:=50) (z:=4151) (w:=15974) p42491x0_2 p42491x2_4
private theorem r42491 : Mixed 42491 42492 := rect_one (certify (K:=201) (blocks:=114) (s:=(-24)) (t:=20125) (by decide +kernel) s42491x0_2 p42491x0_4 (by decide +kernel))
private theorem g42491 : Mixed 42492 42499 := from_sparse (skip_interval (n:=7) (w:=0x80e53018081604) (by decide +kernel))
private theorem s42499x0_1 : Sum (candidate 42499) 1 192 (-839) := checked (by decide +kernel)
private theorem s42499x1_2 : Sum (candidate 42499) 193 9 853 := checked (by decide +kernel)
private theorem s42499x0_2 : Sum (candidate 42499) 1 201 14 := join (a:=1) (n:=192) (m:=9) (z:=(-839)) (w:=853) s42499x0_1 s42499x1_2
private theorem p42499x0_1 : Sum (page 42499) 0 32 21702 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42499x1_2 : Sum (page 42499) 32 32 (-17555) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42499x0_2 : Sum (page 42499) 0 64 4147 := join (a:=0) (n:=32) (m:=32) (z:=21702) (w:=(-17555)) p42499x0_1 p42499x1_2
private theorem p42499x2_3 : Sum (page 42499) 64 32 (-22323) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42499x3_4 : Sum (page 42499) 96 18 38263 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42499x2_4 : Sum (page 42499) 64 50 15940 := join (a:=64) (n:=32) (m:=18) (z:=(-22323)) (w:=38263) p42499x2_3 p42499x3_4
private theorem p42499x0_4 : Sum (page 42499) 0 114 20087 := join (a:=0) (n:=64) (m:=50) (z:=4147) (w:=15940) p42499x0_2 p42499x2_4
private theorem r42499 : Mixed 42499 42500 := rect_one (certify (K:=201) (blocks:=114) (s:=14) (t:=20087) (by decide +kernel) s42499x0_2 p42499x0_4 (by decide +kernel))
private theorem g42499 : Mixed 42500 42509 := from_sparse (skip_interval (n:=9) (w:=0x4048080a08098080604) (by decide +kernel))
private theorem s42509x0_1 : Sum (candidate 42509) 1 192 (-804) := checked (by decide +kernel)
private theorem s42509x1_2 : Sum (candidate 42509) 193 9 860 := checked (by decide +kernel)
private theorem s42509x0_2 : Sum (candidate 42509) 1 201 56 := join (a:=1) (n:=192) (m:=9) (z:=(-804)) (w:=860) s42509x0_1 s42509x1_2
private theorem p42509x0_1 : Sum (page 42509) 0 32 21700 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42509x1_2 : Sum (page 42509) 32 32 (-17583) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42509x0_2 : Sum (page 42509) 0 64 4117 := join (a:=0) (n:=32) (m:=32) (z:=21700) (w:=(-17583)) p42509x0_1 p42509x1_2
private theorem p42509x2_3 : Sum (page 42509) 64 32 (-22357) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42509x3_4 : Sum (page 42509) 96 18 38285 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42509x2_4 : Sum (page 42509) 64 50 15928 := join (a:=64) (n:=32) (m:=18) (z:=(-22357)) (w:=38285) p42509x2_3 p42509x3_4
private theorem p42509x0_4 : Sum (page 42509) 0 114 20045 := join (a:=0) (n:=64) (m:=50) (z:=4117) (w:=15928) p42509x0_2 p42509x2_4
private theorem r42509 : Mixed 42509 42510 := rect_one (certify (K:=201) (blocks:=114) (s:=56) (t:=20045) (by decide +kernel) s42509x0_2 p42509x0_4 (by decide +kernel))
private theorem g42509 : Mixed 42510 42533 := from_sparse (skip_interval (n:=23) (w:=0x100602238802e02578101a02328200602088100a02018400e02) (by decide +kernel))
private theorem s42533x0_1 : Sum (candidate 42533) 1 192 (-892) := checked (by decide +kernel)
private theorem s42533x1_2 : Sum (candidate 42533) 193 9 852 := checked (by decide +kernel)
private theorem s42533x0_2 : Sum (candidate 42533) 1 201 (-40) := join (a:=1) (n:=192) (m:=9) (z:=(-892)) (w:=852) s42533x0_1 s42533x1_2
private theorem p42533x0_1 : Sum (page 42533) 0 32 21663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42533x1_2 : Sum (page 42533) 32 32 (-17465) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42533x0_2 : Sum (page 42533) 0 64 4198 := join (a:=0) (n:=32) (m:=32) (z:=21663) (w:=(-17465)) p42533x0_1 p42533x1_2
private theorem p42533x2_3 : Sum (page 42533) 64 32 (-22316) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42533x3_4 : Sum (page 42533) 96 18 38259 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42533x2_4 : Sum (page 42533) 64 50 15943 := join (a:=64) (n:=32) (m:=18) (z:=(-22316)) (w:=38259) p42533x2_3 p42533x3_4
private theorem p42533x0_4 : Sum (page 42533) 0 114 20141 := join (a:=0) (n:=64) (m:=50) (z:=4198) (w:=15943) p42533x0_2 p42533x2_4
private theorem r42533 : Mixed 42533 42534 := rect_one (certify (K:=201) (blocks:=114) (s:=(-40)) (t:=20141) (by decide +kernel) s42533x0_2 p42533x0_4 (by decide +kernel))
private theorem g42533 : Mixed 42534 42557 := from_sparse (skip_interval (n:=23) (w:=0x100602038202202018113a02028401202098100e02018200a02) (by decide +kernel))
private theorem s42557x0_1 : Sum (candidate 42557) 1 192 (-1001) := checked (by decide +kernel)
private theorem s42557x1_2 : Sum (candidate 42557) 193 9 838 := checked (by decide +kernel)
private theorem s42557x0_2 : Sum (candidate 42557) 1 201 (-163) := join (a:=1) (n:=192) (m:=9) (z:=(-1001)) (w:=838) s42557x0_1 s42557x1_2
private theorem p42557x0_1 : Sum (page 42557) 0 32 21628 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42557x1_2 : Sum (page 42557) 32 32 (-17308) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42557x0_2 : Sum (page 42557) 0 64 4320 := join (a:=0) (n:=32) (m:=32) (z:=21628) (w:=(-17308)) p42557x0_1 p42557x1_2
private theorem p42557x2_3 : Sum (page 42557) 64 32 (-22327) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42557x3_4 : Sum (page 42557) 96 18 38271 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42557x2_4 : Sum (page 42557) 64 50 15944 := join (a:=64) (n:=32) (m:=18) (z:=(-22327)) (w:=38271) p42557x2_3 p42557x3_4
private theorem p42557x0_4 : Sum (page 42557) 0 114 20264 := join (a:=0) (n:=64) (m:=50) (z:=4320) (w:=15944) p42557x0_2 p42557x2_4
private theorem r42557 : Mixed 42557 42558 := rect_one (certify (K:=201) (blocks:=114) (s:=(-163)) (t:=20264) (by decide +kernel) s42557x0_2 p42557x0_4 (by decide +kernel))
private theorem g42557 : Mixed 42558 42569 := from_sparse (skip_interval (n:=11) (w:=0x200602028103e02049001602) (by decide +kernel))
private theorem s42569x0_1 : Sum (candidate 42569) 1 192 (-1026) := checked (by decide +kernel)
private theorem s42569x1_2 : Sum (candidate 42569) 193 9 834 := checked (by decide +kernel)
private theorem s42569x0_2 : Sum (candidate 42569) 1 201 (-192) := join (a:=1) (n:=192) (m:=9) (z:=(-1026)) (w:=834) s42569x0_1 s42569x1_2
private theorem p42569x0_1 : Sum (page 42569) 0 32 21635 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42569x1_2 : Sum (page 42569) 32 32 (-17388) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42569x0_2 : Sum (page 42569) 0 64 4247 := join (a:=0) (n:=32) (m:=32) (z:=21635) (w:=(-17388)) p42569x0_1 p42569x1_2
private theorem p42569x2_3 : Sum (page 42569) 64 32 (-22239) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42569x3_4 : Sum (page 42569) 96 18 38285 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42569x2_4 : Sum (page 42569) 64 50 16046 := join (a:=64) (n:=32) (m:=18) (z:=(-22239)) (w:=38285) p42569x2_3 p42569x3_4
private theorem p42569x0_4 : Sum (page 42569) 0 114 20293 := join (a:=0) (n:=64) (m:=50) (z:=4247) (w:=16046) p42569x0_2 p42569x2_4
private theorem r42569 : Mixed 42569 42570 := rect_one (certify (K:=201) (blocks:=114) (s:=(-192)) (t:=20293) (by decide +kernel) s42569x0_2 p42569x0_4 (by decide +kernel))
private theorem g42569 : Mixed 42570 42571 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s42571x0_1 : Sum (candidate 42571) 1 192 (-1016) := checked (by decide +kernel)
private theorem s42571x1_2 : Sum (candidate 42571) 193 9 838 := checked (by decide +kernel)
private theorem s42571x0_2 : Sum (candidate 42571) 1 201 (-178) := join (a:=1) (n:=192) (m:=9) (z:=(-1016)) (w:=838) s42571x0_1 s42571x1_2
private theorem p42571x0_1 : Sum (page 42571) 0 32 21642 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42571x1_2 : Sum (page 42571) 32 32 (-17420) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42571x0_2 : Sum (page 42571) 0 64 4222 := join (a:=0) (n:=32) (m:=32) (z:=21642) (w:=(-17420)) p42571x0_1 p42571x1_2
private theorem p42571x2_3 : Sum (page 42571) 64 32 (-22226) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42571x3_4 : Sum (page 42571) 96 18 38283 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42571x2_4 : Sum (page 42571) 64 50 16057 := join (a:=64) (n:=32) (m:=18) (z:=(-22226)) (w:=38283) p42571x2_3 p42571x3_4
private theorem p42571x0_4 : Sum (page 42571) 0 114 20279 := join (a:=0) (n:=64) (m:=50) (z:=4222) (w:=16057) p42571x0_2 p42571x2_4
private theorem r42571 : Mixed 42571 42572 := rect_one (certify (K:=201) (blocks:=114) (s:=(-178)) (t:=20279) (by decide +kernel) s42571x0_2 p42571x0_4 (by decide +kernel))
private theorem g42571 : Mixed 42572 42577 := from_sparse (skip_interval (n:=5) (w:=0x100c8080604) (by decide +kernel))
private theorem s42577x0_1 : Sum (candidate 42577) 1 192 (-1011) := checked (by decide +kernel)
private theorem s42577x1_2 : Sum (candidate 42577) 193 9 845 := checked (by decide +kernel)
private theorem s42577x0_2 : Sum (candidate 42577) 1 201 (-166) := join (a:=1) (n:=192) (m:=9) (z:=(-1011)) (w:=845) s42577x0_1 s42577x1_2
private theorem p42577x0_1 : Sum (page 42577) 0 32 21629 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42577x1_2 : Sum (page 42577) 32 32 (-17441) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42577x0_2 : Sum (page 42577) 0 64 4188 := join (a:=0) (n:=32) (m:=32) (z:=21629) (w:=(-17441)) p42577x0_1 p42577x1_2
private theorem p42577x2_3 : Sum (page 42577) 64 32 (-22181) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42577x3_4 : Sum (page 42577) 96 18 38260 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42577x2_4 : Sum (page 42577) 64 50 16079 := join (a:=64) (n:=32) (m:=18) (z:=(-22181)) (w:=38260) p42577x2_3 p42577x3_4
private theorem p42577x0_4 : Sum (page 42577) 0 114 20267 := join (a:=0) (n:=64) (m:=50) (z:=4188) (w:=16079) p42577x0_2 p42577x2_4
private theorem r42577 : Mixed 42577 42578 := rect_one (certify (K:=201) (blocks:=114) (s:=(-166)) (t:=20267) (by decide +kernel) s42577x0_2 p42577x0_4 (by decide +kernel))
private theorem g42577 : Mixed 42578 42589 := from_sparse (skip_interval (n:=11) (w:=0x104a0201820c202188103602) (by decide +kernel))
private theorem s42589x0_1 : Sum (candidate 42589) 1 192 (-1019) := checked (by decide +kernel)
private theorem s42589x1_2 : Sum (candidate 42589) 193 9 854 := checked (by decide +kernel)
private theorem s42589x0_2 : Sum (candidate 42589) 1 201 (-165) := join (a:=1) (n:=192) (m:=9) (z:=(-1019)) (w:=854) s42589x0_1 s42589x1_2
private theorem p42589x0_1 : Sum (page 42589) 0 32 21542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42589x1_2 : Sum (page 42589) 32 32 (-17398) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42589x0_2 : Sum (page 42589) 0 64 4144 := join (a:=0) (n:=32) (m:=32) (z:=21542) (w:=(-17398)) p42589x0_1 p42589x1_2
private theorem p42589x2_3 : Sum (page 42589) 64 32 (-22112) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42589x3_4 : Sum (page 42589) 96 18 38234 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42589x2_4 : Sum (page 42589) 64 50 16122 := join (a:=64) (n:=32) (m:=18) (z:=(-22112)) (w:=38234) p42589x2_3 p42589x3_4
private theorem p42589x0_4 : Sum (page 42589) 0 114 20266 := join (a:=0) (n:=64) (m:=50) (z:=4144) (w:=16122) p42589x0_2 p42589x2_4
private theorem r42589 : Mixed 42589 42590 := rect_one (certify (K:=201) (blocks:=114) (s:=(-165)) (t:=20266) (by decide +kernel) s42589x0_2 p42589x0_4 (by decide +kernel))
private theorem g42589 : Mixed 42590 42611 := from_sparse (skip_interval (n:=21) (w:=0x2018411202028100602068205202048100a025f8800602) (by decide +kernel))
private theorem s42611x0_1 : Sum (candidate 42611) 1 192 (-1011) := checked (by decide +kernel)
private theorem s42611x1_2 : Sum (candidate 42611) 193 9 883 := checked (by decide +kernel)
private theorem s42611x0_2 : Sum (candidate 42611) 1 201 (-128) := join (a:=1) (n:=192) (m:=9) (z:=(-1011)) (w:=883) s42611x0_1 s42611x1_2
private theorem p42611x0_1 : Sum (page 42611) 0 32 21608 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42611x1_2 : Sum (page 42611) 32 32 (-17423) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42611x0_2 : Sum (page 42611) 0 64 4185 := join (a:=0) (n:=32) (m:=32) (z:=21608) (w:=(-17423)) p42611x0_1 p42611x1_2
private theorem p42611x2_3 : Sum (page 42611) 64 32 (-22123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42611x3_4 : Sum (page 42611) 96 18 38167 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42611x2_4 : Sum (page 42611) 64 50 16044 := join (a:=64) (n:=32) (m:=18) (z:=(-22123)) (w:=38167) p42611x2_3 p42611x3_4
private theorem p42611x0_4 : Sum (page 42611) 0 114 20229 := join (a:=0) (n:=64) (m:=50) (z:=4185) (w:=16044) p42611x0_2 p42611x2_4
private theorem r42611 : Mixed 42611 42612 := rect_one (certify (K:=201) (blocks:=114) (s:=(-128)) (t:=20229) (by decide +kernel) s42611x0_2 p42611x0_4 (by decide +kernel))
private theorem g42611 : Mixed 42612 42641 := from_sparse (skip_interval (n:=29) (w:=0x10018080e040280836082c8085e0401808fa80038080604088082608048085604) (by decide +kernel))
private theorem s42641x0_1 : Sum (candidate 42641) 1 192 (-883) := checked (by decide +kernel)
private theorem s42641x1_2 : Sum (candidate 42641) 193 8 784 := checked (by decide +kernel)
private theorem s42641x0_2 : Sum (candidate 42641) 1 200 (-99) := join (a:=1) (n:=192) (m:=8) (z:=(-883)) (w:=784) s42641x0_1 s42641x1_2
private theorem p42641x0_1 : Sum (page 42641) 0 32 21529 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42641x1_2 : Sum (page 42641) 32 32 (-17372) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42641x0_2 : Sum (page 42641) 0 64 4157 := join (a:=0) (n:=32) (m:=32) (z:=21529) (w:=(-17372)) p42641x0_1 p42641x1_2
private theorem p42641x2_3 : Sum (page 42641) 64 32 (-22204) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42641x3_4 : Sum (page 42641) 96 18 38147 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42641x2_4 : Sum (page 42641) 64 50 15943 := join (a:=64) (n:=32) (m:=18) (z:=(-22204)) (w:=38147) p42641x2_3 p42641x3_4
private theorem p42641x0_4 : Sum (page 42641) 0 114 20100 := join (a:=0) (n:=64) (m:=50) (z:=4157) (w:=15943) p42641x0_2 p42641x2_4
private theorem r42641 : Mixed 42641 42642 := rect_one (certify (K:=200) (blocks:=114) (s:=(-99)) (t:=20100) (by decide +kernel) s42641x0_2 p42641x0_4 (by decide +kernel))
private theorem g42641 : Mixed 42642 42643 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s42643x0_1 : Sum (candidate 42643) 1 192 (-844) := checked (by decide +kernel)
private theorem s42643x1_2 : Sum (candidate 42643) 193 8 779 := checked (by decide +kernel)
private theorem s42643x0_2 : Sum (candidate 42643) 1 200 (-65) := join (a:=1) (n:=192) (m:=8) (z:=(-844)) (w:=779) s42643x0_1 s42643x1_2
private theorem p42643x0_1 : Sum (page 42643) 0 32 21523 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42643x1_2 : Sum (page 42643) 32 32 (-17380) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42643x0_2 : Sum (page 42643) 0 64 4143 := join (a:=0) (n:=32) (m:=32) (z:=21523) (w:=(-17380)) p42643x0_1 p42643x1_2
private theorem p42643x2_3 : Sum (page 42643) 64 32 (-22218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42643x3_4 : Sum (page 42643) 96 18 38141 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42643x2_4 : Sum (page 42643) 64 50 15923 := join (a:=64) (n:=32) (m:=18) (z:=(-22218)) (w:=38141) p42643x2_3 p42643x3_4
private theorem p42643x0_4 : Sum (page 42643) 0 114 20066 := join (a:=0) (n:=64) (m:=50) (z:=4143) (w:=15923) p42643x0_2 p42643x2_4
private theorem r42643 : Mixed 42643 42644 := rect_one (certify (K:=200) (blocks:=114) (s:=(-65)) (t:=20066) (by decide +kernel) s42643x0_2 p42643x0_4 (by decide +kernel))
private theorem g42643 : Mixed 42644 42649 := from_sparse (skip_interval (n:=5) (w:=0x8058080604) (by decide +kernel))
private theorem s42649x0_1 : Sum (candidate 42649) 1 192 (-906) := checked (by decide +kernel)
private theorem s42649x1_2 : Sum (candidate 42649) 193 8 797 := checked (by decide +kernel)
private theorem s42649x0_2 : Sum (candidate 42649) 1 200 (-109) := join (a:=1) (n:=192) (m:=8) (z:=(-906)) (w:=797) s42649x0_1 s42649x1_2
private theorem p42649x0_1 : Sum (page 42649) 0 32 21636 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42649x1_2 : Sum (page 42649) 32 32 (-17405) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42649x0_2 : Sum (page 42649) 0 64 4231 := join (a:=0) (n:=32) (m:=32) (z:=21636) (w:=(-17405)) p42649x0_1 p42649x1_2
private theorem p42649x2_3 : Sum (page 42649) 64 32 (-22231) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42649x3_4 : Sum (page 42649) 96 18 38110 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42649x2_4 : Sum (page 42649) 64 50 15879 := join (a:=64) (n:=32) (m:=18) (z:=(-22231)) (w:=38110) p42649x2_3 p42649x3_4
private theorem p42649x0_4 : Sum (page 42649) 0 114 20110 := join (a:=0) (n:=64) (m:=50) (z:=4231) (w:=15879) p42649x0_2 p42649x2_4
private theorem r42649 : Mixed 42649 42650 := rect_one (certify (K:=200) (blocks:=114) (s:=(-109)) (t:=20110) (by decide +kernel) s42649x0_2 p42649x0_4 (by decide +kernel))
private theorem g42649 : Mixed 42650 42667 := from_sparse (skip_interval (n:=17) (w:=0x2028200602128103a02018800a02068101202) (by decide +kernel))
private theorem s42667x0_1 : Sum (candidate 42667) 1 192 (-814) := checked (by decide +kernel)
private theorem s42667x1_2 : Sum (candidate 42667) 193 8 780 := checked (by decide +kernel)
private theorem s42667x0_2 : Sum (candidate 42667) 1 200 (-34) := join (a:=1) (n:=192) (m:=8) (z:=(-814)) (w:=780) s42667x0_1 s42667x1_2
private theorem p42667x0_1 : Sum (page 42667) 0 32 21520 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42667x1_2 : Sum (page 42667) 32 32 (-17338) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42667x0_2 : Sum (page 42667) 0 64 4182 := join (a:=0) (n:=32) (m:=32) (z:=21520) (w:=(-17338)) p42667x0_1 p42667x1_2
private theorem p42667x2_3 : Sum (page 42667) 64 32 (-22243) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42667x3_4 : Sum (page 42667) 96 18 38096 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42667x2_4 : Sum (page 42667) 64 50 15853 := join (a:=64) (n:=32) (m:=18) (z:=(-22243)) (w:=38096) p42667x2_3 p42667x3_4
private theorem p42667x0_4 : Sum (page 42667) 0 114 20035 := join (a:=0) (n:=64) (m:=50) (z:=4182) (w:=15853) p42667x0_2 p42667x2_4
private theorem r42667 : Mixed 42667 42668 := rect_one (certify (K:=200) (blocks:=114) (s:=(-34)) (t:=20035) (by decide +kernel) s42667x0_2 p42667x0_4 (by decide +kernel))
private theorem g42667 : Mixed 42668 42677 := from_sparse (skip_interval (n:=9) (w:=0x4018091610238081204) (by decide +kernel))
private theorem s42677x0_1 : Sum (candidate 42677) 1 192 (-820) := checked (by decide +kernel)
private theorem s42677x1_2 : Sum (candidate 42677) 193 8 781 := checked (by decide +kernel)
private theorem s42677x0_2 : Sum (candidate 42677) 1 200 (-39) := join (a:=1) (n:=192) (m:=8) (z:=(-820)) (w:=781) s42677x0_1 s42677x1_2
private theorem p42677x0_1 : Sum (page 42677) 0 32 21568 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42677x1_2 : Sum (page 42677) 32 32 (-17332) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42677x0_2 : Sum (page 42677) 0 64 4236 := join (a:=0) (n:=32) (m:=32) (z:=21568) (w:=(-17332)) p42677x0_1 p42677x1_2
private theorem p42677x2_3 : Sum (page 42677) 64 32 (-22296) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42677x3_4 : Sum (page 42677) 96 18 38100 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42677x2_4 : Sum (page 42677) 64 50 15804 := join (a:=64) (n:=32) (m:=18) (z:=(-22296)) (w:=38100) p42677x2_3 p42677x3_4
private theorem p42677x0_4 : Sum (page 42677) 0 114 20040 := join (a:=0) (n:=64) (m:=50) (z:=4236) (w:=15804) p42677x0_2 p42677x2_4
private theorem r42677 : Mixed 42677 42678 := rect_one (certify (K:=200) (blocks:=114) (s:=(-39)) (t:=20040) (by decide +kernel) s42677x0_2 p42677x0_4 (by decide +kernel))
private theorem g42677 : Mixed 42678 42683 := from_sparse (skip_interval (n:=5) (w:=0x2018206202) (by decide +kernel))
private theorem s42683x0_1 : Sum (candidate 42683) 1 192 (-788) := checked (by decide +kernel)
private theorem s42683x1_2 : Sum (candidate 42683) 193 8 770 := checked (by decide +kernel)
private theorem s42683x0_2 : Sum (candidate 42683) 1 200 (-18) := join (a:=1) (n:=192) (m:=8) (z:=(-788)) (w:=770) s42683x0_1 s42683x1_2
private theorem p42683x0_1 : Sum (page 42683) 0 32 21600 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42683x1_2 : Sum (page 42683) 32 32 (-17359) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42683x0_2 : Sum (page 42683) 0 64 4241 := join (a:=0) (n:=32) (m:=32) (z:=21600) (w:=(-17359)) p42683x0_1 p42683x1_2
private theorem p42683x2_3 : Sum (page 42683) 64 32 (-22300) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42683x3_4 : Sum (page 42683) 96 18 38078 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42683x2_4 : Sum (page 42683) 64 50 15778 := join (a:=64) (n:=32) (m:=18) (z:=(-22300)) (w:=38078) p42683x2_3 p42683x3_4
private theorem p42683x0_4 : Sum (page 42683) 0 114 20019 := join (a:=0) (n:=64) (m:=50) (z:=4241) (w:=15778) p42683x0_2 p42683x2_4
private theorem r42683 : Mixed 42683 42684 := rect_one (certify (K:=200) (blocks:=114) (s:=(-18)) (t:=20019) (by decide +kernel) s42683x0_2 p42683x0_4 (by decide +kernel))
private theorem g42683 : Mixed 42684 42689 := from_sparse (skip_interval (n:=5) (w:=0x40288080a04) (by decide +kernel))
private theorem s42689x0_1 : Sum (candidate 42689) 1 192 (-810) := checked (by decide +kernel)
private theorem s42689x1_2 : Sum (candidate 42689) 193 8 777 := checked (by decide +kernel)
private theorem s42689x0_2 : Sum (candidate 42689) 1 200 (-33) := join (a:=1) (n:=192) (m:=8) (z:=(-810)) (w:=777) s42689x0_1 s42689x1_2
private theorem p42689x0_1 : Sum (page 42689) 0 32 21594 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42689x1_2 : Sum (page 42689) 32 32 (-17404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42689x0_2 : Sum (page 42689) 0 64 4190 := join (a:=0) (n:=32) (m:=32) (z:=21594) (w:=(-17404)) p42689x0_1 p42689x1_2
private theorem p42689x2_3 : Sum (page 42689) 64 32 (-22236) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42689x3_4 : Sum (page 42689) 96 18 38080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42689x2_4 : Sum (page 42689) 64 50 15844 := join (a:=64) (n:=32) (m:=18) (z:=(-22236)) (w:=38080) p42689x2_3 p42689x3_4
private theorem p42689x0_4 : Sum (page 42689) 0 114 20034 := join (a:=0) (n:=64) (m:=50) (z:=4190) (w:=15844) p42689x0_2 p42689x2_4
private theorem r42689 : Mixed 42689 42690 := rect_one (certify (K:=200) (blocks:=114) (s:=(-33)) (t:=20034) (by decide +kernel) s42689x0_2 p42689x0_4 (by decide +kernel))
private theorem g42689 : Mixed 42690 42697 := from_sparse (skip_interval (n:=7) (w:=0x200a02018101602) (by decide +kernel))
private theorem s42697x0_1 : Sum (candidate 42697) 1 192 (-860) := checked (by decide +kernel)
private theorem s42697x1_2 : Sum (candidate 42697) 193 8 788 := checked (by decide +kernel)
private theorem s42697x0_2 : Sum (candidate 42697) 1 200 (-72) := join (a:=1) (n:=192) (m:=8) (z:=(-860)) (w:=788) s42697x0_1 s42697x1_2
private theorem p42697x0_1 : Sum (page 42697) 0 32 21555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42697x1_2 : Sum (page 42697) 32 32 (-17350) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42697x0_2 : Sum (page 42697) 0 64 4205 := join (a:=0) (n:=32) (m:=32) (z:=21555) (w:=(-17350)) p42697x0_1 p42697x1_2
private theorem p42697x2_3 : Sum (page 42697) 64 32 (-22214) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42697x3_4 : Sum (page 42697) 96 18 38082 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42697x2_4 : Sum (page 42697) 64 50 15868 := join (a:=64) (n:=32) (m:=18) (z:=(-22214)) (w:=38082) p42697x2_3 p42697x3_4
private theorem p42697x0_4 : Sum (page 42697) 0 114 20073 := join (a:=0) (n:=64) (m:=50) (z:=4205) (w:=15868) p42697x0_2 p42697x2_4
private theorem r42697 : Mixed 42697 42698 := rect_one (certify (K:=200) (blocks:=114) (s:=(-72)) (t:=20073) (by decide +kernel) s42697x0_2 p42697x0_4 (by decide +kernel))
private theorem g42697 : Mixed 42698 42701 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s42701x0_1 : Sum (candidate 42701) 1 192 (-838) := checked (by decide +kernel)
private theorem s42701x1_2 : Sum (candidate 42701) 193 8 788 := checked (by decide +kernel)
private theorem s42701x0_2 : Sum (candidate 42701) 1 200 (-50) := join (a:=1) (n:=192) (m:=8) (z:=(-838)) (w:=788) s42701x0_1 s42701x1_2
private theorem p42701x0_1 : Sum (page 42701) 0 32 21493 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42701x1_2 : Sum (page 42701) 32 32 (-17325) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42701x0_2 : Sum (page 42701) 0 64 4168 := join (a:=0) (n:=32) (m:=32) (z:=21493) (w:=(-17325)) p42701x0_1 p42701x1_2
private theorem p42701x2_3 : Sum (page 42701) 64 32 (-22212) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42701x3_4 : Sum (page 42701) 96 18 38095 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42701x2_4 : Sum (page 42701) 64 50 15883 := join (a:=64) (n:=32) (m:=18) (z:=(-22212)) (w:=38095) p42701x2_3 p42701x3_4
private theorem p42701x0_4 : Sum (page 42701) 0 114 20051 := join (a:=0) (n:=64) (m:=50) (z:=4168) (w:=15883) p42701x0_2 p42701x2_4
private theorem r42701 : Mixed 42701 42702 := rect_one (certify (K:=200) (blocks:=114) (s:=(-50)) (t:=20051) (by decide +kernel) s42701x0_2 p42701x0_4 (by decide +kernel))
private theorem g42701 : Mixed 42702 42703 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s42703x0_1 : Sum (candidate 42703) 1 192 (-844) := checked (by decide +kernel)
private theorem s42703x1_2 : Sum (candidate 42703) 193 8 787 := checked (by decide +kernel)
private theorem s42703x0_2 : Sum (candidate 42703) 1 200 (-57) := join (a:=1) (n:=192) (m:=8) (z:=(-844)) (w:=787) s42703x0_1 s42703x1_2
private theorem p42703x0_1 : Sum (page 42703) 0 32 21505 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42703x1_2 : Sum (page 42703) 32 32 (-17331) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42703x0_2 : Sum (page 42703) 0 64 4174 := join (a:=0) (n:=32) (m:=32) (z:=21505) (w:=(-17331)) p42703x0_1 p42703x1_2
private theorem p42703x2_3 : Sum (page 42703) 64 32 (-22213) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42703x3_4 : Sum (page 42703) 96 18 38097 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42703x2_4 : Sum (page 42703) 64 50 15884 := join (a:=64) (n:=32) (m:=18) (z:=(-22213)) (w:=38097) p42703x2_3 p42703x3_4
private theorem p42703x0_4 : Sum (page 42703) 0 114 20058 := join (a:=0) (n:=64) (m:=50) (z:=4174) (w:=15884) p42703x0_2 p42703x2_4
private theorem r42703 : Mixed 42703 42704 := rect_one (certify (K:=200) (blocks:=114) (s:=(-57)) (t:=20058) (by decide +kernel) s42703x0_2 p42703x0_4 (by decide +kernel))
private theorem g42703 : Mixed 42704 42709 := from_sparse (skip_interval (n:=5) (w:=0x4038081210) (by decide +kernel))
private theorem s42709x0_1 : Sum (candidate 42709) 1 192 (-841) := checked (by decide +kernel)
private theorem s42709x1_2 : Sum (candidate 42709) 193 8 786 := checked (by decide +kernel)
private theorem s42709x0_2 : Sum (candidate 42709) 1 200 (-55) := join (a:=1) (n:=192) (m:=8) (z:=(-841)) (w:=786) s42709x0_1 s42709x1_2
private theorem p42709x0_1 : Sum (page 42709) 0 32 21555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42709x1_2 : Sum (page 42709) 32 32 (-17358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42709x0_2 : Sum (page 42709) 0 64 4197 := join (a:=0) (n:=32) (m:=32) (z:=21555) (w:=(-17358)) p42709x0_1 p42709x1_2
private theorem p42709x2_3 : Sum (page 42709) 64 32 (-22241) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42709x3_4 : Sum (page 42709) 96 18 38100 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42709x2_4 : Sum (page 42709) 64 50 15859 := join (a:=64) (n:=32) (m:=18) (z:=(-22241)) (w:=38100) p42709x2_3 p42709x3_4
private theorem p42709x0_4 : Sum (page 42709) 0 114 20056 := join (a:=0) (n:=64) (m:=50) (z:=4197) (w:=15859) p42709x0_2 p42709x2_4
private theorem r42709 : Mixed 42709 42710 := rect_one (certify (K:=200) (blocks:=114) (s:=(-55)) (t:=20056) (by decide +kernel) s42709x0_2 p42709x0_4 (by decide +kernel))
private theorem g42709 : Mixed 42710 42719 := from_sparse (skip_interval (n:=9) (w:=0x2018100a023c8200602) (by decide +kernel))
private theorem s42719x0_1 : Sum (candidate 42719) 1 192 (-925) := checked (by decide +kernel)
private theorem s42719x1_2 : Sum (candidate 42719) 193 8 787 := checked (by decide +kernel)
private theorem s42719x0_2 : Sum (candidate 42719) 1 200 (-138) := join (a:=1) (n:=192) (m:=8) (z:=(-925)) (w:=787) s42719x0_1 s42719x1_2
private theorem p42719x0_1 : Sum (page 42719) 0 32 21604 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42719x1_2 : Sum (page 42719) 32 32 (-17385) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42719x0_2 : Sum (page 42719) 0 64 4219 := join (a:=0) (n:=32) (m:=32) (z:=21604) (w:=(-17385)) p42719x0_1 p42719x1_2
private theorem p42719x2_3 : Sum (page 42719) 64 32 (-22170) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42719x3_4 : Sum (page 42719) 96 18 38090 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42719x2_4 : Sum (page 42719) 64 50 15920 := join (a:=64) (n:=32) (m:=18) (z:=(-22170)) (w:=38090) p42719x2_3 p42719x3_4
private theorem p42719x0_4 : Sum (page 42719) 0 114 20139 := join (a:=0) (n:=64) (m:=50) (z:=4219) (w:=15920) p42719x0_2 p42719x2_4
private theorem r42719 : Mixed 42719 42720 := rect_one (certify (K:=200) (blocks:=114) (s:=(-138)) (t:=20139) (by decide +kernel) s42719x0_2 p42719x0_4 (by decide +kernel))
private theorem g42719 : Mixed 42720 42727 := from_sparse (skip_interval (n:=7) (w:=0x83204048080e20) (by decide +kernel))
private theorem s42727x0_1 : Sum (candidate 42727) 1 192 (-951) := checked (by decide +kernel)
private theorem s42727x1_2 : Sum (candidate 42727) 193 8 797 := checked (by decide +kernel)
private theorem s42727x0_2 : Sum (candidate 42727) 1 200 (-154) := join (a:=1) (n:=192) (m:=8) (z:=(-951)) (w:=797) s42727x0_1 s42727x1_2
private theorem p42727x0_1 : Sum (page 42727) 0 32 21549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42727x1_2 : Sum (page 42727) 32 32 (-17370) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42727x0_2 : Sum (page 42727) 0 64 4179 := join (a:=0) (n:=32) (m:=32) (z:=21549) (w:=(-17370)) p42727x0_1 p42727x1_2
private theorem p42727x2_3 : Sum (page 42727) 64 32 (-22111) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42727x3_4 : Sum (page 42727) 96 18 38087 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42727x2_4 : Sum (page 42727) 64 50 15976 := join (a:=64) (n:=32) (m:=18) (z:=(-22111)) (w:=38087) p42727x2_3 p42727x3_4
private theorem p42727x0_4 : Sum (page 42727) 0 114 20155 := join (a:=0) (n:=64) (m:=50) (z:=4179) (w:=15976) p42727x0_2 p42727x2_4
private theorem r42727 : Mixed 42727 42728 := rect_one (certify (K:=200) (blocks:=114) (s:=(-154)) (t:=20155) (by decide +kernel) s42727x0_2 p42727x0_4 (by decide +kernel))
private theorem g42727 : Mixed 42728 42737 := from_sparse (skip_interval (n:=9) (w:=0x10018092e04068080608) (by decide +kernel))
private theorem s42737x0_1 : Sum (candidate 42737) 1 192 (-976) := checked (by decide +kernel)
private theorem s42737x1_2 : Sum (candidate 42737) 193 8 799 := checked (by decide +kernel)
private theorem s42737x0_2 : Sum (candidate 42737) 1 200 (-177) := join (a:=1) (n:=192) (m:=8) (z:=(-976)) (w:=799) s42737x0_1 s42737x1_2
private theorem p42737x0_1 : Sum (page 42737) 0 32 21529 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42737x1_2 : Sum (page 42737) 32 32 (-17426) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42737x0_2 : Sum (page 42737) 0 64 4103 := join (a:=0) (n:=32) (m:=32) (z:=21529) (w:=(-17426)) p42737x0_1 p42737x1_2
private theorem p42737x2_3 : Sum (page 42737) 64 32 (-22040) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42737x3_4 : Sum (page 42737) 96 18 38115 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42737x2_4 : Sum (page 42737) 64 50 16075 := join (a:=64) (n:=32) (m:=18) (z:=(-22040)) (w:=38115) p42737x2_3 p42737x3_4
private theorem p42737x0_4 : Sum (page 42737) 0 114 20178 := join (a:=0) (n:=64) (m:=50) (z:=4103) (w:=16075) p42737x0_2 p42737x2_4
private theorem r42737 : Mixed 42737 42738 := rect_one (certify (K:=200) (blocks:=114) (s:=(-177)) (t:=20178) (by decide +kernel) s42737x0_2 p42737x0_4 (by decide +kernel))
private theorem g42737 : Mixed 42738 42743 := from_sparse (skip_interval (n:=5) (w:=0x20d8109e02) (by decide +kernel))
private theorem s42743x0_1 : Sum (candidate 42743) 1 192 (-943) := checked (by decide +kernel)
private theorem s42743x1_2 : Sum (candidate 42743) 193 8 796 := checked (by decide +kernel)
private theorem s42743x0_2 : Sum (candidate 42743) 1 200 (-147) := join (a:=1) (n:=192) (m:=8) (z:=(-943)) (w:=796) s42743x0_1 s42743x1_2
private theorem p42743x0_1 : Sum (page 42743) 0 32 21470 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42743x1_2 : Sum (page 42743) 32 32 (-17377) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42743x0_2 : Sum (page 42743) 0 64 4093 := join (a:=0) (n:=32) (m:=32) (z:=21470) (w:=(-17377)) p42743x0_1 p42743x1_2
private theorem p42743x2_3 : Sum (page 42743) 64 32 (-22042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42743x3_4 : Sum (page 42743) 96 18 38097 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42743x2_4 : Sum (page 42743) 64 50 16055 := join (a:=64) (n:=32) (m:=18) (z:=(-22042)) (w:=38097) p42743x2_3 p42743x3_4
private theorem p42743x0_4 : Sum (page 42743) 0 114 20148 := join (a:=0) (n:=64) (m:=50) (z:=4093) (w:=16055) p42743x0_2 p42743x2_4
private theorem r42743 : Mixed 42743 42744 := rect_one (certify (K:=200) (blocks:=114) (s:=(-147)) (t:=20148) (by decide +kernel) s42743x0_2 p42743x0_4 (by decide +kernel))
private theorem g42743 : Mixed 42744 42751 := from_sparse (skip_interval (n:=7) (w:=0x80e04018080a08) (by decide +kernel))
private theorem s42751x0_1 : Sum (candidate 42751) 1 192 (-959) := checked (by decide +kernel)
private theorem s42751x1_2 : Sum (candidate 42751) 193 8 802 := checked (by decide +kernel)
private theorem s42751x0_2 : Sum (candidate 42751) 1 200 (-157) := join (a:=1) (n:=192) (m:=8) (z:=(-959)) (w:=802) s42751x0_1 s42751x1_2
private theorem p42751x0_1 : Sum (page 42751) 0 32 21527 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42751x1_2 : Sum (page 42751) 32 32 (-17424) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42751x0_2 : Sum (page 42751) 0 64 4103 := join (a:=0) (n:=32) (m:=32) (z:=21527) (w:=(-17424)) p42751x0_1 p42751x1_2
private theorem p42751x2_3 : Sum (page 42751) 64 32 (-22039) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42751x3_4 : Sum (page 42751) 96 18 38094 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42751x2_4 : Sum (page 42751) 64 50 16055 := join (a:=64) (n:=32) (m:=18) (z:=(-22039)) (w:=38094) p42751x2_3 p42751x3_4
private theorem p42751x0_4 : Sum (page 42751) 0 114 20158 := join (a:=0) (n:=64) (m:=50) (z:=4103) (w:=16055) p42751x0_2 p42751x2_4
private theorem r42751 : Mixed 42751 42752 := rect_one (certify (K:=200) (blocks:=114) (s:=(-157)) (t:=20158) (by decide +kernel) s42751x0_2 p42751x0_4 (by decide +kernel))
private theorem g42751 : Mixed 42752 42767 := from_sparse (skip_interval (n:=15) (w:=0x80604038087a080480816040280806a7) (by decide +kernel))
private theorem s42767x0_1 : Sum (candidate 42767) 1 192 (-940) := checked (by decide +kernel)
private theorem s42767x1_2 : Sum (candidate 42767) 193 8 796 := checked (by decide +kernel)
private theorem s42767x0_2 : Sum (candidate 42767) 1 200 (-144) := join (a:=1) (n:=192) (m:=8) (z:=(-940)) (w:=796) s42767x0_1 s42767x1_2
private theorem p42767x0_1 : Sum (page 42767) 0 32 21534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42767x1_2 : Sum (page 42767) 32 32 (-17358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42767x0_2 : Sum (page 42767) 0 64 4176 := join (a:=0) (n:=32) (m:=32) (z:=21534) (w:=(-17358)) p42767x0_1 p42767x1_2
private theorem p42767x2_3 : Sum (page 42767) 64 32 (-22122) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42767x3_4 : Sum (page 42767) 96 18 38091 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42767x2_4 : Sum (page 42767) 64 50 15969 := join (a:=64) (n:=32) (m:=18) (z:=(-22122)) (w:=38091) p42767x2_3 p42767x3_4
private theorem p42767x0_4 : Sum (page 42767) 0 114 20145 := join (a:=0) (n:=64) (m:=50) (z:=4176) (w:=15969) p42767x0_2 p42767x2_4
private theorem r42767 : Mixed 42767 42768 := rect_one (certify (K:=200) (blocks:=114) (s:=(-144)) (t:=20145) (by decide +kernel) s42767x0_2 p42767x0_4 (by decide +kernel))
private theorem g42767 : Mixed 42768 42773 := from_sparse (skip_interval (n:=5) (w:=0x4018082610) (by decide +kernel))
private theorem s42773x0_1 : Sum (candidate 42773) 1 192 (-1016) := checked (by decide +kernel)
private theorem s42773x1_2 : Sum (candidate 42773) 193 8 793 := checked (by decide +kernel)
private theorem s42773x0_2 : Sum (candidate 42773) 1 200 (-223) := join (a:=1) (n:=192) (m:=8) (z:=(-1016)) (w:=793) s42773x0_1 s42773x1_2
private theorem p42773x0_1 : Sum (page 42773) 0 32 21530 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42773x1_2 : Sum (page 42773) 32 32 (-17272) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42773x0_2 : Sum (page 42773) 0 64 4258 := join (a:=0) (n:=32) (m:=32) (z:=21530) (w:=(-17272)) p42773x0_1 p42773x1_2
private theorem p42773x2_3 : Sum (page 42773) 64 32 (-22125) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42773x3_4 : Sum (page 42773) 96 18 38091 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42773x2_4 : Sum (page 42773) 64 50 15966 := join (a:=64) (n:=32) (m:=18) (z:=(-22125)) (w:=38091) p42773x2_3 p42773x3_4
private theorem p42773x0_4 : Sum (page 42773) 0 114 20224 := join (a:=0) (n:=64) (m:=50) (z:=4258) (w:=15966) p42773x0_2 p42773x2_4
private theorem r42773 : Mixed 42773 42774 := rect_one (certify (K:=200) (blocks:=114) (s:=(-223)) (t:=20224) (by decide +kernel) s42773x0_2 p42773x0_4 (by decide +kernel))
private theorem g42773 : Mixed 42774 42787 := from_sparse (skip_interval (n:=13) (w:=0x2028800602598101602048203202) (by decide +kernel))
private theorem s42787x0_1 : Sum (candidate 42787) 1 192 (-975) := checked (by decide +kernel)
private theorem s42787x1_2 : Sum (candidate 42787) 193 8 785 := checked (by decide +kernel)
private theorem s42787x0_2 : Sum (candidate 42787) 1 200 (-190) := join (a:=1) (n:=192) (m:=8) (z:=(-975)) (w:=785) s42787x0_1 s42787x1_2
private theorem p42787x0_1 : Sum (page 42787) 0 32 21535 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42787x1_2 : Sum (page 42787) 32 32 (-17287) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42787x0_2 : Sum (page 42787) 0 64 4248 := join (a:=0) (n:=32) (m:=32) (z:=21535) (w:=(-17287)) p42787x0_1 p42787x1_2
private theorem p42787x2_3 : Sum (page 42787) 64 32 (-22121) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42787x3_4 : Sum (page 42787) 96 18 38064 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42787x2_4 : Sum (page 42787) 64 50 15943 := join (a:=64) (n:=32) (m:=18) (z:=(-22121)) (w:=38064) p42787x2_3 p42787x3_4
private theorem p42787x0_4 : Sum (page 42787) 0 114 20191 := join (a:=0) (n:=64) (m:=50) (z:=4248) (w:=15943) p42787x0_2 p42787x2_4
private theorem r42787 : Mixed 42787 42788 := rect_one (certify (K:=200) (blocks:=114) (s:=(-190)) (t:=20191) (by decide +kernel) s42787x0_2 p42787x0_4 (by decide +kernel))
private theorem g42787 : Mixed 42788 42793 := from_sparse (skip_interval (n:=5) (w:=0x8038080604) (by decide +kernel))
private theorem s42793x0_1 : Sum (candidate 42793) 1 192 (-910) := checked (by decide +kernel)
private theorem s42793x1_2 : Sum (candidate 42793) 193 8 800 := checked (by decide +kernel)
private theorem s42793x0_2 : Sum (candidate 42793) 1 200 (-110) := join (a:=1) (n:=192) (m:=8) (z:=(-910)) (w:=800) s42793x0_1 s42793x1_2
private theorem p42793x0_1 : Sum (page 42793) 0 32 21460 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42793x1_2 : Sum (page 42793) 32 32 (-17289) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42793x0_2 : Sum (page 42793) 0 64 4171 := join (a:=0) (n:=32) (m:=32) (z:=21460) (w:=(-17289)) p42793x0_1 p42793x1_2
private theorem p42793x2_3 : Sum (page 42793) 64 32 (-22097) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42793x3_4 : Sum (page 42793) 96 18 38037 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42793x2_4 : Sum (page 42793) 64 50 15940 := join (a:=64) (n:=32) (m:=18) (z:=(-22097)) (w:=38037) p42793x2_3 p42793x3_4
private theorem p42793x0_4 : Sum (page 42793) 0 114 20111 := join (a:=0) (n:=64) (m:=50) (z:=4171) (w:=15940) p42793x0_2 p42793x2_4
private theorem r42793 : Mixed 42793 42794 := rect_one (certify (K:=200) (blocks:=114) (s:=(-110)) (t:=20111) (by decide +kernel) s42793x0_2 p42793x0_4 (by decide +kernel))
private theorem g42793 : Mixed 42794 42797 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s42797x0_1 : Sum (candidate 42797) 1 192 (-866) := checked (by decide +kernel)
private theorem s42797x1_2 : Sum (candidate 42797) 193 8 789 := checked (by decide +kernel)
private theorem s42797x0_2 : Sum (candidate 42797) 1 200 (-77) := join (a:=1) (n:=192) (m:=8) (z:=(-866)) (w:=789) s42797x0_1 s42797x1_2
private theorem p42797x0_1 : Sum (page 42797) 0 32 21460 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42797x1_2 : Sum (page 42797) 32 32 (-17276) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42797x0_2 : Sum (page 42797) 0 64 4184 := join (a:=0) (n:=32) (m:=32) (z:=21460) (w:=(-17276)) p42797x0_1 p42797x1_2
private theorem p42797x2_3 : Sum (page 42797) 64 32 (-22138) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42797x3_4 : Sum (page 42797) 96 18 38032 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42797x2_4 : Sum (page 42797) 64 50 15894 := join (a:=64) (n:=32) (m:=18) (z:=(-22138)) (w:=38032) p42797x2_3 p42797x3_4
private theorem p42797x0_4 : Sum (page 42797) 0 114 20078 := join (a:=0) (n:=64) (m:=50) (z:=4184) (w:=15894) p42797x0_2 p42797x2_4
private theorem r42797 : Mixed 42797 42798 := rect_one (certify (K:=200) (blocks:=114) (s:=(-77)) (t:=20078) (by decide +kernel) s42797x0_2 p42797x0_4 (by decide +kernel))
private theorem g42797 : Mixed 42798 42821 := from_sparse (skip_interval (n:=23) (w:=0x100602179000a02048103e02068200602028102e0201840fe02) (by decide +kernel))
private theorem s42821x0_1 : Sum (candidate 42821) 1 192 (-895) := checked (by decide +kernel)
private theorem s42821x1_2 : Sum (candidate 42821) 193 8 822 := checked (by decide +kernel)
private theorem s42821x0_2 : Sum (candidate 42821) 1 200 (-73) := join (a:=1) (n:=192) (m:=8) (z:=(-895)) (w:=822) s42821x0_1 s42821x1_2
private theorem p42821x0_1 : Sum (page 42821) 0 32 21516 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42821x1_2 : Sum (page 42821) 32 32 (-17326) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42821x0_2 : Sum (page 42821) 0 64 4190 := join (a:=0) (n:=32) (m:=32) (z:=21516) (w:=(-17326)) p42821x0_1 p42821x1_2
private theorem p42821x2_3 : Sum (page 42821) 64 32 (-22125) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42821x3_4 : Sum (page 42821) 96 18 38009 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42821x2_4 : Sum (page 42821) 64 50 15884 := join (a:=64) (n:=32) (m:=18) (z:=(-22125)) (w:=38009) p42821x2_3 p42821x3_4
private theorem p42821x0_4 : Sum (page 42821) 0 114 20074 := join (a:=0) (n:=64) (m:=50) (z:=4190) (w:=15884) p42821x0_2 p42821x2_4
private theorem r42821 : Mixed 42821 42822 := rect_one (certify (K:=200) (blocks:=114) (s:=(-73)) (t:=20074) (by decide +kernel) s42821x0_2 p42821x0_4 (by decide +kernel))
private theorem g42821 : Mixed 42822 42829 := from_sparse (skip_interval (n:=7) (w:=0x10e202018201602) (by decide +kernel))
private theorem s42829x0_1 : Sum (candidate 42829) 1 192 (-841) := checked (by decide +kernel)
private theorem s42829x1_2 : Sum (candidate 42829) 193 8 823 := checked (by decide +kernel)
private theorem s42829x0_2 : Sum (candidate 42829) 1 200 (-18) := join (a:=1) (n:=192) (m:=8) (z:=(-841)) (w:=823) s42829x0_1 s42829x1_2
private theorem p42829x0_1 : Sum (page 42829) 0 32 21519 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42829x1_2 : Sum (page 42829) 32 32 (-17374) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42829x0_2 : Sum (page 42829) 0 64 4145 := join (a:=0) (n:=32) (m:=32) (z:=21519) (w:=(-17374)) p42829x0_1 p42829x1_2
private theorem p42829x2_3 : Sum (page 42829) 64 32 (-22117) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42829x3_4 : Sum (page 42829) 96 18 37991 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p42829x2_4 : Sum (page 42829) 64 50 15874 := join (a:=64) (n:=32) (m:=18) (z:=(-22117)) (w:=37991) p42829x2_3 p42829x3_4
private theorem p42829x0_4 : Sum (page 42829) 0 114 20019 := join (a:=0) (n:=64) (m:=50) (z:=4145) (w:=15874) p42829x0_2 p42829x2_4
private theorem r42829 : Mixed 42829 42830 := rect_one (certify (K:=200) (blocks:=114) (s:=(-18)) (t:=20019) (by decide +kernel) s42829x0_2 p42829x0_4 (by decide +kernel))
private theorem g42829 : Mixed 42830 42839 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02038401202) (by decide +kernel))
private theorem h0_1 : Mixed 42391 42392 := r42391
private theorem h1_2 : Mixed 42392 42397 := g42391
private theorem h2_3 : Mixed 42397 42398 := r42397
private theorem h1_3 : Mixed 42392 42398 := mixed_join (b:=42397) h1_2 h2_3
private theorem h0_3 : Mixed 42391 42398 := mixed_join (b:=42392) h0_1 h1_3
private theorem h3_4 : Mixed 42398 42403 := g42397
private theorem h4_5 : Mixed 42403 42404 := r42403
private theorem h5_6 : Mixed 42404 42407 := g42403
private theorem h4_6 : Mixed 42403 42407 := mixed_join (b:=42404) h4_5 h5_6
private theorem h3_6 : Mixed 42398 42407 := mixed_join (b:=42403) h3_4 h4_6
private theorem h0_6 : Mixed 42391 42407 := mixed_join (b:=42398) h0_3 h3_6
private theorem h6_7 : Mixed 42407 42408 := r42407
private theorem h7_8 : Mixed 42408 42409 := g42407
private theorem h8_9 : Mixed 42409 42410 := r42409
private theorem h7_9 : Mixed 42408 42410 := mixed_join (b:=42409) h7_8 h8_9
private theorem h6_9 : Mixed 42407 42410 := mixed_join (b:=42408) h6_7 h7_9
private theorem h9_10 : Mixed 42410 42433 := g42409
private theorem h10_11 : Mixed 42433 42434 := r42433
private theorem h11_12 : Mixed 42434 42437 := g42433
private theorem h10_12 : Mixed 42433 42437 := mixed_join (b:=42434) h10_11 h11_12
private theorem h9_12 : Mixed 42410 42437 := mixed_join (b:=42433) h9_10 h10_12
private theorem h6_12 : Mixed 42407 42437 := mixed_join (b:=42410) h6_9 h9_12
private theorem h0_12 : Mixed 42391 42437 := mixed_join (b:=42407) h0_6 h6_12
private theorem h12_13 : Mixed 42437 42438 := r42437
private theorem h13_14 : Mixed 42438 42443 := g42437
private theorem h14_15 : Mixed 42443 42444 := r42443
private theorem h13_15 : Mixed 42438 42444 := mixed_join (b:=42443) h13_14 h14_15
private theorem h12_15 : Mixed 42437 42444 := mixed_join (b:=42438) h12_13 h13_15
private theorem h15_16 : Mixed 42444 42451 := g42443
private theorem h16_17 : Mixed 42451 42452 := r42451
private theorem h17_18 : Mixed 42452 42457 := g42451
private theorem h16_18 : Mixed 42451 42457 := mixed_join (b:=42452) h16_17 h17_18
private theorem h15_18 : Mixed 42444 42457 := mixed_join (b:=42451) h15_16 h16_18
private theorem h12_18 : Mixed 42437 42457 := mixed_join (b:=42444) h12_15 h15_18
private theorem h18_19 : Mixed 42457 42458 := r42457
private theorem h19_20 : Mixed 42458 42461 := g42457
private theorem h20_21 : Mixed 42461 42462 := r42461
private theorem h19_21 : Mixed 42458 42462 := mixed_join (b:=42461) h19_20 h20_21
private theorem h18_21 : Mixed 42457 42462 := mixed_join (b:=42458) h18_19 h19_21
private theorem h21_22 : Mixed 42462 42463 := g42461
private theorem h22_23 : Mixed 42463 42464 := r42463
private theorem h23_24 : Mixed 42464 42467 := g42463
private theorem h22_24 : Mixed 42463 42467 := mixed_join (b:=42464) h22_23 h23_24
private theorem h21_24 : Mixed 42462 42467 := mixed_join (b:=42463) h21_22 h22_24
private theorem h18_24 : Mixed 42457 42467 := mixed_join (b:=42462) h18_21 h21_24
private theorem h12_24 : Mixed 42437 42467 := mixed_join (b:=42457) h12_18 h18_24
private theorem h0_24 : Mixed 42391 42467 := mixed_join (b:=42437) h0_12 h12_24
private theorem h24_25 : Mixed 42467 42468 := r42467
private theorem h25_26 : Mixed 42468 42473 := g42467
private theorem h26_27 : Mixed 42473 42474 := r42473
private theorem h25_27 : Mixed 42468 42474 := mixed_join (b:=42473) h25_26 h26_27
private theorem h24_27 : Mixed 42467 42474 := mixed_join (b:=42468) h24_25 h25_27
private theorem h27_28 : Mixed 42474 42487 := g42473
private theorem h28_29 : Mixed 42487 42488 := r42487
private theorem h29_30 : Mixed 42488 42491 := g42487
private theorem h28_30 : Mixed 42487 42491 := mixed_join (b:=42488) h28_29 h29_30
private theorem h27_30 : Mixed 42474 42491 := mixed_join (b:=42487) h27_28 h28_30
private theorem h24_30 : Mixed 42467 42491 := mixed_join (b:=42474) h24_27 h27_30
private theorem h30_31 : Mixed 42491 42492 := r42491
private theorem h31_32 : Mixed 42492 42499 := g42491
private theorem h32_33 : Mixed 42499 42500 := r42499
private theorem h31_33 : Mixed 42492 42500 := mixed_join (b:=42499) h31_32 h32_33
private theorem h30_33 : Mixed 42491 42500 := mixed_join (b:=42492) h30_31 h31_33
private theorem h33_34 : Mixed 42500 42509 := g42499
private theorem h34_35 : Mixed 42509 42510 := r42509
private theorem h35_36 : Mixed 42510 42533 := g42509
private theorem h34_36 : Mixed 42509 42533 := mixed_join (b:=42510) h34_35 h35_36
private theorem h33_36 : Mixed 42500 42533 := mixed_join (b:=42509) h33_34 h34_36
private theorem h30_36 : Mixed 42491 42533 := mixed_join (b:=42500) h30_33 h33_36
private theorem h24_36 : Mixed 42467 42533 := mixed_join (b:=42491) h24_30 h30_36
private theorem h36_37 : Mixed 42533 42534 := r42533
private theorem h37_38 : Mixed 42534 42557 := g42533
private theorem h38_39 : Mixed 42557 42558 := r42557
private theorem h37_39 : Mixed 42534 42558 := mixed_join (b:=42557) h37_38 h38_39
private theorem h36_39 : Mixed 42533 42558 := mixed_join (b:=42534) h36_37 h37_39
private theorem h39_40 : Mixed 42558 42569 := g42557
private theorem h40_41 : Mixed 42569 42570 := r42569
private theorem h41_42 : Mixed 42570 42571 := g42569
private theorem h40_42 : Mixed 42569 42571 := mixed_join (b:=42570) h40_41 h41_42
private theorem h39_42 : Mixed 42558 42571 := mixed_join (b:=42569) h39_40 h40_42
private theorem h36_42 : Mixed 42533 42571 := mixed_join (b:=42558) h36_39 h39_42
private theorem h42_43 : Mixed 42571 42572 := r42571
private theorem h43_44 : Mixed 42572 42577 := g42571
private theorem h44_45 : Mixed 42577 42578 := r42577
private theorem h43_45 : Mixed 42572 42578 := mixed_join (b:=42577) h43_44 h44_45
private theorem h42_45 : Mixed 42571 42578 := mixed_join (b:=42572) h42_43 h43_45
private theorem h45_46 : Mixed 42578 42589 := g42577
private theorem h46_47 : Mixed 42589 42590 := r42589
private theorem h47_48 : Mixed 42590 42611 := g42589
private theorem h46_48 : Mixed 42589 42611 := mixed_join (b:=42590) h46_47 h47_48
private theorem h45_48 : Mixed 42578 42611 := mixed_join (b:=42589) h45_46 h46_48
private theorem h42_48 : Mixed 42571 42611 := mixed_join (b:=42578) h42_45 h45_48
private theorem h36_48 : Mixed 42533 42611 := mixed_join (b:=42571) h36_42 h42_48
private theorem h24_48 : Mixed 42467 42611 := mixed_join (b:=42533) h24_36 h36_48
private theorem h0_48 : Mixed 42391 42611 := mixed_join (b:=42467) h0_24 h24_48
private theorem h48_49 : Mixed 42611 42612 := r42611
private theorem h49_50 : Mixed 42612 42641 := g42611
private theorem h50_51 : Mixed 42641 42642 := r42641
private theorem h49_51 : Mixed 42612 42642 := mixed_join (b:=42641) h49_50 h50_51
private theorem h48_51 : Mixed 42611 42642 := mixed_join (b:=42612) h48_49 h49_51
private theorem h51_52 : Mixed 42642 42643 := g42641
private theorem h52_53 : Mixed 42643 42644 := r42643
private theorem h53_54 : Mixed 42644 42649 := g42643
private theorem h52_54 : Mixed 42643 42649 := mixed_join (b:=42644) h52_53 h53_54
private theorem h51_54 : Mixed 42642 42649 := mixed_join (b:=42643) h51_52 h52_54
private theorem h48_54 : Mixed 42611 42649 := mixed_join (b:=42642) h48_51 h51_54
private theorem h54_55 : Mixed 42649 42650 := r42649
private theorem h55_56 : Mixed 42650 42667 := g42649
private theorem h56_57 : Mixed 42667 42668 := r42667
private theorem h55_57 : Mixed 42650 42668 := mixed_join (b:=42667) h55_56 h56_57
private theorem h54_57 : Mixed 42649 42668 := mixed_join (b:=42650) h54_55 h55_57
private theorem h57_58 : Mixed 42668 42677 := g42667
private theorem h58_59 : Mixed 42677 42678 := r42677
private theorem h59_60 : Mixed 42678 42683 := g42677
private theorem h58_60 : Mixed 42677 42683 := mixed_join (b:=42678) h58_59 h59_60
private theorem h57_60 : Mixed 42668 42683 := mixed_join (b:=42677) h57_58 h58_60
private theorem h54_60 : Mixed 42649 42683 := mixed_join (b:=42668) h54_57 h57_60
private theorem h48_60 : Mixed 42611 42683 := mixed_join (b:=42649) h48_54 h54_60
private theorem h60_61 : Mixed 42683 42684 := r42683
private theorem h61_62 : Mixed 42684 42689 := g42683
private theorem h62_63 : Mixed 42689 42690 := r42689
private theorem h61_63 : Mixed 42684 42690 := mixed_join (b:=42689) h61_62 h62_63
private theorem h60_63 : Mixed 42683 42690 := mixed_join (b:=42684) h60_61 h61_63
private theorem h63_64 : Mixed 42690 42697 := g42689
private theorem h64_65 : Mixed 42697 42698 := r42697
private theorem h65_66 : Mixed 42698 42701 := g42697
private theorem h64_66 : Mixed 42697 42701 := mixed_join (b:=42698) h64_65 h65_66
private theorem h63_66 : Mixed 42690 42701 := mixed_join (b:=42697) h63_64 h64_66
private theorem h60_66 : Mixed 42683 42701 := mixed_join (b:=42690) h60_63 h63_66
private theorem h66_67 : Mixed 42701 42702 := r42701
private theorem h67_68 : Mixed 42702 42703 := g42701
private theorem h68_69 : Mixed 42703 42704 := r42703
private theorem h67_69 : Mixed 42702 42704 := mixed_join (b:=42703) h67_68 h68_69
private theorem h66_69 : Mixed 42701 42704 := mixed_join (b:=42702) h66_67 h67_69
private theorem h69_70 : Mixed 42704 42709 := g42703
private theorem h70_71 : Mixed 42709 42710 := r42709
private theorem h71_72 : Mixed 42710 42719 := g42709
private theorem h70_72 : Mixed 42709 42719 := mixed_join (b:=42710) h70_71 h71_72
private theorem h69_72 : Mixed 42704 42719 := mixed_join (b:=42709) h69_70 h70_72
private theorem h66_72 : Mixed 42701 42719 := mixed_join (b:=42704) h66_69 h69_72
private theorem h60_72 : Mixed 42683 42719 := mixed_join (b:=42701) h60_66 h66_72
private theorem h48_72 : Mixed 42611 42719 := mixed_join (b:=42683) h48_60 h60_72
private theorem h72_73 : Mixed 42719 42720 := r42719
private theorem h73_74 : Mixed 42720 42727 := g42719
private theorem h74_75 : Mixed 42727 42728 := r42727
private theorem h73_75 : Mixed 42720 42728 := mixed_join (b:=42727) h73_74 h74_75
private theorem h72_75 : Mixed 42719 42728 := mixed_join (b:=42720) h72_73 h73_75
private theorem h75_76 : Mixed 42728 42737 := g42727
private theorem h76_77 : Mixed 42737 42738 := r42737
private theorem h77_78 : Mixed 42738 42743 := g42737
private theorem h76_78 : Mixed 42737 42743 := mixed_join (b:=42738) h76_77 h77_78
private theorem h75_78 : Mixed 42728 42743 := mixed_join (b:=42737) h75_76 h76_78
private theorem h72_78 : Mixed 42719 42743 := mixed_join (b:=42728) h72_75 h75_78
private theorem h78_79 : Mixed 42743 42744 := r42743
private theorem h79_80 : Mixed 42744 42751 := g42743
private theorem h80_81 : Mixed 42751 42752 := r42751
private theorem h79_81 : Mixed 42744 42752 := mixed_join (b:=42751) h79_80 h80_81
private theorem h78_81 : Mixed 42743 42752 := mixed_join (b:=42744) h78_79 h79_81
private theorem h81_82 : Mixed 42752 42767 := g42751
private theorem h82_83 : Mixed 42767 42768 := r42767
private theorem h83_84 : Mixed 42768 42773 := g42767
private theorem h82_84 : Mixed 42767 42773 := mixed_join (b:=42768) h82_83 h83_84
private theorem h81_84 : Mixed 42752 42773 := mixed_join (b:=42767) h81_82 h82_84
private theorem h78_84 : Mixed 42743 42773 := mixed_join (b:=42752) h78_81 h81_84
private theorem h72_84 : Mixed 42719 42773 := mixed_join (b:=42743) h72_78 h78_84
private theorem h84_85 : Mixed 42773 42774 := r42773
private theorem h85_86 : Mixed 42774 42787 := g42773
private theorem h86_87 : Mixed 42787 42788 := r42787
private theorem h85_87 : Mixed 42774 42788 := mixed_join (b:=42787) h85_86 h86_87
private theorem h84_87 : Mixed 42773 42788 := mixed_join (b:=42774) h84_85 h85_87
private theorem h87_88 : Mixed 42788 42793 := g42787
private theorem h88_89 : Mixed 42793 42794 := r42793
private theorem h89_90 : Mixed 42794 42797 := g42793
private theorem h88_90 : Mixed 42793 42797 := mixed_join (b:=42794) h88_89 h89_90
private theorem h87_90 : Mixed 42788 42797 := mixed_join (b:=42793) h87_88 h88_90
private theorem h84_90 : Mixed 42773 42797 := mixed_join (b:=42788) h84_87 h87_90
private theorem h90_91 : Mixed 42797 42798 := r42797
private theorem h91_92 : Mixed 42798 42821 := g42797
private theorem h92_93 : Mixed 42821 42822 := r42821
private theorem h91_93 : Mixed 42798 42822 := mixed_join (b:=42821) h91_92 h92_93
private theorem h90_93 : Mixed 42797 42822 := mixed_join (b:=42798) h90_91 h91_93
private theorem h93_94 : Mixed 42822 42829 := g42821
private theorem h94_95 : Mixed 42829 42830 := r42829
private theorem h95_96 : Mixed 42830 42839 := g42829
private theorem h94_96 : Mixed 42829 42839 := mixed_join (b:=42830) h94_95 h95_96
private theorem h93_96 : Mixed 42822 42839 := mixed_join (b:=42829) h93_94 h94_96
private theorem h90_96 : Mixed 42797 42839 := mixed_join (b:=42822) h90_93 h93_96
private theorem h84_96 : Mixed 42773 42839 := mixed_join (b:=42797) h84_90 h90_96
private theorem h72_96 : Mixed 42719 42839 := mixed_join (b:=42773) h72_84 h84_96
private theorem h48_96 : Mixed 42611 42839 := mixed_join (b:=42719) h48_72 h72_96
private theorem h0_96 : Mixed 42391 42839 := mixed_join (b:=42611) h0_48 h48_96
public theorem rows : Mixed 42391 42839 := h0_96
end ButheNumeric.Rect.RectGroup094
