module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup056
private theorem s23563x0_1 : Sum (candidate 23563) 1 192 (-1101) := checked (by decide +kernel)
private theorem s23563x1_2 : Sum (candidate 23563) 193 78 1644 := checked (by decide +kernel)
private theorem s23563x0_2 : Sum (candidate 23563) 1 270 543 := join (a:=1) (n:=192) (m:=78) (z:=(-1101)) (w:=1644) s23563x0_1 s23563x1_2
private theorem p23563x0_1 : Sum (page 23563) 0 32 39137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23563x1_2 : Sum (page 23563) 32 32 (-31551) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23563x0_2 : Sum (page 23563) 0 64 7586 := join (a:=0) (n:=32) (m:=32) (z:=39137) (w:=(-31551)) p23563x0_1 p23563x1_2
private theorem p23563x2_3 : Sum (page 23563) 64 32 (-40242) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23563x3_4 : Sum (page 23563) 96 32 28647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23563x4_5 : Sum (page 23563) 128 25 (-6253) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23563x3_5 : Sum (page 23563) 96 57 22394 := join (a:=96) (n:=32) (m:=25) (z:=28647) (w:=(-6253)) p23563x3_4 p23563x4_5
private theorem p23563x2_5 : Sum (page 23563) 64 89 (-17848) := join (a:=64) (n:=32) (m:=57) (z:=(-40242)) (w:=22394) p23563x2_3 p23563x3_5
private theorem p23563x0_5 : Sum (page 23563) 0 153 (-10262) := join (a:=0) (n:=64) (m:=89) (z:=7586) (w:=(-17848)) p23563x0_2 p23563x2_5
private theorem r23563 : Mixed 23563 23564 := rect_one (certify (K:=270) (blocks:=153) (s:=543) (t:=(-10262)) (by decide +kernel) s23563x0_2 p23563x0_5 (by decide +kernel))
private theorem g23563 : Mixed 23564 23567 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s23567x0_1 : Sum (candidate 23567) 1 192 (-1039) := checked (by decide +kernel)
private theorem s23567x1_2 : Sum (candidate 23567) 193 78 1583 := checked (by decide +kernel)
private theorem s23567x0_2 : Sum (candidate 23567) 1 270 544 := join (a:=1) (n:=192) (m:=78) (z:=(-1039)) (w:=1583) s23567x0_1 s23567x1_2
private theorem p23567x0_1 : Sum (page 23567) 0 32 39024 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23567x1_2 : Sum (page 23567) 32 32 (-31520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23567x0_2 : Sum (page 23567) 0 64 7504 := join (a:=0) (n:=32) (m:=32) (z:=39024) (w:=(-31520)) p23567x0_1 p23567x1_2
private theorem p23567x2_3 : Sum (page 23567) 64 32 (-40184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23567x3_4 : Sum (page 23567) 96 32 28635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23567x4_5 : Sum (page 23567) 128 25 (-6218) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23567x3_5 : Sum (page 23567) 96 57 22417 := join (a:=96) (n:=32) (m:=25) (z:=28635) (w:=(-6218)) p23567x3_4 p23567x4_5
private theorem p23567x2_5 : Sum (page 23567) 64 89 (-17767) := join (a:=64) (n:=32) (m:=57) (z:=(-40184)) (w:=22417) p23567x2_3 p23567x3_5
private theorem p23567x0_5 : Sum (page 23567) 0 153 (-10263) := join (a:=0) (n:=64) (m:=89) (z:=7504) (w:=(-17767)) p23567x0_2 p23567x2_5
private theorem r23567 : Mixed 23567 23568 := rect_one (certify (K:=270) (blocks:=153) (s:=544) (t:=(-10263)) (by decide +kernel) s23567x0_2 p23567x0_5 (by decide +kernel))
private theorem g23567 : Mixed 23568 23581 := from_sparse (skip_interval (n:=13) (w:=0x40880806080c8081604308086210) (by decide +kernel))
private theorem s23581x0_1 : Sum (candidate 23581) 1 192 (-868) := checked (by decide +kernel)
private theorem s23581x1_2 : Sum (candidate 23581) 193 78 1574 := checked (by decide +kernel)
private theorem s23581x0_2 : Sum (candidate 23581) 1 270 706 := join (a:=1) (n:=192) (m:=78) (z:=(-868)) (w:=1574) s23581x0_1 s23581x1_2
private theorem p23581x0_1 : Sum (page 23581) 0 32 39068 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23581x1_2 : Sum (page 23581) 32 32 (-31456) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23581x0_2 : Sum (page 23581) 0 64 7612 := join (a:=0) (n:=32) (m:=32) (z:=39068) (w:=(-31456)) p23581x0_1 p23581x1_2
private theorem p23581x2_3 : Sum (page 23581) 64 32 (-40241) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23581x3_4 : Sum (page 23581) 96 32 28486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23581x4_5 : Sum (page 23581) 128 25 (-6282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23581x3_5 : Sum (page 23581) 96 57 22204 := join (a:=96) (n:=32) (m:=25) (z:=28486) (w:=(-6282)) p23581x3_4 p23581x4_5
private theorem p23581x2_5 : Sum (page 23581) 64 89 (-18037) := join (a:=64) (n:=32) (m:=57) (z:=(-40241)) (w:=22204) p23581x2_3 p23581x3_5
private theorem p23581x0_5 : Sum (page 23581) 0 153 (-10425) := join (a:=0) (n:=64) (m:=89) (z:=7612) (w:=(-18037)) p23581x0_2 p23581x2_5
private theorem r23581 : Mixed 23581 23582 := rect_one (certify (K:=270) (blocks:=153) (s:=706) (t:=(-10425)) (by decide +kernel) s23581x0_2 p23581x0_5 (by decide +kernel))
private theorem g23581 : Mixed 23582 23593 := from_sparse (skip_interval (n:=11) (w:=0x203e0204810ce02028800602) (by decide +kernel))
private theorem s23593x0_1 : Sum (candidate 23593) 1 192 (-935) := checked (by decide +kernel)
private theorem s23593x1_2 : Sum (candidate 23593) 193 78 1527 := checked (by decide +kernel)
private theorem s23593x0_2 : Sum (candidate 23593) 1 270 592 := join (a:=1) (n:=192) (m:=78) (z:=(-935)) (w:=1527) s23593x0_1 s23593x1_2
private theorem p23593x0_1 : Sum (page 23593) 0 32 39038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23593x1_2 : Sum (page 23593) 32 32 (-31441) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23593x0_2 : Sum (page 23593) 0 64 7597 := join (a:=0) (n:=32) (m:=32) (z:=39038) (w:=(-31441)) p23593x0_1 p23593x1_2
private theorem p23593x2_3 : Sum (page 23593) 64 32 (-40117) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23593x3_4 : Sum (page 23593) 96 32 28452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23593x4_5 : Sum (page 23593) 128 25 (-6243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23593x3_5 : Sum (page 23593) 96 57 22209 := join (a:=96) (n:=32) (m:=25) (z:=28452) (w:=(-6243)) p23593x3_4 p23593x4_5
private theorem p23593x2_5 : Sum (page 23593) 64 89 (-17908) := join (a:=64) (n:=32) (m:=57) (z:=(-40117)) (w:=22209) p23593x2_3 p23593x3_5
private theorem p23593x0_5 : Sum (page 23593) 0 153 (-10311) := join (a:=0) (n:=64) (m:=89) (z:=7597) (w:=(-17908)) p23593x0_2 p23593x2_5
private theorem r23593 : Mixed 23593 23594 := rect_one (certify (K:=270) (blocks:=153) (s:=592) (t:=(-10311)) (by decide +kernel) s23593x0_2 p23593x0_5 (by decide +kernel))
private theorem g23593 : Mixed 23594 23599 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s23599x0_1 : Sum (candidate 23599) 1 192 (-957) := checked (by decide +kernel)
private theorem s23599x1_2 : Sum (candidate 23599) 193 78 1611 := checked (by decide +kernel)
private theorem s23599x0_2 : Sum (candidate 23599) 1 270 654 := join (a:=1) (n:=192) (m:=78) (z:=(-957)) (w:=1611) s23599x0_1 s23599x1_2
private theorem p23599x0_1 : Sum (page 23599) 0 32 39013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23599x1_2 : Sum (page 23599) 32 32 (-31471) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23599x0_2 : Sum (page 23599) 0 64 7542 := join (a:=0) (n:=32) (m:=32) (z:=39013) (w:=(-31471)) p23599x0_1 p23599x1_2
private theorem p23599x2_3 : Sum (page 23599) 64 32 (-40123) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23599x3_4 : Sum (page 23599) 96 32 28435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23599x4_5 : Sum (page 23599) 128 25 (-6227) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23599x3_5 : Sum (page 23599) 96 57 22208 := join (a:=96) (n:=32) (m:=25) (z:=28435) (w:=(-6227)) p23599x3_4 p23599x4_5
private theorem p23599x2_5 : Sum (page 23599) 64 89 (-17915) := join (a:=64) (n:=32) (m:=57) (z:=(-40123)) (w:=22208) p23599x2_3 p23599x3_5
private theorem p23599x0_5 : Sum (page 23599) 0 153 (-10373) := join (a:=0) (n:=64) (m:=89) (z:=7542) (w:=(-17915)) p23599x0_2 p23599x2_5
private theorem r23599 : Mixed 23599 23600 := rect_one (certify (K:=270) (blocks:=153) (s:=654) (t:=(-10373)) (by decide +kernel) s23599x0_2 p23599x0_5 (by decide +kernel))
private theorem g23599 : Mixed 23600 23603 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s23603x0_1 : Sum (candidate 23603) 1 192 (-889) := checked (by decide +kernel)
private theorem s23603x1_2 : Sum (candidate 23603) 193 78 1593 := checked (by decide +kernel)
private theorem s23603x0_2 : Sum (candidate 23603) 1 270 704 := join (a:=1) (n:=192) (m:=78) (z:=(-889)) (w:=1593) s23603x0_1 s23603x1_2
private theorem p23603x0_1 : Sum (page 23603) 0 32 38997 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23603x1_2 : Sum (page 23603) 32 32 (-31436) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23603x0_2 : Sum (page 23603) 0 64 7561 := join (a:=0) (n:=32) (m:=32) (z:=38997) (w:=(-31436)) p23603x0_1 p23603x1_2
private theorem p23603x2_3 : Sum (page 23603) 64 32 (-40181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23603x3_4 : Sum (page 23603) 96 32 28416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23603x4_5 : Sum (page 23603) 128 25 (-6219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23603x3_5 : Sum (page 23603) 96 57 22197 := join (a:=96) (n:=32) (m:=25) (z:=28416) (w:=(-6219)) p23603x3_4 p23603x4_5
private theorem p23603x2_5 : Sum (page 23603) 64 89 (-17984) := join (a:=64) (n:=32) (m:=57) (z:=(-40181)) (w:=22197) p23603x2_3 p23603x3_5
private theorem p23603x0_5 : Sum (page 23603) 0 153 (-10423) := join (a:=0) (n:=64) (m:=89) (z:=7561) (w:=(-17984)) p23603x0_2 p23603x2_5
private theorem r23603 : Mixed 23603 23604 := rect_one (certify (K:=270) (blocks:=153) (s:=704) (t:=(-10423)) (by decide +kernel) s23603x0_2 p23603x0_5 (by decide +kernel))
private theorem g23603 : Mixed 23604 23609 := from_sparse (skip_interval (n:=5) (w:=0x8048080a04) (by decide +kernel))
private theorem s23609x0_1 : Sum (candidate 23609) 1 192 (-926) := checked (by decide +kernel)
private theorem s23609x1_2 : Sum (candidate 23609) 193 78 1571 := checked (by decide +kernel)
private theorem s23609x0_2 : Sum (candidate 23609) 1 270 645 := join (a:=1) (n:=192) (m:=78) (z:=(-926)) (w:=1571) s23609x0_1 s23609x1_2
private theorem p23609x0_1 : Sum (page 23609) 0 32 39011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23609x1_2 : Sum (page 23609) 32 32 (-31437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23609x0_2 : Sum (page 23609) 0 64 7574 := join (a:=0) (n:=32) (m:=32) (z:=39011) (w:=(-31437)) p23609x0_1 p23609x1_2
private theorem p23609x2_3 : Sum (page 23609) 64 32 (-40110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23609x3_4 : Sum (page 23609) 96 32 28436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23609x4_5 : Sum (page 23609) 128 25 (-6264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23609x3_5 : Sum (page 23609) 96 57 22172 := join (a:=96) (n:=32) (m:=25) (z:=28436) (w:=(-6264)) p23609x3_4 p23609x4_5
private theorem p23609x2_5 : Sum (page 23609) 64 89 (-17938) := join (a:=64) (n:=32) (m:=57) (z:=(-40110)) (w:=22172) p23609x2_3 p23609x3_5
private theorem p23609x0_5 : Sum (page 23609) 0 153 (-10364) := join (a:=0) (n:=64) (m:=89) (z:=7574) (w:=(-17938)) p23609x0_2 p23609x2_5
private theorem r23609 : Mixed 23609 23610 := rect_one (certify (K:=270) (blocks:=153) (s:=645) (t:=(-10364)) (by decide +kernel) s23609x0_2 p23609x0_5 (by decide +kernel))
private theorem g23609 : Mixed 23610 23623 := from_sparse (skip_interval (n:=13) (w:=0x2068100602059000a02018100e02) (by decide +kernel))
private theorem s23623x0_1 : Sum (candidate 23623) 1 192 (-1093) := checked (by decide +kernel)
private theorem s23623x1_2 : Sum (candidate 23623) 193 78 1618 := checked (by decide +kernel)
private theorem s23623x0_2 : Sum (candidate 23623) 1 270 525 := join (a:=1) (n:=192) (m:=78) (z:=(-1093)) (w:=1618) s23623x0_1 s23623x1_2
private theorem p23623x0_1 : Sum (page 23623) 0 32 38979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23623x1_2 : Sum (page 23623) 32 32 (-31409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23623x0_2 : Sum (page 23623) 0 64 7570 := join (a:=0) (n:=32) (m:=32) (z:=38979) (w:=(-31409)) p23623x0_1 p23623x1_2
private theorem p23623x2_3 : Sum (page 23623) 64 32 (-40149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23623x3_4 : Sum (page 23623) 96 32 28539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23623x4_5 : Sum (page 23623) 128 25 (-6204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23623x3_5 : Sum (page 23623) 96 57 22335 := join (a:=96) (n:=32) (m:=25) (z:=28539) (w:=(-6204)) p23623x3_4 p23623x4_5
private theorem p23623x2_5 : Sum (page 23623) 64 89 (-17814) := join (a:=64) (n:=32) (m:=57) (z:=(-40149)) (w:=22335) p23623x2_3 p23623x3_5
private theorem p23623x0_5 : Sum (page 23623) 0 153 (-10244) := join (a:=0) (n:=64) (m:=89) (z:=7570) (w:=(-17814)) p23623x0_2 p23623x2_5
private theorem r23623 : Mixed 23623 23624 := rect_one (certify (K:=270) (blocks:=153) (s:=525) (t:=(-10244)) (by decide +kernel) s23623x0_2 p23623x0_5 (by decide +kernel))
private theorem g23623 : Mixed 23624 23627 := from_sparse (skip_interval (n:=3) (w:=0x83608) (by decide +kernel))
private theorem s23627x0_1 : Sum (candidate 23627) 1 192 (-1142) := checked (by decide +kernel)
private theorem s23627x1_2 : Sum (candidate 23627) 193 78 1630 := checked (by decide +kernel)
private theorem s23627x0_2 : Sum (candidate 23627) 1 270 488 := join (a:=1) (n:=192) (m:=78) (z:=(-1142)) (w:=1630) s23627x0_1 s23627x1_2
private theorem p23627x0_1 : Sum (page 23627) 0 32 38973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23627x1_2 : Sum (page 23627) 32 32 (-31434) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23627x0_2 : Sum (page 23627) 0 64 7539 := join (a:=0) (n:=32) (m:=32) (z:=38973) (w:=(-31434)) p23627x0_1 p23627x1_2
private theorem p23627x2_3 : Sum (page 23627) 64 32 (-40088) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23627x3_4 : Sum (page 23627) 96 32 28568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23627x4_5 : Sum (page 23627) 128 25 (-6226) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23627x3_5 : Sum (page 23627) 96 57 22342 := join (a:=96) (n:=32) (m:=25) (z:=28568) (w:=(-6226)) p23627x3_4 p23627x4_5
private theorem p23627x2_5 : Sum (page 23627) 64 89 (-17746) := join (a:=64) (n:=32) (m:=57) (z:=(-40088)) (w:=22342) p23627x2_3 p23627x3_5
private theorem p23627x0_5 : Sum (page 23627) 0 153 (-10207) := join (a:=0) (n:=64) (m:=89) (z:=7539) (w:=(-17746)) p23627x0_2 p23627x2_5
private theorem r23627 : Mixed 23627 23628 := rect_one (certify (K:=270) (blocks:=153) (s:=488) (t:=(-10207)) (by decide +kernel) s23627x0_2 p23627x0_5 (by decide +kernel))
private theorem g23627 : Mixed 23628 23629 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s23629x0_1 : Sum (candidate 23629) 1 192 (-1184) := checked (by decide +kernel)
private theorem s23629x1_2 : Sum (candidate 23629) 193 78 1643 := checked (by decide +kernel)
private theorem s23629x0_2 : Sum (candidate 23629) 1 270 459 := join (a:=1) (n:=192) (m:=78) (z:=(-1184)) (w:=1643) s23629x0_1 s23629x1_2
private theorem p23629x0_1 : Sum (page 23629) 0 32 38937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23629x1_2 : Sum (page 23629) 32 32 (-31390) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23629x0_2 : Sum (page 23629) 0 64 7547 := join (a:=0) (n:=32) (m:=32) (z:=38937) (w:=(-31390)) p23629x0_1 p23629x1_2
private theorem p23629x2_3 : Sum (page 23629) 64 32 (-40090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23629x3_4 : Sum (page 23629) 96 32 28563 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23629x4_5 : Sum (page 23629) 128 25 (-6198) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23629x3_5 : Sum (page 23629) 96 57 22365 := join (a:=96) (n:=32) (m:=25) (z:=28563) (w:=(-6198)) p23629x3_4 p23629x4_5
private theorem p23629x2_5 : Sum (page 23629) 64 89 (-17725) := join (a:=64) (n:=32) (m:=57) (z:=(-40090)) (w:=22365) p23629x2_3 p23629x3_5
private theorem p23629x0_5 : Sum (page 23629) 0 153 (-10178) := join (a:=0) (n:=64) (m:=89) (z:=7547) (w:=(-17725)) p23629x0_2 p23629x2_5
private theorem r23629 : Mixed 23629 23630 := rect_one (certify (K:=270) (blocks:=153) (s:=459) (t:=(-10178)) (by decide +kernel) s23629x0_2 p23629x0_5 (by decide +kernel))
private theorem g23629 : Mixed 23630 23633 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s23633x0_1 : Sum (candidate 23633) 1 192 (-1183) := checked (by decide +kernel)
private theorem s23633x1_2 : Sum (candidate 23633) 193 78 1645 := checked (by decide +kernel)
private theorem s23633x0_2 : Sum (candidate 23633) 1 270 462 := join (a:=1) (n:=192) (m:=78) (z:=(-1183)) (w:=1645) s23633x0_1 s23633x1_2
private theorem p23633x0_1 : Sum (page 23633) 0 32 38984 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23633x1_2 : Sum (page 23633) 32 32 (-31416) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23633x0_2 : Sum (page 23633) 0 64 7568 := join (a:=0) (n:=32) (m:=32) (z:=38984) (w:=(-31416)) p23633x0_1 p23633x1_2
private theorem p23633x2_3 : Sum (page 23633) 64 32 (-40072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23633x3_4 : Sum (page 23633) 96 32 28537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23633x4_5 : Sum (page 23633) 128 25 (-6214) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23633x3_5 : Sum (page 23633) 96 57 22323 := join (a:=96) (n:=32) (m:=25) (z:=28537) (w:=(-6214)) p23633x3_4 p23633x4_5
private theorem p23633x2_5 : Sum (page 23633) 64 89 (-17749) := join (a:=64) (n:=32) (m:=57) (z:=(-40072)) (w:=22323) p23633x2_3 p23633x3_5
private theorem p23633x0_5 : Sum (page 23633) 0 153 (-10181) := join (a:=0) (n:=64) (m:=89) (z:=7568) (w:=(-17749)) p23633x0_2 p23633x2_5
private theorem r23633 : Mixed 23633 23634 := rect_one (certify (K:=270) (blocks:=153) (s:=462) (t:=(-10181)) (by decide +kernel) s23633x0_2 p23633x0_5 (by decide +kernel))
private theorem g23633 : Mixed 23634 23663 := from_sparse (skip_interval (n:=29) (w:=0x2048107602148200602038108602018801a02028101202178200e02018100a02) (by decide +kernel))
private theorem s23663x0_1 : Sum (candidate 23663) 1 192 (-929) := checked (by decide +kernel)
private theorem s23663x1_2 : Sum (candidate 23663) 193 77 1655 := checked (by decide +kernel)
private theorem s23663x0_2 : Sum (candidate 23663) 1 269 726 := join (a:=1) (n:=192) (m:=77) (z:=(-929)) (w:=1655) s23663x0_1 s23663x1_2
private theorem p23663x0_1 : Sum (page 23663) 0 32 38886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23663x1_2 : Sum (page 23663) 32 32 (-31334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23663x0_2 : Sum (page 23663) 0 64 7552 := join (a:=0) (n:=32) (m:=32) (z:=38886) (w:=(-31334)) p23663x0_1 p23663x1_2
private theorem p23663x2_3 : Sum (page 23663) 64 32 (-40043) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23663x3_4 : Sum (page 23663) 96 32 28324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23663x4_5 : Sum (page 23663) 128 25 (-6242) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23663x3_5 : Sum (page 23663) 96 57 22082 := join (a:=96) (n:=32) (m:=25) (z:=28324) (w:=(-6242)) p23663x3_4 p23663x4_5
private theorem p23663x2_5 : Sum (page 23663) 64 89 (-17961) := join (a:=64) (n:=32) (m:=57) (z:=(-40043)) (w:=22082) p23663x2_3 p23663x3_5
private theorem p23663x0_5 : Sum (page 23663) 0 153 (-10409) := join (a:=0) (n:=64) (m:=89) (z:=7552) (w:=(-17961)) p23663x0_2 p23663x2_5
private theorem r23663 : Mixed 23663 23664 := rect_one (certify (K:=269) (blocks:=153) (s:=726) (t:=(-10409)) (by decide +kernel) s23663x0_2 p23663x0_5 (by decide +kernel))
private theorem g23663 : Mixed 23664 23669 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s23669x0_1 : Sum (candidate 23669) 1 192 (-1036) := checked (by decide +kernel)
private theorem s23669x1_2 : Sum (candidate 23669) 193 77 1670 := checked (by decide +kernel)
private theorem s23669x0_2 : Sum (candidate 23669) 1 269 634 := join (a:=1) (n:=192) (m:=77) (z:=(-1036)) (w:=1670) s23669x0_1 s23669x1_2
private theorem p23669x0_1 : Sum (page 23669) 0 32 38945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23669x1_2 : Sum (page 23669) 32 32 (-31375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23669x0_2 : Sum (page 23669) 0 64 7570 := join (a:=0) (n:=32) (m:=32) (z:=38945) (w:=(-31375)) p23669x0_1 p23669x1_2
private theorem p23669x2_3 : Sum (page 23669) 64 32 (-40034) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23669x3_4 : Sum (page 23669) 96 32 28393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23669x4_5 : Sum (page 23669) 128 25 (-6246) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23669x3_5 : Sum (page 23669) 96 57 22147 := join (a:=96) (n:=32) (m:=25) (z:=28393) (w:=(-6246)) p23669x3_4 p23669x4_5
private theorem p23669x2_5 : Sum (page 23669) 64 89 (-17887) := join (a:=64) (n:=32) (m:=57) (z:=(-40034)) (w:=22147) p23669x2_3 p23669x3_5
private theorem p23669x0_5 : Sum (page 23669) 0 153 (-10317) := join (a:=0) (n:=64) (m:=89) (z:=7570) (w:=(-17887)) p23669x0_2 p23669x2_5
private theorem r23669 : Mixed 23669 23670 := rect_one (certify (K:=269) (blocks:=153) (s:=634) (t:=(-10317)) (by decide +kernel) s23669x0_2 p23669x0_5 (by decide +kernel))
private theorem g23669 : Mixed 23670 23671 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s23671x0_1 : Sum (candidate 23671) 1 192 (-999) := checked (by decide +kernel)
private theorem s23671x1_2 : Sum (candidate 23671) 193 77 1667 := checked (by decide +kernel)
private theorem s23671x0_2 : Sum (candidate 23671) 1 269 668 := join (a:=1) (n:=192) (m:=77) (z:=(-999)) (w:=1667) s23671x0_1 s23671x1_2
private theorem p23671x0_1 : Sum (page 23671) 0 32 38956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23671x1_2 : Sum (page 23671) 32 32 (-31422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23671x0_2 : Sum (page 23671) 0 64 7534 := join (a:=0) (n:=32) (m:=32) (z:=38956) (w:=(-31422)) p23671x0_1 p23671x1_2
private theorem p23671x2_3 : Sum (page 23671) 64 32 (-40058) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23671x3_4 : Sum (page 23671) 96 32 28375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23671x4_5 : Sum (page 23671) 128 25 (-6202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23671x3_5 : Sum (page 23671) 96 57 22173 := join (a:=96) (n:=32) (m:=25) (z:=28375) (w:=(-6202)) p23671x3_4 p23671x4_5
private theorem p23671x2_5 : Sum (page 23671) 64 89 (-17885) := join (a:=64) (n:=32) (m:=57) (z:=(-40058)) (w:=22173) p23671x2_3 p23671x3_5
private theorem p23671x0_5 : Sum (page 23671) 0 153 (-10351) := join (a:=0) (n:=64) (m:=89) (z:=7534) (w:=(-17885)) p23671x0_2 p23671x2_5
private theorem r23671 : Mixed 23671 23672 := rect_one (certify (K:=269) (blocks:=153) (s:=668) (t:=(-10351)) (by decide +kernel) s23671x0_2 p23671x0_5 (by decide +kernel))
private theorem g23671 : Mixed 23672 23677 := from_sparse (skip_interval (n:=5) (w:=0x40c8080608) (by decide +kernel))
private theorem s23677x0_1 : Sum (candidate 23677) 1 192 (-912) := checked (by decide +kernel)
private theorem s23677x1_2 : Sum (candidate 23677) 193 77 1642 := checked (by decide +kernel)
private theorem s23677x0_2 : Sum (candidate 23677) 1 269 730 := join (a:=1) (n:=192) (m:=77) (z:=(-912)) (w:=1642) s23677x0_1 s23677x1_2
private theorem p23677x0_1 : Sum (page 23677) 0 32 38867 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23677x1_2 : Sum (page 23677) 32 32 (-31384) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23677x0_2 : Sum (page 23677) 0 64 7483 := join (a:=0) (n:=32) (m:=32) (z:=38867) (w:=(-31384)) p23677x0_1 p23677x1_2
private theorem p23677x2_3 : Sum (page 23677) 64 32 (-40017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23677x3_4 : Sum (page 23677) 96 32 28335 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23677x4_5 : Sum (page 23677) 128 25 (-6214) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23677x3_5 : Sum (page 23677) 96 57 22121 := join (a:=96) (n:=32) (m:=25) (z:=28335) (w:=(-6214)) p23677x3_4 p23677x4_5
private theorem p23677x2_5 : Sum (page 23677) 64 89 (-17896) := join (a:=64) (n:=32) (m:=57) (z:=(-40017)) (w:=22121) p23677x2_3 p23677x3_5
private theorem p23677x0_5 : Sum (page 23677) 0 153 (-10413) := join (a:=0) (n:=64) (m:=89) (z:=7483) (w:=(-17896)) p23677x0_2 p23677x2_5
private theorem r23677 : Mixed 23677 23678 := rect_one (certify (K:=269) (blocks:=153) (s:=730) (t:=(-10413)) (by decide +kernel) s23677x0_2 p23677x0_5 (by decide +kernel))
private theorem g23677 : Mixed 23678 23687 := from_sparse (skip_interval (n:=9) (w:=0x201810160203a003602) (by decide +kernel))
private theorem s23687x0_1 : Sum (candidate 23687) 1 192 (-983) := checked (by decide +kernel)
private theorem s23687x1_2 : Sum (candidate 23687) 193 77 1553 := checked (by decide +kernel)
private theorem s23687x0_2 : Sum (candidate 23687) 1 269 570 := join (a:=1) (n:=192) (m:=77) (z:=(-983)) (w:=1553) s23687x0_1 s23687x1_2
private theorem p23687x0_1 : Sum (page 23687) 0 32 38923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23687x1_2 : Sum (page 23687) 32 32 (-31293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23687x0_2 : Sum (page 23687) 0 64 7630 := join (a:=0) (n:=32) (m:=32) (z:=38923) (w:=(-31293)) p23687x0_1 p23687x1_2
private theorem p23687x2_3 : Sum (page 23687) 64 32 (-40036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23687x3_4 : Sum (page 23687) 96 32 28389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23687x4_5 : Sum (page 23687) 128 25 (-6236) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23687x3_5 : Sum (page 23687) 96 57 22153 := join (a:=96) (n:=32) (m:=25) (z:=28389) (w:=(-6236)) p23687x3_4 p23687x4_5
private theorem p23687x2_5 : Sum (page 23687) 64 89 (-17883) := join (a:=64) (n:=32) (m:=57) (z:=(-40036)) (w:=22153) p23687x2_3 p23687x3_5
private theorem p23687x0_5 : Sum (page 23687) 0 153 (-10253) := join (a:=0) (n:=64) (m:=89) (z:=7630) (w:=(-17883)) p23687x0_2 p23687x2_5
private theorem r23687 : Mixed 23687 23688 := rect_one (certify (K:=269) (blocks:=153) (s:=570) (t:=(-10253)) (by decide +kernel) s23687x0_2 p23687x0_5 (by decide +kernel))
private theorem g23687 : Mixed 23688 23689 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s23689x0_1 : Sum (candidate 23689) 1 192 (-979) := checked (by decide +kernel)
private theorem s23689x1_2 : Sum (candidate 23689) 193 77 1502 := checked (by decide +kernel)
private theorem s23689x0_2 : Sum (candidate 23689) 1 269 523 := join (a:=1) (n:=192) (m:=77) (z:=(-979)) (w:=1502) s23689x0_1 s23689x1_2
private theorem p23689x0_1 : Sum (page 23689) 0 32 38901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23689x1_2 : Sum (page 23689) 32 32 (-31228) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23689x0_2 : Sum (page 23689) 0 64 7673 := join (a:=0) (n:=32) (m:=32) (z:=38901) (w:=(-31228)) p23689x0_1 p23689x1_2
private theorem p23689x2_3 : Sum (page 23689) 64 32 (-40023) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23689x3_4 : Sum (page 23689) 96 32 28387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23689x4_5 : Sum (page 23689) 128 25 (-6243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23689x3_5 : Sum (page 23689) 96 57 22144 := join (a:=96) (n:=32) (m:=25) (z:=28387) (w:=(-6243)) p23689x3_4 p23689x4_5
private theorem p23689x2_5 : Sum (page 23689) 64 89 (-17879) := join (a:=64) (n:=32) (m:=57) (z:=(-40023)) (w:=22144) p23689x2_3 p23689x3_5
private theorem p23689x0_5 : Sum (page 23689) 0 153 (-10206) := join (a:=0) (n:=64) (m:=89) (z:=7673) (w:=(-17879)) p23689x0_2 p23689x2_5
private theorem r23689 : Mixed 23689 23690 := rect_one (certify (K:=269) (blocks:=153) (s:=523) (t:=(-10206)) (by decide +kernel) s23689x0_2 p23689x0_5 (by decide +kernel))
private theorem g23689 : Mixed 23690 23719 := from_sparse (skip_interval (n:=29) (w:=0x21281012020b8810602018112e02028200602448101a02048400a02098100602) (by decide +kernel))
private theorem s23719x0_1 : Sum (candidate 23719) 1 192 (-985) := checked (by decide +kernel)
private theorem s23719x1_2 : Sum (candidate 23719) 193 77 1613 := checked (by decide +kernel)
private theorem s23719x0_2 : Sum (candidate 23719) 1 269 628 := join (a:=1) (n:=192) (m:=77) (z:=(-985)) (w:=1613) s23719x0_1 s23719x1_2
private theorem p23719x0_1 : Sum (page 23719) 0 32 38848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23719x1_2 : Sum (page 23719) 32 32 (-31265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23719x0_2 : Sum (page 23719) 0 64 7583 := join (a:=0) (n:=32) (m:=32) (z:=38848) (w:=(-31265)) p23719x0_1 p23719x1_2
private theorem p23719x2_3 : Sum (page 23719) 64 32 (-39948) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23719x3_4 : Sum (page 23719) 96 32 28261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23719x4_5 : Sum (page 23719) 128 25 (-6207) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23719x3_5 : Sum (page 23719) 96 57 22054 := join (a:=96) (n:=32) (m:=25) (z:=28261) (w:=(-6207)) p23719x3_4 p23719x4_5
private theorem p23719x2_5 : Sum (page 23719) 64 89 (-17894) := join (a:=64) (n:=32) (m:=57) (z:=(-39948)) (w:=22054) p23719x2_3 p23719x3_5
private theorem p23719x0_5 : Sum (page 23719) 0 153 (-10311) := join (a:=0) (n:=64) (m:=89) (z:=7583) (w:=(-17894)) p23719x0_2 p23719x2_5
private theorem r23719 : Mixed 23719 23720 := rect_one (certify (K:=269) (blocks:=153) (s:=628) (t:=(-10311)) (by decide +kernel) s23719x0_2 p23719x0_5 (by decide +kernel))
private theorem g23719 : Mixed 23720 23741 := from_sparse (skip_interval (n:=21) (w:=0x4018080e0802808a204098087a10018083204038080608) (by decide +kernel))
private theorem s23741x0_1 : Sum (candidate 23741) 1 192 (-987) := checked (by decide +kernel)
private theorem s23741x1_2 : Sum (candidate 23741) 193 76 1607 := checked (by decide +kernel)
private theorem s23741x0_2 : Sum (candidate 23741) 1 268 620 := join (a:=1) (n:=192) (m:=76) (z:=(-987)) (w:=1607) s23741x0_1 s23741x1_2
private theorem p23741x0_1 : Sum (page 23741) 0 32 38837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23741x1_2 : Sum (page 23741) 32 32 (-31322) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23741x0_2 : Sum (page 23741) 0 64 7515 := join (a:=0) (n:=32) (m:=32) (z:=38837) (w:=(-31322)) p23741x0_1 p23741x1_2
private theorem p23741x2_3 : Sum (page 23741) 64 32 (-39916) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23741x3_4 : Sum (page 23741) 96 32 28317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23741x4_5 : Sum (page 23741) 128 25 (-6183) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23741x3_5 : Sum (page 23741) 96 57 22134 := join (a:=96) (n:=32) (m:=25) (z:=28317) (w:=(-6183)) p23741x3_4 p23741x4_5
private theorem p23741x2_5 : Sum (page 23741) 64 89 (-17782) := join (a:=64) (n:=32) (m:=57) (z:=(-39916)) (w:=22134) p23741x2_3 p23741x3_5
private theorem p23741x0_5 : Sum (page 23741) 0 153 (-10267) := join (a:=0) (n:=64) (m:=89) (z:=7515) (w:=(-17782)) p23741x0_2 p23741x2_5
private theorem r23741 : Mixed 23741 23742 := rect_one (certify (K:=268) (blocks:=153) (s:=620) (t:=(-10267)) (by decide +kernel) s23741x0_2 p23741x0_5 (by decide +kernel))
private theorem g23741 : Mixed 23742 23743 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s23743x0_1 : Sum (candidate 23743) 1 192 (-1012) := checked (by decide +kernel)
private theorem s23743x1_2 : Sum (candidate 23743) 193 76 1584 := checked (by decide +kernel)
private theorem s23743x0_2 : Sum (candidate 23743) 1 268 572 := join (a:=1) (n:=192) (m:=76) (z:=(-1012)) (w:=1584) s23743x0_1 s23743x1_2
private theorem p23743x0_1 : Sum (page 23743) 0 32 38809 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23743x1_2 : Sum (page 23743) 32 32 (-31271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23743x0_2 : Sum (page 23743) 0 64 7538 := join (a:=0) (n:=32) (m:=32) (z:=38809) (w:=(-31271)) p23743x0_1 p23743x1_2
private theorem p23743x2_3 : Sum (page 23743) 64 32 (-39880) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23743x3_4 : Sum (page 23743) 96 32 28314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23743x4_5 : Sum (page 23743) 128 25 (-6191) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23743x3_5 : Sum (page 23743) 96 57 22123 := join (a:=96) (n:=32) (m:=25) (z:=28314) (w:=(-6191)) p23743x3_4 p23743x4_5
private theorem p23743x2_5 : Sum (page 23743) 64 89 (-17757) := join (a:=64) (n:=32) (m:=57) (z:=(-39880)) (w:=22123) p23743x2_3 p23743x3_5
private theorem p23743x0_5 : Sum (page 23743) 0 153 (-10219) := join (a:=0) (n:=64) (m:=89) (z:=7538) (w:=(-17757)) p23743x0_2 p23743x2_5
private theorem r23743 : Mixed 23743 23744 := rect_one (certify (K:=268) (blocks:=153) (s:=572) (t:=(-10219)) (by decide +kernel) s23743x0_2 p23743x0_5 (by decide +kernel))
private theorem g23743 : Mixed 23744 23747 := from_sparse (skip_interval (n:=3) (w:=0x80640) (by decide +kernel))
private theorem s23747x0_1 : Sum (candidate 23747) 1 192 (-963) := checked (by decide +kernel)
private theorem s23747x1_2 : Sum (candidate 23747) 193 76 1582 := checked (by decide +kernel)
private theorem s23747x0_2 : Sum (candidate 23747) 1 268 619 := join (a:=1) (n:=192) (m:=76) (z:=(-963)) (w:=1582) s23747x0_1 s23747x1_2
private theorem p23747x0_1 : Sum (page 23747) 0 32 38776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23747x1_2 : Sum (page 23747) 32 32 (-31271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23747x0_2 : Sum (page 23747) 0 64 7505 := join (a:=0) (n:=32) (m:=32) (z:=38776) (w:=(-31271)) p23747x0_1 p23747x1_2
private theorem p23747x2_3 : Sum (page 23747) 64 32 (-39862) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23747x3_4 : Sum (page 23747) 96 32 28287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23747x4_5 : Sum (page 23747) 128 25 (-6196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23747x3_5 : Sum (page 23747) 96 57 22091 := join (a:=96) (n:=32) (m:=25) (z:=28287) (w:=(-6196)) p23747x3_4 p23747x4_5
private theorem p23747x2_5 : Sum (page 23747) 64 89 (-17771) := join (a:=64) (n:=32) (m:=57) (z:=(-39862)) (w:=22091) p23747x2_3 p23747x3_5
private theorem p23747x0_5 : Sum (page 23747) 0 153 (-10266) := join (a:=0) (n:=64) (m:=89) (z:=7505) (w:=(-17771)) p23747x0_2 p23747x2_5
private theorem r23747 : Mixed 23747 23748 := rect_one (certify (K:=268) (blocks:=153) (s:=619) (t:=(-10266)) (by decide +kernel) s23747x0_2 p23747x0_5 (by decide +kernel))
private theorem g23747 : Mixed 23748 23753 := from_sparse (skip_interval (n:=5) (w:=0x8048081604) (by decide +kernel))
private theorem s23753x0_1 : Sum (candidate 23753) 1 192 (-1001) := checked (by decide +kernel)
private theorem s23753x1_2 : Sum (candidate 23753) 193 76 1614 := checked (by decide +kernel)
private theorem s23753x0_2 : Sum (candidate 23753) 1 268 613 := join (a:=1) (n:=192) (m:=76) (z:=(-1001)) (w:=1614) s23753x0_1 s23753x1_2
private theorem p23753x0_1 : Sum (page 23753) 0 32 38762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23753x1_2 : Sum (page 23753) 32 32 (-31187) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23753x0_2 : Sum (page 23753) 0 64 7575 := join (a:=0) (n:=32) (m:=32) (z:=38762) (w:=(-31187)) p23753x0_1 p23753x1_2
private theorem p23753x2_3 : Sum (page 23753) 64 32 (-39889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23753x3_4 : Sum (page 23753) 96 32 28257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23753x4_5 : Sum (page 23753) 128 25 (-6203) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23753x3_5 : Sum (page 23753) 96 57 22054 := join (a:=96) (n:=32) (m:=25) (z:=28257) (w:=(-6203)) p23753x3_4 p23753x4_5
private theorem p23753x2_5 : Sum (page 23753) 64 89 (-17835) := join (a:=64) (n:=32) (m:=57) (z:=(-39889)) (w:=22054) p23753x2_3 p23753x3_5
private theorem p23753x0_5 : Sum (page 23753) 0 153 (-10260) := join (a:=0) (n:=64) (m:=89) (z:=7575) (w:=(-17835)) p23753x0_2 p23753x2_5
private theorem r23753 : Mixed 23753 23754 := rect_one (certify (K:=268) (blocks:=153) (s:=613) (t:=(-10260)) (by decide +kernel) s23753x0_2 p23753x0_5 (by decide +kernel))
private theorem g23753 : Mixed 23754 23761 := from_sparse (skip_interval (n:=7) (w:=0x402e02018100a02) (by decide +kernel))
private theorem s23761x0_1 : Sum (candidate 23761) 1 192 (-1081) := checked (by decide +kernel)
private theorem s23761x1_2 : Sum (candidate 23761) 193 76 1683 := checked (by decide +kernel)
private theorem s23761x0_2 : Sum (candidate 23761) 1 268 602 := join (a:=1) (n:=192) (m:=76) (z:=(-1081)) (w:=1683) s23761x0_1 s23761x1_2
private theorem p23761x0_1 : Sum (page 23761) 0 32 38745 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23761x1_2 : Sum (page 23761) 32 32 (-31184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23761x0_2 : Sum (page 23761) 0 64 7561 := join (a:=0) (n:=32) (m:=32) (z:=38745) (w:=(-31184)) p23761x0_1 p23761x1_2
private theorem p23761x2_3 : Sum (page 23761) 64 32 (-39891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23761x3_4 : Sum (page 23761) 96 32 28290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23761x4_5 : Sum (page 23761) 128 25 (-6209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23761x3_5 : Sum (page 23761) 96 57 22081 := join (a:=96) (n:=32) (m:=25) (z:=28290) (w:=(-6209)) p23761x3_4 p23761x4_5
private theorem p23761x2_5 : Sum (page 23761) 64 89 (-17810) := join (a:=64) (n:=32) (m:=57) (z:=(-39891)) (w:=22081) p23761x2_3 p23761x3_5
private theorem p23761x0_5 : Sum (page 23761) 0 153 (-10249) := join (a:=0) (n:=64) (m:=89) (z:=7561) (w:=(-17810)) p23761x0_2 p23761x2_5
private theorem r23761 : Mixed 23761 23762 := rect_one (certify (K:=268) (blocks:=153) (s:=602) (t:=(-10249)) (by decide +kernel) s23761x0_2 p23761x0_5 (by decide +kernel))
private theorem g23761 : Mixed 23762 23767 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s23767x0_1 : Sum (candidate 23767) 1 192 (-1094) := checked (by decide +kernel)
private theorem s23767x1_2 : Sum (candidate 23767) 193 76 1717 := checked (by decide +kernel)
private theorem s23767x0_2 : Sum (candidate 23767) 1 268 623 := join (a:=1) (n:=192) (m:=76) (z:=(-1094)) (w:=1717) s23767x0_1 s23767x1_2
private theorem p23767x0_1 : Sum (page 23767) 0 32 38746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23767x1_2 : Sum (page 23767) 32 32 (-31219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23767x0_2 : Sum (page 23767) 0 64 7527 := join (a:=0) (n:=32) (m:=32) (z:=38746) (w:=(-31219)) p23767x0_1 p23767x1_2
private theorem p23767x2_3 : Sum (page 23767) 64 32 (-39942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23767x3_4 : Sum (page 23767) 96 32 28368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23767x4_5 : Sum (page 23767) 128 25 (-6223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23767x3_5 : Sum (page 23767) 96 57 22145 := join (a:=96) (n:=32) (m:=25) (z:=28368) (w:=(-6223)) p23767x3_4 p23767x4_5
private theorem p23767x2_5 : Sum (page 23767) 64 89 (-17797) := join (a:=64) (n:=32) (m:=57) (z:=(-39942)) (w:=22145) p23767x2_3 p23767x3_5
private theorem p23767x0_5 : Sum (page 23767) 0 153 (-10270) := join (a:=0) (n:=64) (m:=89) (z:=7527) (w:=(-17797)) p23767x0_2 p23767x2_5
private theorem r23767 : Mixed 23767 23768 := rect_one (certify (K:=268) (blocks:=153) (s:=623) (t:=(-10270)) (by decide +kernel) s23767x0_2 p23767x0_5 (by decide +kernel))
private theorem g23767 : Mixed 23768 23773 := from_sparse (skip_interval (n:=5) (w:=0x4058081208) (by decide +kernel))
private theorem s23773x0_1 : Sum (candidate 23773) 1 192 (-1039) := checked (by decide +kernel)
private theorem s23773x1_2 : Sum (candidate 23773) 193 78 1531 := checked (by decide +kernel)
private theorem s23773x0_2 : Sum (candidate 23773) 1 270 492 := join (a:=1) (n:=192) (m:=78) (z:=(-1039)) (w:=1531) s23773x0_1 s23773x1_2
private theorem p23773x0_1 : Sum (page 23773) 0 32 38755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23773x1_2 : Sum (page 23773) 32 32 (-31273) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23773x0_2 : Sum (page 23773) 0 64 7482 := join (a:=0) (n:=32) (m:=32) (z:=38755) (w:=(-31273)) p23773x0_1 p23773x1_2
private theorem p23773x2_3 : Sum (page 23773) 64 32 (-39858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23773x3_4 : Sum (page 23773) 96 32 28338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23773x4_5 : Sum (page 23773) 128 24 (-13463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23773x3_5 : Sum (page 23773) 96 56 14875 := join (a:=96) (n:=32) (m:=24) (z:=28338) (w:=(-13463)) p23773x3_4 p23773x4_5
private theorem p23773x2_5 : Sum (page 23773) 64 88 (-24983) := join (a:=64) (n:=32) (m:=56) (z:=(-39858)) (w:=14875) p23773x2_3 p23773x3_5
private theorem p23773x0_5 : Sum (page 23773) 0 152 (-17501) := join (a:=0) (n:=64) (m:=88) (z:=7482) (w:=(-24983)) p23773x0_2 p23773x2_5
private theorem r23773 : Mixed 23773 23774 := rect_one (certify (K:=270) (blocks:=152) (s:=492) (t:=(-17501)) (by decide +kernel) s23773x0_2 p23773x0_5 (by decide +kernel))
private theorem g23773 : Mixed 23774 23789 := from_sparse (skip_interval (n:=15) (w:=0x103602028202202018100e02068800602) (by decide +kernel))
private theorem s23789x0_1 : Sum (candidate 23789) 1 192 (-984) := checked (by decide +kernel)
private theorem s23789x1_2 : Sum (candidate 23789) 193 78 1437 := checked (by decide +kernel)
private theorem s23789x0_2 : Sum (candidate 23789) 1 270 453 := join (a:=1) (n:=192) (m:=78) (z:=(-984)) (w:=1437) s23789x0_1 s23789x1_2
private theorem p23789x0_1 : Sum (page 23789) 0 32 38718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23789x1_2 : Sum (page 23789) 32 32 (-31134) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23789x0_2 : Sum (page 23789) 0 64 7584 := join (a:=0) (n:=32) (m:=32) (z:=38718) (w:=(-31134)) p23789x0_1 p23789x1_2
private theorem p23789x2_3 : Sum (page 23789) 64 32 (-39828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23789x3_4 : Sum (page 23789) 96 32 28192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23789x4_5 : Sum (page 23789) 128 24 (-13410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23789x3_5 : Sum (page 23789) 96 56 14782 := join (a:=96) (n:=32) (m:=24) (z:=28192) (w:=(-13410)) p23789x3_4 p23789x4_5
private theorem p23789x2_5 : Sum (page 23789) 64 88 (-25046) := join (a:=64) (n:=32) (m:=56) (z:=(-39828)) (w:=14782) p23789x2_3 p23789x3_5
private theorem p23789x0_5 : Sum (page 23789) 0 152 (-17462) := join (a:=0) (n:=64) (m:=88) (z:=7584) (w:=(-25046)) p23789x0_2 p23789x2_5
private theorem r23789 : Mixed 23789 23790 := rect_one (certify (K:=270) (blocks:=152) (s:=453) (t:=(-17462)) (by decide +kernel) s23789x0_2 p23789x0_5 (by decide +kernel))
private theorem g23789 : Mixed 23790 23801 := from_sparse (skip_interval (n:=11) (w:=0x2006021a8100a02018404a02) (by decide +kernel))
private theorem s23801x0_1 : Sum (candidate 23801) 1 192 (-936) := checked (by decide +kernel)
private theorem s23801x1_2 : Sum (candidate 23801) 193 77 1517 := checked (by decide +kernel)
private theorem s23801x0_2 : Sum (candidate 23801) 1 269 581 := join (a:=1) (n:=192) (m:=77) (z:=(-936)) (w:=1517) s23801x0_1 s23801x1_2
private theorem p23801x0_1 : Sum (page 23801) 0 32 38692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23801x1_2 : Sum (page 23801) 32 32 (-31221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23801x0_2 : Sum (page 23801) 0 64 7471 := join (a:=0) (n:=32) (m:=32) (z:=38692) (w:=(-31221)) p23801x0_1 p23801x1_2
private theorem p23801x2_3 : Sum (page 23801) 64 32 (-39780) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23801x3_4 : Sum (page 23801) 96 32 28189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23801x4_5 : Sum (page 23801) 128 24 (-13407) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23801x3_5 : Sum (page 23801) 96 56 14782 := join (a:=96) (n:=32) (m:=24) (z:=28189) (w:=(-13407)) p23801x3_4 p23801x4_5
private theorem p23801x2_5 : Sum (page 23801) 64 88 (-24998) := join (a:=64) (n:=32) (m:=56) (z:=(-39780)) (w:=14782) p23801x2_3 p23801x3_5
private theorem p23801x0_5 : Sum (page 23801) 0 152 (-17527) := join (a:=0) (n:=64) (m:=88) (z:=7471) (w:=(-24998)) p23801x0_2 p23801x2_5
private theorem r23801 : Mixed 23801 23802 := rect_one (certify (K:=269) (blocks:=152) (s:=581) (t:=(-17527)) (by decide +kernel) s23801x0_2 p23801x0_5 (by decide +kernel))
private theorem g23801 : Mixed 23802 23813 := from_sparse (skip_interval (n:=11) (w:=0x1006020e9740e02048101a02) (by decide +kernel))
private theorem s23813x0_1 : Sum (candidate 23813) 1 192 (-903) := checked (by decide +kernel)
private theorem s23813x1_2 : Sum (candidate 23813) 193 77 1464 := checked (by decide +kernel)
private theorem s23813x0_2 : Sum (candidate 23813) 1 269 561 := join (a:=1) (n:=192) (m:=77) (z:=(-903)) (w:=1464) s23813x0_1 s23813x1_2
private theorem p23813x0_1 : Sum (page 23813) 0 32 38662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23813x1_2 : Sum (page 23813) 32 32 (-31165) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23813x0_2 : Sum (page 23813) 0 64 7497 := join (a:=0) (n:=32) (m:=32) (z:=38662) (w:=(-31165)) p23813x0_1 p23813x1_2
private theorem p23813x2_3 : Sum (page 23813) 64 32 (-39794) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23813x3_4 : Sum (page 23813) 96 32 28220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23813x4_5 : Sum (page 23813) 128 24 (-13430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23813x3_5 : Sum (page 23813) 96 56 14790 := join (a:=96) (n:=32) (m:=24) (z:=28220) (w:=(-13430)) p23813x3_4 p23813x4_5
private theorem p23813x2_5 : Sum (page 23813) 64 88 (-25004) := join (a:=64) (n:=32) (m:=56) (z:=(-39794)) (w:=14790) p23813x2_3 p23813x3_5
private theorem p23813x0_5 : Sum (page 23813) 0 152 (-17507) := join (a:=0) (n:=64) (m:=88) (z:=7497) (w:=(-25004)) p23813x0_2 p23813x2_5
private theorem r23813 : Mixed 23813 23814 := rect_one (certify (K:=269) (blocks:=152) (s:=561) (t:=(-17507)) (by decide +kernel) s23813x0_2 p23813x0_5 (by decide +kernel))
private theorem g23813 : Mixed 23814 23819 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s23819x0_1 : Sum (candidate 23819) 1 192 (-945) := checked (by decide +kernel)
private theorem s23819x1_2 : Sum (candidate 23819) 193 77 1474 := checked (by decide +kernel)
private theorem s23819x0_2 : Sum (candidate 23819) 1 269 529 := join (a:=1) (n:=192) (m:=77) (z:=(-945)) (w:=1474) s23819x0_1 s23819x1_2
private theorem p23819x0_1 : Sum (page 23819) 0 32 38669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23819x1_2 : Sum (page 23819) 32 32 (-31133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23819x0_2 : Sum (page 23819) 0 64 7536 := join (a:=0) (n:=32) (m:=32) (z:=38669) (w:=(-31133)) p23819x0_1 p23819x1_2
private theorem p23819x2_3 : Sum (page 23819) 64 32 (-39816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23819x3_4 : Sum (page 23819) 96 32 28196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23819x4_5 : Sum (page 23819) 128 24 (-13391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23819x3_5 : Sum (page 23819) 96 56 14805 := join (a:=96) (n:=32) (m:=24) (z:=28196) (w:=(-13391)) p23819x3_4 p23819x4_5
private theorem p23819x2_5 : Sum (page 23819) 64 88 (-25011) := join (a:=64) (n:=32) (m:=56) (z:=(-39816)) (w:=14805) p23819x2_3 p23819x3_5
private theorem p23819x0_5 : Sum (page 23819) 0 152 (-17475) := join (a:=0) (n:=64) (m:=88) (z:=7536) (w:=(-25011)) p23819x0_2 p23819x2_5
private theorem r23819 : Mixed 23819 23820 := rect_one (certify (K:=269) (blocks:=152) (s:=529) (t:=(-17475)) (by decide +kernel) s23819x0_2 p23819x0_5 (by decide +kernel))
private theorem g23819 : Mixed 23820 23827 := from_sparse (skip_interval (n:=7) (w:=0x83210048080e04) (by decide +kernel))
private theorem s23827x0_1 : Sum (candidate 23827) 1 192 (-1112) := checked (by decide +kernel)
private theorem s23827x1_2 : Sum (candidate 23827) 193 77 1547 := checked (by decide +kernel)
private theorem s23827x0_2 : Sum (candidate 23827) 1 269 435 := join (a:=1) (n:=192) (m:=77) (z:=(-1112)) (w:=1547) s23827x0_1 s23827x1_2
private theorem p23827x0_1 : Sum (page 23827) 0 32 38640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23827x1_2 : Sum (page 23827) 32 32 (-31117) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23827x0_2 : Sum (page 23827) 0 64 7523 := join (a:=0) (n:=32) (m:=32) (z:=38640) (w:=(-31117)) p23827x0_1 p23827x1_2
private theorem p23827x2_3 : Sum (page 23827) 64 32 (-39758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23827x3_4 : Sum (page 23827) 96 32 28241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23827x4_5 : Sum (page 23827) 128 24 (-13387) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23827x3_5 : Sum (page 23827) 96 56 14854 := join (a:=96) (n:=32) (m:=24) (z:=28241) (w:=(-13387)) p23827x3_4 p23827x4_5
private theorem p23827x2_5 : Sum (page 23827) 64 88 (-24904) := join (a:=64) (n:=32) (m:=56) (z:=(-39758)) (w:=14854) p23827x2_3 p23827x3_5
private theorem p23827x0_5 : Sum (page 23827) 0 152 (-17381) := join (a:=0) (n:=64) (m:=88) (z:=7523) (w:=(-24904)) p23827x0_2 p23827x2_5
private theorem r23827 : Mixed 23827 23828 := rect_one (certify (K:=269) (blocks:=152) (s:=435) (t:=(-17381)) (by decide +kernel) s23827x0_2 p23827x0_5 (by decide +kernel))
private theorem g23827 : Mixed 23828 23831 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s23831x0_1 : Sum (candidate 23831) 1 192 (-1046) := checked (by decide +kernel)
private theorem s23831x1_2 : Sum (candidate 23831) 193 77 1494 := checked (by decide +kernel)
private theorem s23831x0_2 : Sum (candidate 23831) 1 269 448 := join (a:=1) (n:=192) (m:=77) (z:=(-1046)) (w:=1494) s23831x0_1 s23831x1_2
private theorem p23831x0_1 : Sum (page 23831) 0 32 38676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23831x1_2 : Sum (page 23831) 32 32 (-31126) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23831x0_2 : Sum (page 23831) 0 64 7550 := join (a:=0) (n:=32) (m:=32) (z:=38676) (w:=(-31126)) p23831x0_1 p23831x1_2
private theorem p23831x2_3 : Sum (page 23831) 64 32 (-39748) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23831x3_4 : Sum (page 23831) 96 32 28225 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23831x4_5 : Sum (page 23831) 128 24 (-13421) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23831x3_5 : Sum (page 23831) 96 56 14804 := join (a:=96) (n:=32) (m:=24) (z:=28225) (w:=(-13421)) p23831x3_4 p23831x4_5
private theorem p23831x2_5 : Sum (page 23831) 64 88 (-24944) := join (a:=64) (n:=32) (m:=56) (z:=(-39748)) (w:=14804) p23831x2_3 p23831x3_5
private theorem p23831x0_5 : Sum (page 23831) 0 152 (-17394) := join (a:=0) (n:=64) (m:=88) (z:=7550) (w:=(-24944)) p23831x0_2 p23831x2_5
private theorem r23831 : Mixed 23831 23832 := rect_one (certify (K:=269) (blocks:=152) (s:=448) (t:=(-17394)) (by decide +kernel) s23831x0_2 p23831x0_5 (by decide +kernel))
private theorem g23831 : Mixed 23832 23833 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s23833x0_1 : Sum (candidate 23833) 1 192 (-1007) := checked (by decide +kernel)
private theorem s23833x1_2 : Sum (candidate 23833) 193 77 1470 := checked (by decide +kernel)
private theorem s23833x0_2 : Sum (candidate 23833) 1 269 463 := join (a:=1) (n:=192) (m:=77) (z:=(-1007)) (w:=1470) s23833x0_1 s23833x1_2
private theorem p23833x0_1 : Sum (page 23833) 0 32 38624 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23833x1_2 : Sum (page 23833) 32 32 (-31078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23833x0_2 : Sum (page 23833) 0 64 7546 := join (a:=0) (n:=32) (m:=32) (z:=38624) (w:=(-31078)) p23833x0_1 p23833x1_2
private theorem p23833x2_3 : Sum (page 23833) 64 32 (-39752) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23833x3_4 : Sum (page 23833) 96 32 28202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23833x4_5 : Sum (page 23833) 128 24 (-13405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23833x3_5 : Sum (page 23833) 96 56 14797 := join (a:=96) (n:=32) (m:=24) (z:=28202) (w:=(-13405)) p23833x3_4 p23833x4_5
private theorem p23833x2_5 : Sum (page 23833) 64 88 (-24955) := join (a:=64) (n:=32) (m:=56) (z:=(-39752)) (w:=14797) p23833x2_3 p23833x3_5
private theorem p23833x0_5 : Sum (page 23833) 0 152 (-17409) := join (a:=0) (n:=64) (m:=88) (z:=7546) (w:=(-24955)) p23833x0_2 p23833x2_5
private theorem r23833 : Mixed 23833 23834 := rect_one (certify (K:=269) (blocks:=152) (s:=463) (t:=(-17409)) (by decide +kernel) s23833x0_2 p23833x0_5 (by decide +kernel))
private theorem g23833 : Mixed 23834 23857 := from_sparse (skip_interval (n:=23) (w:=0x400a0201810220203820060202810e2020d8803e023c8100602) (by decide +kernel))
private theorem s23857x0_1 : Sum (candidate 23857) 1 192 (-968) := checked (by decide +kernel)
private theorem s23857x1_2 : Sum (candidate 23857) 193 77 1492 := checked (by decide +kernel)
private theorem s23857x0_2 : Sum (candidate 23857) 1 269 524 := join (a:=1) (n:=192) (m:=77) (z:=(-968)) (w:=1492) s23857x0_1 s23857x1_2
private theorem p23857x0_1 : Sum (page 23857) 0 32 38582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23857x1_2 : Sum (page 23857) 32 32 (-31103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23857x0_2 : Sum (page 23857) 0 64 7479 := join (a:=0) (n:=32) (m:=32) (z:=38582) (w:=(-31103)) p23857x0_1 p23857x1_2
private theorem p23857x2_3 : Sum (page 23857) 64 32 (-39697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23857x3_4 : Sum (page 23857) 96 32 28164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23857x4_5 : Sum (page 23857) 128 24 (-13416) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23857x3_5 : Sum (page 23857) 96 56 14748 := join (a:=96) (n:=32) (m:=24) (z:=28164) (w:=(-13416)) p23857x3_4 p23857x4_5
private theorem p23857x2_5 : Sum (page 23857) 64 88 (-24949) := join (a:=64) (n:=32) (m:=56) (z:=(-39697)) (w:=14748) p23857x2_3 p23857x3_5
private theorem p23857x0_5 : Sum (page 23857) 0 152 (-17470) := join (a:=0) (n:=64) (m:=88) (z:=7479) (w:=(-24949)) p23857x0_2 p23857x2_5
private theorem r23857 : Mixed 23857 23858 := rect_one (certify (K:=269) (blocks:=152) (s:=524) (t:=(-17470)) (by decide +kernel) s23857x0_2 p23857x0_5 (by decide +kernel))
private theorem g23857 : Mixed 23858 23869 := from_sparse (skip_interval (n:=11) (w:=0x103a02018206202358101202) (by decide +kernel))
private theorem s23869x0_1 : Sum (candidate 23869) 1 192 (-1033) := checked (by decide +kernel)
private theorem s23869x1_2 : Sum (candidate 23869) 193 77 1544 := checked (by decide +kernel)
private theorem s23869x0_2 : Sum (candidate 23869) 1 269 511 := join (a:=1) (n:=192) (m:=77) (z:=(-1033)) (w:=1544) s23869x0_1 s23869x1_2
private theorem p23869x0_1 : Sum (page 23869) 0 32 38588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23869x1_2 : Sum (page 23869) 32 32 (-31093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23869x0_2 : Sum (page 23869) 0 64 7495 := join (a:=0) (n:=32) (m:=32) (z:=38588) (w:=(-31093)) p23869x0_1 p23869x1_2
private theorem p23869x2_3 : Sum (page 23869) 64 32 (-39726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23869x3_4 : Sum (page 23869) 96 32 28109 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23869x4_5 : Sum (page 23869) 128 24 (-13335) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23869x3_5 : Sum (page 23869) 96 56 14774 := join (a:=96) (n:=32) (m:=24) (z:=28109) (w:=(-13335)) p23869x3_4 p23869x4_5
private theorem p23869x2_5 : Sum (page 23869) 64 88 (-24952) := join (a:=64) (n:=32) (m:=56) (z:=(-39726)) (w:=14774) p23869x2_3 p23869x3_5
private theorem p23869x0_5 : Sum (page 23869) 0 152 (-17457) := join (a:=0) (n:=64) (m:=88) (z:=7495) (w:=(-24952)) p23869x0_2 p23869x2_5
private theorem r23869 : Mixed 23869 23870 := rect_one (certify (K:=269) (blocks:=152) (s:=511) (t:=(-17457)) (by decide +kernel) s23869x0_2 p23869x0_5 (by decide +kernel))
private theorem g23869 : Mixed 23870 23873 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem s23873x0_1 : Sum (candidate 23873) 1 192 (-949) := checked (by decide +kernel)
private theorem s23873x1_2 : Sum (candidate 23873) 193 77 1545 := checked (by decide +kernel)
private theorem s23873x0_2 : Sum (candidate 23873) 1 269 596 := join (a:=1) (n:=192) (m:=77) (z:=(-949)) (w:=1545) s23873x0_1 s23873x1_2
private theorem p23873x0_1 : Sum (page 23873) 0 32 38514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23873x1_2 : Sum (page 23873) 32 32 (-31103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23873x0_2 : Sum (page 23873) 0 64 7411 := join (a:=0) (n:=32) (m:=32) (z:=38514) (w:=(-31103)) p23873x0_1 p23873x1_2
private theorem p23873x2_3 : Sum (page 23873) 64 32 (-39726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23873x3_4 : Sum (page 23873) 96 32 28132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23873x4_5 : Sum (page 23873) 128 24 (-13359) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23873x3_5 : Sum (page 23873) 96 56 14773 := join (a:=96) (n:=32) (m:=24) (z:=28132) (w:=(-13359)) p23873x3_4 p23873x4_5
private theorem p23873x2_5 : Sum (page 23873) 64 88 (-24953) := join (a:=64) (n:=32) (m:=56) (z:=(-39726)) (w:=14773) p23873x2_3 p23873x3_5
private theorem p23873x0_5 : Sum (page 23873) 0 152 (-17542) := join (a:=0) (n:=64) (m:=88) (z:=7411) (w:=(-24953)) p23873x0_2 p23873x2_5
private theorem r23873 : Mixed 23873 23874 := rect_one (certify (K:=269) (blocks:=152) (s:=596) (t:=(-17542)) (by decide +kernel) s23873x0_2 p23873x0_5 (by decide +kernel))
private theorem g23873 : Mixed 23874 23879 := from_sparse (skip_interval (n:=5) (w:=0x204810fa02) (by decide +kernel))
private theorem s23879x0_1 : Sum (candidate 23879) 1 192 (-990) := checked (by decide +kernel)
private theorem s23879x1_2 : Sum (candidate 23879) 193 77 1541 := checked (by decide +kernel)
private theorem s23879x0_2 : Sum (candidate 23879) 1 269 551 := join (a:=1) (n:=192) (m:=77) (z:=(-990)) (w:=1541) s23879x0_1 s23879x1_2
private theorem p23879x0_1 : Sum (page 23879) 0 32 38647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23879x1_2 : Sum (page 23879) 32 32 (-31141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23879x0_2 : Sum (page 23879) 0 64 7506 := join (a:=0) (n:=32) (m:=32) (z:=38647) (w:=(-31141)) p23879x0_1 p23879x1_2
private theorem p23879x2_3 : Sum (page 23879) 64 32 (-39736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23879x3_4 : Sum (page 23879) 96 32 28118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23879x4_5 : Sum (page 23879) 128 24 (-13385) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23879x3_5 : Sum (page 23879) 96 56 14733 := join (a:=96) (n:=32) (m:=24) (z:=28118) (w:=(-13385)) p23879x3_4 p23879x4_5
private theorem p23879x2_5 : Sum (page 23879) 64 88 (-25003) := join (a:=64) (n:=32) (m:=56) (z:=(-39736)) (w:=14733) p23879x2_3 p23879x3_5
private theorem p23879x0_5 : Sum (page 23879) 0 152 (-17497) := join (a:=0) (n:=64) (m:=88) (z:=7506) (w:=(-25003)) p23879x0_2 p23879x2_5
private theorem r23879 : Mixed 23879 23880 := rect_one (certify (K:=269) (blocks:=152) (s:=551) (t:=(-17497)) (by decide +kernel) s23879x0_2 p23879x0_5 (by decide +kernel))
private theorem g23879 : Mixed 23880 23887 := from_sparse (skip_interval (n:=7) (w:=0x80a04018081608) (by decide +kernel))
private theorem s23887x0_1 : Sum (candidate 23887) 1 192 (-1064) := checked (by decide +kernel)
private theorem s23887x1_2 : Sum (candidate 23887) 193 76 1624 := checked (by decide +kernel)
private theorem s23887x0_2 : Sum (candidate 23887) 1 268 560 := join (a:=1) (n:=192) (m:=76) (z:=(-1064)) (w:=1624) s23887x0_1 s23887x1_2
private theorem p23887x0_1 : Sum (page 23887) 0 32 38520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23887x1_2 : Sum (page 23887) 32 32 (-31019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23887x0_2 : Sum (page 23887) 0 64 7501 := join (a:=0) (n:=32) (m:=32) (z:=38520) (w:=(-31019)) p23887x0_1 p23887x1_2
private theorem p23887x2_3 : Sum (page 23887) 64 32 (-39687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23887x3_4 : Sum (page 23887) 96 32 28105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23887x4_5 : Sum (page 23887) 128 24 (-13362) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23887x3_5 : Sum (page 23887) 96 56 14743 := join (a:=96) (n:=32) (m:=24) (z:=28105) (w:=(-13362)) p23887x3_4 p23887x4_5
private theorem p23887x2_5 : Sum (page 23887) 64 88 (-24944) := join (a:=64) (n:=32) (m:=56) (z:=(-39687)) (w:=14743) p23887x2_3 p23887x3_5
private theorem p23887x0_5 : Sum (page 23887) 0 152 (-17443) := join (a:=0) (n:=64) (m:=88) (z:=7501) (w:=(-24944)) p23887x0_2 p23887x2_5
private theorem r23887 : Mixed 23887 23888 := rect_one (certify (K:=268) (blocks:=152) (s:=560) (t:=(-17443)) (by decide +kernel) s23887x0_2 p23887x0_5 (by decide +kernel))
private theorem g23887 : Mixed 23888 23893 := from_sparse (skip_interval (n:=5) (w:=0x4038080610) (by decide +kernel))
private theorem s23893x0_1 : Sum (candidate 23893) 1 192 (-1115) := checked (by decide +kernel)
private theorem s23893x1_2 : Sum (candidate 23893) 193 76 1572 := checked (by decide +kernel)
private theorem s23893x0_2 : Sum (candidate 23893) 1 268 457 := join (a:=1) (n:=192) (m:=76) (z:=(-1115)) (w:=1572) s23893x0_1 s23893x1_2
private theorem p23893x0_1 : Sum (page 23893) 0 32 38533 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23893x1_2 : Sum (page 23893) 32 32 (-31063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23893x0_2 : Sum (page 23893) 0 64 7470 := join (a:=0) (n:=32) (m:=32) (z:=38533) (w:=(-31063)) p23893x0_1 p23893x1_2
private theorem p23893x2_3 : Sum (page 23893) 64 32 (-39605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23893x3_4 : Sum (page 23893) 96 32 28169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23893x4_5 : Sum (page 23893) 128 24 (-13374) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23893x3_5 : Sum (page 23893) 96 56 14795 := join (a:=96) (n:=32) (m:=24) (z:=28169) (w:=(-13374)) p23893x3_4 p23893x4_5
private theorem p23893x2_5 : Sum (page 23893) 64 88 (-24810) := join (a:=64) (n:=32) (m:=56) (z:=(-39605)) (w:=14795) p23893x2_3 p23893x3_5
private theorem p23893x0_5 : Sum (page 23893) 0 152 (-17340) := join (a:=0) (n:=64) (m:=88) (z:=7470) (w:=(-24810)) p23893x0_2 p23893x2_5
private theorem r23893 : Mixed 23893 23894 := rect_one (certify (K:=268) (blocks:=152) (s:=457) (t:=(-17340)) (by decide +kernel) s23893x0_2 p23893x0_5 (by decide +kernel))
private theorem g23893 : Mixed 23894 23899 := from_sparse (skip_interval (n:=5) (w:=0x20b820a202) (by decide +kernel))
private theorem s23899x0_1 : Sum (candidate 23899) 1 192 (-1155) := checked (by decide +kernel)
private theorem s23899x1_2 : Sum (candidate 23899) 193 76 1531 := checked (by decide +kernel)
private theorem s23899x0_2 : Sum (candidate 23899) 1 268 376 := join (a:=1) (n:=192) (m:=76) (z:=(-1155)) (w:=1531) s23899x0_1 s23899x1_2
private theorem p23899x0_1 : Sum (page 23899) 0 32 38483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23899x1_2 : Sum (page 23899) 32 32 (-31028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23899x0_2 : Sum (page 23899) 0 64 7455 := join (a:=0) (n:=32) (m:=32) (z:=38483) (w:=(-31028)) p23899x0_1 p23899x1_2
private theorem p23899x2_3 : Sum (page 23899) 64 32 (-39576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23899x3_4 : Sum (page 23899) 96 32 28168 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23899x4_5 : Sum (page 23899) 128 24 (-13306) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23899x3_5 : Sum (page 23899) 96 56 14862 := join (a:=96) (n:=32) (m:=24) (z:=28168) (w:=(-13306)) p23899x3_4 p23899x4_5
private theorem p23899x2_5 : Sum (page 23899) 64 88 (-24714) := join (a:=64) (n:=32) (m:=56) (z:=(-39576)) (w:=14862) p23899x2_3 p23899x3_5
private theorem p23899x0_5 : Sum (page 23899) 0 152 (-17259) := join (a:=0) (n:=64) (m:=88) (z:=7455) (w:=(-24714)) p23899x0_2 p23899x2_5
private theorem r23899 : Mixed 23899 23900 := rect_one (certify (K:=268) (blocks:=152) (s:=376) (t:=(-17259)) (by decide +kernel) s23899x0_2 p23899x0_5 (by decide +kernel))
private theorem g23899 : Mixed 23900 23909 := from_sparse (skip_interval (n:=9) (w:=0x4018080a20058080604) (by decide +kernel))
private theorem s23909x0_1 : Sum (candidate 23909) 1 192 (-1021) := checked (by decide +kernel)
private theorem s23909x1_2 : Sum (candidate 23909) 193 76 1505 := checked (by decide +kernel)
private theorem s23909x0_2 : Sum (candidate 23909) 1 268 484 := join (a:=1) (n:=192) (m:=76) (z:=(-1021)) (w:=1505) s23909x0_1 s23909x1_2
private theorem p23909x0_1 : Sum (page 23909) 0 32 38510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23909x1_2 : Sum (page 23909) 32 32 (-31011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23909x0_2 : Sum (page 23909) 0 64 7499 := join (a:=0) (n:=32) (m:=32) (z:=38510) (w:=(-31011)) p23909x0_1 p23909x1_2
private theorem p23909x2_3 : Sum (page 23909) 64 32 (-39650) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23909x3_4 : Sum (page 23909) 96 32 28156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23909x4_5 : Sum (page 23909) 128 24 (-13372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23909x3_5 : Sum (page 23909) 96 56 14784 := join (a:=96) (n:=32) (m:=24) (z:=28156) (w:=(-13372)) p23909x3_4 p23909x4_5
private theorem p23909x2_5 : Sum (page 23909) 64 88 (-24866) := join (a:=64) (n:=32) (m:=56) (z:=(-39650)) (w:=14784) p23909x2_3 p23909x3_5
private theorem p23909x0_5 : Sum (page 23909) 0 152 (-17367) := join (a:=0) (n:=64) (m:=88) (z:=7499) (w:=(-24866)) p23909x0_2 p23909x2_5
private theorem r23909 : Mixed 23909 23910 := rect_one (certify (K:=268) (blocks:=152) (s:=484) (t:=(-17367)) (by decide +kernel) s23909x0_2 p23909x0_5 (by decide +kernel))
private theorem g23909 : Mixed 23910 23911 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s23911x0_1 : Sum (candidate 23911) 1 192 (-1014) := checked (by decide +kernel)
private theorem s23911x1_2 : Sum (candidate 23911) 193 76 1491 := checked (by decide +kernel)
private theorem s23911x0_2 : Sum (candidate 23911) 1 268 477 := join (a:=1) (n:=192) (m:=76) (z:=(-1014)) (w:=1491) s23911x0_1 s23911x1_2
private theorem p23911x0_1 : Sum (page 23911) 0 32 38545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23911x1_2 : Sum (page 23911) 32 32 (-31062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23911x0_2 : Sum (page 23911) 0 64 7483 := join (a:=0) (n:=32) (m:=32) (z:=38545) (w:=(-31062)) p23911x0_1 p23911x1_2
private theorem p23911x2_3 : Sum (page 23911) 64 32 (-39665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23911x3_4 : Sum (page 23911) 96 32 28188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23911x4_5 : Sum (page 23911) 128 24 (-13366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23911x3_5 : Sum (page 23911) 96 56 14822 := join (a:=96) (n:=32) (m:=24) (z:=28188) (w:=(-13366)) p23911x3_4 p23911x4_5
private theorem p23911x2_5 : Sum (page 23911) 64 88 (-24843) := join (a:=64) (n:=32) (m:=56) (z:=(-39665)) (w:=14822) p23911x2_3 p23911x3_5
private theorem p23911x0_5 : Sum (page 23911) 0 152 (-17360) := join (a:=0) (n:=64) (m:=88) (z:=7483) (w:=(-24843)) p23911x0_2 p23911x2_5
private theorem r23911 : Mixed 23911 23912 := rect_one (certify (K:=268) (blocks:=152) (s:=477) (t:=(-17360)) (by decide +kernel) s23911x0_2 p23911x0_5 (by decide +kernel))
private theorem g23911 : Mixed 23912 23917 := from_sparse (skip_interval (n:=5) (w:=0x4028081208) (by decide +kernel))
private theorem s23917x0_1 : Sum (candidate 23917) 1 192 (-952) := checked (by decide +kernel)
private theorem s23917x1_2 : Sum (candidate 23917) 193 76 1537 := checked (by decide +kernel)
private theorem s23917x0_2 : Sum (candidate 23917) 1 268 585 := join (a:=1) (n:=192) (m:=76) (z:=(-952)) (w:=1537) s23917x0_1 s23917x1_2
private theorem p23917x0_1 : Sum (page 23917) 0 32 38413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23917x1_2 : Sum (page 23917) 32 32 (-31010) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23917x0_2 : Sum (page 23917) 0 64 7403 := join (a:=0) (n:=32) (m:=32) (z:=38413) (w:=(-31010)) p23917x0_1 p23917x1_2
private theorem p23917x2_3 : Sum (page 23917) 64 32 (-39645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23917x3_4 : Sum (page 23917) 96 32 28146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23917x4_5 : Sum (page 23917) 128 24 (-13372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23917x3_5 : Sum (page 23917) 96 56 14774 := join (a:=96) (n:=32) (m:=24) (z:=28146) (w:=(-13372)) p23917x3_4 p23917x4_5
private theorem p23917x2_5 : Sum (page 23917) 64 88 (-24871) := join (a:=64) (n:=32) (m:=56) (z:=(-39645)) (w:=14774) p23917x2_3 p23917x3_5
private theorem p23917x0_5 : Sum (page 23917) 0 152 (-17468) := join (a:=0) (n:=64) (m:=88) (z:=7403) (w:=(-24871)) p23917x0_2 p23917x2_5
private theorem r23917 : Mixed 23917 23918 := rect_one (certify (K:=268) (blocks:=152) (s:=585) (t:=(-17468)) (by decide +kernel) s23917x0_2 p23917x0_5 (by decide +kernel))
private theorem g23917 : Mixed 23918 23929 := from_sparse (skip_interval (n:=11) (w:=0x208e02018105e02098400602) (by decide +kernel))
private theorem s23929x0_1 : Sum (candidate 23929) 1 192 (-839) := checked (by decide +kernel)
private theorem s23929x1_2 : Sum (candidate 23929) 193 76 1439 := checked (by decide +kernel)
private theorem s23929x0_2 : Sum (candidate 23929) 1 268 600 := join (a:=1) (n:=192) (m:=76) (z:=(-839)) (w:=1439) s23929x0_1 s23929x1_2
private theorem p23929x0_1 : Sum (page 23929) 0 32 38460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23929x1_2 : Sum (page 23929) 32 32 (-30974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23929x0_2 : Sum (page 23929) 0 64 7486 := join (a:=0) (n:=32) (m:=32) (z:=38460) (w:=(-30974)) p23929x0_1 p23929x1_2
private theorem p23929x2_3 : Sum (page 23929) 64 32 (-39651) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23929x3_4 : Sum (page 23929) 96 32 28023 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23929x4_5 : Sum (page 23929) 128 24 (-13341) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23929x3_5 : Sum (page 23929) 96 56 14682 := join (a:=96) (n:=32) (m:=24) (z:=28023) (w:=(-13341)) p23929x3_4 p23929x4_5
private theorem p23929x2_5 : Sum (page 23929) 64 88 (-24969) := join (a:=64) (n:=32) (m:=56) (z:=(-39651)) (w:=14682) p23929x2_3 p23929x3_5
private theorem p23929x0_5 : Sum (page 23929) 0 152 (-17483) := join (a:=0) (n:=64) (m:=88) (z:=7486) (w:=(-24969)) p23929x0_2 p23929x2_5
private theorem r23929 : Mixed 23929 23930 := rect_one (certify (K:=268) (blocks:=152) (s:=600) (t:=(-17483)) (by decide +kernel) s23929x0_2 p23929x0_5 (by decide +kernel))
private theorem g23929 : Mixed 23930 23957 := from_sparse (skip_interval (n:=27) (w:=0x1006020884056020d8100e020282006022c8104a0201a000a02038101202) (by decide +kernel))
private theorem s23957x0_1 : Sum (candidate 23957) 1 192 (-968) := checked (by decide +kernel)
private theorem s23957x1_2 : Sum (candidate 23957) 193 76 1423 := checked (by decide +kernel)
private theorem s23957x0_2 : Sum (candidate 23957) 1 268 455 := join (a:=1) (n:=192) (m:=76) (z:=(-968)) (w:=1423) s23957x0_1 s23957x1_2
private theorem p23957x0_1 : Sum (page 23957) 0 32 38466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23957x1_2 : Sum (page 23957) 32 32 (-31039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23957x0_2 : Sum (page 23957) 0 64 7427 := join (a:=0) (n:=32) (m:=32) (z:=38466) (w:=(-31039)) p23957x0_1 p23957x1_2
private theorem p23957x2_3 : Sum (page 23957) 64 32 (-39577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23957x3_4 : Sum (page 23957) 96 32 28095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23957x4_5 : Sum (page 23957) 128 24 (-13283) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23957x3_5 : Sum (page 23957) 96 56 14812 := join (a:=96) (n:=32) (m:=24) (z:=28095) (w:=(-13283)) p23957x3_4 p23957x4_5
private theorem p23957x2_5 : Sum (page 23957) 64 88 (-24765) := join (a:=64) (n:=32) (m:=56) (z:=(-39577)) (w:=14812) p23957x2_3 p23957x3_5
private theorem p23957x0_5 : Sum (page 23957) 0 152 (-17338) := join (a:=0) (n:=64) (m:=88) (z:=7427) (w:=(-24765)) p23957x0_2 p23957x2_5
private theorem r23957 : Mixed 23957 23958 := rect_one (certify (K:=268) (blocks:=152) (s:=455) (t:=(-17338)) (by decide +kernel) s23957x0_2 p23957x0_5 (by decide +kernel))
private theorem g23957 : Mixed 23958 23971 := from_sparse (skip_interval (n:=13) (w:=0x2058801202028103e02018201a02) (by decide +kernel))
private theorem s23971x0_1 : Sum (candidate 23971) 1 192 (-1127) := checked (by decide +kernel)
private theorem s23971x1_2 : Sum (candidate 23971) 193 76 1508 := checked (by decide +kernel)
private theorem s23971x0_2 : Sum (candidate 23971) 1 268 381 := join (a:=1) (n:=192) (m:=76) (z:=(-1127)) (w:=1508) s23971x0_1 s23971x1_2
private theorem p23971x0_1 : Sum (page 23971) 0 32 38427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23971x1_2 : Sum (page 23971) 32 32 (-30883) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23971x0_2 : Sum (page 23971) 0 64 7544 := join (a:=0) (n:=32) (m:=32) (z:=38427) (w:=(-30883)) p23971x0_1 p23971x1_2
private theorem p23971x2_3 : Sum (page 23971) 64 32 (-39546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23971x3_4 : Sum (page 23971) 96 32 28067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23971x4_5 : Sum (page 23971) 128 24 (-13329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23971x3_5 : Sum (page 23971) 96 56 14738 := join (a:=96) (n:=32) (m:=24) (z:=28067) (w:=(-13329)) p23971x3_4 p23971x4_5
private theorem p23971x2_5 : Sum (page 23971) 64 88 (-24808) := join (a:=64) (n:=32) (m:=56) (z:=(-39546)) (w:=14738) p23971x2_3 p23971x3_5
private theorem p23971x0_5 : Sum (page 23971) 0 152 (-17264) := join (a:=0) (n:=64) (m:=88) (z:=7544) (w:=(-24808)) p23971x0_2 p23971x2_5
private theorem r23971 : Mixed 23971 23972 := rect_one (certify (K:=268) (blocks:=152) (s:=381) (t:=(-17264)) (by decide +kernel) s23971x0_2 p23971x0_5 (by decide +kernel))
private theorem g23971 : Mixed 23972 23977 := from_sparse (skip_interval (n:=5) (w:=0x80c8080604) (by decide +kernel))
private theorem s23977x0_1 : Sum (candidate 23977) 1 192 (-1115) := checked (by decide +kernel)
private theorem s23977x1_2 : Sum (candidate 23977) 193 75 1623 := checked (by decide +kernel)
private theorem s23977x0_2 : Sum (candidate 23977) 1 267 508 := join (a:=1) (n:=192) (m:=75) (z:=(-1115)) (w:=1623) s23977x0_1 s23977x1_2
private theorem p23977x0_1 : Sum (page 23977) 0 32 38445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23977x1_2 : Sum (page 23977) 32 32 (-30976) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23977x0_2 : Sum (page 23977) 0 64 7469 := join (a:=0) (n:=32) (m:=32) (z:=38445) (w:=(-30976)) p23977x0_1 p23977x1_2
private theorem p23977x2_3 : Sum (page 23977) 64 32 (-39582) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23977x3_4 : Sum (page 23977) 96 32 28072 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23977x4_5 : Sum (page 23977) 128 24 (-13287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23977x3_5 : Sum (page 23977) 96 56 14785 := join (a:=96) (n:=32) (m:=24) (z:=28072) (w:=(-13287)) p23977x3_4 p23977x4_5
private theorem p23977x2_5 : Sum (page 23977) 64 88 (-24797) := join (a:=64) (n:=32) (m:=56) (z:=(-39582)) (w:=14785) p23977x2_3 p23977x3_5
private theorem p23977x0_5 : Sum (page 23977) 0 152 (-17328) := join (a:=0) (n:=64) (m:=88) (z:=7469) (w:=(-24797)) p23977x0_2 p23977x2_5
private theorem r23977 : Mixed 23977 23978 := rect_one (certify (K:=267) (blocks:=152) (s:=508) (t:=(-17328)) (by decide +kernel) s23977x0_2 p23977x0_5 (by decide +kernel))
private theorem g23977 : Mixed 23978 23981 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s23981x0_1 : Sum (candidate 23981) 1 192 (-1088) := checked (by decide +kernel)
private theorem s23981x1_2 : Sum (candidate 23981) 193 75 1647 := checked (by decide +kernel)
private theorem s23981x0_2 : Sum (candidate 23981) 1 267 559 := join (a:=1) (n:=192) (m:=75) (z:=(-1088)) (w:=1647) s23981x0_1 s23981x1_2
private theorem p23981x0_1 : Sum (page 23981) 0 32 38413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23981x1_2 : Sum (page 23981) 32 32 (-31030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23981x0_2 : Sum (page 23981) 0 64 7383 := join (a:=0) (n:=32) (m:=32) (z:=38413) (w:=(-31030)) p23981x0_1 p23981x1_2
private theorem p23981x2_3 : Sum (page 23981) 64 32 (-39515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23981x3_4 : Sum (page 23981) 96 32 28077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23981x4_5 : Sum (page 23981) 128 24 (-13324) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23981x3_5 : Sum (page 23981) 96 56 14753 := join (a:=96) (n:=32) (m:=24) (z:=28077) (w:=(-13324)) p23981x3_4 p23981x4_5
private theorem p23981x2_5 : Sum (page 23981) 64 88 (-24762) := join (a:=64) (n:=32) (m:=56) (z:=(-39515)) (w:=14753) p23981x2_3 p23981x3_5
private theorem p23981x0_5 : Sum (page 23981) 0 152 (-17379) := join (a:=0) (n:=64) (m:=88) (z:=7383) (w:=(-24762)) p23981x0_2 p23981x2_5
private theorem r23981 : Mixed 23981 23982 := rect_one (certify (K:=267) (blocks:=152) (s:=559) (t:=(-17379)) (by decide +kernel) s23981x0_2 p23981x0_5 (by decide +kernel))
private theorem g23981 : Mixed 23982 23993 := from_sparse (skip_interval (n:=11) (w:=0x20060203810a602048403a02) (by decide +kernel))
private theorem s23993x0_1 : Sum (candidate 23993) 1 192 (-1083) := checked (by decide +kernel)
private theorem s23993x1_2 : Sum (candidate 23993) 193 75 1620 := checked (by decide +kernel)
private theorem s23993x0_2 : Sum (candidate 23993) 1 267 537 := join (a:=1) (n:=192) (m:=75) (z:=(-1083)) (w:=1620) s23993x0_1 s23993x1_2
private theorem p23993x0_1 : Sum (page 23993) 0 32 38403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23993x1_2 : Sum (page 23993) 32 32 (-30930) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23993x0_2 : Sum (page 23993) 0 64 7473 := join (a:=0) (n:=32) (m:=32) (z:=38403) (w:=(-30930)) p23993x0_1 p23993x1_2
private theorem p23993x2_3 : Sum (page 23993) 64 32 (-39487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23993x3_4 : Sum (page 23993) 96 32 27984 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23993x4_5 : Sum (page 23993) 128 24 (-13327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23993x3_5 : Sum (page 23993) 96 56 14657 := join (a:=96) (n:=32) (m:=24) (z:=27984) (w:=(-13327)) p23993x3_4 p23993x4_5
private theorem p23993x2_5 : Sum (page 23993) 64 88 (-24830) := join (a:=64) (n:=32) (m:=56) (z:=(-39487)) (w:=14657) p23993x2_3 p23993x3_5
private theorem p23993x0_5 : Sum (page 23993) 0 152 (-17357) := join (a:=0) (n:=64) (m:=88) (z:=7473) (w:=(-24830)) p23993x0_2 p23993x2_5
private theorem r23993 : Mixed 23993 23994 := rect_one (certify (K:=267) (blocks:=152) (s:=537) (t:=(-17357)) (by decide +kernel) s23993x0_2 p23993x0_5 (by decide +kernel))
private theorem g23993 : Mixed 23994 24001 := from_sparse (skip_interval (n:=7) (w:=0x100ce02018100a02) (by decide +kernel))
private theorem h0_1 : Mixed 23563 23564 := r23563
private theorem h1_2 : Mixed 23564 23567 := g23563
private theorem h2_3 : Mixed 23567 23568 := r23567
private theorem h1_3 : Mixed 23564 23568 := mixed_join (b:=23567) h1_2 h2_3
private theorem h0_3 : Mixed 23563 23568 := mixed_join (b:=23564) h0_1 h1_3
private theorem h3_4 : Mixed 23568 23581 := g23567
private theorem h4_5 : Mixed 23581 23582 := r23581
private theorem h5_6 : Mixed 23582 23593 := g23581
private theorem h4_6 : Mixed 23581 23593 := mixed_join (b:=23582) h4_5 h5_6
private theorem h3_6 : Mixed 23568 23593 := mixed_join (b:=23581) h3_4 h4_6
private theorem h0_6 : Mixed 23563 23593 := mixed_join (b:=23568) h0_3 h3_6
private theorem h6_7 : Mixed 23593 23594 := r23593
private theorem h7_8 : Mixed 23594 23599 := g23593
private theorem h8_9 : Mixed 23599 23600 := r23599
private theorem h7_9 : Mixed 23594 23600 := mixed_join (b:=23599) h7_8 h8_9
private theorem h6_9 : Mixed 23593 23600 := mixed_join (b:=23594) h6_7 h7_9
private theorem h9_10 : Mixed 23600 23603 := g23599
private theorem h10_11 : Mixed 23603 23604 := r23603
private theorem h11_12 : Mixed 23604 23609 := g23603
private theorem h10_12 : Mixed 23603 23609 := mixed_join (b:=23604) h10_11 h11_12
private theorem h9_12 : Mixed 23600 23609 := mixed_join (b:=23603) h9_10 h10_12
private theorem h6_12 : Mixed 23593 23609 := mixed_join (b:=23600) h6_9 h9_12
private theorem h0_12 : Mixed 23563 23609 := mixed_join (b:=23593) h0_6 h6_12
private theorem h12_13 : Mixed 23609 23610 := r23609
private theorem h13_14 : Mixed 23610 23623 := g23609
private theorem h14_15 : Mixed 23623 23624 := r23623
private theorem h13_15 : Mixed 23610 23624 := mixed_join (b:=23623) h13_14 h14_15
private theorem h12_15 : Mixed 23609 23624 := mixed_join (b:=23610) h12_13 h13_15
private theorem h15_16 : Mixed 23624 23627 := g23623
private theorem h16_17 : Mixed 23627 23628 := r23627
private theorem h17_18 : Mixed 23628 23629 := g23627
private theorem h16_18 : Mixed 23627 23629 := mixed_join (b:=23628) h16_17 h17_18
private theorem h15_18 : Mixed 23624 23629 := mixed_join (b:=23627) h15_16 h16_18
private theorem h12_18 : Mixed 23609 23629 := mixed_join (b:=23624) h12_15 h15_18
private theorem h18_19 : Mixed 23629 23630 := r23629
private theorem h19_20 : Mixed 23630 23633 := g23629
private theorem h20_21 : Mixed 23633 23634 := r23633
private theorem h19_21 : Mixed 23630 23634 := mixed_join (b:=23633) h19_20 h20_21
private theorem h18_21 : Mixed 23629 23634 := mixed_join (b:=23630) h18_19 h19_21
private theorem h21_22 : Mixed 23634 23663 := g23633
private theorem h22_23 : Mixed 23663 23664 := r23663
private theorem h23_24 : Mixed 23664 23669 := g23663
private theorem h22_24 : Mixed 23663 23669 := mixed_join (b:=23664) h22_23 h23_24
private theorem h21_24 : Mixed 23634 23669 := mixed_join (b:=23663) h21_22 h22_24
private theorem h18_24 : Mixed 23629 23669 := mixed_join (b:=23634) h18_21 h21_24
private theorem h12_24 : Mixed 23609 23669 := mixed_join (b:=23629) h12_18 h18_24
private theorem h0_24 : Mixed 23563 23669 := mixed_join (b:=23609) h0_12 h12_24
private theorem h24_25 : Mixed 23669 23670 := r23669
private theorem h25_26 : Mixed 23670 23671 := g23669
private theorem h26_27 : Mixed 23671 23672 := r23671
private theorem h25_27 : Mixed 23670 23672 := mixed_join (b:=23671) h25_26 h26_27
private theorem h24_27 : Mixed 23669 23672 := mixed_join (b:=23670) h24_25 h25_27
private theorem h27_28 : Mixed 23672 23677 := g23671
private theorem h28_29 : Mixed 23677 23678 := r23677
private theorem h29_30 : Mixed 23678 23687 := g23677
private theorem h28_30 : Mixed 23677 23687 := mixed_join (b:=23678) h28_29 h29_30
private theorem h27_30 : Mixed 23672 23687 := mixed_join (b:=23677) h27_28 h28_30
private theorem h24_30 : Mixed 23669 23687 := mixed_join (b:=23672) h24_27 h27_30
private theorem h30_31 : Mixed 23687 23688 := r23687
private theorem h31_32 : Mixed 23688 23689 := g23687
private theorem h32_33 : Mixed 23689 23690 := r23689
private theorem h31_33 : Mixed 23688 23690 := mixed_join (b:=23689) h31_32 h32_33
private theorem h30_33 : Mixed 23687 23690 := mixed_join (b:=23688) h30_31 h31_33
private theorem h33_34 : Mixed 23690 23719 := g23689
private theorem h34_35 : Mixed 23719 23720 := r23719
private theorem h35_36 : Mixed 23720 23741 := g23719
private theorem h34_36 : Mixed 23719 23741 := mixed_join (b:=23720) h34_35 h35_36
private theorem h33_36 : Mixed 23690 23741 := mixed_join (b:=23719) h33_34 h34_36
private theorem h30_36 : Mixed 23687 23741 := mixed_join (b:=23690) h30_33 h33_36
private theorem h24_36 : Mixed 23669 23741 := mixed_join (b:=23687) h24_30 h30_36
private theorem h36_37 : Mixed 23741 23742 := r23741
private theorem h37_38 : Mixed 23742 23743 := g23741
private theorem h38_39 : Mixed 23743 23744 := r23743
private theorem h37_39 : Mixed 23742 23744 := mixed_join (b:=23743) h37_38 h38_39
private theorem h36_39 : Mixed 23741 23744 := mixed_join (b:=23742) h36_37 h37_39
private theorem h39_40 : Mixed 23744 23747 := g23743
private theorem h40_41 : Mixed 23747 23748 := r23747
private theorem h41_42 : Mixed 23748 23753 := g23747
private theorem h40_42 : Mixed 23747 23753 := mixed_join (b:=23748) h40_41 h41_42
private theorem h39_42 : Mixed 23744 23753 := mixed_join (b:=23747) h39_40 h40_42
private theorem h36_42 : Mixed 23741 23753 := mixed_join (b:=23744) h36_39 h39_42
private theorem h42_43 : Mixed 23753 23754 := r23753
private theorem h43_44 : Mixed 23754 23761 := g23753
private theorem h44_45 : Mixed 23761 23762 := r23761
private theorem h43_45 : Mixed 23754 23762 := mixed_join (b:=23761) h43_44 h44_45
private theorem h42_45 : Mixed 23753 23762 := mixed_join (b:=23754) h42_43 h43_45
private theorem h45_46 : Mixed 23762 23767 := g23761
private theorem h46_47 : Mixed 23767 23768 := r23767
private theorem h47_48 : Mixed 23768 23773 := g23767
private theorem h46_48 : Mixed 23767 23773 := mixed_join (b:=23768) h46_47 h47_48
private theorem h45_48 : Mixed 23762 23773 := mixed_join (b:=23767) h45_46 h46_48
private theorem h42_48 : Mixed 23753 23773 := mixed_join (b:=23762) h42_45 h45_48
private theorem h36_48 : Mixed 23741 23773 := mixed_join (b:=23753) h36_42 h42_48
private theorem h24_48 : Mixed 23669 23773 := mixed_join (b:=23741) h24_36 h36_48
private theorem h0_48 : Mixed 23563 23773 := mixed_join (b:=23669) h0_24 h24_48
private theorem h48_49 : Mixed 23773 23774 := r23773
private theorem h49_50 : Mixed 23774 23789 := g23773
private theorem h50_51 : Mixed 23789 23790 := r23789
private theorem h49_51 : Mixed 23774 23790 := mixed_join (b:=23789) h49_50 h50_51
private theorem h48_51 : Mixed 23773 23790 := mixed_join (b:=23774) h48_49 h49_51
private theorem h51_52 : Mixed 23790 23801 := g23789
private theorem h52_53 : Mixed 23801 23802 := r23801
private theorem h53_54 : Mixed 23802 23813 := g23801
private theorem h52_54 : Mixed 23801 23813 := mixed_join (b:=23802) h52_53 h53_54
private theorem h51_54 : Mixed 23790 23813 := mixed_join (b:=23801) h51_52 h52_54
private theorem h48_54 : Mixed 23773 23813 := mixed_join (b:=23790) h48_51 h51_54
private theorem h54_55 : Mixed 23813 23814 := r23813
private theorem h55_56 : Mixed 23814 23819 := g23813
private theorem h56_57 : Mixed 23819 23820 := r23819
private theorem h55_57 : Mixed 23814 23820 := mixed_join (b:=23819) h55_56 h56_57
private theorem h54_57 : Mixed 23813 23820 := mixed_join (b:=23814) h54_55 h55_57
private theorem h57_58 : Mixed 23820 23827 := g23819
private theorem h58_59 : Mixed 23827 23828 := r23827
private theorem h59_60 : Mixed 23828 23831 := g23827
private theorem h58_60 : Mixed 23827 23831 := mixed_join (b:=23828) h58_59 h59_60
private theorem h57_60 : Mixed 23820 23831 := mixed_join (b:=23827) h57_58 h58_60
private theorem h54_60 : Mixed 23813 23831 := mixed_join (b:=23820) h54_57 h57_60
private theorem h48_60 : Mixed 23773 23831 := mixed_join (b:=23813) h48_54 h54_60
private theorem h60_61 : Mixed 23831 23832 := r23831
private theorem h61_62 : Mixed 23832 23833 := g23831
private theorem h62_63 : Mixed 23833 23834 := r23833
private theorem h61_63 : Mixed 23832 23834 := mixed_join (b:=23833) h61_62 h62_63
private theorem h60_63 : Mixed 23831 23834 := mixed_join (b:=23832) h60_61 h61_63
private theorem h63_64 : Mixed 23834 23857 := g23833
private theorem h64_65 : Mixed 23857 23858 := r23857
private theorem h65_66 : Mixed 23858 23869 := g23857
private theorem h64_66 : Mixed 23857 23869 := mixed_join (b:=23858) h64_65 h65_66
private theorem h63_66 : Mixed 23834 23869 := mixed_join (b:=23857) h63_64 h64_66
private theorem h60_66 : Mixed 23831 23869 := mixed_join (b:=23834) h60_63 h63_66
private theorem h66_67 : Mixed 23869 23870 := r23869
private theorem h67_68 : Mixed 23870 23873 := g23869
private theorem h68_69 : Mixed 23873 23874 := r23873
private theorem h67_69 : Mixed 23870 23874 := mixed_join (b:=23873) h67_68 h68_69
private theorem h66_69 : Mixed 23869 23874 := mixed_join (b:=23870) h66_67 h67_69
private theorem h69_70 : Mixed 23874 23879 := g23873
private theorem h70_71 : Mixed 23879 23880 := r23879
private theorem h71_72 : Mixed 23880 23887 := g23879
private theorem h70_72 : Mixed 23879 23887 := mixed_join (b:=23880) h70_71 h71_72
private theorem h69_72 : Mixed 23874 23887 := mixed_join (b:=23879) h69_70 h70_72
private theorem h66_72 : Mixed 23869 23887 := mixed_join (b:=23874) h66_69 h69_72
private theorem h60_72 : Mixed 23831 23887 := mixed_join (b:=23869) h60_66 h66_72
private theorem h48_72 : Mixed 23773 23887 := mixed_join (b:=23831) h48_60 h60_72
private theorem h72_73 : Mixed 23887 23888 := r23887
private theorem h73_74 : Mixed 23888 23893 := g23887
private theorem h74_75 : Mixed 23893 23894 := r23893
private theorem h73_75 : Mixed 23888 23894 := mixed_join (b:=23893) h73_74 h74_75
private theorem h72_75 : Mixed 23887 23894 := mixed_join (b:=23888) h72_73 h73_75
private theorem h75_76 : Mixed 23894 23899 := g23893
private theorem h76_77 : Mixed 23899 23900 := r23899
private theorem h77_78 : Mixed 23900 23909 := g23899
private theorem h76_78 : Mixed 23899 23909 := mixed_join (b:=23900) h76_77 h77_78
private theorem h75_78 : Mixed 23894 23909 := mixed_join (b:=23899) h75_76 h76_78
private theorem h72_78 : Mixed 23887 23909 := mixed_join (b:=23894) h72_75 h75_78
private theorem h78_79 : Mixed 23909 23910 := r23909
private theorem h79_80 : Mixed 23910 23911 := g23909
private theorem h80_81 : Mixed 23911 23912 := r23911
private theorem h79_81 : Mixed 23910 23912 := mixed_join (b:=23911) h79_80 h80_81
private theorem h78_81 : Mixed 23909 23912 := mixed_join (b:=23910) h78_79 h79_81
private theorem h81_82 : Mixed 23912 23917 := g23911
private theorem h82_83 : Mixed 23917 23918 := r23917
private theorem h83_84 : Mixed 23918 23929 := g23917
private theorem h82_84 : Mixed 23917 23929 := mixed_join (b:=23918) h82_83 h83_84
private theorem h81_84 : Mixed 23912 23929 := mixed_join (b:=23917) h81_82 h82_84
private theorem h78_84 : Mixed 23909 23929 := mixed_join (b:=23912) h78_81 h81_84
private theorem h72_84 : Mixed 23887 23929 := mixed_join (b:=23909) h72_78 h78_84
private theorem h84_85 : Mixed 23929 23930 := r23929
private theorem h85_86 : Mixed 23930 23957 := g23929
private theorem h86_87 : Mixed 23957 23958 := r23957
private theorem h85_87 : Mixed 23930 23958 := mixed_join (b:=23957) h85_86 h86_87
private theorem h84_87 : Mixed 23929 23958 := mixed_join (b:=23930) h84_85 h85_87
private theorem h87_88 : Mixed 23958 23971 := g23957
private theorem h88_89 : Mixed 23971 23972 := r23971
private theorem h89_90 : Mixed 23972 23977 := g23971
private theorem h88_90 : Mixed 23971 23977 := mixed_join (b:=23972) h88_89 h89_90
private theorem h87_90 : Mixed 23958 23977 := mixed_join (b:=23971) h87_88 h88_90
private theorem h84_90 : Mixed 23929 23977 := mixed_join (b:=23958) h84_87 h87_90
private theorem h90_91 : Mixed 23977 23978 := r23977
private theorem h91_92 : Mixed 23978 23981 := g23977
private theorem h92_93 : Mixed 23981 23982 := r23981
private theorem h91_93 : Mixed 23978 23982 := mixed_join (b:=23981) h91_92 h92_93
private theorem h90_93 : Mixed 23977 23982 := mixed_join (b:=23978) h90_91 h91_93
private theorem h93_94 : Mixed 23982 23993 := g23981
private theorem h94_95 : Mixed 23993 23994 := r23993
private theorem h95_96 : Mixed 23994 24001 := g23993
private theorem h94_96 : Mixed 23993 24001 := mixed_join (b:=23994) h94_95 h95_96
private theorem h93_96 : Mixed 23982 24001 := mixed_join (b:=23993) h93_94 h94_96
private theorem h90_96 : Mixed 23977 24001 := mixed_join (b:=23982) h90_93 h93_96
private theorem h84_96 : Mixed 23929 24001 := mixed_join (b:=23977) h84_90 h90_96
private theorem h72_96 : Mixed 23887 24001 := mixed_join (b:=23929) h72_84 h84_96
private theorem h48_96 : Mixed 23773 24001 := mixed_join (b:=23887) h48_72 h72_96
private theorem h0_96 : Mixed 23563 24001 := mixed_join (b:=23773) h0_48 h48_96
public theorem rows : Mixed 23563 24001 := h0_96
end ButheNumeric.Rect.RectGroup056
