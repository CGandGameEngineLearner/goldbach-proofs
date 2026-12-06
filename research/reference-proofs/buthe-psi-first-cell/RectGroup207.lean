module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup207
private theorem s102647x0_1 : Sum (candidate 102647) 1 128 (-439) := checked (by decide +kernel)
private theorem p102647x0_1 : Sum (page 102647) 0 32 8983 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102647x1_2 : Sum (page 102647) 32 32 (-7241) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102647x2_3 : Sum (page 102647) 64 10 (-1046) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102647x1_3 : Sum (page 102647) 32 42 (-8287) := join (a:=32) (n:=32) (m:=10) (z:=(-7241)) (w:=(-1046)) p102647x1_2 p102647x2_3
private theorem p102647x0_3 : Sum (page 102647) 0 74 696 := join (a:=0) (n:=32) (m:=42) (z:=8983) (w:=(-8287)) p102647x0_1 p102647x1_3
private theorem r102647 : Mixed 102647 102648 := rect_one (certify (K:=128) (blocks:=74) (s:=(-439)) (t:=696) (by decide +kernel) s102647x0_1 p102647x0_3 (by decide +kernel))
private theorem g102647 : Mixed 102648 102653 := from_sparse (skip_interval (n:=5) (w:=0x4018082e08) (by decide +kernel))
private theorem s102653x0_1 : Sum (candidate 102653) 1 128 (-441) := checked (by decide +kernel)
private theorem p102653x0_1 : Sum (page 102653) 0 32 8971 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102653x1_2 : Sum (page 102653) 32 32 (-7236) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102653x2_3 : Sum (page 102653) 64 10 (-1037) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102653x1_3 : Sum (page 102653) 32 42 (-8273) := join (a:=32) (n:=32) (m:=10) (z:=(-7236)) (w:=(-1037)) p102653x1_2 p102653x2_3
private theorem p102653x0_3 : Sum (page 102653) 0 74 698 := join (a:=0) (n:=32) (m:=42) (z:=8971) (w:=(-8273)) p102653x0_1 p102653x1_3
private theorem r102653 : Mixed 102653 102654 := rect_one (certify (K:=128) (blocks:=74) (s:=(-441)) (t:=698) (by decide +kernel) s102653x0_1 p102653x0_3 (by decide +kernel))
private theorem g102653 : Mixed 102654 102667 := from_sparse (skip_interval (n:=13) (w:=0x202820120206811f60201c000a02) (by decide +kernel))
private theorem s102667x0_1 : Sum (candidate 102667) 1 128 (-450) := checked (by decide +kernel)
private theorem p102667x0_1 : Sum (page 102667) 0 32 8969 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102667x1_2 : Sum (page 102667) 32 32 (-7238) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102667x2_3 : Sum (page 102667) 64 10 (-1024) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102667x1_3 : Sum (page 102667) 32 42 (-8262) := join (a:=32) (n:=32) (m:=10) (z:=(-7238)) (w:=(-1024)) p102667x1_2 p102667x2_3
private theorem p102667x0_3 : Sum (page 102667) 0 74 707 := join (a:=0) (n:=32) (m:=42) (z:=8969) (w:=(-8262)) p102667x0_1 p102667x1_3
private theorem r102667 : Mixed 102667 102668 := rect_one (certify (K:=128) (blocks:=74) (s:=(-450)) (t:=707) (by decide +kernel) s102667x0_1 p102667x0_3 (by decide +kernel))
private theorem g102667 : Mixed 102668 102673 := from_sparse (skip_interval (n:=5) (w:=0x10298080604) (by decide +kernel))
private theorem s102673x0_1 : Sum (candidate 102673) 1 128 (-440) := checked (by decide +kernel)
private theorem p102673x0_1 : Sum (page 102673) 0 32 8964 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102673x1_2 : Sum (page 102673) 32 32 (-7237) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102673x2_3 : Sum (page 102673) 64 10 (-1030) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102673x1_3 : Sum (page 102673) 32 42 (-8267) := join (a:=32) (n:=32) (m:=10) (z:=(-7237)) (w:=(-1030)) p102673x1_2 p102673x2_3
private theorem p102673x0_3 : Sum (page 102673) 0 74 697 := join (a:=0) (n:=32) (m:=42) (z:=8964) (w:=(-8267)) p102673x0_1 p102673x1_3
private theorem r102673 : Mixed 102673 102674 := rect_one (certify (K:=128) (blocks:=74) (s:=(-440)) (t:=697) (by decide +kernel) s102673x0_1 p102673x0_3 (by decide +kernel))
private theorem g102673 : Mixed 102674 102677 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s102677x0_1 : Sum (candidate 102677) 1 128 (-470) := checked (by decide +kernel)
private theorem p102677x0_1 : Sum (page 102677) 0 32 8999 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102677x1_2 : Sum (page 102677) 32 32 (-7243) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102677x2_3 : Sum (page 102677) 64 10 (-1029) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102677x1_3 : Sum (page 102677) 32 42 (-8272) := join (a:=32) (n:=32) (m:=10) (z:=(-7243)) (w:=(-1029)) p102677x1_2 p102677x2_3
private theorem p102677x0_3 : Sum (page 102677) 0 74 727 := join (a:=0) (n:=32) (m:=42) (z:=8999) (w:=(-8272)) p102677x0_1 p102677x1_3
private theorem r102677 : Mixed 102677 102678 := rect_one (certify (K:=128) (blocks:=74) (s:=(-470)) (t:=727) (by decide +kernel) s102677x0_1 p102677x0_3 (by decide +kernel))
private theorem g102677 : Mixed 102678 102679 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s102679x0_1 : Sum (candidate 102679) 1 128 (-456) := checked (by decide +kernel)
private theorem p102679x0_1 : Sum (page 102679) 0 32 9002 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102679x1_2 : Sum (page 102679) 32 32 (-7259) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102679x2_3 : Sum (page 102679) 64 10 (-1030) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102679x1_3 : Sum (page 102679) 32 42 (-8289) := join (a:=32) (n:=32) (m:=10) (z:=(-7259)) (w:=(-1030)) p102679x1_2 p102679x2_3
private theorem p102679x0_3 : Sum (page 102679) 0 74 713 := join (a:=0) (n:=32) (m:=42) (z:=9002) (w:=(-8289)) p102679x0_1 p102679x1_3
private theorem r102679 : Mixed 102679 102680 := rect_one (certify (K:=128) (blocks:=74) (s:=(-456)) (t:=713) (by decide +kernel) s102679x0_1 p102679x0_3 (by decide +kernel))
private theorem g102679 : Mixed 102680 102701 := from_sparse (skip_interval (n:=21) (w:=0x4048080e08028080604338083a20018080a04038083608) (by decide +kernel))
private theorem s102701x0_1 : Sum (candidate 102701) 1 128 (-418) := checked (by decide +kernel)
private theorem p102701x0_1 : Sum (page 102701) 0 32 8996 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102701x1_2 : Sum (page 102701) 32 32 (-7268) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102701x2_3 : Sum (page 102701) 64 10 (-1053) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102701x1_3 : Sum (page 102701) 32 42 (-8321) := join (a:=32) (n:=32) (m:=10) (z:=(-7268)) (w:=(-1053)) p102701x1_2 p102701x2_3
private theorem p102701x0_3 : Sum (page 102701) 0 74 675 := join (a:=0) (n:=32) (m:=42) (z:=8996) (w:=(-8321)) p102701x0_1 p102701x1_3
private theorem r102701 : Mixed 102701 102702 := rect_one (certify (K:=128) (blocks:=74) (s:=(-418)) (t:=675) (by decide +kernel) s102701x0_1 p102701x0_3 (by decide +kernel))
private theorem g102701 : Mixed 102702 102761 := from_sparse (skip_interval (n:=59) (w:=0x200602698100a0204880160212810060202820fe02018100e022384036020981022020182056020c8100602459007602048100a02068200602878101602018403e02) (by decide +kernel))
private theorem s102761x0_1 : Sum (candidate 102761) 1 128 (-443) := checked (by decide +kernel)
private theorem p102761x0_1 : Sum (page 102761) 0 32 8994 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102761x1_2 : Sum (page 102761) 32 32 (-7218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102761x2_3 : Sum (page 102761) 64 10 (-1076) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102761x1_3 : Sum (page 102761) 32 42 (-8294) := join (a:=32) (n:=32) (m:=10) (z:=(-7218)) (w:=(-1076)) p102761x1_2 p102761x2_3
private theorem p102761x0_3 : Sum (page 102761) 0 74 700 := join (a:=0) (n:=32) (m:=42) (z:=8994) (w:=(-8294)) p102761x0_1 p102761x1_3
private theorem r102761 : Mixed 102761 102762 := rect_one (certify (K:=128) (blocks:=74) (s:=(-443)) (t:=700) (by decide +kernel) s102761x0_1 p102761x0_3 (by decide +kernel))
private theorem g102761 : Mixed 102762 102763 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s102763x0_1 : Sum (candidate 102763) 1 128 (-437) := checked (by decide +kernel)
private theorem p102763x0_1 : Sum (page 102763) 0 32 9008 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102763x1_2 : Sum (page 102763) 32 32 (-7236) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102763x2_3 : Sum (page 102763) 64 10 (-1078) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102763x1_3 : Sum (page 102763) 32 42 (-8314) := join (a:=32) (n:=32) (m:=10) (z:=(-7236)) (w:=(-1078)) p102763x1_2 p102763x2_3
private theorem p102763x0_3 : Sum (page 102763) 0 74 694 := join (a:=0) (n:=32) (m:=42) (z:=9008) (w:=(-8314)) p102763x0_1 p102763x1_3
private theorem r102763 : Mixed 102763 102764 := rect_one (certify (K:=128) (blocks:=74) (s:=(-437)) (t:=694) (by decide +kernel) s102763x0_1 p102763x0_3 (by decide +kernel))
private theorem g102763 : Mixed 102764 102769 := from_sparse (skip_interval (n:=5) (w:=0x10038080604) (by decide +kernel))
private theorem s102769x0_1 : Sum (candidate 102769) 1 128 (-407) := checked (by decide +kernel)
private theorem p102769x0_1 : Sum (page 102769) 0 32 8984 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102769x1_2 : Sum (page 102769) 32 32 (-7237) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102769x2_3 : Sum (page 102769) 64 10 (-1083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102769x1_3 : Sum (page 102769) 32 42 (-8320) := join (a:=32) (n:=32) (m:=10) (z:=(-7237)) (w:=(-1083)) p102769x1_2 p102769x2_3
private theorem p102769x0_3 : Sum (page 102769) 0 74 664 := join (a:=0) (n:=32) (m:=42) (z:=8984) (w:=(-8320)) p102769x0_1 p102769x1_3
private theorem r102769 : Mixed 102769 102770 := rect_one (certify (K:=128) (blocks:=74) (s:=(-407)) (t:=664) (by decide +kernel) s102769x0_1 p102769x0_3 (by decide +kernel))
private theorem g102769 : Mixed 102770 102793 := from_sparse (skip_interval (n:=23) (w:=0x201a02178102e0202a000602038109e02018203202058101202) (by decide +kernel))
private theorem s102793x0_1 : Sum (candidate 102793) 1 128 (-339) := checked (by decide +kernel)
private theorem p102793x0_1 : Sum (page 102793) 0 32 8940 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102793x1_2 : Sum (page 102793) 32 32 (-7258) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102793x2_3 : Sum (page 102793) 64 10 (-1086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102793x1_3 : Sum (page 102793) 32 42 (-8344) := join (a:=32) (n:=32) (m:=10) (z:=(-7258)) (w:=(-1086)) p102793x1_2 p102793x2_3
private theorem p102793x0_3 : Sum (page 102793) 0 74 596 := join (a:=0) (n:=32) (m:=42) (z:=8940) (w:=(-8344)) p102793x0_1 p102793x1_3
private theorem r102793 : Mixed 102793 102794 := rect_one (certify (K:=128) (blocks:=74) (s:=(-339)) (t:=596) (by decide +kernel) s102793x0_1 p102793x0_3 (by decide +kernel))
private theorem g102793 : Mixed 102794 102797 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s102797x0_1 : Sum (candidate 102797) 1 128 (-333) := checked (by decide +kernel)
private theorem p102797x0_1 : Sum (page 102797) 0 32 8918 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102797x1_2 : Sum (page 102797) 32 32 (-7235) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102797x2_3 : Sum (page 102797) 64 10 (-1093) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102797x1_3 : Sum (page 102797) 32 42 (-8328) := join (a:=32) (n:=32) (m:=10) (z:=(-7235)) (w:=(-1093)) p102797x1_2 p102797x2_3
private theorem p102797x0_3 : Sum (page 102797) 0 74 590 := join (a:=0) (n:=32) (m:=42) (z:=8918) (w:=(-8328)) p102797x0_1 p102797x1_3
private theorem r102797 : Mixed 102797 102798 := rect_one (certify (K:=128) (blocks:=74) (s:=(-333)) (t:=590) (by decide +kernel) s102797x0_1 p102797x0_3 (by decide +kernel))
private theorem g102797 : Mixed 102798 102811 := from_sparse (skip_interval (n:=13) (w:=0x203820120202811be02018402202) (by decide +kernel))
private theorem s102811x0_1 : Sum (candidate 102811) 1 128 (-344) := checked (by decide +kernel)
private theorem p102811x0_1 : Sum (page 102811) 0 32 8918 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102811x1_2 : Sum (page 102811) 32 32 (-7226) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102811x2_3 : Sum (page 102811) 64 10 (-1091) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102811x1_3 : Sum (page 102811) 32 42 (-8317) := join (a:=32) (n:=32) (m:=10) (z:=(-7226)) (w:=(-1091)) p102811x1_2 p102811x2_3
private theorem p102811x0_3 : Sum (page 102811) 0 74 601 := join (a:=0) (n:=32) (m:=42) (z:=8918) (w:=(-8317)) p102811x0_1 p102811x1_3
private theorem r102811 : Mixed 102811 102812 := rect_one (certify (K:=128) (blocks:=74) (s:=(-344)) (t:=601) (by decide +kernel) s102811x0_1 p102811x0_3 (by decide +kernel))
private theorem g102811 : Mixed 102812 102829 := from_sparse (skip_interval (n:=17) (w:=0x435808120803809ca04018081620028080604) (by decide +kernel))
private theorem s102829x0_1 : Sum (candidate 102829) 1 128 (-346) := checked (by decide +kernel)
private theorem p102829x0_1 : Sum (page 102829) 0 32 8889 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102829x1_2 : Sum (page 102829) 32 32 (-7212) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102829x2_3 : Sum (page 102829) 64 10 (-1074) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102829x1_3 : Sum (page 102829) 32 42 (-8286) := join (a:=32) (n:=32) (m:=10) (z:=(-7212)) (w:=(-1074)) p102829x1_2 p102829x2_3
private theorem p102829x0_3 : Sum (page 102829) 0 74 603 := join (a:=0) (n:=32) (m:=42) (z:=8889) (w:=(-8286)) p102829x0_1 p102829x1_3
private theorem r102829 : Mixed 102829 102830 := rect_one (certify (K:=128) (blocks:=74) (s:=(-346)) (t:=603) (by decide +kernel) s102829x0_1 p102829x0_3 (by decide +kernel))
private theorem g102829 : Mixed 102830 102841 := from_sparse (skip_interval (n:=11) (w:=0x201602018100a02088400602) (by decide +kernel))
private theorem s102841x0_1 : Sum (candidate 102841) 1 128 (-360) := checked (by decide +kernel)
private theorem p102841x0_1 : Sum (page 102841) 0 32 8920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102841x1_2 : Sum (page 102841) 32 32 (-7215) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102841x2_3 : Sum (page 102841) 64 10 (-1088) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102841x1_3 : Sum (page 102841) 32 42 (-8303) := join (a:=32) (n:=32) (m:=10) (z:=(-7215)) (w:=(-1088)) p102841x1_2 p102841x2_3
private theorem p102841x0_3 : Sum (page 102841) 0 74 617 := join (a:=0) (n:=32) (m:=42) (z:=8920) (w:=(-8303)) p102841x0_1 p102841x1_3
private theorem r102841 : Mixed 102841 102842 := rect_one (certify (K:=128) (blocks:=74) (s:=(-360)) (t:=617) (by decide +kernel) s102841x0_1 p102841x0_3 (by decide +kernel))
private theorem g102841 : Mixed 102842 102859 := from_sparse (skip_interval (n:=17) (w:=0x2248200602518106202019002602028103602) (by decide +kernel))
private theorem s102859x0_1 : Sum (candidate 102859) 1 128 (-360) := checked (by decide +kernel)
private theorem p102859x0_1 : Sum (page 102859) 0 32 8895 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102859x1_2 : Sum (page 102859) 32 32 (-7196) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102859x2_3 : Sum (page 102859) 64 10 (-1082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102859x1_3 : Sum (page 102859) 32 42 (-8278) := join (a:=32) (n:=32) (m:=10) (z:=(-7196)) (w:=(-1082)) p102859x1_2 p102859x2_3
private theorem p102859x0_3 : Sum (page 102859) 0 74 617 := join (a:=0) (n:=32) (m:=42) (z:=8895) (w:=(-8278)) p102859x0_1 p102859x1_3
private theorem r102859 : Mixed 102859 102860 := rect_one (certify (K:=128) (blocks:=74) (s:=(-360)) (t:=617) (by decide +kernel) s102859x0_1 p102859x0_3 (by decide +kernel))
private theorem g102859 : Mixed 102860 102871 := from_sparse (skip_interval (n:=11) (w:=0x81a04018080a100e8081204) (by decide +kernel))
private theorem s102871x0_1 : Sum (candidate 102871) 1 128 (-369) := checked (by decide +kernel)
private theorem p102871x0_1 : Sum (page 102871) 0 32 8926 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102871x1_2 : Sum (page 102871) 32 32 (-7214) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102871x2_3 : Sum (page 102871) 64 10 (-1086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102871x1_3 : Sum (page 102871) 32 42 (-8300) := join (a:=32) (n:=32) (m:=10) (z:=(-7214)) (w:=(-1086)) p102871x1_2 p102871x2_3
private theorem p102871x0_3 : Sum (page 102871) 0 74 626 := join (a:=0) (n:=32) (m:=42) (z:=8926) (w:=(-8300)) p102871x0_1 p102871x1_3
private theorem r102871 : Mixed 102871 102872 := rect_one (certify (K:=128) (blocks:=74) (s:=(-369)) (t:=626) (by decide +kernel) s102871x0_1 p102871x0_3 (by decide +kernel))
private theorem g102871 : Mixed 102872 102877 := from_sparse (skip_interval (n:=5) (w:=0x43e8080608) (by decide +kernel))
private theorem s102877x0_1 : Sum (candidate 102877) 1 128 (-369) := checked (by decide +kernel)
private theorem p102877x0_1 : Sum (page 102877) 0 32 8932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102877x1_2 : Sum (page 102877) 32 32 (-7217) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102877x2_3 : Sum (page 102877) 64 10 (-1089) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102877x1_3 : Sum (page 102877) 32 42 (-8306) := join (a:=32) (n:=32) (m:=10) (z:=(-7217)) (w:=(-1089)) p102877x1_2 p102877x2_3
private theorem p102877x0_3 : Sum (page 102877) 0 74 626 := join (a:=0) (n:=32) (m:=42) (z:=8932) (w:=(-8306)) p102877x0_1 p102877x1_3
private theorem r102877 : Mixed 102877 102878 := rect_one (certify (K:=128) (blocks:=74) (s:=(-369)) (t:=626) (by decide +kernel) s102877x0_1 p102877x0_3 (by decide +kernel))
private theorem g102877 : Mixed 102878 102881 := from_sparse (skip_interval (n:=3) (w:=0x801202) (by decide +kernel))
private theorem s102881x0_1 : Sum (candidate 102881) 1 128 (-364) := checked (by decide +kernel)
private theorem p102881x0_1 : Sum (page 102881) 0 32 8934 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102881x1_2 : Sum (page 102881) 32 32 (-7222) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102881x2_3 : Sum (page 102881) 64 10 (-1091) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102881x1_3 : Sum (page 102881) 32 42 (-8313) := join (a:=32) (n:=32) (m:=10) (z:=(-7222)) (w:=(-1091)) p102881x1_2 p102881x2_3
private theorem p102881x0_3 : Sum (page 102881) 0 74 621 := join (a:=0) (n:=32) (m:=42) (z:=8934) (w:=(-8313)) p102881x0_1 p102881x1_3
private theorem r102881 : Mixed 102881 102882 := rect_one (certify (K:=128) (blocks:=74) (s:=(-364)) (t:=621) (by decide +kernel) s102881x0_1 p102881x0_3 (by decide +kernel))
private theorem g102881 : Mixed 102882 102911 := from_sparse (skip_interval (n:=29) (w:=0x2018100e020282006020881056020d8400a020381006020f8211202018101602) (by decide +kernel))
private theorem s102911x0_1 : Sum (candidate 102911) 1 128 (-407) := checked (by decide +kernel)
private theorem p102911x0_1 : Sum (page 102911) 0 32 8959 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102911x1_2 : Sum (page 102911) 32 32 (-7222) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102911x2_3 : Sum (page 102911) 64 10 (-1073) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102911x1_3 : Sum (page 102911) 32 42 (-8295) := join (a:=32) (n:=32) (m:=10) (z:=(-7222)) (w:=(-1073)) p102911x1_2 p102911x2_3
private theorem p102911x0_3 : Sum (page 102911) 0 74 664 := join (a:=0) (n:=32) (m:=42) (z:=8959) (w:=(-8295)) p102911x0_1 p102911x1_3
private theorem r102911 : Mixed 102911 102912 := rect_one (certify (K:=128) (blocks:=74) (s:=(-407)) (t:=664) (by decide +kernel) s102911x0_1 p102911x0_3 (by decide +kernel))
private theorem g102911 : Mixed 102912 102913 := from_sparse (skip_interval (n:=1) (w:=0xc9) (by decide +kernel))
private theorem s102913x0_1 : Sum (candidate 102913) 1 128 (-416) := checked (by decide +kernel)
private theorem p102913x0_1 : Sum (page 102913) 0 32 8958 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102913x1_2 : Sum (page 102913) 32 32 (-7207) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102913x2_3 : Sum (page 102913) 64 10 (-1078) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102913x1_3 : Sum (page 102913) 32 42 (-8285) := join (a:=32) (n:=32) (m:=10) (z:=(-7207)) (w:=(-1078)) p102913x1_2 p102913x2_3
private theorem p102913x0_3 : Sum (page 102913) 0 74 673 := join (a:=0) (n:=32) (m:=42) (z:=8958) (w:=(-8285)) p102913x0_1 p102913x1_3
private theorem r102913 : Mixed 102913 102914 := rect_one (certify (K:=128) (blocks:=74) (s:=(-416)) (t:=673) (by decide +kernel) s102913x0_1 p102913x0_3 (by decide +kernel))
private theorem g102913 : Mixed 102914 102929 := from_sparse (skip_interval (n:=15) (w:=0x4006020c810260201820ca02308101202) (by decide +kernel))
private theorem s102929x0_1 : Sum (candidate 102929) 1 128 (-421) := checked (by decide +kernel)
private theorem p102929x0_1 : Sum (page 102929) 0 32 8990 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102929x1_2 : Sum (page 102929) 32 32 (-7223) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102929x2_3 : Sum (page 102929) 64 10 (-1089) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102929x1_3 : Sum (page 102929) 32 42 (-8312) := join (a:=32) (n:=32) (m:=10) (z:=(-7223)) (w:=(-1089)) p102929x1_2 p102929x2_3
private theorem p102929x0_3 : Sum (page 102929) 0 74 678 := join (a:=0) (n:=32) (m:=42) (z:=8990) (w:=(-8312)) p102929x0_1 p102929x1_3
private theorem r102929 : Mixed 102929 102930 := rect_one (certify (K:=128) (blocks:=74) (s:=(-421)) (t:=678) (by decide +kernel) s102929x0_1 p102929x0_3 (by decide +kernel))
private theorem g102929 : Mixed 102930 102931 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s102931x0_1 : Sum (candidate 102931) 1 128 (-443) := checked (by decide +kernel)
private theorem p102931x0_1 : Sum (page 102931) 0 32 8975 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102931x1_2 : Sum (page 102931) 32 32 (-7194) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102931x2_3 : Sum (page 102931) 64 10 (-1081) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102931x1_3 : Sum (page 102931) 32 42 (-8275) := join (a:=32) (n:=32) (m:=10) (z:=(-7194)) (w:=(-1081)) p102931x1_2 p102931x2_3
private theorem p102931x0_3 : Sum (page 102931) 0 74 700 := join (a:=0) (n:=32) (m:=42) (z:=8975) (w:=(-8275)) p102931x0_1 p102931x1_3
private theorem r102931 : Mixed 102931 102932 := rect_one (certify (K:=128) (blocks:=74) (s:=(-443)) (t:=700) (by decide +kernel) s102931x0_1 p102931x0_3 (by decide +kernel))
private theorem g102931 : Mixed 102932 102953 := from_sparse (skip_interval (n:=21) (w:=0x82880862040680806203880a6e04018089e08028081204) (by decide +kernel))
private theorem s102953x0_1 : Sum (candidate 102953) 1 128 (-435) := checked (by decide +kernel)
private theorem p102953x0_1 : Sum (page 102953) 0 32 9000 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102953x1_2 : Sum (page 102953) 32 32 (-7243) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102953x2_3 : Sum (page 102953) 64 10 (-1065) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102953x1_3 : Sum (page 102953) 32 42 (-8308) := join (a:=32) (n:=32) (m:=10) (z:=(-7243)) (w:=(-1065)) p102953x1_2 p102953x2_3
private theorem p102953x0_3 : Sum (page 102953) 0 74 692 := join (a:=0) (n:=32) (m:=42) (z:=9000) (w:=(-8308)) p102953x0_1 p102953x1_3
private theorem r102953 : Mixed 102953 102954 := rect_one (certify (K:=128) (blocks:=74) (s:=(-435)) (t:=692) (by decide +kernel) s102953x0_1 p102953x0_3 (by decide +kernel))
private theorem g102953 : Mixed 102954 102967 := from_sparse (skip_interval (n:=13) (w:=0x2028100602098412a02018100a02) (by decide +kernel))
private theorem s102967x0_1 : Sum (candidate 102967) 1 128 (-451) := checked (by decide +kernel)
private theorem p102967x0_1 : Sum (page 102967) 0 32 8971 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102967x1_2 : Sum (page 102967) 32 32 (-7206) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102967x2_3 : Sum (page 102967) 64 10 (-1057) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102967x1_3 : Sum (page 102967) 32 42 (-8263) := join (a:=32) (n:=32) (m:=10) (z:=(-7206)) (w:=(-1057)) p102967x1_2 p102967x2_3
private theorem p102967x0_3 : Sum (page 102967) 0 74 708 := join (a:=0) (n:=32) (m:=42) (z:=8971) (w:=(-8263)) p102967x0_1 p102967x1_3
private theorem r102967 : Mixed 102967 102968 := rect_one (certify (K:=128) (blocks:=74) (s:=(-451)) (t:=708) (by decide +kernel) s102967x0_1 p102967x0_3 (by decide +kernel))
private theorem g102967 : Mixed 102968 102983 := from_sparse (skip_interval (n:=15) (w:=0x806040e8080e40018081a043c8081208) (by decide +kernel))
private theorem s102983x0_1 : Sum (candidate 102983) 1 128 (-423) := checked (by decide +kernel)
private theorem p102983x0_1 : Sum (page 102983) 0 32 8968 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102983x1_2 : Sum (page 102983) 32 32 (-7224) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102983x2_3 : Sum (page 102983) 64 10 (-1064) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102983x1_3 : Sum (page 102983) 32 42 (-8288) := join (a:=32) (n:=32) (m:=10) (z:=(-7224)) (w:=(-1064)) p102983x1_2 p102983x2_3
private theorem p102983x0_3 : Sum (page 102983) 0 74 680 := join (a:=0) (n:=32) (m:=42) (z:=8968) (w:=(-8288)) p102983x0_1 p102983x1_3
private theorem r102983 : Mixed 102983 102984 := rect_one (certify (K:=128) (blocks:=74) (s:=(-423)) (t:=680) (by decide +kernel) s102983x0_1 p102983x0_3 (by decide +kernel))
private theorem g102983 : Mixed 102984 103001 := from_sparse (skip_interval (n:=17) (w:=0x801808fe04028080610038096a04048080a08) (by decide +kernel))
private theorem s103001x0_1 : Sum (candidate 103001) 1 128 (-382) := checked (by decide +kernel)
private theorem p103001x0_1 : Sum (page 103001) 0 32 8971 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103001x1_2 : Sum (page 103001) 32 32 (-7270) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103001x2_3 : Sum (page 103001) 64 10 (-1062) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103001x1_3 : Sum (page 103001) 32 42 (-8332) := join (a:=32) (n:=32) (m:=10) (z:=(-7270)) (w:=(-1062)) p103001x1_2 p103001x2_3
private theorem p103001x0_3 : Sum (page 103001) 0 74 639 := join (a:=0) (n:=32) (m:=42) (z:=8971) (w:=(-8332)) p103001x0_1 p103001x1_3
private theorem r103001 : Mixed 103001 103002 := rect_one (certify (K:=128) (blocks:=74) (s:=(-382)) (t:=639) (by decide +kernel) s103001x0_1 p103001x0_3 (by decide +kernel))
private theorem g103001 : Mixed 103002 103007 := from_sparse (skip_interval (n:=5) (w:=0x20d8102202) (by decide +kernel))
private theorem s103007x0_1 : Sum (candidate 103007) 1 128 (-385) := checked (by decide +kernel)
private theorem p103007x0_1 : Sum (page 103007) 0 32 8940 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103007x1_2 : Sum (page 103007) 32 32 (-7248) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103007x2_3 : Sum (page 103007) 64 10 (-1050) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103007x1_3 : Sum (page 103007) 32 42 (-8298) := join (a:=32) (n:=32) (m:=10) (z:=(-7248)) (w:=(-1050)) p103007x1_2 p103007x2_3
private theorem p103007x0_3 : Sum (page 103007) 0 74 642 := join (a:=0) (n:=32) (m:=42) (z:=8940) (w:=(-8298)) p103007x0_1 p103007x1_3
private theorem r103007 : Mixed 103007 103008 := rect_one (certify (K:=128) (blocks:=74) (s:=(-385)) (t:=642) (by decide +kernel) s103007x0_1 p103007x0_3 (by decide +kernel))
private theorem g103007 : Mixed 103008 103043 := from_sparse (skip_interval (n:=35) (w:=0x81280538081604018080e08628080604868083210048088e04038080608028083e0401809de20) (by decide +kernel))
private theorem s103043x0_1 : Sum (candidate 103043) 1 128 (-372) := checked (by decide +kernel)
private theorem p103043x0_1 : Sum (page 103043) 0 32 8912 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103043x1_2 : Sum (page 103043) 32 32 (-7241) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103043x2_3 : Sum (page 103043) 64 10 (-1042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103043x1_3 : Sum (page 103043) 32 42 (-8283) := join (a:=32) (n:=32) (m:=10) (z:=(-7241)) (w:=(-1042)) p103043x1_2 p103043x2_3
private theorem p103043x0_3 : Sum (page 103043) 0 74 629 := join (a:=0) (n:=32) (m:=42) (z:=8912) (w:=(-8283)) p103043x0_1 p103043x1_3
private theorem r103043 : Mixed 103043 103044 := rect_one (certify (K:=128) (blocks:=74) (s:=(-372)) (t:=629) (by decide +kernel) s103043x0_1 p103043x0_3 (by decide +kernel))
private theorem g103043 : Mixed 103044 103049 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s103049x0_1 : Sum (candidate 103049) 1 128 (-349) := checked (by decide +kernel)
private theorem p103049x0_1 : Sum (page 103049) 0 32 8892 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103049x1_2 : Sum (page 103049) 32 32 (-7249) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103049x2_3 : Sum (page 103049) 64 10 (-1037) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103049x1_3 : Sum (page 103049) 32 42 (-8286) := join (a:=32) (n:=32) (m:=10) (z:=(-7249)) (w:=(-1037)) p103049x1_2 p103049x2_3
private theorem p103049x0_3 : Sum (page 103049) 0 74 606 := join (a:=0) (n:=32) (m:=42) (z:=8892) (w:=(-8286)) p103049x0_1 p103049x1_3
private theorem r103049 : Mixed 103049 103050 := rect_one (certify (K:=128) (blocks:=74) (s:=(-349)) (t:=606) (by decide +kernel) s103049x0_1 p103049x0_3 (by decide +kernel))
private theorem g103049 : Mixed 103050 103067 := from_sparse (skip_interval (n:=17) (w:=0x2018202e02038103602808400a02018101a02) (by decide +kernel))
private theorem s103067x0_1 : Sum (candidate 103067) 1 129 (-382) := checked (by decide +kernel)
private theorem p103067x0_1 : Sum (page 103067) 0 32 8885 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103067x1_2 : Sum (page 103067) 32 32 (-7190) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103067x2_3 : Sum (page 103067) 64 9 4493 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103067x1_3 : Sum (page 103067) 32 41 (-2697) := join (a:=32) (n:=32) (m:=9) (z:=(-7190)) (w:=4493) p103067x1_2 p103067x2_3
private theorem p103067x0_3 : Sum (page 103067) 0 73 6188 := join (a:=0) (n:=32) (m:=41) (z:=8885) (w:=(-2697)) p103067x0_1 p103067x1_3
private theorem r103067 : Mixed 103067 103068 := rect_one (certify (K:=129) (blocks:=73) (s:=(-382)) (t:=6188) (by decide +kernel) s103067x0_1 p103067x0_3 (by decide +kernel))
private theorem g103067 : Mixed 103068 103069 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s103069x0_1 : Sum (candidate 103069) 1 129 (-377) := checked (by decide +kernel)
private theorem p103069x0_1 : Sum (page 103069) 0 32 8890 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103069x1_2 : Sum (page 103069) 32 32 (-7199) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103069x2_3 : Sum (page 103069) 64 9 4492 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103069x1_3 : Sum (page 103069) 32 41 (-2707) := join (a:=32) (n:=32) (m:=9) (z:=(-7199)) (w:=4492) p103069x1_2 p103069x2_3
private theorem p103069x0_3 : Sum (page 103069) 0 73 6183 := join (a:=0) (n:=32) (m:=41) (z:=8890) (w:=(-2707)) p103069x0_1 p103069x1_3
private theorem r103069 : Mixed 103069 103070 := rect_one (certify (K:=129) (blocks:=73) (s:=(-377)) (t:=6183) (by decide +kernel) s103069x0_1 p103069x0_3 (by decide +kernel))
private theorem g103069 : Mixed 103070 103079 := from_sparse (skip_interval (n:=9) (w:=0x20481032021d8800602) (by decide +kernel))
private theorem s103079x0_1 : Sum (candidate 103079) 1 129 (-384) := checked (by decide +kernel)
private theorem p103079x0_1 : Sum (page 103079) 0 32 8897 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103079x1_2 : Sum (page 103079) 32 32 (-7183) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103079x2_3 : Sum (page 103079) 64 9 4476 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103079x1_3 : Sum (page 103079) 32 41 (-2707) := join (a:=32) (n:=32) (m:=9) (z:=(-7183)) (w:=4476) p103079x1_2 p103079x2_3
private theorem p103079x0_3 : Sum (page 103079) 0 73 6190 := join (a:=0) (n:=32) (m:=41) (z:=8897) (w:=(-2707)) p103079x0_1 p103079x1_3
private theorem r103079 : Mixed 103079 103080 := rect_one (certify (K:=129) (blocks:=73) (s:=(-384)) (t:=6190) (by decide +kernel) s103079x0_1 p103079x0_3 (by decide +kernel))
private theorem g103079 : Mixed 103080 103087 := from_sparse (skip_interval (n:=7) (w:=0x80a04018081608) (by decide +kernel))
private theorem s103087x0_1 : Sum (candidate 103087) 1 129 (-392) := checked (by decide +kernel)
private theorem p103087x0_1 : Sum (page 103087) 0 32 8869 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103087x1_2 : Sum (page 103087) 32 32 (-7156) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103087x2_3 : Sum (page 103087) 64 9 4485 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103087x1_3 : Sum (page 103087) 32 41 (-2671) := join (a:=32) (n:=32) (m:=9) (z:=(-7156)) (w:=4485) p103087x1_2 p103087x2_3
private theorem p103087x0_3 : Sum (page 103087) 0 73 6198 := join (a:=0) (n:=32) (m:=41) (z:=8869) (w:=(-2671)) p103087x0_1 p103087x1_3
private theorem r103087 : Mixed 103087 103088 := rect_one (certify (K:=129) (blocks:=73) (s:=(-392)) (t:=6198) (by decide +kernel) s103087x0_1 p103087x0_3 (by decide +kernel))
private theorem g103087 : Mixed 103088 103091 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s103091x0_1 : Sum (candidate 103091) 1 129 (-401) := checked (by decide +kernel)
private theorem p103091x0_1 : Sum (page 103091) 0 32 8866 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103091x1_2 : Sum (page 103091) 32 32 (-7147) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103091x2_3 : Sum (page 103091) 64 9 4488 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103091x1_3 : Sum (page 103091) 32 41 (-2659) := join (a:=32) (n:=32) (m:=9) (z:=(-7147)) (w:=4488) p103091x1_2 p103091x2_3
private theorem p103091x0_3 : Sum (page 103091) 0 73 6207 := join (a:=0) (n:=32) (m:=41) (z:=8866) (w:=(-2659)) p103091x0_1 p103091x1_3
private theorem r103091 : Mixed 103091 103092 := rect_one (certify (K:=129) (blocks:=73) (s:=(-401)) (t:=6207) (by decide +kernel) s103091x0_1 p103091x0_3 (by decide +kernel))
private theorem g103091 : Mixed 103092 103093 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s103093x0_1 : Sum (candidate 103093) 1 129 (-413) := checked (by decide +kernel)
private theorem p103093x0_1 : Sum (page 103093) 0 32 8869 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103093x1_2 : Sum (page 103093) 32 32 (-7138) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103093x2_3 : Sum (page 103093) 64 9 4488 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103093x1_3 : Sum (page 103093) 32 41 (-2650) := join (a:=32) (n:=32) (m:=9) (z:=(-7138)) (w:=4488) p103093x1_2 p103093x2_3
private theorem p103093x0_3 : Sum (page 103093) 0 73 6219 := join (a:=0) (n:=32) (m:=41) (z:=8869) (w:=(-2650)) p103093x0_1 p103093x1_3
private theorem r103093 : Mixed 103093 103094 := rect_one (certify (K:=129) (blocks:=73) (s:=(-413)) (t:=6219) (by decide +kernel) s103093x0_1 p103093x0_3 (by decide +kernel))
private theorem g103093 : Mixed 103094 103099 := from_sparse (skip_interval (n:=5) (w:=0x2418201202) (by decide +kernel))
private theorem s103099x0_1 : Sum (candidate 103099) 1 129 (-407) := checked (by decide +kernel)
private theorem p103099x0_1 : Sum (page 103099) 0 32 8873 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103099x1_2 : Sum (page 103099) 32 32 (-7142) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103099x2_3 : Sum (page 103099) 64 9 4482 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103099x1_3 : Sum (page 103099) 32 41 (-2660) := join (a:=32) (n:=32) (m:=9) (z:=(-7142)) (w:=4482) p103099x1_2 p103099x2_3
private theorem p103099x0_3 : Sum (page 103099) 0 73 6213 := join (a:=0) (n:=32) (m:=41) (z:=8873) (w:=(-2660)) p103099x0_1 p103099x1_3
private theorem r103099 : Mixed 103099 103100 := rect_one (certify (K:=129) (blocks:=73) (s:=(-407)) (t:=6213) (by decide +kernel) s103099x0_1 p103099x0_3 (by decide +kernel))
private theorem g103099 : Mixed 103100 103123 := from_sparse (skip_interval (n:=23) (w:=0x8ca10018080e0402808a208308082e04018080a40038080604) (by decide +kernel))
private theorem s103123x0_1 : Sum (candidate 103123) 1 129 (-455) := checked (by decide +kernel)
private theorem p103123x0_1 : Sum (page 103123) 0 32 8889 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103123x1_2 : Sum (page 103123) 32 32 (-7115) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103123x2_3 : Sum (page 103123) 64 9 4487 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103123x1_3 : Sum (page 103123) 32 41 (-2628) := join (a:=32) (n:=32) (m:=9) (z:=(-7115)) (w:=4487) p103123x1_2 p103123x2_3
private theorem p103123x0_3 : Sum (page 103123) 0 73 6261 := join (a:=0) (n:=32) (m:=41) (z:=8889) (w:=(-2628)) p103123x0_1 p103123x1_3
private theorem r103123 : Mixed 103123 103124 := rect_one (certify (K:=129) (blocks:=73) (s:=(-455)) (t:=6261) (by decide +kernel) s103123x0_1 p103123x0_3 (by decide +kernel))
private theorem g103123 : Mixed 103124 103141 := from_sparse (skip_interval (n:=17) (w:=0x4088080620028092e04048081a088c8080604) (by decide +kernel))
private theorem s103141x0_1 : Sum (candidate 103141) 1 129 (-449) := checked (by decide +kernel)
private theorem p103141x0_1 : Sum (page 103141) 0 32 8893 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103141x1_2 : Sum (page 103141) 32 32 (-7151) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103141x2_3 : Sum (page 103141) 64 9 4513 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103141x1_3 : Sum (page 103141) 32 41 (-2638) := join (a:=32) (n:=32) (m:=9) (z:=(-7151)) (w:=4513) p103141x1_2 p103141x2_3
private theorem p103141x0_3 : Sum (page 103141) 0 73 6255 := join (a:=0) (n:=32) (m:=41) (z:=8893) (w:=(-2638)) p103141x0_1 p103141x1_3
private theorem r103141 : Mixed 103141 103142 := rect_one (certify (K:=129) (blocks:=73) (s:=(-449)) (t:=6255) (by decide +kernel) s103141x0_1 p103141x0_3 (by decide +kernel))
private theorem g103141 : Mixed 103142 103171 := from_sparse (skip_interval (n:=29) (w:=0x205c003602028108e02018200e021581006020e8402602048101602028200602) (by decide +kernel))
private theorem s103171x0_1 : Sum (candidate 103171) 1 129 (-464) := checked (by decide +kernel)
private theorem p103171x0_1 : Sum (page 103171) 0 32 8939 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103171x1_2 : Sum (page 103171) 32 32 (-7186) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103171x2_3 : Sum (page 103171) 64 9 4517 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103171x1_3 : Sum (page 103171) 32 41 (-2669) := join (a:=32) (n:=32) (m:=9) (z:=(-7186)) (w:=4517) p103171x1_2 p103171x2_3
private theorem p103171x0_3 : Sum (page 103171) 0 73 6270 := join (a:=0) (n:=32) (m:=41) (z:=8939) (w:=(-2669)) p103171x0_1 p103171x1_3
private theorem r103171 : Mixed 103171 103172 := rect_one (certify (K:=129) (blocks:=73) (s:=(-464)) (t:=6270) (by decide +kernel) s103171x0_1 p103171x0_3 (by decide +kernel))
private theorem g103171 : Mixed 103172 103177 := from_sparse (skip_interval (n:=5) (w:=0x80c8080604) (by decide +kernel))
private theorem s103177x0_1 : Sum (candidate 103177) 1 129 (-448) := checked (by decide +kernel)
private theorem p103177x0_1 : Sum (page 103177) 0 32 8947 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103177x1_2 : Sum (page 103177) 32 32 (-7205) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103177x2_3 : Sum (page 103177) 64 9 4512 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103177x1_3 : Sum (page 103177) 32 41 (-2693) := join (a:=32) (n:=32) (m:=9) (z:=(-7205)) (w:=4512) p103177x1_2 p103177x2_3
private theorem p103177x0_3 : Sum (page 103177) 0 73 6254 := join (a:=0) (n:=32) (m:=41) (z:=8947) (w:=(-2693)) p103177x0_1 p103177x1_3
private theorem r103177 : Mixed 103177 103178 := rect_one (certify (K:=129) (blocks:=73) (s:=(-448)) (t:=6254) (by decide +kernel) s103177x0_1 p103177x0_3 (by decide +kernel))
private theorem g103177 : Mixed 103178 103183 := from_sparse (skip_interval (n:=5) (w:=0x2068100602) (by decide +kernel))
private theorem s103183x0_1 : Sum (candidate 103183) 1 129 (-468) := checked (by decide +kernel)
private theorem p103183x0_1 : Sum (page 103183) 0 32 8967 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103183x1_2 : Sum (page 103183) 32 32 (-7200) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103183x2_3 : Sum (page 103183) 64 9 4507 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103183x1_3 : Sum (page 103183) 32 41 (-2693) := join (a:=32) (n:=32) (m:=9) (z:=(-7200)) (w:=4507) p103183x1_2 p103183x2_3
private theorem p103183x0_3 : Sum (page 103183) 0 73 6274 := join (a:=0) (n:=32) (m:=41) (z:=8967) (w:=(-2693)) p103183x0_1 p103183x1_3
private theorem r103183 : Mixed 103183 103184 := rect_one (certify (K:=129) (blocks:=73) (s:=(-468)) (t:=6274) (by decide +kernel) s103183x0_1 p103183x0_3 (by decide +kernel))
private theorem g103183 : Mixed 103184 103217 := from_sparse (skip_interval (n:=33) (w:=0x1001808f2040e8080608068080a04048080e200f8080604028084a08018082604038081210) (by decide +kernel))
private theorem s103217x0_1 : Sum (candidate 103217) 1 129 (-452) := checked (by decide +kernel)
private theorem p103217x0_1 : Sum (page 103217) 0 32 8944 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103217x1_2 : Sum (page 103217) 32 32 (-7167) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103217x2_3 : Sum (page 103217) 64 9 4481 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103217x1_3 : Sum (page 103217) 32 41 (-2686) := join (a:=32) (n:=32) (m:=9) (z:=(-7167)) (w:=4481) p103217x1_2 p103217x2_3
private theorem p103217x0_3 : Sum (page 103217) 0 73 6258 := join (a:=0) (n:=32) (m:=41) (z:=8944) (w:=(-2686)) p103217x0_1 p103217x1_3
private theorem r103217 : Mixed 103217 103218 := rect_one (certify (K:=129) (blocks:=73) (s:=(-452)) (t:=6258) (by decide +kernel) s103217x0_1 p103217x0_3 (by decide +kernel))
private theorem g103217 : Mixed 103218 103231 := from_sparse (skip_interval (n:=13) (w:=0x20381006020c820da020d811d202) (by decide +kernel))
private theorem s103231x0_1 : Sum (candidate 103231) 1 129 (-480) := checked (by decide +kernel)
private theorem p103231x0_1 : Sum (page 103231) 0 32 8926 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103231x1_2 : Sum (page 103231) 32 32 (-7135) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103231x2_3 : Sum (page 103231) 64 9 4495 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103231x1_3 : Sum (page 103231) 32 41 (-2640) := join (a:=32) (n:=32) (m:=9) (z:=(-7135)) (w:=4495) p103231x1_2 p103231x2_3
private theorem p103231x0_3 : Sum (page 103231) 0 73 6286 := join (a:=0) (n:=32) (m:=41) (z:=8926) (w:=(-2640)) p103231x0_1 p103231x1_3
private theorem r103231 : Mixed 103231 103232 := rect_one (certify (K:=129) (blocks:=73) (s:=(-480)) (t:=6286) (by decide +kernel) s103231x0_1 p103231x0_3 (by decide +kernel))
private theorem g103231 : Mixed 103232 103237 := from_sparse (skip_interval (n:=5) (w:=0x4028080640) (by decide +kernel))
private theorem s103237x0_1 : Sum (candidate 103237) 1 129 (-492) := checked (by decide +kernel)
private theorem p103237x0_1 : Sum (page 103237) 0 32 8921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103237x1_2 : Sum (page 103237) 32 32 (-7128) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103237x2_3 : Sum (page 103237) 64 9 4505 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103237x1_3 : Sum (page 103237) 32 41 (-2623) := join (a:=32) (n:=32) (m:=9) (z:=(-7128)) (w:=4505) p103237x1_2 p103237x2_3
private theorem p103237x0_3 : Sum (page 103237) 0 73 6298 := join (a:=0) (n:=32) (m:=41) (z:=8921) (w:=(-2623)) p103237x0_1 p103237x1_3
private theorem r103237 : Mixed 103237 103238 := rect_one (certify (K:=129) (blocks:=73) (s:=(-492)) (t:=6298) (by decide +kernel) s103237x0_1 p103237x0_3 (by decide +kernel))
private theorem g103237 : Mixed 103238 103289 := from_sparse (skip_interval (n:=51) (w:=0x20060202811660201840160245811e6021e8200e02018104a020288006020f8105e02048200a022781006026f8402e02018105602088201202) (by decide +kernel))
private theorem s103289x0_1 : Sum (candidate 103289) 1 129 (-403) := checked (by decide +kernel)
private theorem p103289x0_1 : Sum (page 103289) 0 32 8903 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103289x1_2 : Sum (page 103289) 32 32 (-7198) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103289x2_3 : Sum (page 103289) 64 9 4504 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103289x1_3 : Sum (page 103289) 32 41 (-2694) := join (a:=32) (n:=32) (m:=9) (z:=(-7198)) (w:=4504) p103289x1_2 p103289x2_3
private theorem p103289x0_3 : Sum (page 103289) 0 73 6209 := join (a:=0) (n:=32) (m:=41) (z:=8903) (w:=(-2694)) p103289x0_1 p103289x1_3
private theorem r103289 : Mixed 103289 103290 := rect_one (certify (K:=129) (blocks:=73) (s:=(-403)) (t:=6209) (by decide +kernel) s103289x0_1 p103289x0_3 (by decide +kernel))
private theorem g103289 : Mixed 103290 103291 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s103291x0_1 : Sum (candidate 103291) 1 129 (-398) := checked (by decide +kernel)
private theorem p103291x0_1 : Sum (page 103291) 0 32 8910 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103291x1_2 : Sum (page 103291) 32 32 (-7203) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103291x2_3 : Sum (page 103291) 64 9 4497 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103291x1_3 : Sum (page 103291) 32 41 (-2706) := join (a:=32) (n:=32) (m:=9) (z:=(-7203)) (w:=4497) p103291x1_2 p103291x2_3
private theorem p103291x0_3 : Sum (page 103291) 0 73 6204 := join (a:=0) (n:=32) (m:=41) (z:=8910) (w:=(-2706)) p103291x0_1 p103291x1_3
private theorem r103291 : Mixed 103291 103292 := rect_one (certify (K:=129) (blocks:=73) (s:=(-398)) (t:=6204) (by decide +kernel) s103291x0_1 p103291x0_3 (by decide +kernel))
private theorem g103291 : Mixed 103292 103307 := from_sparse (skip_interval (n:=15) (w:=0x80608098081604018086a80028081204) (by decide +kernel))
private theorem s103307x0_1 : Sum (candidate 103307) 1 129 (-375) := checked (by decide +kernel)
private theorem p103307x0_1 : Sum (page 103307) 0 32 8891 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103307x1_2 : Sum (page 103307) 32 32 (-7202) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103307x2_3 : Sum (page 103307) 64 9 4492 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p103307x1_3 : Sum (page 103307) 32 41 (-2710) := join (a:=32) (n:=32) (m:=9) (z:=(-7202)) (w:=4492) p103307x1_2 p103307x2_3
private theorem p103307x0_3 : Sum (page 103307) 0 73 6181 := join (a:=0) (n:=32) (m:=41) (z:=8891) (w:=(-2710)) p103307x0_1 p103307x1_3
private theorem r103307 : Mixed 103307 103308 := rect_one (certify (K:=129) (blocks:=73) (s:=(-375)) (t:=6181) (by decide +kernel) s103307x0_1 p103307x0_3 (by decide +kernel))
private theorem g103307 : Mixed 103308 103319 := from_sparse (skip_interval (n:=11) (w:=0x80604028080e10048082204) (by decide +kernel))
private theorem h0_1 : Mixed 102647 102648 := r102647
private theorem h1_2 : Mixed 102648 102653 := g102647
private theorem h2_3 : Mixed 102653 102654 := r102653
private theorem h1_3 : Mixed 102648 102654 := mixed_join (b:=102653) h1_2 h2_3
private theorem h0_3 : Mixed 102647 102654 := mixed_join (b:=102648) h0_1 h1_3
private theorem h3_4 : Mixed 102654 102667 := g102653
private theorem h4_5 : Mixed 102667 102668 := r102667
private theorem h5_6 : Mixed 102668 102673 := g102667
private theorem h4_6 : Mixed 102667 102673 := mixed_join (b:=102668) h4_5 h5_6
private theorem h3_6 : Mixed 102654 102673 := mixed_join (b:=102667) h3_4 h4_6
private theorem h0_6 : Mixed 102647 102673 := mixed_join (b:=102654) h0_3 h3_6
private theorem h6_7 : Mixed 102673 102674 := r102673
private theorem h7_8 : Mixed 102674 102677 := g102673
private theorem h8_9 : Mixed 102677 102678 := r102677
private theorem h7_9 : Mixed 102674 102678 := mixed_join (b:=102677) h7_8 h8_9
private theorem h6_9 : Mixed 102673 102678 := mixed_join (b:=102674) h6_7 h7_9
private theorem h9_10 : Mixed 102678 102679 := g102677
private theorem h10_11 : Mixed 102679 102680 := r102679
private theorem h11_12 : Mixed 102680 102701 := g102679
private theorem h10_12 : Mixed 102679 102701 := mixed_join (b:=102680) h10_11 h11_12
private theorem h9_12 : Mixed 102678 102701 := mixed_join (b:=102679) h9_10 h10_12
private theorem h6_12 : Mixed 102673 102701 := mixed_join (b:=102678) h6_9 h9_12
private theorem h0_12 : Mixed 102647 102701 := mixed_join (b:=102673) h0_6 h6_12
private theorem h12_13 : Mixed 102701 102702 := r102701
private theorem h13_14 : Mixed 102702 102761 := g102701
private theorem h14_15 : Mixed 102761 102762 := r102761
private theorem h13_15 : Mixed 102702 102762 := mixed_join (b:=102761) h13_14 h14_15
private theorem h12_15 : Mixed 102701 102762 := mixed_join (b:=102702) h12_13 h13_15
private theorem h15_16 : Mixed 102762 102763 := g102761
private theorem h16_17 : Mixed 102763 102764 := r102763
private theorem h17_18 : Mixed 102764 102769 := g102763
private theorem h16_18 : Mixed 102763 102769 := mixed_join (b:=102764) h16_17 h17_18
private theorem h15_18 : Mixed 102762 102769 := mixed_join (b:=102763) h15_16 h16_18
private theorem h12_18 : Mixed 102701 102769 := mixed_join (b:=102762) h12_15 h15_18
private theorem h18_19 : Mixed 102769 102770 := r102769
private theorem h19_20 : Mixed 102770 102793 := g102769
private theorem h20_21 : Mixed 102793 102794 := r102793
private theorem h19_21 : Mixed 102770 102794 := mixed_join (b:=102793) h19_20 h20_21
private theorem h18_21 : Mixed 102769 102794 := mixed_join (b:=102770) h18_19 h19_21
private theorem h21_22 : Mixed 102794 102797 := g102793
private theorem h22_23 : Mixed 102797 102798 := r102797
private theorem h23_24 : Mixed 102798 102811 := g102797
private theorem h22_24 : Mixed 102797 102811 := mixed_join (b:=102798) h22_23 h23_24
private theorem h21_24 : Mixed 102794 102811 := mixed_join (b:=102797) h21_22 h22_24
private theorem h18_24 : Mixed 102769 102811 := mixed_join (b:=102794) h18_21 h21_24
private theorem h12_24 : Mixed 102701 102811 := mixed_join (b:=102769) h12_18 h18_24
private theorem h0_24 : Mixed 102647 102811 := mixed_join (b:=102701) h0_12 h12_24
private theorem h24_25 : Mixed 102811 102812 := r102811
private theorem h25_26 : Mixed 102812 102829 := g102811
private theorem h26_27 : Mixed 102829 102830 := r102829
private theorem h25_27 : Mixed 102812 102830 := mixed_join (b:=102829) h25_26 h26_27
private theorem h24_27 : Mixed 102811 102830 := mixed_join (b:=102812) h24_25 h25_27
private theorem h27_28 : Mixed 102830 102841 := g102829
private theorem h28_29 : Mixed 102841 102842 := r102841
private theorem h29_30 : Mixed 102842 102859 := g102841
private theorem h28_30 : Mixed 102841 102859 := mixed_join (b:=102842) h28_29 h29_30
private theorem h27_30 : Mixed 102830 102859 := mixed_join (b:=102841) h27_28 h28_30
private theorem h24_30 : Mixed 102811 102859 := mixed_join (b:=102830) h24_27 h27_30
private theorem h30_31 : Mixed 102859 102860 := r102859
private theorem h31_32 : Mixed 102860 102871 := g102859
private theorem h32_33 : Mixed 102871 102872 := r102871
private theorem h31_33 : Mixed 102860 102872 := mixed_join (b:=102871) h31_32 h32_33
private theorem h30_33 : Mixed 102859 102872 := mixed_join (b:=102860) h30_31 h31_33
private theorem h33_34 : Mixed 102872 102877 := g102871
private theorem h34_35 : Mixed 102877 102878 := r102877
private theorem h35_36 : Mixed 102878 102881 := g102877
private theorem h34_36 : Mixed 102877 102881 := mixed_join (b:=102878) h34_35 h35_36
private theorem h33_36 : Mixed 102872 102881 := mixed_join (b:=102877) h33_34 h34_36
private theorem h30_36 : Mixed 102859 102881 := mixed_join (b:=102872) h30_33 h33_36
private theorem h24_36 : Mixed 102811 102881 := mixed_join (b:=102859) h24_30 h30_36
private theorem h36_37 : Mixed 102881 102882 := r102881
private theorem h37_38 : Mixed 102882 102911 := g102881
private theorem h38_39 : Mixed 102911 102912 := r102911
private theorem h37_39 : Mixed 102882 102912 := mixed_join (b:=102911) h37_38 h38_39
private theorem h36_39 : Mixed 102881 102912 := mixed_join (b:=102882) h36_37 h37_39
private theorem h39_40 : Mixed 102912 102913 := g102911
private theorem h40_41 : Mixed 102913 102914 := r102913
private theorem h41_42 : Mixed 102914 102929 := g102913
private theorem h40_42 : Mixed 102913 102929 := mixed_join (b:=102914) h40_41 h41_42
private theorem h39_42 : Mixed 102912 102929 := mixed_join (b:=102913) h39_40 h40_42
private theorem h36_42 : Mixed 102881 102929 := mixed_join (b:=102912) h36_39 h39_42
private theorem h42_43 : Mixed 102929 102930 := r102929
private theorem h43_44 : Mixed 102930 102931 := g102929
private theorem h44_45 : Mixed 102931 102932 := r102931
private theorem h43_45 : Mixed 102930 102932 := mixed_join (b:=102931) h43_44 h44_45
private theorem h42_45 : Mixed 102929 102932 := mixed_join (b:=102930) h42_43 h43_45
private theorem h45_46 : Mixed 102932 102953 := g102931
private theorem h46_47 : Mixed 102953 102954 := r102953
private theorem h47_48 : Mixed 102954 102967 := g102953
private theorem h46_48 : Mixed 102953 102967 := mixed_join (b:=102954) h46_47 h47_48
private theorem h45_48 : Mixed 102932 102967 := mixed_join (b:=102953) h45_46 h46_48
private theorem h42_48 : Mixed 102929 102967 := mixed_join (b:=102932) h42_45 h45_48
private theorem h36_48 : Mixed 102881 102967 := mixed_join (b:=102929) h36_42 h42_48
private theorem h24_48 : Mixed 102811 102967 := mixed_join (b:=102881) h24_36 h36_48
private theorem h0_48 : Mixed 102647 102967 := mixed_join (b:=102811) h0_24 h24_48
private theorem h48_49 : Mixed 102967 102968 := r102967
private theorem h49_50 : Mixed 102968 102983 := g102967
private theorem h50_51 : Mixed 102983 102984 := r102983
private theorem h49_51 : Mixed 102968 102984 := mixed_join (b:=102983) h49_50 h50_51
private theorem h48_51 : Mixed 102967 102984 := mixed_join (b:=102968) h48_49 h49_51
private theorem h51_52 : Mixed 102984 103001 := g102983
private theorem h52_53 : Mixed 103001 103002 := r103001
private theorem h53_54 : Mixed 103002 103007 := g103001
private theorem h52_54 : Mixed 103001 103007 := mixed_join (b:=103002) h52_53 h53_54
private theorem h51_54 : Mixed 102984 103007 := mixed_join (b:=103001) h51_52 h52_54
private theorem h48_54 : Mixed 102967 103007 := mixed_join (b:=102984) h48_51 h51_54
private theorem h54_55 : Mixed 103007 103008 := r103007
private theorem h55_56 : Mixed 103008 103043 := g103007
private theorem h56_57 : Mixed 103043 103044 := r103043
private theorem h55_57 : Mixed 103008 103044 := mixed_join (b:=103043) h55_56 h56_57
private theorem h54_57 : Mixed 103007 103044 := mixed_join (b:=103008) h54_55 h55_57
private theorem h57_58 : Mixed 103044 103049 := g103043
private theorem h58_59 : Mixed 103049 103050 := r103049
private theorem h59_60 : Mixed 103050 103067 := g103049
private theorem h58_60 : Mixed 103049 103067 := mixed_join (b:=103050) h58_59 h59_60
private theorem h57_60 : Mixed 103044 103067 := mixed_join (b:=103049) h57_58 h58_60
private theorem h54_60 : Mixed 103007 103067 := mixed_join (b:=103044) h54_57 h57_60
private theorem h48_60 : Mixed 102967 103067 := mixed_join (b:=103007) h48_54 h54_60
private theorem h60_61 : Mixed 103067 103068 := r103067
private theorem h61_62 : Mixed 103068 103069 := g103067
private theorem h62_63 : Mixed 103069 103070 := r103069
private theorem h61_63 : Mixed 103068 103070 := mixed_join (b:=103069) h61_62 h62_63
private theorem h60_63 : Mixed 103067 103070 := mixed_join (b:=103068) h60_61 h61_63
private theorem h63_64 : Mixed 103070 103079 := g103069
private theorem h64_65 : Mixed 103079 103080 := r103079
private theorem h65_66 : Mixed 103080 103087 := g103079
private theorem h64_66 : Mixed 103079 103087 := mixed_join (b:=103080) h64_65 h65_66
private theorem h63_66 : Mixed 103070 103087 := mixed_join (b:=103079) h63_64 h64_66
private theorem h60_66 : Mixed 103067 103087 := mixed_join (b:=103070) h60_63 h63_66
private theorem h66_67 : Mixed 103087 103088 := r103087
private theorem h67_68 : Mixed 103088 103091 := g103087
private theorem h68_69 : Mixed 103091 103092 := r103091
private theorem h67_69 : Mixed 103088 103092 := mixed_join (b:=103091) h67_68 h68_69
private theorem h66_69 : Mixed 103087 103092 := mixed_join (b:=103088) h66_67 h67_69
private theorem h69_70 : Mixed 103092 103093 := g103091
private theorem h70_71 : Mixed 103093 103094 := r103093
private theorem h71_72 : Mixed 103094 103099 := g103093
private theorem h70_72 : Mixed 103093 103099 := mixed_join (b:=103094) h70_71 h71_72
private theorem h69_72 : Mixed 103092 103099 := mixed_join (b:=103093) h69_70 h70_72
private theorem h66_72 : Mixed 103087 103099 := mixed_join (b:=103092) h66_69 h69_72
private theorem h60_72 : Mixed 103067 103099 := mixed_join (b:=103087) h60_66 h66_72
private theorem h48_72 : Mixed 102967 103099 := mixed_join (b:=103067) h48_60 h60_72
private theorem h72_73 : Mixed 103099 103100 := r103099
private theorem h73_74 : Mixed 103100 103123 := g103099
private theorem h74_75 : Mixed 103123 103124 := r103123
private theorem h73_75 : Mixed 103100 103124 := mixed_join (b:=103123) h73_74 h74_75
private theorem h72_75 : Mixed 103099 103124 := mixed_join (b:=103100) h72_73 h73_75
private theorem h75_76 : Mixed 103124 103141 := g103123
private theorem h76_77 : Mixed 103141 103142 := r103141
private theorem h77_78 : Mixed 103142 103171 := g103141
private theorem h76_78 : Mixed 103141 103171 := mixed_join (b:=103142) h76_77 h77_78
private theorem h75_78 : Mixed 103124 103171 := mixed_join (b:=103141) h75_76 h76_78
private theorem h72_78 : Mixed 103099 103171 := mixed_join (b:=103124) h72_75 h75_78
private theorem h78_79 : Mixed 103171 103172 := r103171
private theorem h79_80 : Mixed 103172 103177 := g103171
private theorem h80_81 : Mixed 103177 103178 := r103177
private theorem h79_81 : Mixed 103172 103178 := mixed_join (b:=103177) h79_80 h80_81
private theorem h78_81 : Mixed 103171 103178 := mixed_join (b:=103172) h78_79 h79_81
private theorem h81_82 : Mixed 103178 103183 := g103177
private theorem h82_83 : Mixed 103183 103184 := r103183
private theorem h83_84 : Mixed 103184 103217 := g103183
private theorem h82_84 : Mixed 103183 103217 := mixed_join (b:=103184) h82_83 h83_84
private theorem h81_84 : Mixed 103178 103217 := mixed_join (b:=103183) h81_82 h82_84
private theorem h78_84 : Mixed 103171 103217 := mixed_join (b:=103178) h78_81 h81_84
private theorem h72_84 : Mixed 103099 103217 := mixed_join (b:=103171) h72_78 h78_84
private theorem h84_85 : Mixed 103217 103218 := r103217
private theorem h85_86 : Mixed 103218 103231 := g103217
private theorem h86_87 : Mixed 103231 103232 := r103231
private theorem h85_87 : Mixed 103218 103232 := mixed_join (b:=103231) h85_86 h86_87
private theorem h84_87 : Mixed 103217 103232 := mixed_join (b:=103218) h84_85 h85_87
private theorem h87_88 : Mixed 103232 103237 := g103231
private theorem h88_89 : Mixed 103237 103238 := r103237
private theorem h89_90 : Mixed 103238 103289 := g103237
private theorem h88_90 : Mixed 103237 103289 := mixed_join (b:=103238) h88_89 h89_90
private theorem h87_90 : Mixed 103232 103289 := mixed_join (b:=103237) h87_88 h88_90
private theorem h84_90 : Mixed 103217 103289 := mixed_join (b:=103232) h84_87 h87_90
private theorem h90_91 : Mixed 103289 103290 := r103289
private theorem h91_92 : Mixed 103290 103291 := g103289
private theorem h92_93 : Mixed 103291 103292 := r103291
private theorem h91_93 : Mixed 103290 103292 := mixed_join (b:=103291) h91_92 h92_93
private theorem h90_93 : Mixed 103289 103292 := mixed_join (b:=103290) h90_91 h91_93
private theorem h93_94 : Mixed 103292 103307 := g103291
private theorem h94_95 : Mixed 103307 103308 := r103307
private theorem h95_96 : Mixed 103308 103319 := g103307
private theorem h94_96 : Mixed 103307 103319 := mixed_join (b:=103308) h94_95 h95_96
private theorem h93_96 : Mixed 103292 103319 := mixed_join (b:=103307) h93_94 h94_96
private theorem h90_96 : Mixed 103289 103319 := mixed_join (b:=103292) h90_93 h93_96
private theorem h84_96 : Mixed 103217 103319 := mixed_join (b:=103289) h84_90 h90_96
private theorem h72_96 : Mixed 103099 103319 := mixed_join (b:=103217) h72_84 h84_96
private theorem h48_96 : Mixed 102967 103319 := mixed_join (b:=103099) h48_72 h72_96
private theorem h0_96 : Mixed 102647 103319 := mixed_join (b:=102967) h0_48 h48_96
public theorem rows : Mixed 102647 103319 := h0_96
end ButheNumeric.Rect.RectGroup207
