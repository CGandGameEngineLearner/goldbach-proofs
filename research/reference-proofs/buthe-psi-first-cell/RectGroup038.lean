module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup038
private theorem s15131x0_1 : Sum (candidate 15131) 1 192 (-1547) := checked (by decide +kernel)
private theorem s15131x1_2 : Sum (candidate 15131) 193 145 (-555) := checked (by decide +kernel)
private theorem s15131x0_2 : Sum (candidate 15131) 1 337 (-2102) := join (a:=1) (n:=192) (m:=145) (z:=(-1547)) (w:=(-555)) s15131x0_1 s15131x1_2
private theorem p15131x0_1 : Sum (page 15131) 0 32 60872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15131x1_2 : Sum (page 15131) 32 32 (-49106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15131x2_3 : Sum (page 15131) 64 32 (-62605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15131x1_3 : Sum (page 15131) 32 64 (-111711) := join (a:=32) (n:=32) (m:=32) (z:=(-49106)) (w:=(-62605)) p15131x1_2 p15131x2_3
private theorem p15131x0_3 : Sum (page 15131) 0 96 (-50839) := join (a:=0) (n:=32) (m:=64) (z:=60872) (w:=(-111711)) p15131x0_1 p15131x1_3
private theorem p15131x3_4 : Sum (page 15131) 96 32 44510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15131x4_5 : Sum (page 15131) 128 32 6630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15131x5_6 : Sum (page 15131) 160 31 2813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15131x4_6 : Sum (page 15131) 128 63 9443 := join (a:=128) (n:=32) (m:=31) (z:=6630) (w:=2813) p15131x4_5 p15131x5_6
private theorem p15131x3_6 : Sum (page 15131) 96 95 53953 := join (a:=96) (n:=32) (m:=63) (z:=44510) (w:=9443) p15131x3_4 p15131x4_6
private theorem p15131x0_6 : Sum (page 15131) 0 191 3114 := join (a:=0) (n:=96) (m:=95) (z:=(-50839)) (w:=53953) p15131x0_3 p15131x3_6
private theorem r15131 : Mixed 15131 15132 := rect_one (certify (K:=337) (blocks:=191) (s:=(-2102)) (t:=3114) (by decide +kernel) s15131x0_2 p15131x0_6 (by decide +kernel))
private theorem g15131 : Mixed 15132 15137 := from_sparse (skip_interval (n:=5) (w:=0x20018084a04) (by decide +kernel))
private theorem s15137x0_1 : Sum (candidate 15137) 1 192 (-1612) := checked (by decide +kernel)
private theorem s15137x1_2 : Sum (candidate 15137) 193 145 (-527) := checked (by decide +kernel)
private theorem s15137x0_2 : Sum (candidate 15137) 1 337 (-2139) := join (a:=1) (n:=192) (m:=145) (z:=(-1612)) (w:=(-527)) s15137x0_1 s15137x1_2
private theorem p15137x0_1 : Sum (page 15137) 0 32 60860 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15137x1_2 : Sum (page 15137) 32 32 (-48953) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15137x2_3 : Sum (page 15137) 64 32 (-62595) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15137x1_3 : Sum (page 15137) 32 64 (-111548) := join (a:=32) (n:=32) (m:=32) (z:=(-48953)) (w:=(-62595)) p15137x1_2 p15137x2_3
private theorem p15137x0_3 : Sum (page 15137) 0 96 (-50688) := join (a:=0) (n:=32) (m:=64) (z:=60860) (w:=(-111548)) p15137x0_1 p15137x1_3
private theorem p15137x3_4 : Sum (page 15137) 96 32 44407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15137x4_5 : Sum (page 15137) 128 32 6636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15137x5_6 : Sum (page 15137) 160 31 2796 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15137x4_6 : Sum (page 15137) 128 63 9432 := join (a:=128) (n:=32) (m:=31) (z:=6636) (w:=2796) p15137x4_5 p15137x5_6
private theorem p15137x3_6 : Sum (page 15137) 96 95 53839 := join (a:=96) (n:=32) (m:=63) (z:=44407) (w:=9432) p15137x3_4 p15137x4_6
private theorem p15137x0_6 : Sum (page 15137) 0 191 3151 := join (a:=0) (n:=96) (m:=95) (z:=(-50688)) (w:=53839) p15137x0_3 p15137x3_6
private theorem r15137 : Mixed 15137 15138 := rect_one (certify (K:=337) (blocks:=191) (s:=(-2139)) (t:=3151) (by decide +kernel) s15137x0_2 p15137x0_6 (by decide +kernel))
private theorem g15137 : Mixed 15138 15139 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s15139x0_1 : Sum (candidate 15139) 1 192 (-1515) := checked (by decide +kernel)
private theorem s15139x1_2 : Sum (candidate 15139) 193 145 (-497) := checked (by decide +kernel)
private theorem s15139x0_2 : Sum (candidate 15139) 1 337 (-2012) := join (a:=1) (n:=192) (m:=145) (z:=(-1515)) (w:=(-497)) s15139x0_1 s15139x1_2
private theorem p15139x0_1 : Sum (page 15139) 0 32 60823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15139x1_2 : Sum (page 15139) 32 32 (-48993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15139x2_3 : Sum (page 15139) 64 32 (-62624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15139x1_3 : Sum (page 15139) 32 64 (-111617) := join (a:=32) (n:=32) (m:=32) (z:=(-48993)) (w:=(-62624)) p15139x1_2 p15139x2_3
private theorem p15139x0_3 : Sum (page 15139) 0 96 (-50794) := join (a:=0) (n:=32) (m:=64) (z:=60823) (w:=(-111617)) p15139x0_1 p15139x1_3
private theorem p15139x3_4 : Sum (page 15139) 96 32 44378 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15139x4_5 : Sum (page 15139) 128 32 6629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15139x5_6 : Sum (page 15139) 160 31 2811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15139x4_6 : Sum (page 15139) 128 63 9440 := join (a:=128) (n:=32) (m:=31) (z:=6629) (w:=2811) p15139x4_5 p15139x5_6
private theorem p15139x3_6 : Sum (page 15139) 96 95 53818 := join (a:=96) (n:=32) (m:=63) (z:=44378) (w:=9440) p15139x3_4 p15139x4_6
private theorem p15139x0_6 : Sum (page 15139) 0 191 3024 := join (a:=0) (n:=96) (m:=95) (z:=(-50794)) (w:=53818) p15139x0_3 p15139x3_6
private theorem r15139 : Mixed 15139 15140 := rect_one (certify (K:=337) (blocks:=191) (s:=(-2012)) (t:=3024) (by decide +kernel) s15139x0_2 p15139x0_6 (by decide +kernel))
private theorem g15139 : Mixed 15140 15149 := from_sparse (skip_interval (n:=9) (w:=0x4288080a08098080604) (by decide +kernel))
private theorem s15149x0_1 : Sum (candidate 15149) 1 192 (-1502) := checked (by decide +kernel)
private theorem s15149x1_2 : Sum (candidate 15149) 193 145 (-490) := checked (by decide +kernel)
private theorem s15149x0_2 : Sum (candidate 15149) 1 337 (-1992) := join (a:=1) (n:=192) (m:=145) (z:=(-1502)) (w:=(-490)) s15149x0_1 s15149x1_2
private theorem p15149x0_1 : Sum (page 15149) 0 32 60802 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15149x1_2 : Sum (page 15149) 32 32 (-48958) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15149x2_3 : Sum (page 15149) 64 32 (-62573) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15149x1_3 : Sum (page 15149) 32 64 (-111531) := join (a:=32) (n:=32) (m:=32) (z:=(-48958)) (w:=(-62573)) p15149x1_2 p15149x2_3
private theorem p15149x0_3 : Sum (page 15149) 0 96 (-50729) := join (a:=0) (n:=32) (m:=64) (z:=60802) (w:=(-111531)) p15149x0_1 p15149x1_3
private theorem p15149x3_4 : Sum (page 15149) 96 32 44369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15149x4_5 : Sum (page 15149) 128 32 6527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15149x5_6 : Sum (page 15149) 160 31 2837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15149x4_6 : Sum (page 15149) 128 63 9364 := join (a:=128) (n:=32) (m:=31) (z:=6527) (w:=2837) p15149x4_5 p15149x5_6
private theorem p15149x3_6 : Sum (page 15149) 96 95 53733 := join (a:=96) (n:=32) (m:=63) (z:=44369) (w:=9364) p15149x3_4 p15149x4_6
private theorem p15149x0_6 : Sum (page 15149) 0 191 3004 := join (a:=0) (n:=96) (m:=95) (z:=(-50729)) (w:=53733) p15149x0_3 p15149x3_6
private theorem r15149 : Mixed 15149 15150 := rect_one (certify (K:=337) (blocks:=191) (s:=(-1992)) (t:=3004) (by decide +kernel) s15149x0_2 p15149x0_6 (by decide +kernel))
private theorem g15149 : Mixed 15150 15161 := from_sparse (skip_interval (n:=11) (w:=0x2006020b8100a0201840da02) (by decide +kernel))
private theorem s15161x0_1 : Sum (candidate 15161) 1 192 (-1431) := checked (by decide +kernel)
private theorem s15161x1_2 : Sum (candidate 15161) 193 145 (-511) := checked (by decide +kernel)
private theorem s15161x0_2 : Sum (candidate 15161) 1 337 (-1942) := join (a:=1) (n:=192) (m:=145) (z:=(-1431)) (w:=(-511)) s15161x0_1 s15161x1_2
private theorem p15161x0_1 : Sum (page 15161) 0 32 60781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15161x1_2 : Sum (page 15161) 32 32 (-49021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15161x2_3 : Sum (page 15161) 64 32 (-62532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15161x1_3 : Sum (page 15161) 32 64 (-111553) := join (a:=32) (n:=32) (m:=32) (z:=(-49021)) (w:=(-62532)) p15161x1_2 p15161x2_3
private theorem p15161x0_3 : Sum (page 15161) 0 96 (-50772) := join (a:=0) (n:=32) (m:=64) (z:=60781) (w:=(-111553)) p15161x0_1 p15161x1_3
private theorem p15161x3_4 : Sum (page 15161) 96 32 44385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15161x4_5 : Sum (page 15161) 128 32 6552 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15161x5_6 : Sum (page 15161) 160 31 2789 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15161x4_6 : Sum (page 15161) 128 63 9341 := join (a:=128) (n:=32) (m:=31) (z:=6552) (w:=2789) p15161x4_5 p15161x5_6
private theorem p15161x3_6 : Sum (page 15161) 96 95 53726 := join (a:=96) (n:=32) (m:=63) (z:=44385) (w:=9341) p15161x3_4 p15161x4_6
private theorem p15161x0_6 : Sum (page 15161) 0 191 2954 := join (a:=0) (n:=96) (m:=95) (z:=(-50772)) (w:=53726) p15161x0_3 p15161x3_6
private theorem r15161 : Mixed 15161 15162 := rect_one (certify (K:=337) (blocks:=191) (s:=(-1942)) (t:=2954) (by decide +kernel) s15161x0_2 p15161x0_6 (by decide +kernel))
private theorem g15161 : Mixed 15162 15173 := from_sparse (skip_interval (n:=11) (w:=0x100602039003a02048107602) (by decide +kernel))
private theorem s15173x0_1 : Sum (candidate 15173) 1 192 (-1453) := checked (by decide +kernel)
private theorem s15173x1_2 : Sum (candidate 15173) 193 144 (-529) := checked (by decide +kernel)
private theorem s15173x0_2 : Sum (candidate 15173) 1 336 (-1982) := join (a:=1) (n:=192) (m:=144) (z:=(-1453)) (w:=(-529)) s15173x0_1 s15173x1_2
private theorem p15173x0_1 : Sum (page 15173) 0 32 60670 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15173x1_2 : Sum (page 15173) 32 32 (-49003) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15173x2_3 : Sum (page 15173) 64 32 (-62396) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15173x1_3 : Sum (page 15173) 32 64 (-111399) := join (a:=32) (n:=32) (m:=32) (z:=(-49003)) (w:=(-62396)) p15173x1_2 p15173x2_3
private theorem p15173x0_3 : Sum (page 15173) 0 96 (-50729) := join (a:=0) (n:=32) (m:=64) (z:=60670) (w:=(-111399)) p15173x0_1 p15173x1_3
private theorem p15173x3_4 : Sum (page 15173) 96 32 44307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15173x4_5 : Sum (page 15173) 128 32 6625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15173x5_6 : Sum (page 15173) 160 31 2788 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15173x4_6 : Sum (page 15173) 128 63 9413 := join (a:=128) (n:=32) (m:=31) (z:=6625) (w:=2788) p15173x4_5 p15173x5_6
private theorem p15173x3_6 : Sum (page 15173) 96 95 53720 := join (a:=96) (n:=32) (m:=63) (z:=44307) (w:=9413) p15173x3_4 p15173x4_6
private theorem p15173x0_6 : Sum (page 15173) 0 191 2991 := join (a:=0) (n:=96) (m:=95) (z:=(-50729)) (w:=53720) p15173x0_3 p15173x3_6
private theorem r15173 : Mixed 15173 15174 := rect_one (certify (K:=336) (blocks:=191) (s:=(-1982)) (t:=2991) (by decide +kernel) s15173x0_2 p15173x0_6 (by decide +kernel))
private theorem g15173 : Mixed 15174 15187 := from_sparse (skip_interval (n:=13) (w:=0x2028401202088105602018203202) (by decide +kernel))
private theorem s15187x0_1 : Sum (candidate 15187) 1 192 (-1728) := checked (by decide +kernel)
private theorem s15187x1_2 : Sum (candidate 15187) 193 144 (-342) := checked (by decide +kernel)
private theorem s15187x0_2 : Sum (candidate 15187) 1 336 (-2070) := join (a:=1) (n:=192) (m:=144) (z:=(-1728)) (w:=(-342)) s15187x0_1 s15187x1_2
private theorem p15187x0_1 : Sum (page 15187) 0 32 60627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15187x1_2 : Sum (page 15187) 32 32 (-48866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15187x2_3 : Sum (page 15187) 64 32 (-62402) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15187x1_3 : Sum (page 15187) 32 64 (-111268) := join (a:=32) (n:=32) (m:=32) (z:=(-48866)) (w:=(-62402)) p15187x1_2 p15187x2_3
private theorem p15187x0_3 : Sum (page 15187) 0 96 (-50641) := join (a:=0) (n:=32) (m:=64) (z:=60627) (w:=(-111268)) p15187x0_1 p15187x1_3
private theorem p15187x3_4 : Sum (page 15187) 96 32 44316 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15187x4_5 : Sum (page 15187) 128 32 6525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15187x5_6 : Sum (page 15187) 160 31 2879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15187x4_6 : Sum (page 15187) 128 63 9404 := join (a:=128) (n:=32) (m:=31) (z:=6525) (w:=2879) p15187x4_5 p15187x5_6
private theorem p15187x3_6 : Sum (page 15187) 96 95 53720 := join (a:=96) (n:=32) (m:=63) (z:=44316) (w:=9404) p15187x3_4 p15187x4_6
private theorem p15187x0_6 : Sum (page 15187) 0 191 3079 := join (a:=0) (n:=96) (m:=95) (z:=(-50641)) (w:=53720) p15187x0_3 p15187x3_6
private theorem r15187 : Mixed 15187 15188 := rect_one (certify (K:=336) (blocks:=191) (s:=(-2070)) (t:=3079) (by decide +kernel) s15187x0_2 p15187x0_6 (by decide +kernel))
private theorem g15187 : Mixed 15188 15193 := from_sparse (skip_interval (n:=5) (w:=0x8058080604) (by decide +kernel))
private theorem s15193x0_1 : Sum (candidate 15193) 1 192 (-1726) := checked (by decide +kernel)
private theorem s15193x1_2 : Sum (candidate 15193) 193 144 (-344) := checked (by decide +kernel)
private theorem s15193x0_2 : Sum (candidate 15193) 1 336 (-2070) := join (a:=1) (n:=192) (m:=144) (z:=(-1726)) (w:=(-344)) s15193x0_1 s15193x1_2
private theorem p15193x0_1 : Sum (page 15193) 0 32 60604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15193x1_2 : Sum (page 15193) 32 32 (-48764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15193x2_3 : Sum (page 15193) 64 32 (-62450) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15193x1_3 : Sum (page 15193) 32 64 (-111214) := join (a:=32) (n:=32) (m:=32) (z:=(-48764)) (w:=(-62450)) p15193x1_2 p15193x2_3
private theorem p15193x0_3 : Sum (page 15193) 0 96 (-50610) := join (a:=0) (n:=32) (m:=64) (z:=60604) (w:=(-111214)) p15193x0_1 p15193x1_3
private theorem p15193x3_4 : Sum (page 15193) 96 32 44301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15193x4_5 : Sum (page 15193) 128 32 6577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15193x5_6 : Sum (page 15193) 160 31 2811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15193x4_6 : Sum (page 15193) 128 63 9388 := join (a:=128) (n:=32) (m:=31) (z:=6577) (w:=2811) p15193x4_5 p15193x5_6
private theorem p15193x3_6 : Sum (page 15193) 96 95 53689 := join (a:=96) (n:=32) (m:=63) (z:=44301) (w:=9388) p15193x3_4 p15193x4_6
private theorem p15193x0_6 : Sum (page 15193) 0 191 3079 := join (a:=0) (n:=96) (m:=95) (z:=(-50610)) (w:=53689) p15193x0_3 p15193x3_6
private theorem r15193 : Mixed 15193 15194 := rect_one (certify (K:=336) (blocks:=191) (s:=(-2070)) (t:=3079) (by decide +kernel) s15193x0_2 p15193x0_6 (by decide +kernel))
private theorem g15193 : Mixed 15194 15199 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s15199x0_1 : Sum (candidate 15199) 1 192 (-1663) := checked (by decide +kernel)
private theorem s15199x1_2 : Sum (candidate 15199) 193 144 (-293) := checked (by decide +kernel)
private theorem s15199x0_2 : Sum (candidate 15199) 1 336 (-1956) := join (a:=1) (n:=192) (m:=144) (z:=(-1663)) (w:=(-293)) s15199x0_1 s15199x1_2
private theorem p15199x0_1 : Sum (page 15199) 0 32 60630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15199x1_2 : Sum (page 15199) 32 32 (-48891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15199x2_3 : Sum (page 15199) 64 32 (-62378) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15199x1_3 : Sum (page 15199) 32 64 (-111269) := join (a:=32) (n:=32) (m:=32) (z:=(-48891)) (w:=(-62378)) p15199x1_2 p15199x2_3
private theorem p15199x0_3 : Sum (page 15199) 0 96 (-50639) := join (a:=0) (n:=32) (m:=64) (z:=60630) (w:=(-111269)) p15199x0_1 p15199x1_3
private theorem p15199x3_4 : Sum (page 15199) 96 32 44191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15199x4_5 : Sum (page 15199) 128 32 6584 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15199x5_6 : Sum (page 15199) 160 31 2829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15199x4_6 : Sum (page 15199) 128 63 9413 := join (a:=128) (n:=32) (m:=31) (z:=6584) (w:=2829) p15199x4_5 p15199x5_6
private theorem p15199x3_6 : Sum (page 15199) 96 95 53604 := join (a:=96) (n:=32) (m:=63) (z:=44191) (w:=9413) p15199x3_4 p15199x4_6
private theorem p15199x0_6 : Sum (page 15199) 0 191 2965 := join (a:=0) (n:=96) (m:=95) (z:=(-50639)) (w:=53604) p15199x0_3 p15199x3_6
private theorem r15199 : Mixed 15199 15200 := rect_one (certify (K:=336) (blocks:=191) (s:=(-1956)) (t:=2965) (by decide +kernel) s15199x0_2 p15199x0_6 (by decide +kernel))
private theorem g15199 : Mixed 15200 15217 := from_sparse (skip_interval (n:=17) (w:=0x10028080604038088608018080a040b8083620) (by decide +kernel))
private theorem s15217x0_1 : Sum (candidate 15217) 1 192 (-1573) := checked (by decide +kernel)
private theorem s15217x1_2 : Sum (candidate 15217) 193 145 (-343) := checked (by decide +kernel)
private theorem s15217x0_2 : Sum (candidate 15217) 1 337 (-1916) := join (a:=1) (n:=192) (m:=145) (z:=(-1573)) (w:=(-343)) s15217x0_1 s15217x1_2
private theorem p15217x0_1 : Sum (page 15217) 0 32 60466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15217x1_2 : Sum (page 15217) 32 32 (-48818) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15217x2_3 : Sum (page 15217) 64 32 (-62236) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15217x1_3 : Sum (page 15217) 32 64 (-111054) := join (a:=32) (n:=32) (m:=32) (z:=(-48818)) (w:=(-62236)) p15217x1_2 p15217x2_3
private theorem p15217x0_3 : Sum (page 15217) 0 96 (-50588) := join (a:=0) (n:=32) (m:=64) (z:=60466) (w:=(-111054)) p15217x0_1 p15217x1_3
private theorem p15217x3_4 : Sum (page 15217) 96 32 44230 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15217x4_5 : Sum (page 15217) 128 32 6502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15217x5_6 : Sum (page 15217) 160 30 6828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15217x4_6 : Sum (page 15217) 128 62 13330 := join (a:=128) (n:=32) (m:=30) (z:=6502) (w:=6828) p15217x4_5 p15217x5_6
private theorem p15217x3_6 : Sum (page 15217) 96 94 57560 := join (a:=96) (n:=32) (m:=62) (z:=44230) (w:=13330) p15217x3_4 p15217x4_6
private theorem p15217x0_6 : Sum (page 15217) 0 190 6972 := join (a:=0) (n:=96) (m:=94) (z:=(-50588)) (w:=57560) p15217x0_3 p15217x3_6
private theorem r15217 : Mixed 15217 15218 := rect_one (certify (K:=337) (blocks:=190) (s:=(-1916)) (t:=6972) (by decide +kernel) s15217x0_2 p15217x0_6 (by decide +kernel))
private theorem g15217 : Mixed 15218 15227 := from_sparse (skip_interval (n:=9) (w:=0x2018201a020f8101202) (by decide +kernel))
private theorem s15227x0_1 : Sum (candidate 15227) 1 192 (-1537) := checked (by decide +kernel)
private theorem s15227x1_2 : Sum (candidate 15227) 193 145 (-364) := checked (by decide +kernel)
private theorem s15227x0_2 : Sum (candidate 15227) 1 337 (-1901) := join (a:=1) (n:=192) (m:=145) (z:=(-1537)) (w:=(-364)) s15227x0_1 s15227x1_2
private theorem p15227x0_1 : Sum (page 15227) 0 32 60452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15227x1_2 : Sum (page 15227) 32 32 (-48736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15227x2_3 : Sum (page 15227) 64 32 (-62283) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15227x1_3 : Sum (page 15227) 32 64 (-111019) := join (a:=32) (n:=32) (m:=32) (z:=(-48736)) (w:=(-62283)) p15227x1_2 p15227x2_3
private theorem p15227x0_3 : Sum (page 15227) 0 96 (-50567) := join (a:=0) (n:=32) (m:=64) (z:=60452) (w:=(-111019)) p15227x0_1 p15227x1_3
private theorem p15227x3_4 : Sum (page 15227) 96 32 44073 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15227x4_5 : Sum (page 15227) 128 32 6568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15227x5_6 : Sum (page 15227) 160 30 6883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15227x4_6 : Sum (page 15227) 128 62 13451 := join (a:=128) (n:=32) (m:=30) (z:=6568) (w:=6883) p15227x4_5 p15227x5_6
private theorem p15227x3_6 : Sum (page 15227) 96 94 57524 := join (a:=96) (n:=32) (m:=62) (z:=44073) (w:=13451) p15227x3_4 p15227x4_6
private theorem p15227x0_6 : Sum (page 15227) 0 190 6957 := join (a:=0) (n:=96) (m:=94) (z:=(-50567)) (w:=57524) p15227x0_3 p15227x3_6
private theorem r15227 : Mixed 15227 15228 := rect_one (certify (K:=337) (blocks:=190) (s:=(-1901)) (t:=6957) (by decide +kernel) s15227x0_2 p15227x0_6 (by decide +kernel))
private theorem g15227 : Mixed 15228 15233 := from_sparse (skip_interval (n:=5) (w:=0x7701808c204) (by decide +kernel))
private theorem s15233x0_1 : Sum (candidate 15233) 1 192 (-1655) := checked (by decide +kernel)
private theorem s15233x1_2 : Sum (candidate 15233) 193 145 (-405) := checked (by decide +kernel)
private theorem s15233x0_2 : Sum (candidate 15233) 1 337 (-2060) := join (a:=1) (n:=192) (m:=145) (z:=(-1655)) (w:=(-405)) s15233x0_1 s15233x1_2
private theorem p15233x0_1 : Sum (page 15233) 0 32 60405 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15233x1_2 : Sum (page 15233) 32 32 (-48719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15233x2_3 : Sum (page 15233) 64 32 (-62129) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15233x1_3 : Sum (page 15233) 32 64 (-110848) := join (a:=32) (n:=32) (m:=32) (z:=(-48719)) (w:=(-62129)) p15233x1_2 p15233x2_3
private theorem p15233x0_3 : Sum (page 15233) 0 96 (-50443) := join (a:=0) (n:=32) (m:=64) (z:=60405) (w:=(-110848)) p15233x0_1 p15233x1_3
private theorem p15233x3_4 : Sum (page 15233) 96 32 44111 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15233x4_5 : Sum (page 15233) 128 32 6563 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15233x5_6 : Sum (page 15233) 160 30 6885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15233x4_6 : Sum (page 15233) 128 62 13448 := join (a:=128) (n:=32) (m:=30) (z:=6563) (w:=6885) p15233x4_5 p15233x5_6
private theorem p15233x3_6 : Sum (page 15233) 96 94 57559 := join (a:=96) (n:=32) (m:=62) (z:=44111) (w:=13448) p15233x3_4 p15233x4_6
private theorem p15233x0_6 : Sum (page 15233) 0 190 7116 := join (a:=0) (n:=96) (m:=94) (z:=(-50443)) (w:=57559) p15233x0_3 p15233x3_6
private theorem r15233 : Mixed 15233 15234 := rect_one (certify (K:=337) (blocks:=190) (s:=(-2060)) (t:=7116) (by decide +kernel) s15233x0_2 p15233x0_6 (by decide +kernel))
private theorem g15233 : Mixed 15234 15241 := from_sparse (skip_interval (n:=7) (w:=0x206202048100a02) (by decide +kernel))
private theorem s15241x0_1 : Sum (candidate 15241) 1 192 (-1664) := checked (by decide +kernel)
private theorem s15241x1_2 : Sum (candidate 15241) 193 145 (-367) := checked (by decide +kernel)
private theorem s15241x0_2 : Sum (candidate 15241) 1 337 (-2031) := join (a:=1) (n:=192) (m:=145) (z:=(-1664)) (w:=(-367)) s15241x0_1 s15241x1_2
private theorem p15241x0_1 : Sum (page 15241) 0 32 60462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15241x1_2 : Sum (page 15241) 32 32 (-48614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15241x2_3 : Sum (page 15241) 64 32 (-62301) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15241x1_3 : Sum (page 15241) 32 64 (-110915) := join (a:=32) (n:=32) (m:=32) (z:=(-48614)) (w:=(-62301)) p15241x1_2 p15241x2_3
private theorem p15241x0_3 : Sum (page 15241) 0 96 (-50453) := join (a:=0) (n:=32) (m:=64) (z:=60462) (w:=(-110915)) p15241x0_1 p15241x1_3
private theorem p15241x3_4 : Sum (page 15241) 96 32 44118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15241x4_5 : Sum (page 15241) 128 32 6595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15241x5_6 : Sum (page 15241) 160 30 6827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15241x4_6 : Sum (page 15241) 128 62 13422 := join (a:=128) (n:=32) (m:=30) (z:=6595) (w:=6827) p15241x4_5 p15241x5_6
private theorem p15241x3_6 : Sum (page 15241) 96 94 57540 := join (a:=96) (n:=32) (m:=62) (z:=44118) (w:=13422) p15241x3_4 p15241x4_6
private theorem p15241x0_6 : Sum (page 15241) 0 190 7087 := join (a:=0) (n:=96) (m:=94) (z:=(-50453)) (w:=57540) p15241x0_3 p15241x3_6
private theorem r15241 : Mixed 15241 15242 := rect_one (certify (K:=337) (blocks:=190) (s:=(-2031)) (t:=7087) (by decide +kernel) s15241x0_2 p15241x0_6 (by decide +kernel))
private theorem g15241 : Mixed 15242 15259 := from_sparse (skip_interval (n:=17) (w:=0x205820360203810ca02018409e02028100602) (by decide +kernel))
private theorem s15259x0_1 : Sum (candidate 15259) 1 192 (-1693) := checked (by decide +kernel)
private theorem s15259x1_2 : Sum (candidate 15259) 193 144 (-139) := checked (by decide +kernel)
private theorem s15259x0_2 : Sum (candidate 15259) 1 336 (-1832) := join (a:=1) (n:=192) (m:=144) (z:=(-1693)) (w:=(-139)) s15259x0_1 s15259x1_2
private theorem p15259x0_1 : Sum (page 15259) 0 32 60347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15259x1_2 : Sum (page 15259) 32 32 (-48643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15259x2_3 : Sum (page 15259) 64 32 (-62193) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15259x1_3 : Sum (page 15259) 32 64 (-110836) := join (a:=32) (n:=32) (m:=32) (z:=(-48643)) (w:=(-62193)) p15259x1_2 p15259x2_3
private theorem p15259x0_3 : Sum (page 15259) 0 96 (-50489) := join (a:=0) (n:=32) (m:=64) (z:=60347) (w:=(-110836)) p15259x0_1 p15259x1_3
private theorem p15259x3_4 : Sum (page 15259) 96 32 44010 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15259x4_5 : Sum (page 15259) 128 32 6532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15259x5_6 : Sum (page 15259) 160 30 6820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15259x4_6 : Sum (page 15259) 128 62 13352 := join (a:=128) (n:=32) (m:=30) (z:=6532) (w:=6820) p15259x4_5 p15259x5_6
private theorem p15259x3_6 : Sum (page 15259) 96 94 57362 := join (a:=96) (n:=32) (m:=62) (z:=44010) (w:=13352) p15259x3_4 p15259x4_6
private theorem p15259x0_6 : Sum (page 15259) 0 190 6873 := join (a:=0) (n:=96) (m:=94) (z:=(-50489)) (w:=57362) p15259x0_3 p15259x3_6
private theorem r15259 : Mixed 15259 15260 := rect_one (certify (K:=336) (blocks:=190) (s:=(-1832)) (t:=6873) (by decide +kernel) s15259x0_2 p15259x0_6 (by decide +kernel))
private theorem g15259 : Mixed 15260 15263 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s15263x0_1 : Sum (candidate 15263) 1 192 (-1856) := checked (by decide +kernel)
private theorem s15263x1_2 : Sum (candidate 15263) 193 144 (-173) := checked (by decide +kernel)
private theorem s15263x0_2 : Sum (candidate 15263) 1 336 (-2029) := join (a:=1) (n:=192) (m:=144) (z:=(-1856)) (w:=(-173)) s15263x0_1 s15263x1_2
private theorem p15263x0_1 : Sum (page 15263) 0 32 60338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15263x1_2 : Sum (page 15263) 32 32 (-48654) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15263x2_3 : Sum (page 15263) 64 32 (-62149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15263x1_3 : Sum (page 15263) 32 64 (-110803) := join (a:=32) (n:=32) (m:=32) (z:=(-48654)) (w:=(-62149)) p15263x1_2 p15263x2_3
private theorem p15263x0_3 : Sum (page 15263) 0 96 (-50465) := join (a:=0) (n:=32) (m:=64) (z:=60338) (w:=(-110803)) p15263x0_1 p15263x1_3
private theorem p15263x3_4 : Sum (page 15263) 96 32 44049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15263x4_5 : Sum (page 15263) 128 32 6564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15263x5_6 : Sum (page 15263) 160 30 6922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15263x4_6 : Sum (page 15263) 128 62 13486 := join (a:=128) (n:=32) (m:=30) (z:=6564) (w:=6922) p15263x4_5 p15263x5_6
private theorem p15263x3_6 : Sum (page 15263) 96 94 57535 := join (a:=96) (n:=32) (m:=62) (z:=44049) (w:=13486) p15263x3_4 p15263x4_6
private theorem p15263x0_6 : Sum (page 15263) 0 190 7070 := join (a:=0) (n:=96) (m:=94) (z:=(-50465)) (w:=57535) p15263x0_3 p15263x3_6
private theorem r15263 : Mixed 15263 15264 := rect_one (certify (K:=336) (blocks:=190) (s:=(-2029)) (t:=7070) (by decide +kernel) s15263x0_2 p15263x0_6 (by decide +kernel))
private theorem g15263 : Mixed 15264 15269 := from_sparse (skip_interval (n:=5) (w:=0x4018080a20) (by decide +kernel))
private theorem s15269x0_1 : Sum (candidate 15269) 1 192 (-1947) := checked (by decide +kernel)
private theorem s15269x1_2 : Sum (candidate 15269) 193 144 (-190) := checked (by decide +kernel)
private theorem s15269x0_2 : Sum (candidate 15269) 1 336 (-2137) := join (a:=1) (n:=192) (m:=144) (z:=(-1947)) (w:=(-190)) s15269x0_1 s15269x1_2
private theorem p15269x0_1 : Sum (page 15269) 0 32 60322 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15269x1_2 : Sum (page 15269) 32 32 (-48593) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15269x2_3 : Sum (page 15269) 64 32 (-62004) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15269x1_3 : Sum (page 15269) 32 64 (-110597) := join (a:=32) (n:=32) (m:=32) (z:=(-48593)) (w:=(-62004)) p15269x1_2 p15269x2_3
private theorem p15269x0_3 : Sum (page 15269) 0 96 (-50275) := join (a:=0) (n:=32) (m:=64) (z:=60322) (w:=(-110597)) p15269x0_1 p15269x1_3
private theorem p15269x3_4 : Sum (page 15269) 96 32 44080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15269x4_5 : Sum (page 15269) 128 32 6533 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15269x5_6 : Sum (page 15269) 160 30 6840 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15269x4_6 : Sum (page 15269) 128 62 13373 := join (a:=128) (n:=32) (m:=30) (z:=6533) (w:=6840) p15269x4_5 p15269x5_6
private theorem p15269x3_6 : Sum (page 15269) 96 94 57453 := join (a:=96) (n:=32) (m:=62) (z:=44080) (w:=13373) p15269x3_4 p15269x4_6
private theorem p15269x0_6 : Sum (page 15269) 0 190 7178 := join (a:=0) (n:=96) (m:=94) (z:=(-50275)) (w:=57453) p15269x0_3 p15269x3_6
private theorem r15269 : Mixed 15269 15270 := rect_one (certify (K:=336) (blocks:=190) (s:=(-2137)) (t:=7178) (by decide +kernel) s15269x0_2 p15269x0_6 (by decide +kernel))
private theorem g15269 : Mixed 15270 15271 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s15271x0_1 : Sum (candidate 15271) 1 192 (-1928) := checked (by decide +kernel)
private theorem s15271x1_2 : Sum (candidate 15271) 193 144 (-162) := checked (by decide +kernel)
private theorem s15271x0_2 : Sum (candidate 15271) 1 336 (-2090) := join (a:=1) (n:=192) (m:=144) (z:=(-1928)) (w:=(-162)) s15271x0_1 s15271x1_2
private theorem p15271x0_1 : Sum (page 15271) 0 32 60315 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15271x1_2 : Sum (page 15271) 32 32 (-48569) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15271x2_3 : Sum (page 15271) 64 32 (-62060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15271x1_3 : Sum (page 15271) 32 64 (-110629) := join (a:=32) (n:=32) (m:=32) (z:=(-48569)) (w:=(-62060)) p15271x1_2 p15271x2_3
private theorem p15271x0_3 : Sum (page 15271) 0 96 (-50314) := join (a:=0) (n:=32) (m:=64) (z:=60315) (w:=(-110629)) p15271x0_1 p15271x1_3
private theorem p15271x3_4 : Sum (page 15271) 96 32 44031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15271x4_5 : Sum (page 15271) 128 32 6552 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15271x5_6 : Sum (page 15271) 160 30 6862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15271x4_6 : Sum (page 15271) 128 62 13414 := join (a:=128) (n:=32) (m:=30) (z:=6552) (w:=6862) p15271x4_5 p15271x5_6
private theorem p15271x3_6 : Sum (page 15271) 96 94 57445 := join (a:=96) (n:=32) (m:=62) (z:=44031) (w:=13414) p15271x3_4 p15271x4_6
private theorem p15271x0_6 : Sum (page 15271) 0 190 7131 := join (a:=0) (n:=96) (m:=94) (z:=(-50314)) (w:=57445) p15271x0_3 p15271x3_6
private theorem r15271 : Mixed 15271 15272 := rect_one (certify (K:=336) (blocks:=190) (s:=(-2090)) (t:=7131) (by decide +kernel) s15271x0_2 p15271x0_6 (by decide +kernel))
private theorem g15271 : Mixed 15272 15277 := from_sparse (skip_interval (n:=5) (w:=0x40c8081208) (by decide +kernel))
private theorem s15277x0_1 : Sum (candidate 15277) 1 192 (-1871) := checked (by decide +kernel)
private theorem s15277x1_2 : Sum (candidate 15277) 193 144 (-130) := checked (by decide +kernel)
private theorem s15277x0_2 : Sum (candidate 15277) 1 336 (-2001) := join (a:=1) (n:=192) (m:=144) (z:=(-1871)) (w:=(-130)) s15277x0_1 s15277x1_2
private theorem p15277x0_1 : Sum (page 15277) 0 32 60285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15277x1_2 : Sum (page 15277) 32 32 (-48600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15277x2_3 : Sum (page 15277) 64 32 (-62048) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15277x1_3 : Sum (page 15277) 32 64 (-110648) := join (a:=32) (n:=32) (m:=32) (z:=(-48600)) (w:=(-62048)) p15277x1_2 p15277x2_3
private theorem p15277x0_3 : Sum (page 15277) 0 96 (-50363) := join (a:=0) (n:=32) (m:=64) (z:=60285) (w:=(-110648)) p15277x0_1 p15277x1_3
private theorem p15277x3_4 : Sum (page 15277) 96 32 43983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15277x4_5 : Sum (page 15277) 128 32 6547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15277x5_6 : Sum (page 15277) 160 30 6875 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15277x4_6 : Sum (page 15277) 128 62 13422 := join (a:=128) (n:=32) (m:=30) (z:=6547) (w:=6875) p15277x4_5 p15277x5_6
private theorem p15277x3_6 : Sum (page 15277) 96 94 57405 := join (a:=96) (n:=32) (m:=62) (z:=43983) (w:=13422) p15277x3_4 p15277x4_6
private theorem p15277x0_6 : Sum (page 15277) 0 190 7042 := join (a:=0) (n:=96) (m:=94) (z:=(-50363)) (w:=57405) p15277x0_3 p15277x3_6
private theorem r15277 : Mixed 15277 15278 := rect_one (certify (K:=336) (blocks:=190) (s:=(-2001)) (t:=7042) (by decide +kernel) s15277x0_2 p15277x0_6 (by decide +kernel))
private theorem g15277 : Mixed 15278 15287 := from_sparse (skip_interval (n:=9) (w:=0x2018102202038400602) (by decide +kernel))
private theorem s15287x0_1 : Sum (candidate 15287) 1 192 (-1764) := checked (by decide +kernel)
private theorem s15287x1_2 : Sum (candidate 15287) 193 144 (-187) := checked (by decide +kernel)
private theorem s15287x0_2 : Sum (candidate 15287) 1 336 (-1951) := join (a:=1) (n:=192) (m:=144) (z:=(-1764)) (w:=(-187)) s15287x0_1 s15287x1_2
private theorem p15287x0_1 : Sum (page 15287) 0 32 60294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15287x1_2 : Sum (page 15287) 32 32 (-48545) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15287x2_3 : Sum (page 15287) 64 32 (-62018) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15287x1_3 : Sum (page 15287) 32 64 (-110563) := join (a:=32) (n:=32) (m:=32) (z:=(-48545)) (w:=(-62018)) p15287x1_2 p15287x2_3
private theorem p15287x0_3 : Sum (page 15287) 0 96 (-50269) := join (a:=0) (n:=32) (m:=64) (z:=60294) (w:=(-110563)) p15287x0_1 p15287x1_3
private theorem p15287x3_4 : Sum (page 15287) 96 32 43941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15287x4_5 : Sum (page 15287) 128 32 6525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15287x5_6 : Sum (page 15287) 160 30 6795 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15287x4_6 : Sum (page 15287) 128 62 13320 := join (a:=128) (n:=32) (m:=30) (z:=6525) (w:=6795) p15287x4_5 p15287x5_6
private theorem p15287x3_6 : Sum (page 15287) 96 94 57261 := join (a:=96) (n:=32) (m:=62) (z:=43941) (w:=13320) p15287x3_4 p15287x4_6
private theorem p15287x0_6 : Sum (page 15287) 0 190 6992 := join (a:=0) (n:=96) (m:=94) (z:=(-50269)) (w:=57261) p15287x0_3 p15287x3_6
private theorem r15287 : Mixed 15287 15288 := rect_one (certify (K:=336) (blocks:=190) (s:=(-1951)) (t:=6992) (by decide +kernel) s15287x0_2 p15287x0_6 (by decide +kernel))
private theorem g15287 : Mixed 15288 15289 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s15289x0_1 : Sum (candidate 15289) 1 192 (-1637) := checked (by decide +kernel)
private theorem s15289x1_2 : Sum (candidate 15289) 193 144 (-233) := checked (by decide +kernel)
private theorem s15289x0_2 : Sum (candidate 15289) 1 336 (-1870) := join (a:=1) (n:=192) (m:=144) (z:=(-1637)) (w:=(-233)) s15289x0_1 s15289x1_2
private theorem p15289x0_1 : Sum (page 15289) 0 32 60197 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15289x1_2 : Sum (page 15289) 32 32 (-48553) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15289x2_3 : Sum (page 15289) 64 32 (-62005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15289x1_3 : Sum (page 15289) 32 64 (-110558) := join (a:=32) (n:=32) (m:=32) (z:=(-48553)) (w:=(-62005)) p15289x1_2 p15289x2_3
private theorem p15289x0_3 : Sum (page 15289) 0 96 (-50361) := join (a:=0) (n:=32) (m:=64) (z:=60197) (w:=(-110558)) p15289x0_1 p15289x1_3
private theorem p15289x3_4 : Sum (page 15289) 96 32 43979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15289x4_5 : Sum (page 15289) 128 32 6487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15289x5_6 : Sum (page 15289) 160 30 6806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15289x4_6 : Sum (page 15289) 128 62 13293 := join (a:=128) (n:=32) (m:=30) (z:=6487) (w:=6806) p15289x4_5 p15289x5_6
private theorem p15289x3_6 : Sum (page 15289) 96 94 57272 := join (a:=96) (n:=32) (m:=62) (z:=43979) (w:=13293) p15289x3_4 p15289x4_6
private theorem p15289x0_6 : Sum (page 15289) 0 190 6911 := join (a:=0) (n:=96) (m:=94) (z:=(-50361)) (w:=57272) p15289x0_3 p15289x3_6
private theorem r15289 : Mixed 15289 15290 := rect_one (certify (K:=336) (blocks:=190) (s:=(-1870)) (t:=6911) (by decide +kernel) s15289x0_2 p15289x0_6 (by decide +kernel))
private theorem g15289 : Mixed 15290 15299 := from_sparse (skip_interval (n:=9) (w:=0x2019000a02148101202) (by decide +kernel))
private theorem s15299x0_1 : Sum (candidate 15299) 1 192 (-1714) := checked (by decide +kernel)
private theorem s15299x1_2 : Sum (candidate 15299) 193 143 (-266) := checked (by decide +kernel)
private theorem s15299x0_2 : Sum (candidate 15299) 1 335 (-1980) := join (a:=1) (n:=192) (m:=143) (z:=(-1714)) (w:=(-266)) s15299x0_1 s15299x1_2
private theorem p15299x0_1 : Sum (page 15299) 0 32 60242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15299x1_2 : Sum (page 15299) 32 32 (-48523) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15299x2_3 : Sum (page 15299) 64 32 (-61900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15299x1_3 : Sum (page 15299) 32 64 (-110423) := join (a:=32) (n:=32) (m:=32) (z:=(-48523)) (w:=(-61900)) p15299x1_2 p15299x2_3
private theorem p15299x0_3 : Sum (page 15299) 0 96 (-50181) := join (a:=0) (n:=32) (m:=64) (z:=60242) (w:=(-110423)) p15299x0_1 p15299x1_3
private theorem p15299x3_4 : Sum (page 15299) 96 32 43883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15299x4_5 : Sum (page 15299) 128 32 6527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15299x5_6 : Sum (page 15299) 160 30 6777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15299x4_6 : Sum (page 15299) 128 62 13304 := join (a:=128) (n:=32) (m:=30) (z:=6527) (w:=6777) p15299x4_5 p15299x5_6
private theorem p15299x3_6 : Sum (page 15299) 96 94 57187 := join (a:=96) (n:=32) (m:=62) (z:=43883) (w:=13304) p15299x3_4 p15299x4_6
private theorem p15299x0_6 : Sum (page 15299) 0 190 7006 := join (a:=0) (n:=96) (m:=94) (z:=(-50181)) (w:=57187) p15299x0_3 p15299x3_6
private theorem r15299 : Mixed 15299 15300 := rect_one (certify (K:=335) (blocks:=190) (s:=(-1980)) (t:=7006) (by decide +kernel) s15299x0_2 p15299x0_6 (by decide +kernel))
private theorem g15299 : Mixed 15300 15307 := from_sparse (skip_interval (n:=7) (w:=0x80a08018081604) (by decide +kernel))
private theorem s15307x0_1 : Sum (candidate 15307) 1 192 (-1800) := checked (by decide +kernel)
private theorem s15307x1_2 : Sum (candidate 15307) 193 143 (-227) := checked (by decide +kernel)
private theorem s15307x0_2 : Sum (candidate 15307) 1 335 (-2027) := join (a:=1) (n:=192) (m:=143) (z:=(-1800)) (w:=(-227)) s15307x0_1 s15307x1_2
private theorem p15307x0_1 : Sum (page 15307) 0 32 60118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15307x1_2 : Sum (page 15307) 32 32 (-48512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15307x2_3 : Sum (page 15307) 64 32 (-61945) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15307x1_3 : Sum (page 15307) 32 64 (-110457) := join (a:=32) (n:=32) (m:=32) (z:=(-48512)) (w:=(-61945)) p15307x1_2 p15307x2_3
private theorem p15307x0_3 : Sum (page 15307) 0 96 (-50339) := join (a:=0) (n:=32) (m:=64) (z:=60118) (w:=(-110457)) p15307x0_1 p15307x1_3
private theorem p15307x3_4 : Sum (page 15307) 96 32 43992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15307x4_5 : Sum (page 15307) 128 32 6524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15307x5_6 : Sum (page 15307) 160 30 6876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15307x4_6 : Sum (page 15307) 128 62 13400 := join (a:=128) (n:=32) (m:=30) (z:=6524) (w:=6876) p15307x4_5 p15307x5_6
private theorem p15307x3_6 : Sum (page 15307) 96 94 57392 := join (a:=96) (n:=32) (m:=62) (z:=43992) (w:=13400) p15307x3_4 p15307x4_6
private theorem p15307x0_6 : Sum (page 15307) 0 190 7053 := join (a:=0) (n:=96) (m:=94) (z:=(-50339)) (w:=57392) p15307x0_3 p15307x3_6
private theorem r15307 : Mixed 15307 15308 := rect_one (certify (K:=335) (blocks:=190) (s:=(-2027)) (t:=7053) (by decide +kernel) s15307x0_2 p15307x0_6 (by decide +kernel))
private theorem g15307 : Mixed 15308 15313 := from_sparse (skip_interval (n:=5) (w:=0x101e8080e04) (by decide +kernel))
private theorem s15313x0_1 : Sum (candidate 15313) 1 192 (-1869) := checked (by decide +kernel)
private theorem s15313x1_2 : Sum (candidate 15313) 193 143 (-161) := checked (by decide +kernel)
private theorem s15313x0_2 : Sum (candidate 15313) 1 335 (-2030) := join (a:=1) (n:=192) (m:=143) (z:=(-1869)) (w:=(-161)) s15313x0_1 s15313x1_2
private theorem p15313x0_1 : Sum (page 15313) 0 32 60138 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15313x1_2 : Sum (page 15313) 32 32 (-48484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15313x2_3 : Sum (page 15313) 64 32 (-61899) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15313x1_3 : Sum (page 15313) 32 64 (-110383) := join (a:=32) (n:=32) (m:=32) (z:=(-48484)) (w:=(-61899)) p15313x1_2 p15313x2_3
private theorem p15313x0_3 : Sum (page 15313) 0 96 (-50245) := join (a:=0) (n:=32) (m:=64) (z:=60138) (w:=(-110383)) p15313x0_1 p15313x1_3
private theorem p15313x3_4 : Sum (page 15313) 96 32 43920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15313x4_5 : Sum (page 15313) 128 32 6490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15313x5_6 : Sum (page 15313) 160 30 6891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15313x4_6 : Sum (page 15313) 128 62 13381 := join (a:=128) (n:=32) (m:=30) (z:=6490) (w:=6891) p15313x4_5 p15313x5_6
private theorem p15313x3_6 : Sum (page 15313) 96 94 57301 := join (a:=96) (n:=32) (m:=62) (z:=43920) (w:=13381) p15313x3_4 p15313x4_6
private theorem p15313x0_6 : Sum (page 15313) 0 190 7056 := join (a:=0) (n:=96) (m:=94) (z:=(-50245)) (w:=57301) p15313x0_3 p15313x3_6
private theorem r15313 : Mixed 15313 15314 := rect_one (certify (K:=335) (blocks:=190) (s:=(-2030)) (t:=7056) (by decide +kernel) s15313x0_2 p15313x0_6 (by decide +kernel))
private theorem g15313 : Mixed 15314 15319 := from_sparse (skip_interval (n:=5) (w:=0x21a8100602) (by decide +kernel))
private theorem s15319x0_1 : Sum (candidate 15319) 1 192 (-1820) := checked (by decide +kernel)
private theorem s15319x1_2 : Sum (candidate 15319) 193 143 (-190) := checked (by decide +kernel)
private theorem s15319x0_2 : Sum (candidate 15319) 1 335 (-2010) := join (a:=1) (n:=192) (m:=143) (z:=(-1820)) (w:=(-190)) s15319x0_1 s15319x1_2
private theorem p15319x0_1 : Sum (page 15319) 0 32 60061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15319x1_2 : Sum (page 15319) 32 32 (-48428) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15319x2_3 : Sum (page 15319) 64 32 (-61823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15319x1_3 : Sum (page 15319) 32 64 (-110251) := join (a:=32) (n:=32) (m:=32) (z:=(-48428)) (w:=(-61823)) p15319x1_2 p15319x2_3
private theorem p15319x0_3 : Sum (page 15319) 0 96 (-50190) := join (a:=0) (n:=32) (m:=64) (z:=60061) (w:=(-110251)) p15319x0_1 p15319x1_3
private theorem p15319x3_4 : Sum (page 15319) 96 32 43867 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15319x4_5 : Sum (page 15319) 128 32 6495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15319x5_6 : Sum (page 15319) 160 30 6864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15319x4_6 : Sum (page 15319) 128 62 13359 := join (a:=128) (n:=32) (m:=30) (z:=6495) (w:=6864) p15319x4_5 p15319x5_6
private theorem p15319x3_6 : Sum (page 15319) 96 94 57226 := join (a:=96) (n:=32) (m:=62) (z:=43867) (w:=13359) p15319x3_4 p15319x4_6
private theorem p15319x0_6 : Sum (page 15319) 0 190 7036 := join (a:=0) (n:=96) (m:=94) (z:=(-50190)) (w:=57226) p15319x0_3 p15319x3_6
private theorem r15319 : Mixed 15319 15320 := rect_one (certify (K:=335) (blocks:=190) (s:=(-2010)) (t:=7036) (by decide +kernel) s15319x0_2 p15319x0_6 (by decide +kernel))
private theorem g15319 : Mixed 15320 15329 := from_sparse (skip_interval (n:=9) (w:=0x20048083204038080608) (by decide +kernel))
private theorem s15329x0_1 : Sum (candidate 15329) 1 192 (-1991) := checked (by decide +kernel)
private theorem s15329x1_2 : Sum (candidate 15329) 193 143 38 := checked (by decide +kernel)
private theorem s15329x0_2 : Sum (candidate 15329) 1 335 (-1953) := join (a:=1) (n:=192) (m:=143) (z:=(-1991)) (w:=38) s15329x0_1 s15329x1_2
private theorem p15329x0_1 : Sum (page 15329) 0 32 60104 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15329x1_2 : Sum (page 15329) 32 32 (-48351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15329x2_3 : Sum (page 15329) 64 32 (-61889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15329x1_3 : Sum (page 15329) 32 64 (-110240) := join (a:=32) (n:=32) (m:=32) (z:=(-48351)) (w:=(-61889)) p15329x1_2 p15329x2_3
private theorem p15329x0_3 : Sum (page 15329) 0 96 (-50136) := join (a:=0) (n:=32) (m:=64) (z:=60104) (w:=(-110240)) p15329x0_1 p15329x1_3
private theorem p15329x3_4 : Sum (page 15329) 96 32 43846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15329x4_5 : Sum (page 15329) 128 32 6474 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15329x5_6 : Sum (page 15329) 160 30 6795 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15329x4_6 : Sum (page 15329) 128 62 13269 := join (a:=128) (n:=32) (m:=30) (z:=6474) (w:=6795) p15329x4_5 p15329x5_6
private theorem p15329x3_6 : Sum (page 15329) 96 94 57115 := join (a:=96) (n:=32) (m:=62) (z:=43846) (w:=13269) p15329x3_4 p15329x4_6
private theorem p15329x0_6 : Sum (page 15329) 0 190 6979 := join (a:=0) (n:=96) (m:=94) (z:=(-50136)) (w:=57115) p15329x0_3 p15329x3_6
private theorem r15329 : Mixed 15329 15330 := rect_one (certify (K:=335) (blocks:=190) (s:=(-1953)) (t:=6979) (by decide +kernel) s15329x0_2 p15329x0_6 (by decide +kernel))
private theorem g15329 : Mixed 15330 15331 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s15331x0_1 : Sum (candidate 15331) 1 192 (-2008) := checked (by decide +kernel)
private theorem s15331x1_2 : Sum (candidate 15331) 193 143 40 := checked (by decide +kernel)
private theorem s15331x0_2 : Sum (candidate 15331) 1 335 (-1968) := join (a:=1) (n:=192) (m:=143) (z:=(-2008)) (w:=40) s15331x0_1 s15331x1_2
private theorem p15331x0_1 : Sum (page 15331) 0 32 60103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15331x1_2 : Sum (page 15331) 32 32 (-48490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15331x2_3 : Sum (page 15331) 64 32 (-61792) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15331x1_3 : Sum (page 15331) 32 64 (-110282) := join (a:=32) (n:=32) (m:=32) (z:=(-48490)) (w:=(-61792)) p15331x1_2 p15331x2_3
private theorem p15331x0_3 : Sum (page 15331) 0 96 (-50179) := join (a:=0) (n:=32) (m:=64) (z:=60103) (w:=(-110282)) p15331x0_1 p15331x1_3
private theorem p15331x3_4 : Sum (page 15331) 96 32 43897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15331x4_5 : Sum (page 15331) 128 32 6512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15331x5_6 : Sum (page 15331) 160 30 6764 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15331x4_6 : Sum (page 15331) 128 62 13276 := join (a:=128) (n:=32) (m:=30) (z:=6512) (w:=6764) p15331x4_5 p15331x5_6
private theorem p15331x3_6 : Sum (page 15331) 96 94 57173 := join (a:=96) (n:=32) (m:=62) (z:=43897) (w:=13276) p15331x3_4 p15331x4_6
private theorem p15331x0_6 : Sum (page 15331) 0 190 6994 := join (a:=0) (n:=96) (m:=94) (z:=(-50179)) (w:=57173) p15331x0_3 p15331x3_6
private theorem r15331 : Mixed 15331 15332 := rect_one (certify (K:=335) (blocks:=190) (s:=(-1968)) (t:=6994) (by decide +kernel) s15331x0_2 p15331x0_6 (by decide +kernel))
private theorem g15331 : Mixed 15332 15349 := from_sparse (skip_interval (n:=17) (w:=0x4338081210218083a04018086208028080604) (by decide +kernel))
private theorem s15349x0_1 : Sum (candidate 15349) 1 192 (-1956) := checked (by decide +kernel)
private theorem s15349x1_2 : Sum (candidate 15349) 193 142 (-46) := checked (by decide +kernel)
private theorem s15349x0_2 : Sum (candidate 15349) 1 334 (-2002) := join (a:=1) (n:=192) (m:=142) (z:=(-1956)) (w:=(-46)) s15349x0_1 s15349x1_2
private theorem p15349x0_1 : Sum (page 15349) 0 32 60032 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15349x1_2 : Sum (page 15349) 32 32 (-48371) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15349x2_3 : Sum (page 15349) 64 32 (-61783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15349x1_3 : Sum (page 15349) 32 64 (-110154) := join (a:=32) (n:=32) (m:=32) (z:=(-48371)) (w:=(-61783)) p15349x1_2 p15349x2_3
private theorem p15349x0_3 : Sum (page 15349) 0 96 (-50122) := join (a:=0) (n:=32) (m:=64) (z:=60032) (w:=(-110154)) p15349x0_1 p15349x1_3
private theorem p15349x3_4 : Sum (page 15349) 96 32 43767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15349x4_5 : Sum (page 15349) 128 32 6543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15349x5_6 : Sum (page 15349) 160 30 6825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15349x4_6 : Sum (page 15349) 128 62 13368 := join (a:=128) (n:=32) (m:=30) (z:=6543) (w:=6825) p15349x4_5 p15349x5_6
private theorem p15349x3_6 : Sum (page 15349) 96 94 57135 := join (a:=96) (n:=32) (m:=62) (z:=43767) (w:=13368) p15349x3_4 p15349x4_6
private theorem p15349x0_6 : Sum (page 15349) 0 190 7013 := join (a:=0) (n:=96) (m:=94) (z:=(-50122)) (w:=57135) p15349x0_3 p15349x3_6
private theorem r15349 : Mixed 15349 15350 := rect_one (certify (K:=334) (blocks:=190) (s:=(-2002)) (t:=7013) (by decide +kernel) s15349x0_2 p15349x0_6 (by decide +kernel))
private theorem g15349 : Mixed 15350 15359 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02068200602) (by decide +kernel))
private theorem s15359x0_1 : Sum (candidate 15359) 1 192 (-1951) := checked (by decide +kernel)
private theorem s15359x1_2 : Sum (candidate 15359) 193 142 (-124) := checked (by decide +kernel)
private theorem s15359x0_2 : Sum (candidate 15359) 1 334 (-2075) := join (a:=1) (n:=192) (m:=142) (z:=(-1951)) (w:=(-124)) s15359x0_1 s15359x1_2
private theorem p15359x0_1 : Sum (page 15359) 0 32 59941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15359x1_2 : Sum (page 15359) 32 32 (-48357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15359x2_3 : Sum (page 15359) 64 32 (-61697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15359x1_3 : Sum (page 15359) 32 64 (-110054) := join (a:=32) (n:=32) (m:=32) (z:=(-48357)) (w:=(-61697)) p15359x1_2 p15359x2_3
private theorem p15359x0_3 : Sum (page 15359) 0 96 (-50113) := join (a:=0) (n:=32) (m:=64) (z:=59941) (w:=(-110054)) p15359x0_1 p15359x1_3
private theorem p15359x3_4 : Sum (page 15359) 96 32 43865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15359x4_5 : Sum (page 15359) 128 32 6512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15359x5_6 : Sum (page 15359) 160 30 6822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15359x4_6 : Sum (page 15359) 128 62 13334 := join (a:=128) (n:=32) (m:=30) (z:=6512) (w:=6822) p15359x4_5 p15359x5_6
private theorem p15359x3_6 : Sum (page 15359) 96 94 57199 := join (a:=96) (n:=32) (m:=62) (z:=43865) (w:=13334) p15359x3_4 p15359x4_6
private theorem p15359x0_6 : Sum (page 15359) 0 190 7086 := join (a:=0) (n:=96) (m:=94) (z:=(-50113)) (w:=57199) p15359x0_3 p15359x3_6
private theorem r15359 : Mixed 15359 15360 := rect_one (certify (K:=334) (blocks:=190) (s:=(-2075)) (t:=7086) (by decide +kernel) s15359x0_2 p15359x0_6 (by decide +kernel))
private theorem g15359 : Mixed 15360 15361 := from_sparse (skip_interval (n:=1) (w:=0xf) (by decide +kernel))
private theorem s15361x0_1 : Sum (candidate 15361) 1 192 (-2005) := checked (by decide +kernel)
private theorem s15361x1_2 : Sum (candidate 15361) 193 142 (-89) := checked (by decide +kernel)
private theorem s15361x0_2 : Sum (candidate 15361) 1 334 (-2094) := join (a:=1) (n:=192) (m:=142) (z:=(-2005)) (w:=(-89)) s15361x0_1 s15361x1_2
private theorem p15361x0_1 : Sum (page 15361) 0 32 59916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15361x1_2 : Sum (page 15361) 32 32 (-48273) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15361x2_3 : Sum (page 15361) 64 32 (-61681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15361x1_3 : Sum (page 15361) 32 64 (-109954) := join (a:=32) (n:=32) (m:=32) (z:=(-48273)) (w:=(-61681)) p15361x1_2 p15361x2_3
private theorem p15361x0_3 : Sum (page 15361) 0 96 (-50038) := join (a:=0) (n:=32) (m:=64) (z:=59916) (w:=(-109954)) p15361x0_1 p15361x1_3
private theorem p15361x3_4 : Sum (page 15361) 96 32 43822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15361x4_5 : Sum (page 15361) 128 32 6500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15361x5_6 : Sum (page 15361) 160 30 6821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15361x4_6 : Sum (page 15361) 128 62 13321 := join (a:=128) (n:=32) (m:=30) (z:=6500) (w:=6821) p15361x4_5 p15361x5_6
private theorem p15361x3_6 : Sum (page 15361) 96 94 57143 := join (a:=96) (n:=32) (m:=62) (z:=43822) (w:=13321) p15361x3_4 p15361x4_6
private theorem p15361x0_6 : Sum (page 15361) 0 190 7105 := join (a:=0) (n:=96) (m:=94) (z:=(-50038)) (w:=57143) p15361x0_3 p15361x3_6
private theorem r15361 : Mixed 15361 15362 := rect_one (certify (K:=334) (blocks:=190) (s:=(-2094)) (t:=7105) (by decide +kernel) s15361x0_2 p15361x0_6 (by decide +kernel))
private theorem g15361 : Mixed 15362 15373 := from_sparse (skip_interval (n:=11) (w:=0x10260201820f202028103602) (by decide +kernel))
private theorem s15373x0_1 : Sum (candidate 15373) 1 192 (-1942) := checked (by decide +kernel)
private theorem s15373x1_2 : Sum (candidate 15373) 193 142 52 := checked (by decide +kernel)
private theorem s15373x0_2 : Sum (candidate 15373) 1 334 (-1890) := join (a:=1) (n:=192) (m:=142) (z:=(-1942)) (w:=52) s15373x0_1 s15373x1_2
private theorem p15373x0_1 : Sum (page 15373) 0 32 59895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15373x1_2 : Sum (page 15373) 32 32 (-48304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15373x2_3 : Sum (page 15373) 64 32 (-61675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15373x1_3 : Sum (page 15373) 32 64 (-109979) := join (a:=32) (n:=32) (m:=32) (z:=(-48304)) (w:=(-61675)) p15373x1_2 p15373x2_3
private theorem p15373x0_3 : Sum (page 15373) 0 96 (-50084) := join (a:=0) (n:=32) (m:=64) (z:=59895) (w:=(-109979)) p15373x0_1 p15373x1_3
private theorem p15373x3_4 : Sum (page 15373) 96 32 43727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15373x4_5 : Sum (page 15373) 128 32 6479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15373x5_6 : Sum (page 15373) 160 30 6779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15373x4_6 : Sum (page 15373) 128 62 13258 := join (a:=128) (n:=32) (m:=30) (z:=6479) (w:=6779) p15373x4_5 p15373x5_6
private theorem p15373x3_6 : Sum (page 15373) 96 94 56985 := join (a:=96) (n:=32) (m:=62) (z:=43727) (w:=13258) p15373x3_4 p15373x4_6
private theorem p15373x0_6 : Sum (page 15373) 0 190 6901 := join (a:=0) (n:=96) (m:=94) (z:=(-50084)) (w:=56985) p15373x0_3 p15373x3_6
private theorem r15373 : Mixed 15373 15374 := rect_one (certify (K:=334) (blocks:=190) (s:=(-1890)) (t:=6901) (by decide +kernel) s15373x0_2 p15373x0_6 (by decide +kernel))
private theorem g15373 : Mixed 15374 15377 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s15377x0_1 : Sum (candidate 15377) 1 192 (-1959) := checked (by decide +kernel)
private theorem s15377x1_2 : Sum (candidate 15377) 193 144 125 := checked (by decide +kernel)
private theorem s15377x0_2 : Sum (candidate 15377) 1 336 (-1834) := join (a:=1) (n:=192) (m:=144) (z:=(-1959)) (w:=125) s15377x0_1 s15377x1_2
private theorem p15377x0_1 : Sum (page 15377) 0 32 59881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15377x1_2 : Sum (page 15377) 32 32 (-48293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15377x2_3 : Sum (page 15377) 64 32 (-61606) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15377x1_3 : Sum (page 15377) 32 64 (-109899) := join (a:=32) (n:=32) (m:=32) (z:=(-48293)) (w:=(-61606)) p15377x1_2 p15377x2_3
private theorem p15377x0_3 : Sum (page 15377) 0 96 (-50018) := join (a:=0) (n:=32) (m:=64) (z:=59881) (w:=(-109899)) p15377x0_1 p15377x1_3
private theorem p15377x3_4 : Sum (page 15377) 96 32 43661 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15377x4_5 : Sum (page 15377) 128 32 6483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15377x5_6 : Sum (page 15377) 160 29 9101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15377x4_6 : Sum (page 15377) 128 61 15584 := join (a:=128) (n:=32) (m:=29) (z:=6483) (w:=9101) p15377x4_5 p15377x5_6
private theorem p15377x3_6 : Sum (page 15377) 96 93 59245 := join (a:=96) (n:=32) (m:=61) (z:=43661) (w:=15584) p15377x3_4 p15377x4_6
private theorem p15377x0_6 : Sum (page 15377) 0 189 9227 := join (a:=0) (n:=96) (m:=93) (z:=(-50018)) (w:=59245) p15377x0_3 p15377x3_6
private theorem r15377 : Mixed 15377 15378 := rect_one (certify (K:=336) (blocks:=189) (s:=(-1834)) (t:=9227) (by decide +kernel) s15377x0_2 p15377x0_6 (by decide +kernel))
private theorem g15377 : Mixed 15378 15383 := from_sparse (skip_interval (n:=5) (w:=0x2048100e02) (by decide +kernel))
private theorem s15383x0_1 : Sum (candidate 15383) 1 192 (-1930) := checked (by decide +kernel)
private theorem s15383x1_2 : Sum (candidate 15383) 193 143 12 := checked (by decide +kernel)
private theorem s15383x0_2 : Sum (candidate 15383) 1 335 (-1918) := join (a:=1) (n:=192) (m:=143) (z:=(-1930)) (w:=12) s15383x0_1 s15383x1_2
private theorem p15383x0_1 : Sum (page 15383) 0 32 59895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15383x1_2 : Sum (page 15383) 32 32 (-48295) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15383x2_3 : Sum (page 15383) 64 32 (-61645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15383x1_3 : Sum (page 15383) 32 64 (-109940) := join (a:=32) (n:=32) (m:=32) (z:=(-48295)) (w:=(-61645)) p15383x1_2 p15383x2_3
private theorem p15383x0_3 : Sum (page 15383) 0 96 (-50045) := join (a:=0) (n:=32) (m:=64) (z:=59895) (w:=(-109940)) p15383x0_1 p15383x1_3
private theorem p15383x3_4 : Sum (page 15383) 96 32 43697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15383x4_5 : Sum (page 15383) 128 32 6536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15383x5_6 : Sum (page 15383) 160 29 9101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15383x4_6 : Sum (page 15383) 128 61 15637 := join (a:=128) (n:=32) (m:=29) (z:=6536) (w:=9101) p15383x4_5 p15383x5_6
private theorem p15383x3_6 : Sum (page 15383) 96 93 59334 := join (a:=96) (n:=32) (m:=61) (z:=43697) (w:=15637) p15383x3_4 p15383x4_6
private theorem p15383x0_6 : Sum (page 15383) 0 189 9289 := join (a:=0) (n:=96) (m:=93) (z:=(-50045)) (w:=59334) p15383x0_3 p15383x3_6
private theorem r15383 : Mixed 15383 15384 := rect_one (certify (K:=335) (blocks:=189) (s:=(-1918)) (t:=9289) (by decide +kernel) s15383x0_2 p15383x0_6 (by decide +kernel))
private theorem g15383 : Mixed 15384 15391 := from_sparse (skip_interval (n:=7) (w:=0x81604018080a08) (by decide +kernel))
private theorem s15391x0_1 : Sum (candidate 15391) 1 192 (-2141) := checked (by decide +kernel)
private theorem s15391x1_2 : Sum (candidate 15391) 193 143 81 := checked (by decide +kernel)
private theorem s15391x0_2 : Sum (candidate 15391) 1 335 (-2060) := join (a:=1) (n:=192) (m:=143) (z:=(-2141)) (w:=81) s15391x0_1 s15391x1_2
private theorem p15391x0_1 : Sum (page 15391) 0 32 59855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15391x1_2 : Sum (page 15391) 32 32 (-48158) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15391x2_3 : Sum (page 15391) 64 32 (-61632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15391x1_3 : Sum (page 15391) 32 64 (-109790) := join (a:=32) (n:=32) (m:=32) (z:=(-48158)) (w:=(-61632)) p15391x1_2 p15391x2_3
private theorem p15391x0_3 : Sum (page 15391) 0 96 (-49935) := join (a:=0) (n:=32) (m:=64) (z:=59855) (w:=(-109790)) p15391x0_1 p15391x1_3
private theorem p15391x3_4 : Sum (page 15391) 96 32 43716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15391x4_5 : Sum (page 15391) 128 32 6512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15391x5_6 : Sum (page 15391) 160 29 9138 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15391x4_6 : Sum (page 15391) 128 61 15650 := join (a:=128) (n:=32) (m:=29) (z:=6512) (w:=9138) p15391x4_5 p15391x5_6
private theorem p15391x3_6 : Sum (page 15391) 96 93 59366 := join (a:=96) (n:=32) (m:=61) (z:=43716) (w:=15650) p15391x3_4 p15391x4_6
private theorem p15391x0_6 : Sum (page 15391) 0 189 9431 := join (a:=0) (n:=96) (m:=93) (z:=(-49935)) (w:=59366) p15391x0_3 p15391x3_6
private theorem r15391 : Mixed 15391 15392 := rect_one (certify (K:=335) (blocks:=189) (s:=(-2060)) (t:=9431) (by decide +kernel) s15391x0_2 p15391x0_6 (by decide +kernel))
private theorem g15391 : Mixed 15392 15401 := from_sparse (skip_interval (n:=9) (w:=0x804808b204028080620) (by decide +kernel))
private theorem s15401x0_1 : Sum (candidate 15401) 1 192 (-2074) := checked (by decide +kernel)
private theorem s15401x1_2 : Sum (candidate 15401) 193 143 181 := checked (by decide +kernel)
private theorem s15401x0_2 : Sum (candidate 15401) 1 335 (-1893) := join (a:=1) (n:=192) (m:=143) (z:=(-2074)) (w:=181) s15401x0_1 s15401x1_2
private theorem p15401x0_1 : Sum (page 15401) 0 32 59777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15401x1_2 : Sum (page 15401) 32 32 (-48270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15401x2_3 : Sum (page 15401) 64 32 (-61526) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15401x1_3 : Sum (page 15401) 32 64 (-109796) := join (a:=32) (n:=32) (m:=32) (z:=(-48270)) (w:=(-61526)) p15401x1_2 p15401x2_3
private theorem p15401x0_3 : Sum (page 15401) 0 96 (-50019) := join (a:=0) (n:=32) (m:=64) (z:=59777) (w:=(-109796)) p15401x0_1 p15401x1_3
private theorem p15401x3_4 : Sum (page 15401) 96 32 43685 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15401x4_5 : Sum (page 15401) 128 32 6465 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15401x5_6 : Sum (page 15401) 160 29 9133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15401x4_6 : Sum (page 15401) 128 61 15598 := join (a:=128) (n:=32) (m:=29) (z:=6465) (w:=9133) p15401x4_5 p15401x5_6
private theorem p15401x3_6 : Sum (page 15401) 96 93 59283 := join (a:=96) (n:=32) (m:=61) (z:=43685) (w:=15598) p15401x3_4 p15401x4_6
private theorem p15401x0_6 : Sum (page 15401) 0 189 9264 := join (a:=0) (n:=96) (m:=93) (z:=(-50019)) (w:=59283) p15401x0_3 p15401x3_6
private theorem r15401 : Mixed 15401 15402 := rect_one (certify (K:=335) (blocks:=189) (s:=(-1893)) (t:=9264) (by decide +kernel) s15401x0_2 p15401x0_6 (by decide +kernel))
private theorem g15401 : Mixed 15402 15413 := from_sparse (skip_interval (n:=11) (w:=0x100602098400e02018109202) (by decide +kernel))
private theorem s15413x0_1 : Sum (candidate 15413) 1 192 (-2069) := checked (by decide +kernel)
private theorem s15413x1_2 : Sum (candidate 15413) 193 143 53 := checked (by decide +kernel)
private theorem s15413x0_2 : Sum (candidate 15413) 1 335 (-2016) := join (a:=1) (n:=192) (m:=143) (z:=(-2069)) (w:=53) s15413x0_1 s15413x1_2
private theorem p15413x0_1 : Sum (page 15413) 0 32 59733 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15413x1_2 : Sum (page 15413) 32 32 (-48167) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15413x2_3 : Sum (page 15413) 64 32 (-61480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15413x1_3 : Sum (page 15413) 32 64 (-109647) := join (a:=32) (n:=32) (m:=32) (z:=(-48167)) (w:=(-61480)) p15413x1_2 p15413x2_3
private theorem p15413x0_3 : Sum (page 15413) 0 96 (-49914) := join (a:=0) (n:=32) (m:=64) (z:=59733) (w:=(-109647)) p15413x0_1 p15413x1_3
private theorem p15413x3_4 : Sum (page 15413) 96 32 43690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15413x4_5 : Sum (page 15413) 128 32 6465 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15413x5_6 : Sum (page 15413) 160 29 9146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15413x4_6 : Sum (page 15413) 128 61 15611 := join (a:=128) (n:=32) (m:=29) (z:=6465) (w:=9146) p15413x4_5 p15413x5_6
private theorem p15413x3_6 : Sum (page 15413) 96 93 59301 := join (a:=96) (n:=32) (m:=61) (z:=43690) (w:=15611) p15413x3_4 p15413x4_6
private theorem p15413x0_6 : Sum (page 15413) 0 189 9387 := join (a:=0) (n:=96) (m:=93) (z:=(-49914)) (w:=59301) p15413x0_3 p15413x3_6
private theorem r15413 : Mixed 15413 15414 := rect_one (certify (K:=335) (blocks:=189) (s:=(-2016)) (t:=9387) (by decide +kernel) s15413x0_2 p15413x0_6 (by decide +kernel))
private theorem g15413 : Mixed 15414 15427 := from_sparse (skip_interval (n:=13) (w:=0x20c90006020381022020d8200a02) (by decide +kernel))
private theorem s15427x0_1 : Sum (candidate 15427) 1 192 (-2066) := checked (by decide +kernel)
private theorem s15427x1_2 : Sum (candidate 15427) 193 142 153 := checked (by decide +kernel)
private theorem s15427x0_2 : Sum (candidate 15427) 1 334 (-1913) := join (a:=1) (n:=192) (m:=142) (z:=(-2066)) (w:=153) s15427x0_1 s15427x1_2
private theorem p15427x0_1 : Sum (page 15427) 0 32 59737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15427x1_2 : Sum (page 15427) 32 32 (-48220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15427x2_3 : Sum (page 15427) 64 32 (-61403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15427x1_3 : Sum (page 15427) 32 64 (-109623) := join (a:=32) (n:=32) (m:=32) (z:=(-48220)) (w:=(-61403)) p15427x1_2 p15427x2_3
private theorem p15427x0_3 : Sum (page 15427) 0 96 (-49886) := join (a:=0) (n:=32) (m:=64) (z:=59737) (w:=(-109623)) p15427x0_1 p15427x1_3
private theorem p15427x3_4 : Sum (page 15427) 96 32 43611 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15427x4_5 : Sum (page 15427) 128 32 6491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15427x5_6 : Sum (page 15427) 160 29 9046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15427x4_6 : Sum (page 15427) 128 61 15537 := join (a:=128) (n:=32) (m:=29) (z:=6491) (w:=9046) p15427x4_5 p15427x5_6
private theorem p15427x3_6 : Sum (page 15427) 96 93 59148 := join (a:=96) (n:=32) (m:=61) (z:=43611) (w:=15537) p15427x3_4 p15427x4_6
private theorem p15427x0_6 : Sum (page 15427) 0 189 9262 := join (a:=0) (n:=96) (m:=93) (z:=(-49886)) (w:=59148) p15427x0_3 p15427x3_6
private theorem r15427 : Mixed 15427 15428 := rect_one (certify (K:=334) (blocks:=189) (s:=(-1913)) (t:=9262) (by decide +kernel) s15427x0_2 p15427x0_6 (by decide +kernel))
private theorem g15427 : Mixed 15428 15439 := from_sparse (skip_interval (n:=11) (w:=0x85604048081608068080604) (by decide +kernel))
private theorem s15439x0_1 : Sum (candidate 15439) 1 192 (-2042) := checked (by decide +kernel)
private theorem s15439x1_2 : Sum (candidate 15439) 193 142 175 := checked (by decide +kernel)
private theorem s15439x0_2 : Sum (candidate 15439) 1 334 (-1867) := join (a:=1) (n:=192) (m:=142) (z:=(-2042)) (w:=175) s15439x0_1 s15439x1_2
private theorem p15439x0_1 : Sum (page 15439) 0 32 59728 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15439x1_2 : Sum (page 15439) 32 32 (-48135) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15439x2_3 : Sum (page 15439) 64 32 (-61479) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15439x1_3 : Sum (page 15439) 32 64 (-109614) := join (a:=32) (n:=32) (m:=32) (z:=(-48135)) (w:=(-61479)) p15439x1_2 p15439x2_3
private theorem p15439x0_3 : Sum (page 15439) 0 96 (-49886) := join (a:=0) (n:=32) (m:=64) (z:=59728) (w:=(-109614)) p15439x0_1 p15439x1_3
private theorem p15439x3_4 : Sum (page 15439) 96 32 43541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15439x4_5 : Sum (page 15439) 128 32 6410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15439x5_6 : Sum (page 15439) 160 29 9151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15439x4_6 : Sum (page 15439) 128 61 15561 := join (a:=128) (n:=32) (m:=29) (z:=6410) (w:=9151) p15439x4_5 p15439x5_6
private theorem p15439x3_6 : Sum (page 15439) 96 93 59102 := join (a:=96) (n:=32) (m:=61) (z:=43541) (w:=15561) p15439x3_4 p15439x4_6
private theorem p15439x0_6 : Sum (page 15439) 0 189 9216 := join (a:=0) (n:=96) (m:=93) (z:=(-49886)) (w:=59102) p15439x0_3 p15439x3_6
private theorem r15439 : Mixed 15439 15440 := rect_one (certify (K:=334) (blocks:=189) (s:=(-1867)) (t:=9216) (by decide +kernel) s15439x0_2 p15439x0_6 (by decide +kernel))
private theorem g15439 : Mixed 15440 15443 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s15443x0_1 : Sum (candidate 15443) 1 192 (-2132) := checked (by decide +kernel)
private theorem s15443x1_2 : Sum (candidate 15443) 193 142 207 := checked (by decide +kernel)
private theorem s15443x0_2 : Sum (candidate 15443) 1 334 (-1925) := join (a:=1) (n:=192) (m:=142) (z:=(-2132)) (w:=207) s15443x0_1 s15443x1_2
private theorem p15443x0_1 : Sum (page 15443) 0 32 59659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15443x1_2 : Sum (page 15443) 32 32 (-48141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15443x2_3 : Sum (page 15443) 64 32 (-61376) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15443x1_3 : Sum (page 15443) 32 64 (-109517) := join (a:=32) (n:=32) (m:=32) (z:=(-48141)) (w:=(-61376)) p15443x1_2 p15443x2_3
private theorem p15443x0_3 : Sum (page 15443) 0 96 (-49858) := join (a:=0) (n:=32) (m:=64) (z:=59659) (w:=(-109517)) p15443x0_1 p15443x1_3
private theorem p15443x3_4 : Sum (page 15443) 96 32 43568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15443x4_5 : Sum (page 15443) 128 32 6458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15443x5_6 : Sum (page 15443) 160 29 9106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15443x4_6 : Sum (page 15443) 128 61 15564 := join (a:=128) (n:=32) (m:=29) (z:=6458) (w:=9106) p15443x4_5 p15443x5_6
private theorem p15443x3_6 : Sum (page 15443) 96 93 59132 := join (a:=96) (n:=32) (m:=61) (z:=43568) (w:=15564) p15443x3_4 p15443x4_6
private theorem p15443x0_6 : Sum (page 15443) 0 189 9274 := join (a:=0) (n:=96) (m:=93) (z:=(-49858)) (w:=59132) p15443x0_3 p15443x3_6
private theorem r15443 : Mixed 15443 15444 := rect_one (certify (K:=334) (blocks:=189) (s:=(-1925)) (t:=9274) (by decide +kernel) s15443x0_2 p15443x0_6 (by decide +kernel))
private theorem g15443 : Mixed 15444 15451 := from_sparse (skip_interval (n:=7) (w:=0x80e08018080a04) (by decide +kernel))
private theorem s15451x0_1 : Sum (candidate 15451) 1 192 (-2253) := checked (by decide +kernel)
private theorem s15451x1_2 : Sum (candidate 15451) 193 142 312 := checked (by decide +kernel)
private theorem s15451x0_2 : Sum (candidate 15451) 1 334 (-1941) := join (a:=1) (n:=192) (m:=142) (z:=(-2253)) (w:=312) s15451x0_1 s15451x1_2
private theorem p15451x0_1 : Sum (page 15451) 0 32 59630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15451x1_2 : Sum (page 15451) 32 32 (-47951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15451x2_3 : Sum (page 15451) 64 32 (-61360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15451x1_3 : Sum (page 15451) 32 64 (-109311) := join (a:=32) (n:=32) (m:=32) (z:=(-47951)) (w:=(-61360)) p15451x1_2 p15451x2_3
private theorem p15451x0_3 : Sum (page 15451) 0 96 (-49681) := join (a:=0) (n:=32) (m:=64) (z:=59630) (w:=(-109311)) p15451x0_1 p15451x1_3
private theorem p15451x3_4 : Sum (page 15451) 96 32 43442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15451x4_5 : Sum (page 15451) 128 32 6455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15451x5_6 : Sum (page 15451) 160 29 9074 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15451x4_6 : Sum (page 15451) 128 61 15529 := join (a:=128) (n:=32) (m:=29) (z:=6455) (w:=9074) p15451x4_5 p15451x5_6
private theorem p15451x3_6 : Sum (page 15451) 96 93 58971 := join (a:=96) (n:=32) (m:=61) (z:=43442) (w:=15529) p15451x3_4 p15451x4_6
private theorem p15451x0_6 : Sum (page 15451) 0 189 9290 := join (a:=0) (n:=96) (m:=93) (z:=(-49681)) (w:=58971) p15451x0_3 p15451x3_6
private theorem r15451 : Mixed 15451 15452 := rect_one (certify (K:=334) (blocks:=189) (s:=(-1941)) (t:=9290) (by decide +kernel) s15451x0_2 p15451x0_6 (by decide +kernel))
private theorem g15451 : Mixed 15452 15461 := from_sparse (skip_interval (n:=9) (w:=0x4018081a20028081204) (by decide +kernel))
private theorem s15461x0_1 : Sum (candidate 15461) 1 192 (-2284) := checked (by decide +kernel)
private theorem s15461x1_2 : Sum (candidate 15461) 193 142 195 := checked (by decide +kernel)
private theorem s15461x0_2 : Sum (candidate 15461) 1 334 (-2089) := join (a:=1) (n:=192) (m:=142) (z:=(-2284)) (w:=195) s15461x0_1 s15461x1_2
private theorem p15461x0_1 : Sum (page 15461) 0 32 59557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15461x1_2 : Sum (page 15461) 32 32 (-47984) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15461x2_3 : Sum (page 15461) 64 32 (-61319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15461x1_3 : Sum (page 15461) 32 64 (-109303) := join (a:=32) (n:=32) (m:=32) (z:=(-47984)) (w:=(-61319)) p15461x1_2 p15461x2_3
private theorem p15461x0_3 : Sum (page 15461) 0 96 (-49746) := join (a:=0) (n:=32) (m:=64) (z:=59557) (w:=(-109303)) p15461x0_1 p15461x1_3
private theorem p15461x3_4 : Sum (page 15461) 96 32 43573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15461x4_5 : Sum (page 15461) 128 32 6491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15461x5_6 : Sum (page 15461) 160 29 9120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15461x4_6 : Sum (page 15461) 128 61 15611 := join (a:=128) (n:=32) (m:=29) (z:=6491) (w:=9120) p15461x4_5 p15461x5_6
private theorem p15461x3_6 : Sum (page 15461) 96 93 59184 := join (a:=96) (n:=32) (m:=61) (z:=43573) (w:=15611) p15461x3_4 p15461x4_6
private theorem p15461x0_6 : Sum (page 15461) 0 189 9438 := join (a:=0) (n:=96) (m:=93) (z:=(-49746)) (w:=59184) p15461x0_3 p15461x3_6
private theorem r15461 : Mixed 15461 15462 := rect_one (certify (K:=334) (blocks:=189) (s:=(-2089)) (t:=9438) (by decide +kernel) s15461x0_2 p15461x0_6 (by decide +kernel))
private theorem g15461 : Mixed 15462 15467 := from_sparse (skip_interval (n:=5) (w:=0x2018200e02) (by decide +kernel))
private theorem s15467x0_1 : Sum (candidate 15467) 1 192 (-2089) := checked (by decide +kernel)
private theorem s15467x1_2 : Sum (candidate 15467) 193 142 281 := checked (by decide +kernel)
private theorem s15467x0_2 : Sum (candidate 15467) 1 334 (-1808) := join (a:=1) (n:=192) (m:=142) (z:=(-2089)) (w:=281) s15467x0_1 s15467x1_2
private theorem p15467x0_1 : Sum (page 15467) 0 32 59501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15467x1_2 : Sum (page 15467) 32 32 (-47957) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15467x2_3 : Sum (page 15467) 64 32 (-61255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15467x1_3 : Sum (page 15467) 32 64 (-109212) := join (a:=32) (n:=32) (m:=32) (z:=(-47957)) (w:=(-61255)) p15467x1_2 p15467x2_3
private theorem p15467x0_3 : Sum (page 15467) 0 96 (-49711) := join (a:=0) (n:=32) (m:=64) (z:=59501) (w:=(-109212)) p15467x0_1 p15467x1_3
private theorem p15467x3_4 : Sum (page 15467) 96 32 43478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15467x4_5 : Sum (page 15467) 128 32 6411 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15467x5_6 : Sum (page 15467) 160 29 8979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15467x4_6 : Sum (page 15467) 128 61 15390 := join (a:=128) (n:=32) (m:=29) (z:=6411) (w:=8979) p15467x4_5 p15467x5_6
private theorem p15467x3_6 : Sum (page 15467) 96 93 58868 := join (a:=96) (n:=32) (m:=61) (z:=43478) (w:=15390) p15467x3_4 p15467x4_6
private theorem p15467x0_6 : Sum (page 15467) 0 189 9157 := join (a:=0) (n:=96) (m:=93) (z:=(-49711)) (w:=58868) p15467x0_3 p15467x3_6
private theorem r15467 : Mixed 15467 15468 := rect_one (certify (K:=334) (blocks:=189) (s:=(-1808)) (t:=9157) (by decide +kernel) s15467x0_2 p15467x0_6 (by decide +kernel))
private theorem g15467 : Mixed 15468 15473 := from_sparse (skip_interval (n:=5) (w:=0x10288083e04) (by decide +kernel))
private theorem s15473x0_1 : Sum (candidate 15473) 1 192 (-2153) := checked (by decide +kernel)
private theorem s15473x1_2 : Sum (candidate 15473) 193 141 314 := checked (by decide +kernel)
private theorem s15473x0_2 : Sum (candidate 15473) 1 333 (-1839) := join (a:=1) (n:=192) (m:=141) (z:=(-2153)) (w:=314) s15473x0_1 s15473x1_2
private theorem p15473x0_1 : Sum (page 15473) 0 32 59558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15473x1_2 : Sum (page 15473) 32 32 (-48048) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15473x2_3 : Sum (page 15473) 64 32 (-61274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15473x1_3 : Sum (page 15473) 32 64 (-109322) := join (a:=32) (n:=32) (m:=32) (z:=(-48048)) (w:=(-61274)) p15473x1_2 p15473x2_3
private theorem p15473x0_3 : Sum (page 15473) 0 96 (-49764) := join (a:=0) (n:=32) (m:=64) (z:=59558) (w:=(-109322)) p15473x0_1 p15473x1_3
private theorem p15473x3_4 : Sum (page 15473) 96 32 43467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15473x4_5 : Sum (page 15473) 128 32 6371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15473x5_6 : Sum (page 15473) 160 29 9092 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15473x4_6 : Sum (page 15473) 128 61 15463 := join (a:=128) (n:=32) (m:=29) (z:=6371) (w:=9092) p15473x4_5 p15473x5_6
private theorem p15473x3_6 : Sum (page 15473) 96 93 58930 := join (a:=96) (n:=32) (m:=61) (z:=43467) (w:=15463) p15473x3_4 p15473x4_6
private theorem p15473x0_6 : Sum (page 15473) 0 189 9166 := join (a:=0) (n:=96) (m:=93) (z:=(-49764)) (w:=58930) p15473x0_3 p15473x3_6
private theorem r15473 : Mixed 15473 15474 := rect_one (certify (K:=333) (blocks:=189) (s:=(-1839)) (t:=9166) (by decide +kernel) s15473x0_2 p15473x0_6 (by decide +kernel))
private theorem g15473 : Mixed 15474 15493 := from_sparse (skip_interval (n:=19) (w:=0x100e02049e42202028100602388202e02018103202) (by decide +kernel))
private theorem s15493x0_1 : Sum (candidate 15493) 1 192 (-2306) := checked (by decide +kernel)
private theorem s15493x1_2 : Sum (candidate 15493) 193 141 181 := checked (by decide +kernel)
private theorem s15493x0_2 : Sum (candidate 15493) 1 333 (-2125) := join (a:=1) (n:=192) (m:=141) (z:=(-2306)) (w:=181) s15493x0_1 s15493x1_2
private theorem p15493x0_1 : Sum (page 15493) 0 32 59445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15493x1_2 : Sum (page 15493) 32 32 (-47916) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15493x2_3 : Sum (page 15493) 64 32 (-61160) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15493x1_3 : Sum (page 15493) 32 64 (-109076) := join (a:=32) (n:=32) (m:=32) (z:=(-47916)) (w:=(-61160)) p15493x1_2 p15493x2_3
private theorem p15493x0_3 : Sum (page 15493) 0 96 (-49631) := join (a:=0) (n:=32) (m:=64) (z:=59445) (w:=(-109076)) p15493x0_1 p15493x1_3
private theorem p15493x3_4 : Sum (page 15493) 96 32 43449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15493x4_5 : Sum (page 15493) 128 32 6539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15493x5_6 : Sum (page 15493) 160 29 9095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15493x4_6 : Sum (page 15493) 128 61 15634 := join (a:=128) (n:=32) (m:=29) (z:=6539) (w:=9095) p15493x4_5 p15493x5_6
private theorem p15493x3_6 : Sum (page 15493) 96 93 59083 := join (a:=96) (n:=32) (m:=61) (z:=43449) (w:=15634) p15493x3_4 p15493x4_6
private theorem p15493x0_6 : Sum (page 15493) 0 189 9452 := join (a:=0) (n:=96) (m:=93) (z:=(-49631)) (w:=59083) p15493x0_3 p15493x3_6
private theorem r15493 : Mixed 15493 15494 := rect_one (certify (K:=333) (blocks:=189) (s:=(-2125)) (t:=9452) (by decide +kernel) s15493x0_2 p15493x0_6 (by decide +kernel))
private theorem g15493 : Mixed 15494 15497 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s15497x0_1 : Sum (candidate 15497) 1 192 (-2258) := checked (by decide +kernel)
private theorem s15497x1_2 : Sum (candidate 15497) 193 141 287 := checked (by decide +kernel)
private theorem s15497x0_2 : Sum (candidate 15497) 1 333 (-1971) := join (a:=1) (n:=192) (m:=141) (z:=(-2258)) (w:=287) s15497x0_1 s15497x1_2
private theorem p15497x0_1 : Sum (page 15497) 0 32 59446 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15497x1_2 : Sum (page 15497) 32 32 (-47846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15497x2_3 : Sum (page 15497) 64 32 (-61201) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15497x1_3 : Sum (page 15497) 32 64 (-109047) := join (a:=32) (n:=32) (m:=32) (z:=(-47846)) (w:=(-61201)) p15497x1_2 p15497x2_3
private theorem p15497x0_3 : Sum (page 15497) 0 96 (-49601) := join (a:=0) (n:=32) (m:=64) (z:=59446) (w:=(-109047)) p15497x0_1 p15497x1_3
private theorem p15497x3_4 : Sum (page 15497) 96 32 43355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15497x4_5 : Sum (page 15497) 128 32 6452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15497x5_6 : Sum (page 15497) 160 29 9092 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15497x4_6 : Sum (page 15497) 128 61 15544 := join (a:=128) (n:=32) (m:=29) (z:=6452) (w:=9092) p15497x4_5 p15497x5_6
private theorem p15497x3_6 : Sum (page 15497) 96 93 58899 := join (a:=96) (n:=32) (m:=61) (z:=43355) (w:=15544) p15497x3_4 p15497x4_6
private theorem p15497x0_6 : Sum (page 15497) 0 189 9298 := join (a:=0) (n:=96) (m:=93) (z:=(-49601)) (w:=58899) p15497x0_3 p15497x3_6
private theorem r15497 : Mixed 15497 15498 := rect_one (certify (K:=333) (blocks:=189) (s:=(-1971)) (t:=9298) (by decide +kernel) s15497x0_2 p15497x0_6 (by decide +kernel))
private theorem g15497 : Mixed 15498 15511 := from_sparse (skip_interval (n:=13) (w:=0x2068101202028404a02018101602) (by decide +kernel))
private theorem s15511x0_1 : Sum (candidate 15511) 1 192 (-2237) := checked (by decide +kernel)
private theorem s15511x1_2 : Sum (candidate 15511) 193 141 327 := checked (by decide +kernel)
private theorem s15511x0_2 : Sum (candidate 15511) 1 333 (-1910) := join (a:=1) (n:=192) (m:=141) (z:=(-2237)) (w:=327) s15511x0_1 s15511x1_2
private theorem p15511x0_1 : Sum (page 15511) 0 32 59398 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15511x1_2 : Sum (page 15511) 32 32 (-47844) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15511x2_3 : Sum (page 15511) 64 32 (-61076) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15511x1_3 : Sum (page 15511) 32 64 (-108920) := join (a:=32) (n:=32) (m:=32) (z:=(-47844)) (w:=(-61076)) p15511x1_2 p15511x2_3
private theorem p15511x0_3 : Sum (page 15511) 0 96 (-49522) := join (a:=0) (n:=32) (m:=64) (z:=59398) (w:=(-108920)) p15511x0_1 p15511x1_3
private theorem p15511x3_4 : Sum (page 15511) 96 32 43342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15511x4_5 : Sum (page 15511) 128 32 6360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15511x5_6 : Sum (page 15511) 160 29 9057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15511x4_6 : Sum (page 15511) 128 61 15417 := join (a:=128) (n:=32) (m:=29) (z:=6360) (w:=9057) p15511x4_5 p15511x5_6
private theorem p15511x3_6 : Sum (page 15511) 96 93 58759 := join (a:=96) (n:=32) (m:=61) (z:=43342) (w:=15417) p15511x3_4 p15511x4_6
private theorem p15511x0_6 : Sum (page 15511) 0 189 9237 := join (a:=0) (n:=96) (m:=93) (z:=(-49522)) (w:=58759) p15511x0_3 p15511x3_6
private theorem r15511 : Mixed 15511 15512 := rect_one (certify (K:=333) (blocks:=189) (s:=(-1910)) (t:=9237) (by decide +kernel) s15511x0_2 p15511x0_6 (by decide +kernel))
private theorem g15511 : Mixed 15512 15527 := from_sparse (skip_interval (n:=15) (w:=0x83604158081620018087604028080608) (by decide +kernel))
private theorem s15527x0_1 : Sum (candidate 15527) 1 192 (-2223) := checked (by decide +kernel)
private theorem s15527x1_2 : Sum (candidate 15527) 193 140 295 := checked (by decide +kernel)
private theorem s15527x0_2 : Sum (candidate 15527) 1 332 (-1928) := join (a:=1) (n:=192) (m:=140) (z:=(-2223)) (w:=295) s15527x0_1 s15527x1_2
private theorem p15527x0_1 : Sum (page 15527) 0 32 59330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15527x1_2 : Sum (page 15527) 32 32 (-47775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15527x2_3 : Sum (page 15527) 64 32 (-61029) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15527x1_3 : Sum (page 15527) 32 64 (-108804) := join (a:=32) (n:=32) (m:=32) (z:=(-47775)) (w:=(-61029)) p15527x1_2 p15527x2_3
private theorem p15527x0_3 : Sum (page 15527) 0 96 (-49474) := join (a:=0) (n:=32) (m:=64) (z:=59330) (w:=(-108804)) p15527x0_1 p15527x1_3
private theorem p15527x3_4 : Sum (page 15527) 96 32 43252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15527x4_5 : Sum (page 15527) 128 32 6470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15527x5_6 : Sum (page 15527) 160 29 8985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15527x4_6 : Sum (page 15527) 128 61 15455 := join (a:=128) (n:=32) (m:=29) (z:=6470) (w:=8985) p15527x4_5 p15527x5_6
private theorem p15527x3_6 : Sum (page 15527) 96 93 58707 := join (a:=96) (n:=32) (m:=61) (z:=43252) (w:=15455) p15527x3_4 p15527x4_6
private theorem p15527x0_6 : Sum (page 15527) 0 189 9233 := join (a:=0) (n:=96) (m:=93) (z:=(-49474)) (w:=58707) p15527x0_3 p15527x3_6
private theorem r15527 : Mixed 15527 15528 := rect_one (certify (K:=332) (blocks:=189) (s:=(-1928)) (t:=9233) (by decide +kernel) s15527x0_2 p15527x0_6 (by decide +kernel))
private theorem g15527 : Mixed 15528 15541 := from_sparse (skip_interval (n:=13) (w:=0x4148080610028086204018086a08) (by decide +kernel))
private theorem s15541x0_1 : Sum (candidate 15541) 1 192 (-2328) := checked (by decide +kernel)
private theorem s15541x1_2 : Sum (candidate 15541) 193 142 440 := checked (by decide +kernel)
private theorem s15541x0_2 : Sum (candidate 15541) 1 334 (-1888) := join (a:=1) (n:=192) (m:=142) (z:=(-2328)) (w:=440) s15541x0_1 s15541x1_2
private theorem p15541x0_1 : Sum (page 15541) 0 32 59267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15541x1_2 : Sum (page 15541) 32 32 (-47727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15541x2_3 : Sum (page 15541) 64 32 (-61026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15541x1_3 : Sum (page 15541) 32 64 (-108753) := join (a:=32) (n:=32) (m:=32) (z:=(-47727)) (w:=(-61026)) p15541x1_2 p15541x2_3
private theorem p15541x0_3 : Sum (page 15541) 0 96 (-49486) := join (a:=0) (n:=32) (m:=64) (z:=59267) (w:=(-108753)) p15541x0_1 p15541x1_3
private theorem p15541x3_4 : Sum (page 15541) 96 32 43282 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15541x4_5 : Sum (page 15541) 128 32 6391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15541x5_6 : Sum (page 15541) 160 28 20406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15541x4_6 : Sum (page 15541) 128 60 26797 := join (a:=128) (n:=32) (m:=28) (z:=6391) (w:=20406) p15541x4_5 p15541x5_6
private theorem p15541x3_6 : Sum (page 15541) 96 92 70079 := join (a:=96) (n:=32) (m:=60) (z:=43282) (w:=26797) p15541x3_4 p15541x4_6
private theorem p15541x0_6 : Sum (page 15541) 0 188 20593 := join (a:=0) (n:=96) (m:=92) (z:=(-49486)) (w:=70079) p15541x0_3 p15541x3_6
private theorem r15541 : Mixed 15541 15542 := rect_one (certify (K:=334) (blocks:=188) (s:=(-1888)) (t:=20593) (by decide +kernel) s15541x0_2 p15541x0_6 (by decide +kernel))
private theorem g15541 : Mixed 15542 15551 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02028201202) (by decide +kernel))
private theorem s15551x0_1 : Sum (candidate 15551) 1 192 (-2340) := checked (by decide +kernel)
private theorem s15551x1_2 : Sum (candidate 15551) 193 142 502 := checked (by decide +kernel)
private theorem s15551x0_2 : Sum (candidate 15551) 1 334 (-1838) := join (a:=1) (n:=192) (m:=142) (z:=(-2340)) (w:=502) s15551x0_1 s15551x1_2
private theorem p15551x0_1 : Sum (page 15551) 0 32 59169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15551x1_2 : Sum (page 15551) 32 32 (-47666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15551x2_3 : Sum (page 15551) 64 32 (-60908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15551x1_3 : Sum (page 15551) 32 64 (-108574) := join (a:=32) (n:=32) (m:=32) (z:=(-47666)) (w:=(-60908)) p15551x1_2 p15551x2_3
private theorem p15551x0_3 : Sum (page 15551) 0 96 (-49405) := join (a:=0) (n:=32) (m:=64) (z:=59169) (w:=(-108574)) p15551x0_1 p15551x1_3
private theorem p15551x3_4 : Sum (page 15551) 96 32 43207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15551x4_5 : Sum (page 15551) 128 32 6432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15551x5_6 : Sum (page 15551) 160 28 20309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15551x4_6 : Sum (page 15551) 128 60 26741 := join (a:=128) (n:=32) (m:=28) (z:=6432) (w:=20309) p15551x4_5 p15551x5_6
private theorem p15551x3_6 : Sum (page 15551) 96 92 69948 := join (a:=96) (n:=32) (m:=60) (z:=43207) (w:=26741) p15551x3_4 p15551x4_6
private theorem p15551x0_6 : Sum (page 15551) 0 188 20543 := join (a:=0) (n:=96) (m:=92) (z:=(-49405)) (w:=69948) p15551x0_3 p15551x3_6
private theorem r15551 : Mixed 15551 15552 := rect_one (certify (K:=334) (blocks:=188) (s:=(-1838)) (t:=20543) (by decide +kernel) s15551x0_2 p15551x0_6 (by decide +kernel))
private theorem g15551 : Mixed 15552 15559 := from_sparse (skip_interval (n:=7) (w:=0x85e0401808ce40) (by decide +kernel))
private theorem h0_1 : Mixed 15131 15132 := r15131
private theorem h1_2 : Mixed 15132 15137 := g15131
private theorem h2_3 : Mixed 15137 15138 := r15137
private theorem h1_3 : Mixed 15132 15138 := mixed_join (b:=15137) h1_2 h2_3
private theorem h0_3 : Mixed 15131 15138 := mixed_join (b:=15132) h0_1 h1_3
private theorem h3_4 : Mixed 15138 15139 := g15137
private theorem h4_5 : Mixed 15139 15140 := r15139
private theorem h5_6 : Mixed 15140 15149 := g15139
private theorem h4_6 : Mixed 15139 15149 := mixed_join (b:=15140) h4_5 h5_6
private theorem h3_6 : Mixed 15138 15149 := mixed_join (b:=15139) h3_4 h4_6
private theorem h0_6 : Mixed 15131 15149 := mixed_join (b:=15138) h0_3 h3_6
private theorem h6_7 : Mixed 15149 15150 := r15149
private theorem h7_8 : Mixed 15150 15161 := g15149
private theorem h8_9 : Mixed 15161 15162 := r15161
private theorem h7_9 : Mixed 15150 15162 := mixed_join (b:=15161) h7_8 h8_9
private theorem h6_9 : Mixed 15149 15162 := mixed_join (b:=15150) h6_7 h7_9
private theorem h9_10 : Mixed 15162 15173 := g15161
private theorem h10_11 : Mixed 15173 15174 := r15173
private theorem h11_12 : Mixed 15174 15187 := g15173
private theorem h10_12 : Mixed 15173 15187 := mixed_join (b:=15174) h10_11 h11_12
private theorem h9_12 : Mixed 15162 15187 := mixed_join (b:=15173) h9_10 h10_12
private theorem h6_12 : Mixed 15149 15187 := mixed_join (b:=15162) h6_9 h9_12
private theorem h0_12 : Mixed 15131 15187 := mixed_join (b:=15149) h0_6 h6_12
private theorem h12_13 : Mixed 15187 15188 := r15187
private theorem h13_14 : Mixed 15188 15193 := g15187
private theorem h14_15 : Mixed 15193 15194 := r15193
private theorem h13_15 : Mixed 15188 15194 := mixed_join (b:=15193) h13_14 h14_15
private theorem h12_15 : Mixed 15187 15194 := mixed_join (b:=15188) h12_13 h13_15
private theorem h15_16 : Mixed 15194 15199 := g15193
private theorem h16_17 : Mixed 15199 15200 := r15199
private theorem h17_18 : Mixed 15200 15217 := g15199
private theorem h16_18 : Mixed 15199 15217 := mixed_join (b:=15200) h16_17 h17_18
private theorem h15_18 : Mixed 15194 15217 := mixed_join (b:=15199) h15_16 h16_18
private theorem h12_18 : Mixed 15187 15217 := mixed_join (b:=15194) h12_15 h15_18
private theorem h18_19 : Mixed 15217 15218 := r15217
private theorem h19_20 : Mixed 15218 15227 := g15217
private theorem h20_21 : Mixed 15227 15228 := r15227
private theorem h19_21 : Mixed 15218 15228 := mixed_join (b:=15227) h19_20 h20_21
private theorem h18_21 : Mixed 15217 15228 := mixed_join (b:=15218) h18_19 h19_21
private theorem h21_22 : Mixed 15228 15233 := g15227
private theorem h22_23 : Mixed 15233 15234 := r15233
private theorem h23_24 : Mixed 15234 15241 := g15233
private theorem h22_24 : Mixed 15233 15241 := mixed_join (b:=15234) h22_23 h23_24
private theorem h21_24 : Mixed 15228 15241 := mixed_join (b:=15233) h21_22 h22_24
private theorem h18_24 : Mixed 15217 15241 := mixed_join (b:=15228) h18_21 h21_24
private theorem h12_24 : Mixed 15187 15241 := mixed_join (b:=15217) h12_18 h18_24
private theorem h0_24 : Mixed 15131 15241 := mixed_join (b:=15187) h0_12 h12_24
private theorem h24_25 : Mixed 15241 15242 := r15241
private theorem h25_26 : Mixed 15242 15259 := g15241
private theorem h26_27 : Mixed 15259 15260 := r15259
private theorem h25_27 : Mixed 15242 15260 := mixed_join (b:=15259) h25_26 h26_27
private theorem h24_27 : Mixed 15241 15260 := mixed_join (b:=15242) h24_25 h25_27
private theorem h27_28 : Mixed 15260 15263 := g15259
private theorem h28_29 : Mixed 15263 15264 := r15263
private theorem h29_30 : Mixed 15264 15269 := g15263
private theorem h28_30 : Mixed 15263 15269 := mixed_join (b:=15264) h28_29 h29_30
private theorem h27_30 : Mixed 15260 15269 := mixed_join (b:=15263) h27_28 h28_30
private theorem h24_30 : Mixed 15241 15269 := mixed_join (b:=15260) h24_27 h27_30
private theorem h30_31 : Mixed 15269 15270 := r15269
private theorem h31_32 : Mixed 15270 15271 := g15269
private theorem h32_33 : Mixed 15271 15272 := r15271
private theorem h31_33 : Mixed 15270 15272 := mixed_join (b:=15271) h31_32 h32_33
private theorem h30_33 : Mixed 15269 15272 := mixed_join (b:=15270) h30_31 h31_33
private theorem h33_34 : Mixed 15272 15277 := g15271
private theorem h34_35 : Mixed 15277 15278 := r15277
private theorem h35_36 : Mixed 15278 15287 := g15277
private theorem h34_36 : Mixed 15277 15287 := mixed_join (b:=15278) h34_35 h35_36
private theorem h33_36 : Mixed 15272 15287 := mixed_join (b:=15277) h33_34 h34_36
private theorem h30_36 : Mixed 15269 15287 := mixed_join (b:=15272) h30_33 h33_36
private theorem h24_36 : Mixed 15241 15287 := mixed_join (b:=15269) h24_30 h30_36
private theorem h36_37 : Mixed 15287 15288 := r15287
private theorem h37_38 : Mixed 15288 15289 := g15287
private theorem h38_39 : Mixed 15289 15290 := r15289
private theorem h37_39 : Mixed 15288 15290 := mixed_join (b:=15289) h37_38 h38_39
private theorem h36_39 : Mixed 15287 15290 := mixed_join (b:=15288) h36_37 h37_39
private theorem h39_40 : Mixed 15290 15299 := g15289
private theorem h40_41 : Mixed 15299 15300 := r15299
private theorem h41_42 : Mixed 15300 15307 := g15299
private theorem h40_42 : Mixed 15299 15307 := mixed_join (b:=15300) h40_41 h41_42
private theorem h39_42 : Mixed 15290 15307 := mixed_join (b:=15299) h39_40 h40_42
private theorem h36_42 : Mixed 15287 15307 := mixed_join (b:=15290) h36_39 h39_42
private theorem h42_43 : Mixed 15307 15308 := r15307
private theorem h43_44 : Mixed 15308 15313 := g15307
private theorem h44_45 : Mixed 15313 15314 := r15313
private theorem h43_45 : Mixed 15308 15314 := mixed_join (b:=15313) h43_44 h44_45
private theorem h42_45 : Mixed 15307 15314 := mixed_join (b:=15308) h42_43 h43_45
private theorem h45_46 : Mixed 15314 15319 := g15313
private theorem h46_47 : Mixed 15319 15320 := r15319
private theorem h47_48 : Mixed 15320 15329 := g15319
private theorem h46_48 : Mixed 15319 15329 := mixed_join (b:=15320) h46_47 h47_48
private theorem h45_48 : Mixed 15314 15329 := mixed_join (b:=15319) h45_46 h46_48
private theorem h42_48 : Mixed 15307 15329 := mixed_join (b:=15314) h42_45 h45_48
private theorem h36_48 : Mixed 15287 15329 := mixed_join (b:=15307) h36_42 h42_48
private theorem h24_48 : Mixed 15241 15329 := mixed_join (b:=15287) h24_36 h36_48
private theorem h0_48 : Mixed 15131 15329 := mixed_join (b:=15241) h0_24 h24_48
private theorem h48_49 : Mixed 15329 15330 := r15329
private theorem h49_50 : Mixed 15330 15331 := g15329
private theorem h50_51 : Mixed 15331 15332 := r15331
private theorem h49_51 : Mixed 15330 15332 := mixed_join (b:=15331) h49_50 h50_51
private theorem h48_51 : Mixed 15329 15332 := mixed_join (b:=15330) h48_49 h49_51
private theorem h51_52 : Mixed 15332 15349 := g15331
private theorem h52_53 : Mixed 15349 15350 := r15349
private theorem h53_54 : Mixed 15350 15359 := g15349
private theorem h52_54 : Mixed 15349 15359 := mixed_join (b:=15350) h52_53 h53_54
private theorem h51_54 : Mixed 15332 15359 := mixed_join (b:=15349) h51_52 h52_54
private theorem h48_54 : Mixed 15329 15359 := mixed_join (b:=15332) h48_51 h51_54
private theorem h54_55 : Mixed 15359 15360 := r15359
private theorem h55_56 : Mixed 15360 15361 := g15359
private theorem h56_57 : Mixed 15361 15362 := r15361
private theorem h55_57 : Mixed 15360 15362 := mixed_join (b:=15361) h55_56 h56_57
private theorem h54_57 : Mixed 15359 15362 := mixed_join (b:=15360) h54_55 h55_57
private theorem h57_58 : Mixed 15362 15373 := g15361
private theorem h58_59 : Mixed 15373 15374 := r15373
private theorem h59_60 : Mixed 15374 15377 := g15373
private theorem h58_60 : Mixed 15373 15377 := mixed_join (b:=15374) h58_59 h59_60
private theorem h57_60 : Mixed 15362 15377 := mixed_join (b:=15373) h57_58 h58_60
private theorem h54_60 : Mixed 15359 15377 := mixed_join (b:=15362) h54_57 h57_60
private theorem h48_60 : Mixed 15329 15377 := mixed_join (b:=15359) h48_54 h54_60
private theorem h60_61 : Mixed 15377 15378 := r15377
private theorem h61_62 : Mixed 15378 15383 := g15377
private theorem h62_63 : Mixed 15383 15384 := r15383
private theorem h61_63 : Mixed 15378 15384 := mixed_join (b:=15383) h61_62 h62_63
private theorem h60_63 : Mixed 15377 15384 := mixed_join (b:=15378) h60_61 h61_63
private theorem h63_64 : Mixed 15384 15391 := g15383
private theorem h64_65 : Mixed 15391 15392 := r15391
private theorem h65_66 : Mixed 15392 15401 := g15391
private theorem h64_66 : Mixed 15391 15401 := mixed_join (b:=15392) h64_65 h65_66
private theorem h63_66 : Mixed 15384 15401 := mixed_join (b:=15391) h63_64 h64_66
private theorem h60_66 : Mixed 15377 15401 := mixed_join (b:=15384) h60_63 h63_66
private theorem h66_67 : Mixed 15401 15402 := r15401
private theorem h67_68 : Mixed 15402 15413 := g15401
private theorem h68_69 : Mixed 15413 15414 := r15413
private theorem h67_69 : Mixed 15402 15414 := mixed_join (b:=15413) h67_68 h68_69
private theorem h66_69 : Mixed 15401 15414 := mixed_join (b:=15402) h66_67 h67_69
private theorem h69_70 : Mixed 15414 15427 := g15413
private theorem h70_71 : Mixed 15427 15428 := r15427
private theorem h71_72 : Mixed 15428 15439 := g15427
private theorem h70_72 : Mixed 15427 15439 := mixed_join (b:=15428) h70_71 h71_72
private theorem h69_72 : Mixed 15414 15439 := mixed_join (b:=15427) h69_70 h70_72
private theorem h66_72 : Mixed 15401 15439 := mixed_join (b:=15414) h66_69 h69_72
private theorem h60_72 : Mixed 15377 15439 := mixed_join (b:=15401) h60_66 h66_72
private theorem h48_72 : Mixed 15329 15439 := mixed_join (b:=15377) h48_60 h60_72
private theorem h72_73 : Mixed 15439 15440 := r15439
private theorem h73_74 : Mixed 15440 15443 := g15439
private theorem h74_75 : Mixed 15443 15444 := r15443
private theorem h73_75 : Mixed 15440 15444 := mixed_join (b:=15443) h73_74 h74_75
private theorem h72_75 : Mixed 15439 15444 := mixed_join (b:=15440) h72_73 h73_75
private theorem h75_76 : Mixed 15444 15451 := g15443
private theorem h76_77 : Mixed 15451 15452 := r15451
private theorem h77_78 : Mixed 15452 15461 := g15451
private theorem h76_78 : Mixed 15451 15461 := mixed_join (b:=15452) h76_77 h77_78
private theorem h75_78 : Mixed 15444 15461 := mixed_join (b:=15451) h75_76 h76_78
private theorem h72_78 : Mixed 15439 15461 := mixed_join (b:=15444) h72_75 h75_78
private theorem h78_79 : Mixed 15461 15462 := r15461
private theorem h79_80 : Mixed 15462 15467 := g15461
private theorem h80_81 : Mixed 15467 15468 := r15467
private theorem h79_81 : Mixed 15462 15468 := mixed_join (b:=15467) h79_80 h80_81
private theorem h78_81 : Mixed 15461 15468 := mixed_join (b:=15462) h78_79 h79_81
private theorem h81_82 : Mixed 15468 15473 := g15467
private theorem h82_83 : Mixed 15473 15474 := r15473
private theorem h83_84 : Mixed 15474 15493 := g15473
private theorem h82_84 : Mixed 15473 15493 := mixed_join (b:=15474) h82_83 h83_84
private theorem h81_84 : Mixed 15468 15493 := mixed_join (b:=15473) h81_82 h82_84
private theorem h78_84 : Mixed 15461 15493 := mixed_join (b:=15468) h78_81 h81_84
private theorem h72_84 : Mixed 15439 15493 := mixed_join (b:=15461) h72_78 h78_84
private theorem h84_85 : Mixed 15493 15494 := r15493
private theorem h85_86 : Mixed 15494 15497 := g15493
private theorem h86_87 : Mixed 15497 15498 := r15497
private theorem h85_87 : Mixed 15494 15498 := mixed_join (b:=15497) h85_86 h86_87
private theorem h84_87 : Mixed 15493 15498 := mixed_join (b:=15494) h84_85 h85_87
private theorem h87_88 : Mixed 15498 15511 := g15497
private theorem h88_89 : Mixed 15511 15512 := r15511
private theorem h89_90 : Mixed 15512 15527 := g15511
private theorem h88_90 : Mixed 15511 15527 := mixed_join (b:=15512) h88_89 h89_90
private theorem h87_90 : Mixed 15498 15527 := mixed_join (b:=15511) h87_88 h88_90
private theorem h84_90 : Mixed 15493 15527 := mixed_join (b:=15498) h84_87 h87_90
private theorem h90_91 : Mixed 15527 15528 := r15527
private theorem h91_92 : Mixed 15528 15541 := g15527
private theorem h92_93 : Mixed 15541 15542 := r15541
private theorem h91_93 : Mixed 15528 15542 := mixed_join (b:=15541) h91_92 h92_93
private theorem h90_93 : Mixed 15527 15542 := mixed_join (b:=15528) h90_91 h91_93
private theorem h93_94 : Mixed 15542 15551 := g15541
private theorem h94_95 : Mixed 15551 15552 := r15551
private theorem h95_96 : Mixed 15552 15559 := g15551
private theorem h94_96 : Mixed 15551 15559 := mixed_join (b:=15552) h94_95 h95_96
private theorem h93_96 : Mixed 15542 15559 := mixed_join (b:=15551) h93_94 h94_96
private theorem h90_96 : Mixed 15527 15559 := mixed_join (b:=15542) h90_93 h93_96
private theorem h84_96 : Mixed 15493 15559 := mixed_join (b:=15527) h84_90 h90_96
private theorem h72_96 : Mixed 15439 15559 := mixed_join (b:=15493) h72_84 h84_96
private theorem h48_96 : Mixed 15329 15559 := mixed_join (b:=15439) h48_72 h72_96
private theorem h0_96 : Mixed 15131 15559 := mixed_join (b:=15329) h0_48 h48_96
public theorem rows : Mixed 15131 15559 := h0_96
end ButheNumeric.Rect.RectGroup038
