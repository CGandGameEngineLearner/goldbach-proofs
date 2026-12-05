module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup055
private theorem s23053x0_1 : Sum (candidate 23053) 1 192 (-721) := checked (by decide +kernel)
private theorem s23053x1_2 : Sum (candidate 23053) 193 81 1594 := checked (by decide +kernel)
private theorem s23053x0_2 : Sum (candidate 23053) 1 273 873 := join (a:=1) (n:=192) (m:=81) (z:=(-721)) (w:=1594) s23053x0_1 s23053x1_2
private theorem p23053x0_1 : Sum (page 23053) 0 32 39934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23053x1_2 : Sum (page 23053) 32 32 (-32219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23053x0_2 : Sum (page 23053) 0 64 7715 := join (a:=0) (n:=32) (m:=32) (z:=39934) (w:=(-32219)) p23053x0_1 p23053x1_2
private theorem p23053x2_3 : Sum (page 23053) 64 32 (-41110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23053x3_4 : Sum (page 23053) 96 32 29175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23053x4_5 : Sum (page 23053) 128 27 (-13851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23053x3_5 : Sum (page 23053) 96 59 15324 := join (a:=96) (n:=32) (m:=27) (z:=29175) (w:=(-13851)) p23053x3_4 p23053x4_5
private theorem p23053x2_5 : Sum (page 23053) 64 91 (-25786) := join (a:=64) (n:=32) (m:=59) (z:=(-41110)) (w:=15324) p23053x2_3 p23053x3_5
private theorem p23053x0_5 : Sum (page 23053) 0 155 (-18071) := join (a:=0) (n:=64) (m:=91) (z:=7715) (w:=(-25786)) p23053x0_2 p23053x2_5
private theorem r23053 : Mixed 23053 23054 := rect_one (certify (K:=273) (blocks:=155) (s:=873) (t:=(-18071)) (by decide +kernel) s23053x0_2 p23053x0_5 (by decide +kernel))
private theorem g23053 : Mixed 23054 23057 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s23057x0_1 : Sum (candidate 23057) 1 192 (-738) := checked (by decide +kernel)
private theorem s23057x1_2 : Sum (candidate 23057) 193 81 1646 := checked (by decide +kernel)
private theorem s23057x0_2 : Sum (candidate 23057) 1 273 908 := join (a:=1) (n:=192) (m:=81) (z:=(-738)) (w:=1646) s23057x0_1 s23057x1_2
private theorem p23057x0_1 : Sum (page 23057) 0 32 39938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23057x1_2 : Sum (page 23057) 32 32 (-32258) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23057x0_2 : Sum (page 23057) 0 64 7680 := join (a:=0) (n:=32) (m:=32) (z:=39938) (w:=(-32258)) p23057x0_1 p23057x1_2
private theorem p23057x2_3 : Sum (page 23057) 64 32 (-41091) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23057x3_4 : Sum (page 23057) 96 32 29174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23057x4_5 : Sum (page 23057) 128 27 (-13869) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23057x3_5 : Sum (page 23057) 96 59 15305 := join (a:=96) (n:=32) (m:=27) (z:=29174) (w:=(-13869)) p23057x3_4 p23057x4_5
private theorem p23057x2_5 : Sum (page 23057) 64 91 (-25786) := join (a:=64) (n:=32) (m:=59) (z:=(-41091)) (w:=15305) p23057x2_3 p23057x3_5
private theorem p23057x0_5 : Sum (page 23057) 0 155 (-18106) := join (a:=0) (n:=64) (m:=91) (z:=7680) (w:=(-25786)) p23057x0_2 p23057x2_5
private theorem r23057 : Mixed 23057 23058 := rect_one (certify (K:=273) (blocks:=155) (s:=908) (t:=(-18106)) (by decide +kernel) s23057x0_2 p23057x0_5 (by decide +kernel))
private theorem g23057 : Mixed 23058 23059 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s23059x0_1 : Sum (candidate 23059) 1 192 (-748) := checked (by decide +kernel)
private theorem s23059x1_2 : Sum (candidate 23059) 193 81 1654 := checked (by decide +kernel)
private theorem s23059x0_2 : Sum (candidate 23059) 1 273 906 := join (a:=1) (n:=192) (m:=81) (z:=(-748)) (w:=1654) s23059x0_1 s23059x1_2
private theorem p23059x0_1 : Sum (page 23059) 0 32 39955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23059x1_2 : Sum (page 23059) 32 32 (-32289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23059x0_2 : Sum (page 23059) 0 64 7666 := join (a:=0) (n:=32) (m:=32) (z:=39955) (w:=(-32289)) p23059x0_1 p23059x1_2
private theorem p23059x2_3 : Sum (page 23059) 64 32 (-41069) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23059x3_4 : Sum (page 23059) 96 32 29182 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23059x4_5 : Sum (page 23059) 128 27 (-13883) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23059x3_5 : Sum (page 23059) 96 59 15299 := join (a:=96) (n:=32) (m:=27) (z:=29182) (w:=(-13883)) p23059x3_4 p23059x4_5
private theorem p23059x2_5 : Sum (page 23059) 64 91 (-25770) := join (a:=64) (n:=32) (m:=59) (z:=(-41069)) (w:=15299) p23059x2_3 p23059x3_5
private theorem p23059x0_5 : Sum (page 23059) 0 155 (-18104) := join (a:=0) (n:=64) (m:=91) (z:=7666) (w:=(-25770)) p23059x0_2 p23059x2_5
private theorem r23059 : Mixed 23059 23060 := rect_one (certify (K:=273) (blocks:=155) (s:=906) (t:=(-18104)) (by decide +kernel) s23059x0_2 p23059x0_5 (by decide +kernel))
private theorem g23059 : Mixed 23060 23063 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s23063x0_1 : Sum (candidate 23063) 1 192 (-791) := checked (by decide +kernel)
private theorem s23063x1_2 : Sum (candidate 23063) 193 81 1618 := checked (by decide +kernel)
private theorem s23063x0_2 : Sum (candidate 23063) 1 273 827 := join (a:=1) (n:=192) (m:=81) (z:=(-791)) (w:=1618) s23063x0_1 s23063x1_2
private theorem p23063x0_1 : Sum (page 23063) 0 32 39971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23063x1_2 : Sum (page 23063) 32 32 (-32192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23063x0_2 : Sum (page 23063) 0 64 7779 := join (a:=0) (n:=32) (m:=32) (z:=39971) (w:=(-32192)) p23063x0_1 p23063x1_2
private theorem p23063x2_3 : Sum (page 23063) 64 32 (-41077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23063x3_4 : Sum (page 23063) 96 32 29175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23063x4_5 : Sum (page 23063) 128 27 (-13902) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23063x3_5 : Sum (page 23063) 96 59 15273 := join (a:=96) (n:=32) (m:=27) (z:=29175) (w:=(-13902)) p23063x3_4 p23063x4_5
private theorem p23063x2_5 : Sum (page 23063) 64 91 (-25804) := join (a:=64) (n:=32) (m:=59) (z:=(-41077)) (w:=15273) p23063x2_3 p23063x3_5
private theorem p23063x0_5 : Sum (page 23063) 0 155 (-18025) := join (a:=0) (n:=64) (m:=91) (z:=7779) (w:=(-25804)) p23063x0_2 p23063x2_5
private theorem r23063 : Mixed 23063 23064 := rect_one (certify (K:=273) (blocks:=155) (s:=827) (t:=(-18025)) (by decide +kernel) s23063x0_2 p23063x0_5 (by decide +kernel))
private theorem g23063 : Mixed 23064 23071 := from_sparse (skip_interval (n:=7) (w:=0x82204048080a08) (by decide +kernel))
private theorem s23071x0_1 : Sum (candidate 23071) 1 192 (-713) := checked (by decide +kernel)
private theorem s23071x1_2 : Sum (candidate 23071) 193 81 1525 := checked (by decide +kernel)
private theorem s23071x0_2 : Sum (candidate 23071) 1 273 812 := join (a:=1) (n:=192) (m:=81) (z:=(-713)) (w:=1525) s23071x0_1 s23071x1_2
private theorem p23071x0_1 : Sum (page 23071) 0 32 39893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23071x1_2 : Sum (page 23071) 32 32 (-32038) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23071x0_2 : Sum (page 23071) 0 64 7855 := join (a:=0) (n:=32) (m:=32) (z:=39893) (w:=(-32038)) p23071x0_1 p23071x1_2
private theorem p23071x2_3 : Sum (page 23071) 64 32 (-41095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23071x3_4 : Sum (page 23071) 96 32 29100 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23071x4_5 : Sum (page 23071) 128 27 (-13870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23071x3_5 : Sum (page 23071) 96 59 15230 := join (a:=96) (n:=32) (m:=27) (z:=29100) (w:=(-13870)) p23071x3_4 p23071x4_5
private theorem p23071x2_5 : Sum (page 23071) 64 91 (-25865) := join (a:=64) (n:=32) (m:=59) (z:=(-41095)) (w:=15230) p23071x2_3 p23071x3_5
private theorem p23071x0_5 : Sum (page 23071) 0 155 (-18010) := join (a:=0) (n:=64) (m:=91) (z:=7855) (w:=(-25865)) p23071x0_2 p23071x2_5
private theorem r23071 : Mixed 23071 23072 := rect_one (certify (K:=273) (blocks:=155) (s:=812) (t:=(-18010)) (by decide +kernel) s23071x0_2 p23071x0_5 (by decide +kernel))
private theorem g23071 : Mixed 23072 23081 := from_sparse (skip_interval (n:=9) (w:=0x8018085e040c8080620) (by decide +kernel))
private theorem s23081x0_1 : Sum (candidate 23081) 1 192 (-629) := checked (by decide +kernel)
private theorem s23081x1_2 : Sum (candidate 23081) 193 80 1483 := checked (by decide +kernel)
private theorem s23081x0_2 : Sum (candidate 23081) 1 272 854 := join (a:=1) (n:=192) (m:=80) (z:=(-629)) (w:=1483) s23081x0_1 s23081x1_2
private theorem p23081x0_1 : Sum (page 23081) 0 32 39890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23081x1_2 : Sum (page 23081) 32 32 (-32275) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23081x0_2 : Sum (page 23081) 0 64 7615 := join (a:=0) (n:=32) (m:=32) (z:=39890) (w:=(-32275)) p23081x0_1 p23081x1_2
private theorem p23081x2_3 : Sum (page 23081) 64 32 (-40972) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23081x3_4 : Sum (page 23081) 96 32 29204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23081x4_5 : Sum (page 23081) 128 27 (-13836) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23081x3_5 : Sum (page 23081) 96 59 15368 := join (a:=96) (n:=32) (m:=27) (z:=29204) (w:=(-13836)) p23081x3_4 p23081x4_5
private theorem p23081x2_5 : Sum (page 23081) 64 91 (-25604) := join (a:=64) (n:=32) (m:=59) (z:=(-40972)) (w:=15368) p23081x2_3 p23081x3_5
private theorem p23081x0_5 : Sum (page 23081) 0 155 (-17989) := join (a:=0) (n:=64) (m:=91) (z:=7615) (w:=(-25604)) p23081x0_2 p23081x2_5
private theorem r23081 : Mixed 23081 23082 := rect_one (certify (K:=272) (blocks:=155) (s:=854) (t:=(-17989)) (by decide +kernel) s23081x0_2 p23081x0_5 (by decide +kernel))
private theorem g23081 : Mixed 23082 23087 := from_sparse (skip_interval (n:=5) (w:=0x22f8105202) (by decide +kernel))
private theorem s23087x0_1 : Sum (candidate 23087) 1 192 (-686) := checked (by decide +kernel)
private theorem s23087x1_2 : Sum (candidate 23087) 193 80 1531 := checked (by decide +kernel)
private theorem s23087x0_2 : Sum (candidate 23087) 1 272 845 := join (a:=1) (n:=192) (m:=80) (z:=(-686)) (w:=1531) s23087x0_1 s23087x1_2
private theorem p23087x0_1 : Sum (page 23087) 0 32 39856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23087x1_2 : Sum (page 23087) 32 32 (-32139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23087x0_2 : Sum (page 23087) 0 64 7717 := join (a:=0) (n:=32) (m:=32) (z:=39856) (w:=(-32139)) p23087x0_1 p23087x1_2
private theorem p23087x2_3 : Sum (page 23087) 64 32 (-41005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23087x3_4 : Sum (page 23087) 96 32 29116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23087x4_5 : Sum (page 23087) 128 27 (-13808) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23087x3_5 : Sum (page 23087) 96 59 15308 := join (a:=96) (n:=32) (m:=27) (z:=29116) (w:=(-13808)) p23087x3_4 p23087x4_5
private theorem p23087x2_5 : Sum (page 23087) 64 91 (-25697) := join (a:=64) (n:=32) (m:=59) (z:=(-41005)) (w:=15308) p23087x2_3 p23087x3_5
private theorem p23087x0_5 : Sum (page 23087) 0 155 (-17980) := join (a:=0) (n:=64) (m:=91) (z:=7717) (w:=(-25697)) p23087x0_2 p23087x2_5
private theorem r23087 : Mixed 23087 23088 := rect_one (certify (K:=272) (blocks:=155) (s:=845) (t:=(-17980)) (by decide +kernel) s23087x0_2 p23087x0_5 (by decide +kernel))
private theorem g23087 : Mixed 23088 23099 := from_sparse (skip_interval (n:=11) (w:=0x80608028080e04018081610) (by decide +kernel))
private theorem s23099x0_1 : Sum (candidate 23099) 1 192 (-692) := checked (by decide +kernel)
private theorem s23099x1_2 : Sum (candidate 23099) 193 80 1519 := checked (by decide +kernel)
private theorem s23099x0_2 : Sum (candidate 23099) 1 272 827 := join (a:=1) (n:=192) (m:=80) (z:=(-692)) (w:=1519) s23099x0_1 s23099x1_2
private theorem p23099x0_1 : Sum (page 23099) 0 32 39920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23099x1_2 : Sum (page 23099) 32 32 (-32129) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23099x0_2 : Sum (page 23099) 0 64 7791 := join (a:=0) (n:=32) (m:=32) (z:=39920) (w:=(-32129)) p23099x0_1 p23099x1_2
private theorem p23099x2_3 : Sum (page 23099) 64 32 (-41042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23099x3_4 : Sum (page 23099) 96 32 29080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23099x4_5 : Sum (page 23099) 128 27 (-13791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23099x3_5 : Sum (page 23099) 96 59 15289 := join (a:=96) (n:=32) (m:=27) (z:=29080) (w:=(-13791)) p23099x3_4 p23099x4_5
private theorem p23099x2_5 : Sum (page 23099) 64 91 (-25753) := join (a:=64) (n:=32) (m:=59) (z:=(-41042)) (w:=15289) p23099x2_3 p23099x3_5
private theorem p23099x0_5 : Sum (page 23099) 0 155 (-17962) := join (a:=0) (n:=64) (m:=91) (z:=7791) (w:=(-25753)) p23099x0_2 p23099x2_5
private theorem r23099 : Mixed 23099 23100 := rect_one (certify (K:=272) (blocks:=155) (s:=827) (t:=(-17962)) (by decide +kernel) s23099x0_2 p23099x0_5 (by decide +kernel))
private theorem g23099 : Mixed 23100 23117 := from_sparse (skip_interval (n:=17) (w:=0x4018083a083c8080604038080a40048081a04) (by decide +kernel))
private theorem s23117x0_1 : Sum (candidate 23117) 1 192 (-623) := checked (by decide +kernel)
private theorem s23117x1_2 : Sum (candidate 23117) 193 80 1560 := checked (by decide +kernel)
private theorem s23117x0_2 : Sum (candidate 23117) 1 272 937 := join (a:=1) (n:=192) (m:=80) (z:=(-623)) (w:=1560) s23117x0_1 s23117x1_2
private theorem p23117x0_1 : Sum (page 23117) 0 32 39826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23117x1_2 : Sum (page 23117) 32 32 (-32157) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23117x0_2 : Sum (page 23117) 0 64 7669 := join (a:=0) (n:=32) (m:=32) (z:=39826) (w:=(-32157)) p23117x0_1 p23117x1_2
private theorem p23117x2_3 : Sum (page 23117) 64 32 (-41000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23117x3_4 : Sum (page 23117) 96 32 29051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23117x4_5 : Sum (page 23117) 128 27 (-13792) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23117x3_5 : Sum (page 23117) 96 59 15259 := join (a:=96) (n:=32) (m:=27) (z:=29051) (w:=(-13792)) p23117x3_4 p23117x4_5
private theorem p23117x2_5 : Sum (page 23117) 64 91 (-25741) := join (a:=64) (n:=32) (m:=59) (z:=(-41000)) (w:=15259) p23117x2_3 p23117x3_5
private theorem p23117x0_5 : Sum (page 23117) 0 155 (-18072) := join (a:=0) (n:=64) (m:=91) (z:=7669) (w:=(-25741)) p23117x0_2 p23117x2_5
private theorem r23117 : Mixed 23117 23118 := rect_one (certify (K:=272) (blocks:=155) (s:=937) (t:=(-18072)) (by decide +kernel) s23117x0_2 p23117x0_5 (by decide +kernel))
private theorem g23117 : Mixed 23118 23131 := from_sparse (skip_interval (n:=13) (w:=0x2328200602128102602048407a02) (by decide +kernel))
private theorem s23131x0_1 : Sum (candidate 23131) 1 192 (-821) := checked (by decide +kernel)
private theorem s23131x1_2 : Sum (candidate 23131) 193 80 1653 := checked (by decide +kernel)
private theorem s23131x0_2 : Sum (candidate 23131) 1 272 832 := join (a:=1) (n:=192) (m:=80) (z:=(-821)) (w:=1653) s23131x0_1 s23131x1_2
private theorem p23131x0_1 : Sum (page 23131) 0 32 39840 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23131x1_2 : Sum (page 23131) 32 32 (-32063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23131x0_2 : Sum (page 23131) 0 64 7777 := join (a:=0) (n:=32) (m:=32) (z:=39840) (w:=(-32063)) p23131x0_1 p23131x1_2
private theorem p23131x2_3 : Sum (page 23131) 64 32 (-40995) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23131x3_4 : Sum (page 23131) 96 32 29038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23131x4_5 : Sum (page 23131) 128 27 (-13787) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23131x3_5 : Sum (page 23131) 96 59 15251 := join (a:=96) (n:=32) (m:=27) (z:=29038) (w:=(-13787)) p23131x3_4 p23131x4_5
private theorem p23131x2_5 : Sum (page 23131) 64 91 (-25744) := join (a:=64) (n:=32) (m:=59) (z:=(-40995)) (w:=15251) p23131x2_3 p23131x3_5
private theorem p23131x0_5 : Sum (page 23131) 0 155 (-17967) := join (a:=0) (n:=64) (m:=91) (z:=7777) (w:=(-25744)) p23131x0_2 p23131x2_5
private theorem r23131 : Mixed 23131 23132 := rect_one (certify (K:=272) (blocks:=155) (s:=832) (t:=(-17967)) (by decide +kernel) s23131x0_2 p23131x0_5 (by decide +kernel))
private theorem g23131 : Mixed 23132 23143 := from_sparse (skip_interval (n:=11) (w:=0x892040d8082220028080604) (by decide +kernel))
private theorem s23143x0_1 : Sum (candidate 23143) 1 192 (-896) := checked (by decide +kernel)
private theorem s23143x1_2 : Sum (candidate 23143) 193 80 1721 := checked (by decide +kernel)
private theorem s23143x0_2 : Sum (candidate 23143) 1 272 825 := join (a:=1) (n:=192) (m:=80) (z:=(-896)) (w:=1721) s23143x0_1 s23143x1_2
private theorem p23143x0_1 : Sum (page 23143) 0 32 39792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23143x1_2 : Sum (page 23143) 32 32 (-32119) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23143x0_2 : Sum (page 23143) 0 64 7673 := join (a:=0) (n:=32) (m:=32) (z:=39792) (w:=(-32119)) p23143x0_1 p23143x1_2
private theorem p23143x2_3 : Sum (page 23143) 64 32 (-40903) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23143x3_4 : Sum (page 23143) 96 32 29087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23143x4_5 : Sum (page 23143) 128 27 (-13817) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23143x3_5 : Sum (page 23143) 96 59 15270 := join (a:=96) (n:=32) (m:=27) (z:=29087) (w:=(-13817)) p23143x3_4 p23143x4_5
private theorem p23143x2_5 : Sum (page 23143) 64 91 (-25633) := join (a:=64) (n:=32) (m:=59) (z:=(-40903)) (w:=15270) p23143x2_3 p23143x3_5
private theorem p23143x0_5 : Sum (page 23143) 0 155 (-17960) := join (a:=0) (n:=64) (m:=91) (z:=7673) (w:=(-25633)) p23143x0_2 p23143x2_5
private theorem r23143 : Mixed 23143 23144 := rect_one (certify (K:=272) (blocks:=155) (s:=825) (t:=(-17960)) (by decide +kernel) s23143x0_2 p23143x0_5 (by decide +kernel))
private theorem g23143 : Mixed 23144 23159 := from_sparse (skip_interval (n:=15) (w:=0x81204028091210018080e04278080608) (by decide +kernel))
private theorem s23159x0_1 : Sum (candidate 23159) 1 192 (-766) := checked (by decide +kernel)
private theorem s23159x1_2 : Sum (candidate 23159) 193 80 1643 := checked (by decide +kernel)
private theorem s23159x0_2 : Sum (candidate 23159) 1 272 877 := join (a:=1) (n:=192) (m:=80) (z:=(-766)) (w:=1643) s23159x0_1 s23159x1_2
private theorem p23159x0_1 : Sum (page 23159) 0 32 39776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23159x1_2 : Sum (page 23159) 32 32 (-32077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23159x0_2 : Sum (page 23159) 0 64 7699 := join (a:=0) (n:=32) (m:=32) (z:=39776) (w:=(-32077)) p23159x0_1 p23159x1_2
private theorem p23159x2_3 : Sum (page 23159) 64 32 (-40938) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23159x3_4 : Sum (page 23159) 96 32 29001 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23159x4_5 : Sum (page 23159) 128 27 (-13774) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23159x3_5 : Sum (page 23159) 96 59 15227 := join (a:=96) (n:=32) (m:=27) (z:=29001) (w:=(-13774)) p23159x3_4 p23159x4_5
private theorem p23159x2_5 : Sum (page 23159) 64 91 (-25711) := join (a:=64) (n:=32) (m:=59) (z:=(-40938)) (w:=15227) p23159x2_3 p23159x3_5
private theorem p23159x0_5 : Sum (page 23159) 0 155 (-18012) := join (a:=0) (n:=64) (m:=91) (z:=7699) (w:=(-25711)) p23159x0_2 p23159x2_5
private theorem r23159 : Mixed 23159 23160 := rect_one (certify (K:=272) (blocks:=155) (s:=877) (t:=(-18012)) (by decide +kernel) s23159x0_2 p23159x0_5 (by decide +kernel))
private theorem g23159 : Mixed 23160 23167 := from_sparse (skip_interval (n:=7) (w:=0x80a04018082608) (by decide +kernel))
private theorem s23167x0_1 : Sum (candidate 23167) 1 192 (-810) := checked (by decide +kernel)
private theorem s23167x1_2 : Sum (candidate 23167) 193 81 1530 := checked (by decide +kernel)
private theorem s23167x0_2 : Sum (candidate 23167) 1 273 720 := join (a:=1) (n:=192) (m:=81) (z:=(-810)) (w:=1530) s23167x0_1 s23167x1_2
private theorem p23167x0_1 : Sum (page 23167) 0 32 39732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23167x1_2 : Sum (page 23167) 32 32 (-32004) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23167x0_2 : Sum (page 23167) 0 64 7728 := join (a:=0) (n:=32) (m:=32) (z:=39732) (w:=(-32004)) p23167x0_1 p23167x1_2
private theorem p23167x2_3 : Sum (page 23167) 64 32 (-40889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23167x3_4 : Sum (page 23167) 96 32 28995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23167x4_5 : Sum (page 23167) 128 26 (-16209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23167x3_5 : Sum (page 23167) 96 58 12786 := join (a:=96) (n:=32) (m:=26) (z:=28995) (w:=(-16209)) p23167x3_4 p23167x4_5
private theorem p23167x2_5 : Sum (page 23167) 64 90 (-28103) := join (a:=64) (n:=32) (m:=58) (z:=(-40889)) (w:=12786) p23167x2_3 p23167x3_5
private theorem p23167x0_5 : Sum (page 23167) 0 154 (-20375) := join (a:=0) (n:=64) (m:=90) (z:=7728) (w:=(-28103)) p23167x0_2 p23167x2_5
private theorem r23167 : Mixed 23167 23168 := rect_one (certify (K:=273) (blocks:=154) (s:=720) (t:=(-20375)) (by decide +kernel) s23167x0_2 p23167x0_5 (by decide +kernel))
private theorem g23167 : Mixed 23168 23173 := from_sparse (skip_interval (n:=5) (w:=0x4088080680) (by decide +kernel))
private theorem s23173x0_1 : Sum (candidate 23173) 1 192 (-654) := checked (by decide +kernel)
private theorem s23173x1_2 : Sum (candidate 23173) 193 81 1576 := checked (by decide +kernel)
private theorem s23173x0_2 : Sum (candidate 23173) 1 273 922 := join (a:=1) (n:=192) (m:=81) (z:=(-654)) (w:=1576) s23173x0_1 s23173x1_2
private theorem p23173x0_1 : Sum (page 23173) 0 32 39757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23173x1_2 : Sum (page 23173) 32 32 (-32070) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23173x0_2 : Sum (page 23173) 0 64 7687 := join (a:=0) (n:=32) (m:=32) (z:=39757) (w:=(-32070)) p23173x0_1 p23173x1_2
private theorem p23173x2_3 : Sum (page 23173) 64 32 (-40983) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23173x3_4 : Sum (page 23173) 96 32 28954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23173x4_5 : Sum (page 23173) 128 26 (-16235) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23173x3_5 : Sum (page 23173) 96 58 12719 := join (a:=96) (n:=32) (m:=26) (z:=28954) (w:=(-16235)) p23173x3_4 p23173x4_5
private theorem p23173x2_5 : Sum (page 23173) 64 90 (-28264) := join (a:=64) (n:=32) (m:=58) (z:=(-40983)) (w:=12719) p23173x2_3 p23173x3_5
private theorem p23173x0_5 : Sum (page 23173) 0 154 (-20577) := join (a:=0) (n:=64) (m:=90) (z:=7687) (w:=(-28264)) p23173x0_2 p23173x2_5
private theorem r23173 : Mixed 23173 23174 := rect_one (certify (K:=273) (blocks:=154) (s:=922) (t:=(-20577)) (by decide +kernel) s23173x0_2 p23173x0_5 (by decide +kernel))
private theorem g23173 : Mixed 23174 23189 := from_sparse (skip_interval (n:=15) (w:=0x10060202840c202018101a02188201202) (by decide +kernel))
private theorem s23189x0_1 : Sum (candidate 23189) 1 192 (-780) := checked (by decide +kernel)
private theorem s23189x1_2 : Sum (candidate 23189) 193 81 1417 := checked (by decide +kernel)
private theorem s23189x0_2 : Sum (candidate 23189) 1 273 637 := join (a:=1) (n:=192) (m:=81) (z:=(-780)) (w:=1417) s23189x0_1 s23189x1_2
private theorem p23189x0_1 : Sum (page 23189) 0 32 39683 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23189x1_2 : Sum (page 23189) 32 32 (-32012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23189x0_2 : Sum (page 23189) 0 64 7671 := join (a:=0) (n:=32) (m:=32) (z:=39683) (w:=(-32012)) p23189x0_1 p23189x1_2
private theorem p23189x2_3 : Sum (page 23189) 64 32 (-40816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23189x3_4 : Sum (page 23189) 96 32 29046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23189x4_5 : Sum (page 23189) 128 26 (-16193) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23189x3_5 : Sum (page 23189) 96 58 12853 := join (a:=96) (n:=32) (m:=26) (z:=29046) (w:=(-16193)) p23189x3_4 p23189x4_5
private theorem p23189x2_5 : Sum (page 23189) 64 90 (-27963) := join (a:=64) (n:=32) (m:=58) (z:=(-40816)) (w:=12853) p23189x2_3 p23189x3_5
private theorem p23189x0_5 : Sum (page 23189) 0 154 (-20292) := join (a:=0) (n:=64) (m:=90) (z:=7671) (w:=(-27963)) p23189x0_2 p23189x2_5
private theorem r23189 : Mixed 23189 23190 := rect_one (certify (K:=273) (blocks:=154) (s:=637) (t:=(-20292)) (by decide +kernel) s23189x0_2 p23189x0_5 (by decide +kernel))
private theorem g23189 : Mixed 23190 23197 := from_sparse (skip_interval (n:=7) (w:=0x100a020d8200e02) (by decide +kernel))
private theorem s23197x0_1 : Sum (candidate 23197) 1 192 (-747) := checked (by decide +kernel)
private theorem s23197x1_2 : Sum (candidate 23197) 193 81 1388 := checked (by decide +kernel)
private theorem s23197x0_2 : Sum (candidate 23197) 1 273 641 := join (a:=1) (n:=192) (m:=81) (z:=(-747)) (w:=1388) s23197x0_1 s23197x1_2
private theorem p23197x0_1 : Sum (page 23197) 0 32 39731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23197x1_2 : Sum (page 23197) 32 32 (-31962) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23197x0_2 : Sum (page 23197) 0 64 7769 := join (a:=0) (n:=32) (m:=32) (z:=39731) (w:=(-31962)) p23197x0_1 p23197x1_2
private theorem p23197x2_3 : Sum (page 23197) 64 32 (-40805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23197x3_4 : Sum (page 23197) 96 32 28944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23197x4_5 : Sum (page 23197) 128 26 (-16204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23197x3_5 : Sum (page 23197) 96 58 12740 := join (a:=96) (n:=32) (m:=26) (z:=28944) (w:=(-16204)) p23197x3_4 p23197x4_5
private theorem p23197x2_5 : Sum (page 23197) 64 90 (-28065) := join (a:=64) (n:=32) (m:=58) (z:=(-40805)) (w:=12740) p23197x2_3 p23197x3_5
private theorem p23197x0_5 : Sum (page 23197) 0 154 (-20296) := join (a:=0) (n:=64) (m:=90) (z:=7769) (w:=(-28065)) p23197x0_2 p23197x2_5
private theorem r23197 : Mixed 23197 23198 := rect_one (certify (K:=273) (blocks:=154) (s:=641) (t:=(-20296)) (by decide +kernel) s23197x0_2 p23197x0_5 (by decide +kernel))
private theorem g23197 : Mixed 23198 23201 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s23201x0_1 : Sum (candidate 23201) 1 192 (-702) := checked (by decide +kernel)
private theorem s23201x1_2 : Sum (candidate 23201) 193 81 1355 := checked (by decide +kernel)
private theorem s23201x0_2 : Sum (candidate 23201) 1 273 653 := join (a:=1) (n:=192) (m:=81) (z:=(-702)) (w:=1355) s23201x0_1 s23201x1_2
private theorem p23201x0_1 : Sum (page 23201) 0 32 39701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23201x1_2 : Sum (page 23201) 32 32 (-31939) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23201x0_2 : Sum (page 23201) 0 64 7762 := join (a:=0) (n:=32) (m:=32) (z:=39701) (w:=(-31939)) p23201x0_1 p23201x1_2
private theorem p23201x2_3 : Sum (page 23201) 64 32 (-40799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23201x3_4 : Sum (page 23201) 96 32 28945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23201x4_5 : Sum (page 23201) 128 26 (-16216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23201x3_5 : Sum (page 23201) 96 58 12729 := join (a:=96) (n:=32) (m:=26) (z:=28945) (w:=(-16216)) p23201x3_4 p23201x4_5
private theorem p23201x2_5 : Sum (page 23201) 64 90 (-28070) := join (a:=64) (n:=32) (m:=58) (z:=(-40799)) (w:=12729) p23201x2_3 p23201x3_5
private theorem p23201x0_5 : Sum (page 23201) 0 154 (-20308) := join (a:=0) (n:=64) (m:=90) (z:=7762) (w:=(-28070)) p23201x0_2 p23201x2_5
private theorem r23201 : Mixed 23201 23202 := rect_one (certify (K:=273) (blocks:=154) (s:=653) (t:=(-20308)) (by decide +kernel) s23201x0_2 p23201x0_5 (by decide +kernel))
private theorem g23201 : Mixed 23202 23203 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s23203x0_1 : Sum (candidate 23203) 1 192 (-710) := checked (by decide +kernel)
private theorem s23203x1_2 : Sum (candidate 23203) 193 81 1364 := checked (by decide +kernel)
private theorem s23203x0_2 : Sum (candidate 23203) 1 273 654 := join (a:=1) (n:=192) (m:=81) (z:=(-710)) (w:=1364) s23203x0_1 s23203x1_2
private theorem p23203x0_1 : Sum (page 23203) 0 32 39690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23203x1_2 : Sum (page 23203) 32 32 (-31968) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23203x0_2 : Sum (page 23203) 0 64 7722 := join (a:=0) (n:=32) (m:=32) (z:=39690) (w:=(-31968)) p23203x0_1 p23203x1_2
private theorem p23203x2_3 : Sum (page 23203) 64 32 (-40763) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23203x3_4 : Sum (page 23203) 96 32 28977 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23203x4_5 : Sum (page 23203) 128 26 (-16245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23203x3_5 : Sum (page 23203) 96 58 12732 := join (a:=96) (n:=32) (m:=26) (z:=28977) (w:=(-16245)) p23203x3_4 p23203x4_5
private theorem p23203x2_5 : Sum (page 23203) 64 90 (-28031) := join (a:=64) (n:=32) (m:=58) (z:=(-40763)) (w:=12732) p23203x2_3 p23203x3_5
private theorem p23203x0_5 : Sum (page 23203) 0 154 (-20309) := join (a:=0) (n:=64) (m:=90) (z:=7722) (w:=(-28031)) p23203x0_2 p23203x2_5
private theorem r23203 : Mixed 23203 23204 := rect_one (certify (K:=273) (blocks:=154) (s:=654) (t:=(-20309)) (by decide +kernel) s23203x0_2 p23203x0_5 (by decide +kernel))
private theorem g23203 : Mixed 23204 23209 := from_sparse (skip_interval (n:=5) (w:=0x80b8080604) (by decide +kernel))
private theorem s23209x0_1 : Sum (candidate 23209) 1 192 (-688) := checked (by decide +kernel)
private theorem s23209x1_2 : Sum (candidate 23209) 193 81 1411 := checked (by decide +kernel)
private theorem s23209x0_2 : Sum (candidate 23209) 1 273 723 := join (a:=1) (n:=192) (m:=81) (z:=(-688)) (w:=1411) s23209x0_1 s23209x1_2
private theorem p23209x0_1 : Sum (page 23209) 0 32 39693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23209x1_2 : Sum (page 23209) 32 32 (-31993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23209x0_2 : Sum (page 23209) 0 64 7700 := join (a:=0) (n:=32) (m:=32) (z:=39693) (w:=(-31993)) p23209x0_1 p23209x1_2
private theorem p23209x2_3 : Sum (page 23209) 64 32 (-40882) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23209x3_4 : Sum (page 23209) 96 32 29012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23209x4_5 : Sum (page 23209) 128 26 (-16208) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23209x3_5 : Sum (page 23209) 96 58 12804 := join (a:=96) (n:=32) (m:=26) (z:=29012) (w:=(-16208)) p23209x3_4 p23209x4_5
private theorem p23209x2_5 : Sum (page 23209) 64 90 (-28078) := join (a:=64) (n:=32) (m:=58) (z:=(-40882)) (w:=12804) p23209x2_3 p23209x3_5
private theorem p23209x0_5 : Sum (page 23209) 0 154 (-20378) := join (a:=0) (n:=64) (m:=90) (z:=7700) (w:=(-28078)) p23209x0_2 p23209x2_5
private theorem r23209 : Mixed 23209 23210 := rect_one (certify (K:=273) (blocks:=154) (s:=723) (t:=(-20378)) (by decide +kernel) s23209x0_2 p23209x0_5 (by decide +kernel))
private theorem g23209 : Mixed 23210 23227 := from_sparse (skip_interval (n:=17) (w:=0x20c8200602058100e02018400a02458101202) (by decide +kernel))
private theorem s23227x0_1 : Sum (candidate 23227) 1 192 (-824) := checked (by decide +kernel)
private theorem s23227x1_2 : Sum (candidate 23227) 193 81 1531 := checked (by decide +kernel)
private theorem s23227x0_2 : Sum (candidate 23227) 1 273 707 := join (a:=1) (n:=192) (m:=81) (z:=(-824)) (w:=1531) s23227x0_1 s23227x1_2
private theorem p23227x0_1 : Sum (page 23227) 0 32 39653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23227x1_2 : Sum (page 23227) 32 32 (-31965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23227x0_2 : Sum (page 23227) 0 64 7688 := join (a:=0) (n:=32) (m:=32) (z:=39653) (w:=(-31965)) p23227x0_1 p23227x1_2
private theorem p23227x2_3 : Sum (page 23227) 64 32 (-40770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23227x3_4 : Sum (page 23227) 96 32 28898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23227x4_5 : Sum (page 23227) 128 26 (-16178) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23227x3_5 : Sum (page 23227) 96 58 12720 := join (a:=96) (n:=32) (m:=26) (z:=28898) (w:=(-16178)) p23227x3_4 p23227x4_5
private theorem p23227x2_5 : Sum (page 23227) 64 90 (-28050) := join (a:=64) (n:=32) (m:=58) (z:=(-40770)) (w:=12720) p23227x2_3 p23227x3_5
private theorem p23227x0_5 : Sum (page 23227) 0 154 (-20362) := join (a:=0) (n:=64) (m:=90) (z:=7688) (w:=(-28050)) p23227x0_2 p23227x2_5
private theorem r23227 : Mixed 23227 23228 := rect_one (certify (K:=273) (blocks:=154) (s:=707) (t:=(-20362)) (by decide +kernel) s23227x0_2 p23227x0_5 (by decide +kernel))
private theorem g23227 : Mixed 23228 23251 := from_sparse (skip_interval (n:=23) (w:=0x88610288080a04058080608088082604018080e40068081204) (by decide +kernel))
private theorem s23251x0_1 : Sum (candidate 23251) 1 192 (-876) := checked (by decide +kernel)
private theorem s23251x1_2 : Sum (candidate 23251) 193 80 1660 := checked (by decide +kernel)
private theorem s23251x0_2 : Sum (candidate 23251) 1 272 784 := join (a:=1) (n:=192) (m:=80) (z:=(-876)) (w:=1660) s23251x0_1 s23251x1_2
private theorem p23251x0_1 : Sum (page 23251) 0 32 39581 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23251x1_2 : Sum (page 23251) 32 32 (-31934) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23251x0_2 : Sum (page 23251) 0 64 7647 := join (a:=0) (n:=32) (m:=32) (z:=39581) (w:=(-31934)) p23251x0_1 p23251x1_2
private theorem p23251x2_3 : Sum (page 23251) 64 32 (-40760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23251x3_4 : Sum (page 23251) 96 32 28919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23251x4_5 : Sum (page 23251) 128 26 (-16173) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23251x3_5 : Sum (page 23251) 96 58 12746 := join (a:=96) (n:=32) (m:=26) (z:=28919) (w:=(-16173)) p23251x3_4 p23251x4_5
private theorem p23251x2_5 : Sum (page 23251) 64 90 (-28014) := join (a:=64) (n:=32) (m:=58) (z:=(-40760)) (w:=12746) p23251x2_3 p23251x3_5
private theorem p23251x0_5 : Sum (page 23251) 0 154 (-20367) := join (a:=0) (n:=64) (m:=90) (z:=7647) (w:=(-28014)) p23251x0_2 p23251x2_5
private theorem r23251 : Mixed 23251 23252 := rect_one (certify (K:=272) (blocks:=154) (s:=784) (t:=(-20367)) (by decide +kernel) s23251x0_2 p23251x0_5 (by decide +kernel))
private theorem g23251 : Mixed 23252 23269 := from_sparse (skip_interval (n:=17) (w:=0x41a8081220158080e04018081a08028080604) (by decide +kernel))
private theorem s23269x0_1 : Sum (candidate 23269) 1 192 (-859) := checked (by decide +kernel)
private theorem s23269x1_2 : Sum (candidate 23269) 193 80 1647 := checked (by decide +kernel)
private theorem s23269x0_2 : Sum (candidate 23269) 1 272 788 := join (a:=1) (n:=192) (m:=80) (z:=(-859)) (w:=1647) s23269x0_1 s23269x1_2
private theorem p23269x0_1 : Sum (page 23269) 0 32 39567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23269x1_2 : Sum (page 23269) 32 32 (-31912) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23269x0_2 : Sum (page 23269) 0 64 7655 := join (a:=0) (n:=32) (m:=32) (z:=39567) (w:=(-31912)) p23269x0_1 p23269x1_2
private theorem p23269x2_3 : Sum (page 23269) 64 32 (-40776) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23269x3_4 : Sum (page 23269) 96 32 28913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23269x4_5 : Sum (page 23269) 128 26 (-16163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23269x3_5 : Sum (page 23269) 96 58 12750 := join (a:=96) (n:=32) (m:=26) (z:=28913) (w:=(-16163)) p23269x3_4 p23269x4_5
private theorem p23269x2_5 : Sum (page 23269) 64 90 (-28026) := join (a:=64) (n:=32) (m:=58) (z:=(-40776)) (w:=12750) p23269x2_3 p23269x3_5
private theorem p23269x0_5 : Sum (page 23269) 0 154 (-20371) := join (a:=0) (n:=64) (m:=90) (z:=7655) (w:=(-28026)) p23269x0_2 p23269x2_5
private theorem r23269 : Mixed 23269 23270 := rect_one (certify (K:=272) (blocks:=154) (s:=788) (t:=(-20371)) (by decide +kernel) s23269x0_2 p23269x0_5 (by decide +kernel))
private theorem g23269 : Mixed 23270 23279 := from_sparse (skip_interval (n:=9) (w:=0x2018103202088200602) (by decide +kernel))
private theorem s23279x0_1 : Sum (candidate 23279) 1 192 (-815) := checked (by decide +kernel)
private theorem s23279x1_2 : Sum (candidate 23279) 193 80 1535 := checked (by decide +kernel)
private theorem s23279x0_2 : Sum (candidate 23279) 1 272 720 := join (a:=1) (n:=192) (m:=80) (z:=(-815)) (w:=1535) s23279x0_1 s23279x1_2
private theorem p23279x0_1 : Sum (page 23279) 0 32 39503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23279x1_2 : Sum (page 23279) 32 32 (-31882) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23279x0_2 : Sum (page 23279) 0 64 7621 := join (a:=0) (n:=32) (m:=32) (z:=39503) (w:=(-31882)) p23279x0_1 p23279x1_2
private theorem p23279x2_3 : Sum (page 23279) 64 32 (-40642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23279x3_4 : Sum (page 23279) 96 32 28866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23279x4_5 : Sum (page 23279) 128 26 (-16148) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23279x3_5 : Sum (page 23279) 96 58 12718 := join (a:=96) (n:=32) (m:=26) (z:=28866) (w:=(-16148)) p23279x3_4 p23279x4_5
private theorem p23279x2_5 : Sum (page 23279) 64 90 (-27924) := join (a:=64) (n:=32) (m:=58) (z:=(-40642)) (w:=12718) p23279x2_3 p23279x3_5
private theorem p23279x0_5 : Sum (page 23279) 0 154 (-20303) := join (a:=0) (n:=64) (m:=90) (z:=7621) (w:=(-27924)) p23279x0_2 p23279x2_5
private theorem r23279 : Mixed 23279 23280 := rect_one (certify (K:=272) (blocks:=154) (s:=720) (t:=(-20303)) (by decide +kernel) s23279x0_2 p23279x0_5 (by decide +kernel))
private theorem g23279 : Mixed 23280 23291 := from_sparse (skip_interval (n:=11) (w:=0x80608058080a04048083e10) (by decide +kernel))
private theorem s23291x0_1 : Sum (candidate 23291) 1 192 (-737) := checked (by decide +kernel)
private theorem s23291x1_2 : Sum (candidate 23291) 193 80 1487 := checked (by decide +kernel)
private theorem s23291x0_2 : Sum (candidate 23291) 1 272 750 := join (a:=1) (n:=192) (m:=80) (z:=(-737)) (w:=1487) s23291x0_1 s23291x1_2
private theorem p23291x0_1 : Sum (page 23291) 0 32 39571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23291x1_2 : Sum (page 23291) 32 32 (-31877) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23291x0_2 : Sum (page 23291) 0 64 7694 := join (a:=0) (n:=32) (m:=32) (z:=39571) (w:=(-31877)) p23291x0_1 p23291x1_2
private theorem p23291x2_3 : Sum (page 23291) 64 32 (-40678) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23291x3_4 : Sum (page 23291) 96 32 28822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23291x4_5 : Sum (page 23291) 128 26 (-16171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23291x3_5 : Sum (page 23291) 96 58 12651 := join (a:=96) (n:=32) (m:=26) (z:=28822) (w:=(-16171)) p23291x3_4 p23291x4_5
private theorem p23291x2_5 : Sum (page 23291) 64 90 (-28027) := join (a:=64) (n:=32) (m:=58) (z:=(-40678)) (w:=12651) p23291x2_3 p23291x3_5
private theorem p23291x0_5 : Sum (page 23291) 0 154 (-20333) := join (a:=0) (n:=64) (m:=90) (z:=7694) (w:=(-28027)) p23291x0_2 p23291x2_5
private theorem r23291 : Mixed 23291 23292 := rect_one (certify (K:=272) (blocks:=154) (s:=750) (t:=(-20333)) (by decide +kernel) s23291x0_2 p23291x0_5 (by decide +kernel))
private theorem g23291 : Mixed 23292 23293 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s23293x0_1 : Sum (candidate 23293) 1 192 (-779) := checked (by decide +kernel)
private theorem s23293x1_2 : Sum (candidate 23293) 193 80 1498 := checked (by decide +kernel)
private theorem s23293x0_2 : Sum (candidate 23293) 1 272 719 := join (a:=1) (n:=192) (m:=80) (z:=(-779)) (w:=1498) s23293x0_1 s23293x1_2
private theorem p23293x0_1 : Sum (page 23293) 0 32 39540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23293x1_2 : Sum (page 23293) 32 32 (-31858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23293x0_2 : Sum (page 23293) 0 64 7682 := join (a:=0) (n:=32) (m:=32) (z:=39540) (w:=(-31858)) p23293x0_1 p23293x1_2
private theorem p23293x2_3 : Sum (page 23293) 64 32 (-40689) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23293x3_4 : Sum (page 23293) 96 32 28839 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23293x4_5 : Sum (page 23293) 128 26 (-16134) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23293x3_5 : Sum (page 23293) 96 58 12705 := join (a:=96) (n:=32) (m:=26) (z:=28839) (w:=(-16134)) p23293x3_4 p23293x4_5
private theorem p23293x2_5 : Sum (page 23293) 64 90 (-27984) := join (a:=64) (n:=32) (m:=58) (z:=(-40689)) (w:=12705) p23293x2_3 p23293x3_5
private theorem p23293x0_5 : Sum (page 23293) 0 154 (-20302) := join (a:=0) (n:=64) (m:=90) (z:=7682) (w:=(-27984)) p23293x0_2 p23293x2_5
private theorem r23293 : Mixed 23293 23294 := rect_one (certify (K:=272) (blocks:=154) (s:=719) (t:=(-20302)) (by decide +kernel) s23293x0_2 p23293x0_5 (by decide +kernel))
private theorem g23293 : Mixed 23294 23297 := from_sparse (skip_interval (n:=3) (w:=0x16c0602) (by decide +kernel))
private theorem s23297x0_1 : Sum (candidate 23297) 1 192 (-839) := checked (by decide +kernel)
private theorem s23297x1_2 : Sum (candidate 23297) 193 80 1525 := checked (by decide +kernel)
private theorem s23297x0_2 : Sum (candidate 23297) 1 272 686 := join (a:=1) (n:=192) (m:=80) (z:=(-839)) (w:=1525) s23297x0_1 s23297x1_2
private theorem p23297x0_1 : Sum (page 23297) 0 32 39488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23297x1_2 : Sum (page 23297) 32 32 (-31828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23297x0_2 : Sum (page 23297) 0 64 7660 := join (a:=0) (n:=32) (m:=32) (z:=39488) (w:=(-31828)) p23297x0_1 p23297x1_2
private theorem p23297x2_3 : Sum (page 23297) 64 32 (-40687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23297x3_4 : Sum (page 23297) 96 32 28879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23297x4_5 : Sum (page 23297) 128 26 (-16121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23297x3_5 : Sum (page 23297) 96 58 12758 := join (a:=96) (n:=32) (m:=26) (z:=28879) (w:=(-16121)) p23297x3_4 p23297x4_5
private theorem p23297x2_5 : Sum (page 23297) 64 90 (-27929) := join (a:=64) (n:=32) (m:=58) (z:=(-40687)) (w:=12758) p23297x2_3 p23297x3_5
private theorem p23297x0_5 : Sum (page 23297) 0 154 (-20269) := join (a:=0) (n:=64) (m:=90) (z:=7660) (w:=(-27929)) p23297x0_2 p23297x2_5
private theorem r23297 : Mixed 23297 23298 := rect_one (certify (K:=272) (blocks:=154) (s:=686) (t:=(-20269)) (by decide +kernel) s23297x0_2 p23297x0_5 (by decide +kernel))
private theorem g23297 : Mixed 23298 23311 := from_sparse (skip_interval (n:=13) (w:=0x2058100602028200e020d8102e02) (by decide +kernel))
private theorem s23311x0_1 : Sum (candidate 23311) 1 192 (-873) := checked (by decide +kernel)
private theorem s23311x1_2 : Sum (candidate 23311) 193 80 1545 := checked (by decide +kernel)
private theorem s23311x0_2 : Sum (candidate 23311) 1 272 672 := join (a:=1) (n:=192) (m:=80) (z:=(-873)) (w:=1545) s23311x0_1 s23311x1_2
private theorem p23311x0_1 : Sum (page 23311) 0 32 39421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23311x1_2 : Sum (page 23311) 32 32 (-31798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23311x0_2 : Sum (page 23311) 0 64 7623 := join (a:=0) (n:=32) (m:=32) (z:=39421) (w:=(-31798)) p23311x0_1 p23311x1_2
private theorem p23311x2_3 : Sum (page 23311) 64 32 (-40632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23311x3_4 : Sum (page 23311) 96 32 28814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23311x4_5 : Sum (page 23311) 128 26 (-16060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23311x3_5 : Sum (page 23311) 96 58 12754 := join (a:=96) (n:=32) (m:=26) (z:=28814) (w:=(-16060)) p23311x3_4 p23311x4_5
private theorem p23311x2_5 : Sum (page 23311) 64 90 (-27878) := join (a:=64) (n:=32) (m:=58) (z:=(-40632)) (w:=12754) p23311x2_3 p23311x3_5
private theorem p23311x0_5 : Sum (page 23311) 0 154 (-20255) := join (a:=0) (n:=64) (m:=90) (z:=7623) (w:=(-27878)) p23311x0_2 p23311x2_5
private theorem r23311 : Mixed 23311 23312 := rect_one (certify (K:=272) (blocks:=154) (s:=672) (t:=(-20255)) (by decide +kernel) s23311x0_2 p23311x0_5 (by decide +kernel))
private theorem g23311 : Mixed 23312 23321 := from_sparse (skip_interval (n:=9) (w:=0x8048080e04028080610) (by decide +kernel))
private theorem s23321x0_1 : Sum (candidate 23321) 1 192 (-851) := checked (by decide +kernel)
private theorem s23321x1_2 : Sum (candidate 23321) 193 79 1638 := checked (by decide +kernel)
private theorem s23321x0_2 : Sum (candidate 23321) 1 271 787 := join (a:=1) (n:=192) (m:=79) (z:=(-851)) (w:=1638) s23321x0_1 s23321x1_2
private theorem p23321x0_1 : Sum (page 23321) 0 32 39527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23321x1_2 : Sum (page 23321) 32 32 (-31806) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23321x0_2 : Sum (page 23321) 0 64 7721 := join (a:=0) (n:=32) (m:=32) (z:=39527) (w:=(-31806)) p23321x0_1 p23321x1_2
private theorem p23321x2_3 : Sum (page 23321) 64 32 (-40712) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23321x3_4 : Sum (page 23321) 96 32 28873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23321x4_5 : Sum (page 23321) 128 26 (-16180) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23321x3_5 : Sum (page 23321) 96 58 12693 := join (a:=96) (n:=32) (m:=26) (z:=28873) (w:=(-16180)) p23321x3_4 p23321x4_5
private theorem p23321x2_5 : Sum (page 23321) 64 90 (-28019) := join (a:=64) (n:=32) (m:=58) (z:=(-40712)) (w:=12693) p23321x2_3 p23321x3_5
private theorem p23321x0_5 : Sum (page 23321) 0 154 (-20298) := join (a:=0) (n:=64) (m:=90) (z:=7721) (w:=(-28019)) p23321x0_2 p23321x2_5
private theorem r23321 : Mixed 23321 23322 := rect_one (certify (K:=271) (blocks:=154) (s:=787) (t:=(-20298)) (by decide +kernel) s23321x0_2 p23321x0_5 (by decide +kernel))
private theorem g23321 : Mixed 23322 23327 := from_sparse (skip_interval (n:=5) (w:=0x201810a602) (by decide +kernel))
private theorem s23327x0_1 : Sum (candidate 23327) 1 192 (-833) := checked (by decide +kernel)
private theorem s23327x1_2 : Sum (candidate 23327) 193 79 1618 := checked (by decide +kernel)
private theorem s23327x0_2 : Sum (candidate 23327) 1 271 785 := join (a:=1) (n:=192) (m:=79) (z:=(-833)) (w:=1618) s23327x0_1 s23327x1_2
private theorem p23327x0_1 : Sum (page 23327) 0 32 39452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23327x1_2 : Sum (page 23327) 32 32 (-31801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23327x0_2 : Sum (page 23327) 0 64 7651 := join (a:=0) (n:=32) (m:=32) (z:=39452) (w:=(-31801)) p23327x0_1 p23327x1_2
private theorem p23327x2_3 : Sum (page 23327) 64 32 (-40636) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23327x3_4 : Sum (page 23327) 96 32 28825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23327x4_5 : Sum (page 23327) 128 26 (-16136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23327x3_5 : Sum (page 23327) 96 58 12689 := join (a:=96) (n:=32) (m:=26) (z:=28825) (w:=(-16136)) p23327x3_4 p23327x4_5
private theorem p23327x2_5 : Sum (page 23327) 64 90 (-27947) := join (a:=64) (n:=32) (m:=58) (z:=(-40636)) (w:=12689) p23327x2_3 p23327x3_5
private theorem p23327x0_5 : Sum (page 23327) 0 154 (-20296) := join (a:=0) (n:=64) (m:=90) (z:=7651) (w:=(-27947)) p23327x0_2 p23327x2_5
private theorem r23327 : Mixed 23327 23328 := rect_one (certify (K:=271) (blocks:=154) (s:=785) (t:=(-20296)) (by decide +kernel) s23327x0_2 p23327x0_5 (by decide +kernel))
private theorem g23327 : Mixed 23328 23333 := from_sparse (skip_interval (n:=5) (w:=0x4018085220) (by decide +kernel))
private theorem s23333x0_1 : Sum (candidate 23333) 1 192 (-997) := checked (by decide +kernel)
private theorem s23333x1_2 : Sum (candidate 23333) 193 79 1683 := checked (by decide +kernel)
private theorem s23333x0_2 : Sum (candidate 23333) 1 271 686 := join (a:=1) (n:=192) (m:=79) (z:=(-997)) (w:=1683) s23333x0_1 s23333x1_2
private theorem p23333x0_1 : Sum (page 23333) 0 32 39462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23333x1_2 : Sum (page 23333) 32 32 (-31830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23333x0_2 : Sum (page 23333) 0 64 7632 := join (a:=0) (n:=32) (m:=32) (z:=39462) (w:=(-31830)) p23333x0_1 p23333x1_2
private theorem p23333x2_3 : Sum (page 23333) 64 32 (-40570) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23333x3_4 : Sum (page 23333) 96 32 28806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23333x4_5 : Sum (page 23333) 128 26 (-16065) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23333x3_5 : Sum (page 23333) 96 58 12741 := join (a:=96) (n:=32) (m:=26) (z:=28806) (w:=(-16065)) p23333x3_4 p23333x4_5
private theorem p23333x2_5 : Sum (page 23333) 64 90 (-27829) := join (a:=64) (n:=32) (m:=58) (z:=(-40570)) (w:=12741) p23333x2_3 p23333x3_5
private theorem p23333x0_5 : Sum (page 23333) 0 154 (-20197) := join (a:=0) (n:=64) (m:=90) (z:=7632) (w:=(-27829)) p23333x0_2 p23333x2_5
private theorem r23333 : Mixed 23333 23334 := rect_one (certify (K:=271) (blocks:=154) (s:=686) (t:=(-20197)) (by decide +kernel) s23333x0_2 p23333x0_5 (by decide +kernel))
private theorem g23333 : Mixed 23334 23339 := from_sparse (skip_interval (n:=5) (w:=0x2048200a02) (by decide +kernel))
private theorem s23339x0_1 : Sum (candidate 23339) 1 192 (-860) := checked (by decide +kernel)
private theorem s23339x1_2 : Sum (candidate 23339) 193 79 1637 := checked (by decide +kernel)
private theorem s23339x0_2 : Sum (candidate 23339) 1 271 777 := join (a:=1) (n:=192) (m:=79) (z:=(-860)) (w:=1637) s23339x0_1 s23339x1_2
private theorem p23339x0_1 : Sum (page 23339) 0 32 39421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23339x1_2 : Sum (page 23339) 32 32 (-31735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23339x0_2 : Sum (page 23339) 0 64 7686 := join (a:=0) (n:=32) (m:=32) (z:=39421) (w:=(-31735)) p23339x0_1 p23339x1_2
private theorem p23339x2_3 : Sum (page 23339) 64 32 (-40580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23339x3_4 : Sum (page 23339) 96 32 28765 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23339x4_5 : Sum (page 23339) 128 26 (-16159) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23339x3_5 : Sum (page 23339) 96 58 12606 := join (a:=96) (n:=32) (m:=26) (z:=28765) (w:=(-16159)) p23339x3_4 p23339x4_5
private theorem p23339x2_5 : Sum (page 23339) 64 90 (-27974) := join (a:=64) (n:=32) (m:=58) (z:=(-40580)) (w:=12606) p23339x2_3 p23339x3_5
private theorem p23339x0_5 : Sum (page 23339) 0 154 (-20288) := join (a:=0) (n:=64) (m:=90) (z:=7686) (w:=(-27974)) p23339x0_2 p23339x2_5
private theorem r23339 : Mixed 23339 23340 := rect_one (certify (K:=271) (blocks:=154) (s:=777) (t:=(-20288)) (by decide +kernel) s23339x0_2 p23339x0_5 (by decide +kernel))
private theorem g23339 : Mixed 23340 23357 := from_sparse (skip_interval (n:=17) (w:=0x40d808f208098080604128080a10018082204) (by decide +kernel))
private theorem s23357x0_1 : Sum (candidate 23357) 1 192 (-934) := checked (by decide +kernel)
private theorem s23357x1_2 : Sum (candidate 23357) 193 79 1655 := checked (by decide +kernel)
private theorem s23357x0_2 : Sum (candidate 23357) 1 271 721 := join (a:=1) (n:=192) (m:=79) (z:=(-934)) (w:=1655) s23357x0_1 s23357x1_2
private theorem p23357x0_1 : Sum (page 23357) 0 32 39422 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23357x1_2 : Sum (page 23357) 32 32 (-31771) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23357x0_2 : Sum (page 23357) 0 64 7651 := join (a:=0) (n:=32) (m:=32) (z:=39422) (w:=(-31771)) p23357x0_1 p23357x1_2
private theorem p23357x2_3 : Sum (page 23357) 64 32 (-40592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23357x3_4 : Sum (page 23357) 96 32 28764 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23357x4_5 : Sum (page 23357) 128 26 (-16055) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23357x3_5 : Sum (page 23357) 96 58 12709 := join (a:=96) (n:=32) (m:=26) (z:=28764) (w:=(-16055)) p23357x3_4 p23357x4_5
private theorem p23357x2_5 : Sum (page 23357) 64 90 (-27883) := join (a:=64) (n:=32) (m:=58) (z:=(-40592)) (w:=12709) p23357x2_3 p23357x3_5
private theorem p23357x0_5 : Sum (page 23357) 0 154 (-20232) := join (a:=0) (n:=64) (m:=90) (z:=7651) (w:=(-27883)) p23357x0_2 p23357x2_5
private theorem r23357 : Mixed 23357 23358 := rect_one (certify (K:=271) (blocks:=154) (s:=721) (t:=(-20232)) (by decide +kernel) s23357x0_2 p23357x0_5 (by decide +kernel))
private theorem g23357 : Mixed 23358 23369 := from_sparse (skip_interval (n:=11) (w:=0x200602028107a02019000e02) (by decide +kernel))
private theorem s23369x0_1 : Sum (candidate 23369) 1 192 (-842) := checked (by decide +kernel)
private theorem s23369x1_2 : Sum (candidate 23369) 193 79 1689 := checked (by decide +kernel)
private theorem s23369x0_2 : Sum (candidate 23369) 1 271 847 := join (a:=1) (n:=192) (m:=79) (z:=(-842)) (w:=1689) s23369x0_1 s23369x1_2
private theorem p23369x0_1 : Sum (page 23369) 0 32 39362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23369x1_2 : Sum (page 23369) 32 32 (-31774) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23369x0_2 : Sum (page 23369) 0 64 7588 := join (a:=0) (n:=32) (m:=32) (z:=39362) (w:=(-31774)) p23369x0_1 p23369x1_2
private theorem p23369x2_3 : Sum (page 23369) 64 32 (-40558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23369x3_4 : Sum (page 23369) 96 32 28753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23369x4_5 : Sum (page 23369) 128 26 (-16141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23369x3_5 : Sum (page 23369) 96 58 12612 := join (a:=96) (n:=32) (m:=26) (z:=28753) (w:=(-16141)) p23369x3_4 p23369x4_5
private theorem p23369x2_5 : Sum (page 23369) 64 90 (-27946) := join (a:=64) (n:=32) (m:=58) (z:=(-40558)) (w:=12612) p23369x2_3 p23369x3_5
private theorem p23369x0_5 : Sum (page 23369) 0 154 (-20358) := join (a:=0) (n:=64) (m:=90) (z:=7588) (w:=(-27946)) p23369x0_2 p23369x2_5
private theorem r23369 : Mixed 23369 23370 := rect_one (certify (K:=271) (blocks:=154) (s:=847) (t:=(-20358)) (by decide +kernel) s23369x0_2 p23369x0_5 (by decide +kernel))
private theorem g23369 : Mixed 23370 23371 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s23371x0_1 : Sum (candidate 23371) 1 192 (-861) := checked (by decide +kernel)
private theorem s23371x1_2 : Sum (candidate 23371) 193 79 1662 := checked (by decide +kernel)
private theorem s23371x0_2 : Sum (candidate 23371) 1 271 801 := join (a:=1) (n:=192) (m:=79) (z:=(-861)) (w:=1662) s23371x0_1 s23371x1_2
private theorem p23371x0_1 : Sum (page 23371) 0 32 39428 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23371x1_2 : Sum (page 23371) 32 32 (-31775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23371x0_2 : Sum (page 23371) 0 64 7653 := join (a:=0) (n:=32) (m:=32) (z:=39428) (w:=(-31775)) p23371x0_1 p23371x1_2
private theorem p23371x2_3 : Sum (page 23371) 64 32 (-40592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23371x3_4 : Sum (page 23371) 96 32 28749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23371x4_5 : Sum (page 23371) 128 26 (-16122) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23371x3_5 : Sum (page 23371) 96 58 12627 := join (a:=96) (n:=32) (m:=26) (z:=28749) (w:=(-16122)) p23371x3_4 p23371x4_5
private theorem p23371x2_5 : Sum (page 23371) 64 90 (-27965) := join (a:=64) (n:=32) (m:=58) (z:=(-40592)) (w:=12627) p23371x2_3 p23371x3_5
private theorem p23371x0_5 : Sum (page 23371) 0 154 (-20312) := join (a:=0) (n:=64) (m:=90) (z:=7653) (w:=(-27965)) p23371x0_2 p23371x2_5
private theorem r23371 : Mixed 23371 23372 := rect_one (certify (K:=271) (blocks:=154) (s:=801) (t:=(-20312)) (by decide +kernel) s23371x0_2 p23371x0_5 (by decide +kernel))
private theorem g23371 : Mixed 23372 23399 := from_sparse (skip_interval (n:=27) (w:=0x80604028092a2004808260403808060821808ce0401808c2103e8081204) (by decide +kernel))
private theorem s23399x0_1 : Sum (candidate 23399) 1 192 (-919) := checked (by decide +kernel)
private theorem s23399x1_2 : Sum (candidate 23399) 193 79 1668 := checked (by decide +kernel)
private theorem s23399x0_2 : Sum (candidate 23399) 1 271 749 := join (a:=1) (n:=192) (m:=79) (z:=(-919)) (w:=1668) s23399x0_1 s23399x1_2
private theorem p23399x0_1 : Sum (page 23399) 0 32 39328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23399x1_2 : Sum (page 23399) 32 32 (-31706) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23399x0_2 : Sum (page 23399) 0 64 7622 := join (a:=0) (n:=32) (m:=32) (z:=39328) (w:=(-31706)) p23399x0_1 p23399x1_2
private theorem p23399x2_3 : Sum (page 23399) 64 32 (-40500) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23399x3_4 : Sum (page 23399) 96 32 28708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23399x4_5 : Sum (page 23399) 128 26 (-16090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23399x3_5 : Sum (page 23399) 96 58 12618 := join (a:=96) (n:=32) (m:=26) (z:=28708) (w:=(-16090)) p23399x3_4 p23399x4_5
private theorem p23399x2_5 : Sum (page 23399) 64 90 (-27882) := join (a:=64) (n:=32) (m:=58) (z:=(-40500)) (w:=12618) p23399x2_3 p23399x3_5
private theorem p23399x0_5 : Sum (page 23399) 0 154 (-20260) := join (a:=0) (n:=64) (m:=90) (z:=7622) (w:=(-27882)) p23399x0_2 p23399x2_5
private theorem r23399 : Mixed 23399 23400 := rect_one (certify (K:=271) (blocks:=154) (s:=749) (t:=(-20260)) (by decide +kernel) s23399x0_2 p23399x0_5 (by decide +kernel))
private theorem g23399 : Mixed 23400 23417 := from_sparse (skip_interval (n:=17) (w:=0x8018081a0414808a2102c8080a04018080e08) (by decide +kernel))
private theorem s23417x0_1 : Sum (candidate 23417) 1 192 (-896) := checked (by decide +kernel)
private theorem s23417x1_2 : Sum (candidate 23417) 193 78 1690 := checked (by decide +kernel)
private theorem s23417x0_2 : Sum (candidate 23417) 1 270 794 := join (a:=1) (n:=192) (m:=78) (z:=(-896)) (w:=1690) s23417x0_1 s23417x1_2
private theorem p23417x0_1 : Sum (page 23417) 0 32 39280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23417x1_2 : Sum (page 23417) 32 32 (-31661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23417x0_2 : Sum (page 23417) 0 64 7619 := join (a:=0) (n:=32) (m:=32) (z:=39280) (w:=(-31661)) p23417x0_1 p23417x1_2
private theorem p23417x2_3 : Sum (page 23417) 64 32 (-40433) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23417x3_4 : Sum (page 23417) 96 32 28703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23417x4_5 : Sum (page 23417) 128 26 (-16122) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23417x3_5 : Sum (page 23417) 96 58 12581 := join (a:=96) (n:=32) (m:=26) (z:=28703) (w:=(-16122)) p23417x3_4 p23417x4_5
private theorem p23417x2_5 : Sum (page 23417) 64 90 (-27852) := join (a:=64) (n:=32) (m:=58) (z:=(-40433)) (w:=12581) p23417x2_3 p23417x3_5
private theorem p23417x0_5 : Sum (page 23417) 0 154 (-20233) := join (a:=0) (n:=64) (m:=90) (z:=7619) (w:=(-27852)) p23417x0_2 p23417x2_5
private theorem r23417 : Mixed 23417 23418 := rect_one (certify (K:=270) (blocks:=154) (s:=794) (t:=(-20233)) (by decide +kernel) s23417x0_2 p23417x0_5 (by decide +kernel))
private theorem g23417 : Mixed 23418 23431 := from_sparse (skip_interval (n:=13) (w:=0x20381012020ca007602018101602) (by decide +kernel))
private theorem s23431x0_1 : Sum (candidate 23431) 1 192 (-983) := checked (by decide +kernel)
private theorem s23431x1_2 : Sum (candidate 23431) 193 78 1722 := checked (by decide +kernel)
private theorem s23431x0_2 : Sum (candidate 23431) 1 270 739 := join (a:=1) (n:=192) (m:=78) (z:=(-983)) (w:=1722) s23431x0_1 s23431x1_2
private theorem p23431x0_1 : Sum (page 23431) 0 32 39212 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23431x1_2 : Sum (page 23431) 32 32 (-31648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23431x0_2 : Sum (page 23431) 0 64 7564 := join (a:=0) (n:=32) (m:=32) (z:=39212) (w:=(-31648)) p23431x0_1 p23431x1_2
private theorem p23431x2_3 : Sum (page 23431) 64 32 (-40399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23431x3_4 : Sum (page 23431) 96 32 28701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23431x4_5 : Sum (page 23431) 128 26 (-16044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23431x3_5 : Sum (page 23431) 96 58 12657 := join (a:=96) (n:=32) (m:=26) (z:=28701) (w:=(-16044)) p23431x3_4 p23431x4_5
private theorem p23431x2_5 : Sum (page 23431) 64 90 (-27742) := join (a:=64) (n:=32) (m:=58) (z:=(-40399)) (w:=12657) p23431x2_3 p23431x3_5
private theorem p23431x0_5 : Sum (page 23431) 0 154 (-20178) := join (a:=0) (n:=64) (m:=90) (z:=7564) (w:=(-27742)) p23431x0_2 p23431x2_5
private theorem r23431 : Mixed 23431 23432 := rect_one (certify (K:=270) (blocks:=154) (s:=739) (t:=(-20178)) (by decide +kernel) s23431x0_2 p23431x0_5 (by decide +kernel))
private theorem g23431 : Mixed 23432 23447 := from_sparse (skip_interval (n:=15) (w:=0x81204038081610018082e04028080608) (by decide +kernel))
private theorem s23447x0_1 : Sum (candidate 23447) 1 192 (-897) := checked (by decide +kernel)
private theorem s23447x1_2 : Sum (candidate 23447) 193 78 1599 := checked (by decide +kernel)
private theorem s23447x0_2 : Sum (candidate 23447) 1 270 702 := join (a:=1) (n:=192) (m:=78) (z:=(-897)) (w:=1599) s23447x0_1 s23447x1_2
private theorem p23447x0_1 : Sum (page 23447) 0 32 39274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23447x1_2 : Sum (page 23447) 32 32 (-31607) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23447x0_2 : Sum (page 23447) 0 64 7667 := join (a:=0) (n:=32) (m:=32) (z:=39274) (w:=(-31607)) p23447x0_1 p23447x1_2
private theorem p23447x2_3 : Sum (page 23447) 64 32 (-40393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23447x3_4 : Sum (page 23447) 96 32 28629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23447x4_5 : Sum (page 23447) 128 26 (-16044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23447x3_5 : Sum (page 23447) 96 58 12585 := join (a:=96) (n:=32) (m:=26) (z:=28629) (w:=(-16044)) p23447x3_4 p23447x4_5
private theorem p23447x2_5 : Sum (page 23447) 64 90 (-27808) := join (a:=64) (n:=32) (m:=58) (z:=(-40393)) (w:=12585) p23447x2_3 p23447x3_5
private theorem p23447x0_5 : Sum (page 23447) 0 154 (-20141) := join (a:=0) (n:=64) (m:=90) (z:=7667) (w:=(-27808)) p23447x0_2 p23447x2_5
private theorem r23447 : Mixed 23447 23448 := rect_one (certify (K:=270) (blocks:=154) (s:=702) (t:=(-20141)) (by decide +kernel) s23447x0_2 p23447x0_5 (by decide +kernel))
private theorem g23447 : Mixed 23448 23459 := from_sparse (skip_interval (n:=11) (w:=0x80620028085e04018090608) (by decide +kernel))
private theorem s23459x0_1 : Sum (candidate 23459) 1 192 (-1037) := checked (by decide +kernel)
private theorem s23459x1_2 : Sum (candidate 23459) 193 80 1569 := checked (by decide +kernel)
private theorem s23459x0_2 : Sum (candidate 23459) 1 272 532 := join (a:=1) (n:=192) (m:=80) (z:=(-1037)) (w:=1569) s23459x0_1 s23459x1_2
private theorem p23459x0_1 : Sum (page 23459) 0 32 39257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23459x1_2 : Sum (page 23459) 32 32 (-31671) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23459x0_2 : Sum (page 23459) 0 64 7586 := join (a:=0) (n:=32) (m:=32) (z:=39257) (w:=(-31671)) p23459x0_1 p23459x1_2
private theorem p23459x2_3 : Sum (page 23459) 64 32 (-40320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23459x3_4 : Sum (page 23459) 96 32 28692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23459x4_5 : Sum (page 23459) 128 25 (-6281) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23459x3_5 : Sum (page 23459) 96 57 22411 := join (a:=96) (n:=32) (m:=25) (z:=28692) (w:=(-6281)) p23459x3_4 p23459x4_5
private theorem p23459x2_5 : Sum (page 23459) 64 89 (-17909) := join (a:=64) (n:=32) (m:=57) (z:=(-40320)) (w:=22411) p23459x2_3 p23459x3_5
private theorem p23459x0_5 : Sum (page 23459) 0 153 (-10323) := join (a:=0) (n:=64) (m:=89) (z:=7586) (w:=(-17909)) p23459x0_2 p23459x2_5
private theorem r23459 : Mixed 23459 23460 := rect_one (certify (K:=272) (blocks:=153) (s:=532) (t:=(-10323)) (by decide +kernel) s23459x0_2 p23459x0_5 (by decide +kernel))
private theorem g23459 : Mixed 23460 23473 := from_sparse (skip_interval (n:=13) (w:=0x101880806040f8080a080d8083a04) (by decide +kernel))
private theorem s23473x0_1 : Sum (candidate 23473) 1 192 (-845) := checked (by decide +kernel)
private theorem s23473x1_2 : Sum (candidate 23473) 193 79 1578 := checked (by decide +kernel)
private theorem s23473x0_2 : Sum (candidate 23473) 1 271 733 := join (a:=1) (n:=192) (m:=79) (z:=(-845)) (w:=1578) s23473x0_1 s23473x1_2
private theorem p23473x0_1 : Sum (page 23473) 0 32 39236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23473x1_2 : Sum (page 23473) 32 32 (-31604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23473x0_2 : Sum (page 23473) 0 64 7632 := join (a:=0) (n:=32) (m:=32) (z:=39236) (w:=(-31604)) p23473x0_1 p23473x1_2
private theorem p23473x2_3 : Sum (page 23473) 64 32 (-40422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23473x3_4 : Sum (page 23473) 96 32 28555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23473x4_5 : Sum (page 23473) 128 25 (-6253) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23473x3_5 : Sum (page 23473) 96 57 22302 := join (a:=96) (n:=32) (m:=25) (z:=28555) (w:=(-6253)) p23473x3_4 p23473x4_5
private theorem p23473x2_5 : Sum (page 23473) 64 89 (-18120) := join (a:=64) (n:=32) (m:=57) (z:=(-40422)) (w:=22302) p23473x2_3 p23473x3_5
private theorem p23473x0_5 : Sum (page 23473) 0 153 (-10488) := join (a:=0) (n:=64) (m:=89) (z:=7632) (w:=(-18120)) p23473x0_2 p23473x2_5
private theorem r23473 : Mixed 23473 23474 := rect_one (certify (K:=271) (blocks:=153) (s:=733) (t:=(-10488)) (by decide +kernel) s23473x0_2 p23473x0_5 (by decide +kernel))
private theorem g23473 : Mixed 23474 23497 := from_sparse (skip_interval (n:=23) (w:=0x200a02018111602299000602028102e02048206a02088100602) (by decide +kernel))
private theorem s23497x0_1 : Sum (candidate 23497) 1 192 (-1024) := checked (by decide +kernel)
private theorem s23497x1_2 : Sum (candidate 23497) 193 79 1568 := checked (by decide +kernel)
private theorem s23497x0_2 : Sum (candidate 23497) 1 271 544 := join (a:=1) (n:=192) (m:=79) (z:=(-1024)) (w:=1568) s23497x0_1 s23497x1_2
private theorem p23497x0_1 : Sum (page 23497) 0 32 39244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23497x1_2 : Sum (page 23497) 32 32 (-31574) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23497x0_2 : Sum (page 23497) 0 64 7670 := join (a:=0) (n:=32) (m:=32) (z:=39244) (w:=(-31574)) p23497x0_1 p23497x1_2
private theorem p23497x2_3 : Sum (page 23497) 64 32 (-40326) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23497x3_4 : Sum (page 23497) 96 32 28638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23497x4_5 : Sum (page 23497) 128 25 (-6281) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23497x3_5 : Sum (page 23497) 96 57 22357 := join (a:=96) (n:=32) (m:=25) (z:=28638) (w:=(-6281)) p23497x3_4 p23497x4_5
private theorem p23497x2_5 : Sum (page 23497) 64 89 (-17969) := join (a:=64) (n:=32) (m:=57) (z:=(-40326)) (w:=22357) p23497x2_3 p23497x3_5
private theorem p23497x0_5 : Sum (page 23497) 0 153 (-10299) := join (a:=0) (n:=64) (m:=89) (z:=7670) (w:=(-17969)) p23497x0_2 p23497x2_5
private theorem r23497 : Mixed 23497 23498 := rect_one (certify (K:=271) (blocks:=153) (s:=544) (t:=(-10299)) (by decide +kernel) s23497x0_2 p23497x0_5 (by decide +kernel))
private theorem g23497 : Mixed 23498 23509 := from_sparse (skip_interval (n:=11) (w:=0x101602018402602238101202) (by decide +kernel))
private theorem s23509x0_1 : Sum (candidate 23509) 1 192 (-918) := checked (by decide +kernel)
private theorem s23509x1_2 : Sum (candidate 23509) 193 79 1565 := checked (by decide +kernel)
private theorem s23509x0_2 : Sum (candidate 23509) 1 271 647 := join (a:=1) (n:=192) (m:=79) (z:=(-918)) (w:=1565) s23509x0_1 s23509x1_2
private theorem p23509x0_1 : Sum (page 23509) 0 32 39160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23509x1_2 : Sum (page 23509) 32 32 (-31609) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23509x0_2 : Sum (page 23509) 0 64 7551 := join (a:=0) (n:=32) (m:=32) (z:=39160) (w:=(-31609)) p23509x0_1 p23509x1_2
private theorem p23509x2_3 : Sum (page 23509) 64 32 (-40291) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23509x3_4 : Sum (page 23509) 96 32 28599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23509x4_5 : Sum (page 23509) 128 25 (-6261) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23509x3_5 : Sum (page 23509) 96 57 22338 := join (a:=96) (n:=32) (m:=25) (z:=28599) (w:=(-6261)) p23509x3_4 p23509x4_5
private theorem p23509x2_5 : Sum (page 23509) 64 89 (-17953) := join (a:=64) (n:=32) (m:=57) (z:=(-40291)) (w:=22338) p23509x2_3 p23509x3_5
private theorem p23509x0_5 : Sum (page 23509) 0 153 (-10402) := join (a:=0) (n:=64) (m:=89) (z:=7551) (w:=(-17953)) p23509x0_2 p23509x2_5
private theorem r23509 : Mixed 23509 23510 := rect_one (certify (K:=271) (blocks:=153) (s:=647) (t:=(-10402)) (by decide +kernel) s23509x0_2 p23509x0_5 (by decide +kernel))
private theorem g23509 : Mixed 23510 23531 := from_sparse (skip_interval (n:=21) (w:=0x2018200e020c8100602158803a020d8100a02038200602) (by decide +kernel))
private theorem s23531x0_1 : Sum (candidate 23531) 1 192 (-1052) := checked (by decide +kernel)
private theorem s23531x1_2 : Sum (candidate 23531) 193 79 1683 := checked (by decide +kernel)
private theorem s23531x0_2 : Sum (candidate 23531) 1 271 631 := join (a:=1) (n:=192) (m:=79) (z:=(-1052)) (w:=1683) s23531x0_1 s23531x1_2
private theorem p23531x0_1 : Sum (page 23531) 0 32 39147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23531x1_2 : Sum (page 23531) 32 32 (-31571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23531x0_2 : Sum (page 23531) 0 64 7576 := join (a:=0) (n:=32) (m:=32) (z:=39147) (w:=(-31571)) p23531x0_1 p23531x1_2
private theorem p23531x2_3 : Sum (page 23531) 64 32 (-40248) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23531x3_4 : Sum (page 23531) 96 32 28578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23531x4_5 : Sum (page 23531) 128 25 (-6292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23531x3_5 : Sum (page 23531) 96 57 22286 := join (a:=96) (n:=32) (m:=25) (z:=28578) (w:=(-6292)) p23531x3_4 p23531x4_5
private theorem p23531x2_5 : Sum (page 23531) 64 89 (-17962) := join (a:=64) (n:=32) (m:=57) (z:=(-40248)) (w:=22286) p23531x2_3 p23531x3_5
private theorem p23531x0_5 : Sum (page 23531) 0 153 (-10386) := join (a:=0) (n:=64) (m:=89) (z:=7576) (w:=(-17962)) p23531x0_2 p23531x2_5
private theorem r23531 : Mixed 23531 23532 := rect_one (certify (K:=271) (blocks:=153) (s:=631) (t:=(-10386)) (by decide +kernel) s23531x0_2 p23531x0_5 (by decide +kernel))
private theorem g23531 : Mixed 23532 23537 := from_sparse (skip_interval (n:=5) (w:=0x1004808ca04) (by decide +kernel))
private theorem s23537x0_1 : Sum (candidate 23537) 1 192 (-937) := checked (by decide +kernel)
private theorem s23537x1_2 : Sum (candidate 23537) 193 79 1647 := checked (by decide +kernel)
private theorem s23537x0_2 : Sum (candidate 23537) 1 271 710 := join (a:=1) (n:=192) (m:=79) (z:=(-937)) (w:=1647) s23537x0_1 s23537x1_2
private theorem p23537x0_1 : Sum (page 23537) 0 32 39119 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23537x1_2 : Sum (page 23537) 32 32 (-31543) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23537x0_2 : Sum (page 23537) 0 64 7576 := join (a:=0) (n:=32) (m:=32) (z:=39119) (w:=(-31543)) p23537x0_1 p23537x1_2
private theorem p23537x2_3 : Sum (page 23537) 64 32 (-40251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23537x3_4 : Sum (page 23537) 96 32 28471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23537x4_5 : Sum (page 23537) 128 25 (-6261) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23537x3_5 : Sum (page 23537) 96 57 22210 := join (a:=96) (n:=32) (m:=25) (z:=28471) (w:=(-6261)) p23537x3_4 p23537x4_5
private theorem p23537x2_5 : Sum (page 23537) 64 89 (-18041) := join (a:=64) (n:=32) (m:=57) (z:=(-40251)) (w:=22210) p23537x2_3 p23537x3_5
private theorem p23537x0_5 : Sum (page 23537) 0 153 (-10465) := join (a:=0) (n:=64) (m:=89) (z:=7576) (w:=(-18041)) p23537x0_2 p23537x2_5
private theorem r23537 : Mixed 23537 23538 := rect_one (certify (K:=271) (blocks:=153) (s:=710) (t:=(-10465)) (by decide +kernel) s23537x0_2 p23537x0_5 (by decide +kernel))
private theorem g23537 : Mixed 23538 23539 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s23539x0_1 : Sum (candidate 23539) 1 192 (-937) := checked (by decide +kernel)
private theorem s23539x1_2 : Sum (candidate 23539) 193 79 1653 := checked (by decide +kernel)
private theorem s23539x0_2 : Sum (candidate 23539) 1 271 716 := join (a:=1) (n:=192) (m:=79) (z:=(-937)) (w:=1653) s23539x0_1 s23539x1_2
private theorem p23539x0_1 : Sum (page 23539) 0 32 39091 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23539x1_2 : Sum (page 23539) 32 32 (-31523) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23539x0_2 : Sum (page 23539) 0 64 7568 := join (a:=0) (n:=32) (m:=32) (z:=39091) (w:=(-31523)) p23539x0_1 p23539x1_2
private theorem p23539x2_3 : Sum (page 23539) 64 32 (-40244) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23539x3_4 : Sum (page 23539) 96 32 28454 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23539x4_5 : Sum (page 23539) 128 25 (-6249) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23539x3_5 : Sum (page 23539) 96 57 22205 := join (a:=96) (n:=32) (m:=25) (z:=28454) (w:=(-6249)) p23539x3_4 p23539x4_5
private theorem p23539x2_5 : Sum (page 23539) 64 89 (-18039) := join (a:=64) (n:=32) (m:=57) (z:=(-40244)) (w:=22205) p23539x2_3 p23539x3_5
private theorem p23539x0_5 : Sum (page 23539) 0 153 (-10471) := join (a:=0) (n:=64) (m:=89) (z:=7568) (w:=(-18039)) p23539x0_2 p23539x2_5
private theorem r23539 : Mixed 23539 23540 := rect_one (certify (K:=271) (blocks:=153) (s:=716) (t:=(-10471)) (by decide +kernel) s23539x0_2 p23539x0_5 (by decide +kernel))
private theorem g23539 : Mixed 23540 23549 := from_sparse (skip_interval (n:=9) (w:=0x4018080a08068080604) (by decide +kernel))
private theorem s23549x0_1 : Sum (candidate 23549) 1 192 (-944) := checked (by decide +kernel)
private theorem s23549x1_2 : Sum (candidate 23549) 193 79 1569 := checked (by decide +kernel)
private theorem s23549x0_2 : Sum (candidate 23549) 1 271 625 := join (a:=1) (n:=192) (m:=79) (z:=(-944)) (w:=1569) s23549x0_1 s23549x1_2
private theorem p23549x0_1 : Sum (page 23549) 0 32 39150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23549x1_2 : Sum (page 23549) 32 32 (-31571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23549x0_2 : Sum (page 23549) 0 64 7579 := join (a:=0) (n:=32) (m:=32) (z:=39150) (w:=(-31571)) p23549x0_1 p23549x1_2
private theorem p23549x2_3 : Sum (page 23549) 64 32 (-40221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23549x3_4 : Sum (page 23549) 96 32 28493 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23549x4_5 : Sum (page 23549) 128 25 (-6231) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23549x3_5 : Sum (page 23549) 96 57 22262 := join (a:=96) (n:=32) (m:=25) (z:=28493) (w:=(-6231)) p23549x3_4 p23549x4_5
private theorem p23549x2_5 : Sum (page 23549) 64 89 (-17959) := join (a:=64) (n:=32) (m:=57) (z:=(-40221)) (w:=22262) p23549x2_3 p23549x3_5
private theorem p23549x0_5 : Sum (page 23549) 0 153 (-10380) := join (a:=0) (n:=64) (m:=89) (z:=7579) (w:=(-17959)) p23549x0_2 p23549x2_5
private theorem r23549 : Mixed 23549 23550 := rect_one (certify (K:=271) (blocks:=153) (s:=625) (t:=(-10380)) (by decide +kernel) s23549x0_2 p23549x0_5 (by decide +kernel))
private theorem g23549 : Mixed 23550 23557 := from_sparse (skip_interval (n:=7) (w:=0x100a020485c1602) (by decide +kernel))
private theorem s23557x0_1 : Sum (candidate 23557) 1 192 (-1040) := checked (by decide +kernel)
private theorem s23557x1_2 : Sum (candidate 23557) 193 78 1578 := checked (by decide +kernel)
private theorem s23557x0_2 : Sum (candidate 23557) 1 270 538 := join (a:=1) (n:=192) (m:=78) (z:=(-1040)) (w:=1578) s23557x0_1 s23557x1_2
private theorem p23557x0_1 : Sum (page 23557) 0 32 39025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23557x1_2 : Sum (page 23557) 32 32 (-31413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23557x0_2 : Sum (page 23557) 0 64 7612 := join (a:=0) (n:=32) (m:=32) (z:=39025) (w:=(-31413)) p23557x0_1 p23557x1_2
private theorem p23557x2_3 : Sum (page 23557) 64 32 (-40206) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23557x3_4 : Sum (page 23557) 96 32 28586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23557x4_5 : Sum (page 23557) 128 25 (-6249) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23557x3_5 : Sum (page 23557) 96 57 22337 := join (a:=96) (n:=32) (m:=25) (z:=28586) (w:=(-6249)) p23557x3_4 p23557x4_5
private theorem p23557x2_5 : Sum (page 23557) 64 89 (-17869) := join (a:=64) (n:=32) (m:=57) (z:=(-40206)) (w:=22337) p23557x2_3 p23557x3_5
private theorem p23557x0_5 : Sum (page 23557) 0 153 (-10257) := join (a:=0) (n:=64) (m:=89) (z:=7612) (w:=(-17869)) p23557x0_2 p23557x2_5
private theorem r23557 : Mixed 23557 23558 := rect_one (certify (K:=270) (blocks:=153) (s:=538) (t:=(-10257)) (by decide +kernel) s23557x0_2 p23557x0_5 (by decide +kernel))
private theorem g23557 : Mixed 23558 23561 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s23561x0_1 : Sum (candidate 23561) 1 192 (-1082) := checked (by decide +kernel)
private theorem s23561x1_2 : Sum (candidate 23561) 193 78 1668 := checked (by decide +kernel)
private theorem s23561x0_2 : Sum (candidate 23561) 1 270 586 := join (a:=1) (n:=192) (m:=78) (z:=(-1082)) (w:=1668) s23561x0_1 s23561x1_2
private theorem p23561x0_1 : Sum (page 23561) 0 32 39115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23561x1_2 : Sum (page 23561) 32 32 (-31544) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23561x0_2 : Sum (page 23561) 0 64 7571 := join (a:=0) (n:=32) (m:=32) (z:=39115) (w:=(-31544)) p23561x0_1 p23561x1_2
private theorem p23561x2_3 : Sum (page 23561) 64 32 (-40241) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23561x3_4 : Sum (page 23561) 96 32 28606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23561x4_5 : Sum (page 23561) 128 25 (-6241) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23561x3_5 : Sum (page 23561) 96 57 22365 := join (a:=96) (n:=32) (m:=25) (z:=28606) (w:=(-6241)) p23561x3_4 p23561x4_5
private theorem p23561x2_5 : Sum (page 23561) 64 89 (-17876) := join (a:=64) (n:=32) (m:=57) (z:=(-40241)) (w:=22365) p23561x2_3 p23561x3_5
private theorem p23561x0_5 : Sum (page 23561) 0 153 (-10305) := join (a:=0) (n:=64) (m:=89) (z:=7571) (w:=(-17876)) p23561x0_2 p23561x2_5
private theorem r23561 : Mixed 23561 23562 := rect_one (certify (K:=270) (blocks:=153) (s:=586) (t:=(-10305)) (by decide +kernel) s23561x0_2 p23561x0_5 (by decide +kernel))
private theorem g23561 : Mixed 23562 23563 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem h0_1 : Mixed 23053 23054 := r23053
private theorem h1_2 : Mixed 23054 23057 := g23053
private theorem h2_3 : Mixed 23057 23058 := r23057
private theorem h1_3 : Mixed 23054 23058 := mixed_join (b:=23057) h1_2 h2_3
private theorem h0_3 : Mixed 23053 23058 := mixed_join (b:=23054) h0_1 h1_3
private theorem h3_4 : Mixed 23058 23059 := g23057
private theorem h4_5 : Mixed 23059 23060 := r23059
private theorem h5_6 : Mixed 23060 23063 := g23059
private theorem h4_6 : Mixed 23059 23063 := mixed_join (b:=23060) h4_5 h5_6
private theorem h3_6 : Mixed 23058 23063 := mixed_join (b:=23059) h3_4 h4_6
private theorem h0_6 : Mixed 23053 23063 := mixed_join (b:=23058) h0_3 h3_6
private theorem h6_7 : Mixed 23063 23064 := r23063
private theorem h7_8 : Mixed 23064 23071 := g23063
private theorem h8_9 : Mixed 23071 23072 := r23071
private theorem h7_9 : Mixed 23064 23072 := mixed_join (b:=23071) h7_8 h8_9
private theorem h6_9 : Mixed 23063 23072 := mixed_join (b:=23064) h6_7 h7_9
private theorem h9_10 : Mixed 23072 23081 := g23071
private theorem h10_11 : Mixed 23081 23082 := r23081
private theorem h11_12 : Mixed 23082 23087 := g23081
private theorem h10_12 : Mixed 23081 23087 := mixed_join (b:=23082) h10_11 h11_12
private theorem h9_12 : Mixed 23072 23087 := mixed_join (b:=23081) h9_10 h10_12
private theorem h6_12 : Mixed 23063 23087 := mixed_join (b:=23072) h6_9 h9_12
private theorem h0_12 : Mixed 23053 23087 := mixed_join (b:=23063) h0_6 h6_12
private theorem h12_13 : Mixed 23087 23088 := r23087
private theorem h13_14 : Mixed 23088 23099 := g23087
private theorem h14_15 : Mixed 23099 23100 := r23099
private theorem h13_15 : Mixed 23088 23100 := mixed_join (b:=23099) h13_14 h14_15
private theorem h12_15 : Mixed 23087 23100 := mixed_join (b:=23088) h12_13 h13_15
private theorem h15_16 : Mixed 23100 23117 := g23099
private theorem h16_17 : Mixed 23117 23118 := r23117
private theorem h17_18 : Mixed 23118 23131 := g23117
private theorem h16_18 : Mixed 23117 23131 := mixed_join (b:=23118) h16_17 h17_18
private theorem h15_18 : Mixed 23100 23131 := mixed_join (b:=23117) h15_16 h16_18
private theorem h12_18 : Mixed 23087 23131 := mixed_join (b:=23100) h12_15 h15_18
private theorem h18_19 : Mixed 23131 23132 := r23131
private theorem h19_20 : Mixed 23132 23143 := g23131
private theorem h20_21 : Mixed 23143 23144 := r23143
private theorem h19_21 : Mixed 23132 23144 := mixed_join (b:=23143) h19_20 h20_21
private theorem h18_21 : Mixed 23131 23144 := mixed_join (b:=23132) h18_19 h19_21
private theorem h21_22 : Mixed 23144 23159 := g23143
private theorem h22_23 : Mixed 23159 23160 := r23159
private theorem h23_24 : Mixed 23160 23167 := g23159
private theorem h22_24 : Mixed 23159 23167 := mixed_join (b:=23160) h22_23 h23_24
private theorem h21_24 : Mixed 23144 23167 := mixed_join (b:=23159) h21_22 h22_24
private theorem h18_24 : Mixed 23131 23167 := mixed_join (b:=23144) h18_21 h21_24
private theorem h12_24 : Mixed 23087 23167 := mixed_join (b:=23131) h12_18 h18_24
private theorem h0_24 : Mixed 23053 23167 := mixed_join (b:=23087) h0_12 h12_24
private theorem h24_25 : Mixed 23167 23168 := r23167
private theorem h25_26 : Mixed 23168 23173 := g23167
private theorem h26_27 : Mixed 23173 23174 := r23173
private theorem h25_27 : Mixed 23168 23174 := mixed_join (b:=23173) h25_26 h26_27
private theorem h24_27 : Mixed 23167 23174 := mixed_join (b:=23168) h24_25 h25_27
private theorem h27_28 : Mixed 23174 23189 := g23173
private theorem h28_29 : Mixed 23189 23190 := r23189
private theorem h29_30 : Mixed 23190 23197 := g23189
private theorem h28_30 : Mixed 23189 23197 := mixed_join (b:=23190) h28_29 h29_30
private theorem h27_30 : Mixed 23174 23197 := mixed_join (b:=23189) h27_28 h28_30
private theorem h24_30 : Mixed 23167 23197 := mixed_join (b:=23174) h24_27 h27_30
private theorem h30_31 : Mixed 23197 23198 := r23197
private theorem h31_32 : Mixed 23198 23201 := g23197
private theorem h32_33 : Mixed 23201 23202 := r23201
private theorem h31_33 : Mixed 23198 23202 := mixed_join (b:=23201) h31_32 h32_33
private theorem h30_33 : Mixed 23197 23202 := mixed_join (b:=23198) h30_31 h31_33
private theorem h33_34 : Mixed 23202 23203 := g23201
private theorem h34_35 : Mixed 23203 23204 := r23203
private theorem h35_36 : Mixed 23204 23209 := g23203
private theorem h34_36 : Mixed 23203 23209 := mixed_join (b:=23204) h34_35 h35_36
private theorem h33_36 : Mixed 23202 23209 := mixed_join (b:=23203) h33_34 h34_36
private theorem h30_36 : Mixed 23197 23209 := mixed_join (b:=23202) h30_33 h33_36
private theorem h24_36 : Mixed 23167 23209 := mixed_join (b:=23197) h24_30 h30_36
private theorem h36_37 : Mixed 23209 23210 := r23209
private theorem h37_38 : Mixed 23210 23227 := g23209
private theorem h38_39 : Mixed 23227 23228 := r23227
private theorem h37_39 : Mixed 23210 23228 := mixed_join (b:=23227) h37_38 h38_39
private theorem h36_39 : Mixed 23209 23228 := mixed_join (b:=23210) h36_37 h37_39
private theorem h39_40 : Mixed 23228 23251 := g23227
private theorem h40_41 : Mixed 23251 23252 := r23251
private theorem h41_42 : Mixed 23252 23269 := g23251
private theorem h40_42 : Mixed 23251 23269 := mixed_join (b:=23252) h40_41 h41_42
private theorem h39_42 : Mixed 23228 23269 := mixed_join (b:=23251) h39_40 h40_42
private theorem h36_42 : Mixed 23209 23269 := mixed_join (b:=23228) h36_39 h39_42
private theorem h42_43 : Mixed 23269 23270 := r23269
private theorem h43_44 : Mixed 23270 23279 := g23269
private theorem h44_45 : Mixed 23279 23280 := r23279
private theorem h43_45 : Mixed 23270 23280 := mixed_join (b:=23279) h43_44 h44_45
private theorem h42_45 : Mixed 23269 23280 := mixed_join (b:=23270) h42_43 h43_45
private theorem h45_46 : Mixed 23280 23291 := g23279
private theorem h46_47 : Mixed 23291 23292 := r23291
private theorem h47_48 : Mixed 23292 23293 := g23291
private theorem h46_48 : Mixed 23291 23293 := mixed_join (b:=23292) h46_47 h47_48
private theorem h45_48 : Mixed 23280 23293 := mixed_join (b:=23291) h45_46 h46_48
private theorem h42_48 : Mixed 23269 23293 := mixed_join (b:=23280) h42_45 h45_48
private theorem h36_48 : Mixed 23209 23293 := mixed_join (b:=23269) h36_42 h42_48
private theorem h24_48 : Mixed 23167 23293 := mixed_join (b:=23209) h24_36 h36_48
private theorem h0_48 : Mixed 23053 23293 := mixed_join (b:=23167) h0_24 h24_48
private theorem h48_49 : Mixed 23293 23294 := r23293
private theorem h49_50 : Mixed 23294 23297 := g23293
private theorem h50_51 : Mixed 23297 23298 := r23297
private theorem h49_51 : Mixed 23294 23298 := mixed_join (b:=23297) h49_50 h50_51
private theorem h48_51 : Mixed 23293 23298 := mixed_join (b:=23294) h48_49 h49_51
private theorem h51_52 : Mixed 23298 23311 := g23297
private theorem h52_53 : Mixed 23311 23312 := r23311
private theorem h53_54 : Mixed 23312 23321 := g23311
private theorem h52_54 : Mixed 23311 23321 := mixed_join (b:=23312) h52_53 h53_54
private theorem h51_54 : Mixed 23298 23321 := mixed_join (b:=23311) h51_52 h52_54
private theorem h48_54 : Mixed 23293 23321 := mixed_join (b:=23298) h48_51 h51_54
private theorem h54_55 : Mixed 23321 23322 := r23321
private theorem h55_56 : Mixed 23322 23327 := g23321
private theorem h56_57 : Mixed 23327 23328 := r23327
private theorem h55_57 : Mixed 23322 23328 := mixed_join (b:=23327) h55_56 h56_57
private theorem h54_57 : Mixed 23321 23328 := mixed_join (b:=23322) h54_55 h55_57
private theorem h57_58 : Mixed 23328 23333 := g23327
private theorem h58_59 : Mixed 23333 23334 := r23333
private theorem h59_60 : Mixed 23334 23339 := g23333
private theorem h58_60 : Mixed 23333 23339 := mixed_join (b:=23334) h58_59 h59_60
private theorem h57_60 : Mixed 23328 23339 := mixed_join (b:=23333) h57_58 h58_60
private theorem h54_60 : Mixed 23321 23339 := mixed_join (b:=23328) h54_57 h57_60
private theorem h48_60 : Mixed 23293 23339 := mixed_join (b:=23321) h48_54 h54_60
private theorem h60_61 : Mixed 23339 23340 := r23339
private theorem h61_62 : Mixed 23340 23357 := g23339
private theorem h62_63 : Mixed 23357 23358 := r23357
private theorem h61_63 : Mixed 23340 23358 := mixed_join (b:=23357) h61_62 h62_63
private theorem h60_63 : Mixed 23339 23358 := mixed_join (b:=23340) h60_61 h61_63
private theorem h63_64 : Mixed 23358 23369 := g23357
private theorem h64_65 : Mixed 23369 23370 := r23369
private theorem h65_66 : Mixed 23370 23371 := g23369
private theorem h64_66 : Mixed 23369 23371 := mixed_join (b:=23370) h64_65 h65_66
private theorem h63_66 : Mixed 23358 23371 := mixed_join (b:=23369) h63_64 h64_66
private theorem h60_66 : Mixed 23339 23371 := mixed_join (b:=23358) h60_63 h63_66
private theorem h66_67 : Mixed 23371 23372 := r23371
private theorem h67_68 : Mixed 23372 23399 := g23371
private theorem h68_69 : Mixed 23399 23400 := r23399
private theorem h67_69 : Mixed 23372 23400 := mixed_join (b:=23399) h67_68 h68_69
private theorem h66_69 : Mixed 23371 23400 := mixed_join (b:=23372) h66_67 h67_69
private theorem h69_70 : Mixed 23400 23417 := g23399
private theorem h70_71 : Mixed 23417 23418 := r23417
private theorem h71_72 : Mixed 23418 23431 := g23417
private theorem h70_72 : Mixed 23417 23431 := mixed_join (b:=23418) h70_71 h71_72
private theorem h69_72 : Mixed 23400 23431 := mixed_join (b:=23417) h69_70 h70_72
private theorem h66_72 : Mixed 23371 23431 := mixed_join (b:=23400) h66_69 h69_72
private theorem h60_72 : Mixed 23339 23431 := mixed_join (b:=23371) h60_66 h66_72
private theorem h48_72 : Mixed 23293 23431 := mixed_join (b:=23339) h48_60 h60_72
private theorem h72_73 : Mixed 23431 23432 := r23431
private theorem h73_74 : Mixed 23432 23447 := g23431
private theorem h74_75 : Mixed 23447 23448 := r23447
private theorem h73_75 : Mixed 23432 23448 := mixed_join (b:=23447) h73_74 h74_75
private theorem h72_75 : Mixed 23431 23448 := mixed_join (b:=23432) h72_73 h73_75
private theorem h75_76 : Mixed 23448 23459 := g23447
private theorem h76_77 : Mixed 23459 23460 := r23459
private theorem h77_78 : Mixed 23460 23473 := g23459
private theorem h76_78 : Mixed 23459 23473 := mixed_join (b:=23460) h76_77 h77_78
private theorem h75_78 : Mixed 23448 23473 := mixed_join (b:=23459) h75_76 h76_78
private theorem h72_78 : Mixed 23431 23473 := mixed_join (b:=23448) h72_75 h75_78
private theorem h78_79 : Mixed 23473 23474 := r23473
private theorem h79_80 : Mixed 23474 23497 := g23473
private theorem h80_81 : Mixed 23497 23498 := r23497
private theorem h79_81 : Mixed 23474 23498 := mixed_join (b:=23497) h79_80 h80_81
private theorem h78_81 : Mixed 23473 23498 := mixed_join (b:=23474) h78_79 h79_81
private theorem h81_82 : Mixed 23498 23509 := g23497
private theorem h82_83 : Mixed 23509 23510 := r23509
private theorem h83_84 : Mixed 23510 23531 := g23509
private theorem h82_84 : Mixed 23509 23531 := mixed_join (b:=23510) h82_83 h83_84
private theorem h81_84 : Mixed 23498 23531 := mixed_join (b:=23509) h81_82 h82_84
private theorem h78_84 : Mixed 23473 23531 := mixed_join (b:=23498) h78_81 h81_84
private theorem h72_84 : Mixed 23431 23531 := mixed_join (b:=23473) h72_78 h78_84
private theorem h84_85 : Mixed 23531 23532 := r23531
private theorem h85_86 : Mixed 23532 23537 := g23531
private theorem h86_87 : Mixed 23537 23538 := r23537
private theorem h85_87 : Mixed 23532 23538 := mixed_join (b:=23537) h85_86 h86_87
private theorem h84_87 : Mixed 23531 23538 := mixed_join (b:=23532) h84_85 h85_87
private theorem h87_88 : Mixed 23538 23539 := g23537
private theorem h88_89 : Mixed 23539 23540 := r23539
private theorem h89_90 : Mixed 23540 23549 := g23539
private theorem h88_90 : Mixed 23539 23549 := mixed_join (b:=23540) h88_89 h89_90
private theorem h87_90 : Mixed 23538 23549 := mixed_join (b:=23539) h87_88 h88_90
private theorem h84_90 : Mixed 23531 23549 := mixed_join (b:=23538) h84_87 h87_90
private theorem h90_91 : Mixed 23549 23550 := r23549
private theorem h91_92 : Mixed 23550 23557 := g23549
private theorem h92_93 : Mixed 23557 23558 := r23557
private theorem h91_93 : Mixed 23550 23558 := mixed_join (b:=23557) h91_92 h92_93
private theorem h90_93 : Mixed 23549 23558 := mixed_join (b:=23550) h90_91 h91_93
private theorem h93_94 : Mixed 23558 23561 := g23557
private theorem h94_95 : Mixed 23561 23562 := r23561
private theorem h95_96 : Mixed 23562 23563 := g23561
private theorem h94_96 : Mixed 23561 23563 := mixed_join (b:=23562) h94_95 h95_96
private theorem h93_96 : Mixed 23558 23563 := mixed_join (b:=23561) h93_94 h94_96
private theorem h90_96 : Mixed 23549 23563 := mixed_join (b:=23558) h90_93 h93_96
private theorem h84_96 : Mixed 23531 23563 := mixed_join (b:=23549) h84_90 h90_96
private theorem h72_96 : Mixed 23431 23563 := mixed_join (b:=23531) h72_84 h84_96
private theorem h48_96 : Mixed 23293 23563 := mixed_join (b:=23431) h48_72 h72_96
private theorem h0_96 : Mixed 23053 23563 := mixed_join (b:=23293) h0_48 h48_96
public theorem rows : Mixed 23053 23563 := h0_96
end ButheNumeric.Rect.RectGroup055
