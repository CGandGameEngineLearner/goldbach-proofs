module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup084
private theorem s37337x0_1 : Sum (candidate 37337) 1 192 (-1087) := checked (by decide +kernel)
private theorem s37337x1_2 : Sum (candidate 37337) 193 22 (-139) := checked (by decide +kernel)
private theorem s37337x0_2 : Sum (candidate 37337) 1 214 (-1226) := join (a:=1) (n:=192) (m:=22) (z:=(-1087)) (w:=(-139)) s37337x0_1 s37337x1_2
private theorem p37337x0_1 : Sum (page 37337) 0 32 24627 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37337x1_2 : Sum (page 37337) 32 32 (-19835) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37337x0_2 : Sum (page 37337) 0 64 4792 := join (a:=0) (n:=32) (m:=32) (z:=24627) (w:=(-19835)) p37337x0_1 p37337x1_2
private theorem p37337x2_3 : Sum (page 37337) 64 32 (-25406) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37337x3_4 : Sum (page 37337) 96 26 26763 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37337x2_4 : Sum (page 37337) 64 58 1357 := join (a:=64) (n:=32) (m:=26) (z:=(-25406)) (w:=26763) p37337x2_3 p37337x3_4
private theorem p37337x0_4 : Sum (page 37337) 0 122 6149 := join (a:=0) (n:=64) (m:=58) (z:=4792) (w:=1357) p37337x0_2 p37337x2_4
private theorem r37337 : Mixed 37337 37338 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1226)) (t:=6149) (by decide +kernel) s37337x0_2 p37337x0_4 (by decide +kernel))
private theorem g37337 : Mixed 37338 37339 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s37339x0_1 : Sum (candidate 37339) 1 192 (-1085) := checked (by decide +kernel)
private theorem s37339x1_2 : Sum (candidate 37339) 193 22 (-137) := checked (by decide +kernel)
private theorem s37339x0_2 : Sum (candidate 37339) 1 214 (-1222) := join (a:=1) (n:=192) (m:=22) (z:=(-1085)) (w:=(-137)) s37339x0_1 s37339x1_2
private theorem p37339x0_1 : Sum (page 37339) 0 32 24628 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37339x1_2 : Sum (page 37339) 32 32 (-19841) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37339x0_2 : Sum (page 37339) 0 64 4787 := join (a:=0) (n:=32) (m:=32) (z:=24628) (w:=(-19841)) p37339x0_1 p37339x1_2
private theorem p37339x2_3 : Sum (page 37339) 64 32 (-25395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37339x3_4 : Sum (page 37339) 96 26 26753 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37339x2_4 : Sum (page 37339) 64 58 1358 := join (a:=64) (n:=32) (m:=26) (z:=(-25395)) (w:=26753) p37339x2_3 p37339x3_4
private theorem p37339x0_4 : Sum (page 37339) 0 122 6145 := join (a:=0) (n:=64) (m:=58) (z:=4787) (w:=1358) p37339x0_2 p37339x2_4
private theorem r37339 : Mixed 37339 37340 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1222)) (t:=6145) (by decide +kernel) s37339x0_2 p37339x0_4 (by decide +kernel))
private theorem g37339 : Mixed 37340 37357 := from_sparse (skip_interval (n:=17) (w:=0x4028080608148082204018080a2035808a204) (by decide +kernel))
private theorem s37357x0_1 : Sum (candidate 37357) 1 192 (-1030) := checked (by decide +kernel)
private theorem s37357x1_2 : Sum (candidate 37357) 193 22 (-173) := checked (by decide +kernel)
private theorem s37357x0_2 : Sum (candidate 37357) 1 214 (-1203) := join (a:=1) (n:=192) (m:=22) (z:=(-1030)) (w:=(-173)) s37357x0_1 s37357x1_2
private theorem p37357x0_1 : Sum (page 37357) 0 32 24679 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37357x1_2 : Sum (page 37357) 32 32 (-19921) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37357x0_2 : Sum (page 37357) 0 64 4758 := join (a:=0) (n:=32) (m:=32) (z:=24679) (w:=(-19921)) p37357x0_1 p37357x1_2
private theorem p37357x2_3 : Sum (page 37357) 64 32 (-25354) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37357x3_4 : Sum (page 37357) 96 26 26722 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37357x2_4 : Sum (page 37357) 64 58 1368 := join (a:=64) (n:=32) (m:=26) (z:=(-25354)) (w:=26722) p37357x2_3 p37357x3_4
private theorem p37357x0_4 : Sum (page 37357) 0 122 6126 := join (a:=0) (n:=64) (m:=58) (z:=4758) (w:=1368) p37357x0_2 p37357x2_4
private theorem r37357 : Mixed 37357 37358 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1203)) (t:=6126) (by decide +kernel) s37357x0_2 p37357x0_4 (by decide +kernel))
private theorem g37357 : Mixed 37358 37361 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s37361x0_1 : Sum (candidate 37361) 1 192 (-1004) := checked (by decide +kernel)
private theorem s37361x1_2 : Sum (candidate 37361) 193 22 (-183) := checked (by decide +kernel)
private theorem s37361x0_2 : Sum (candidate 37361) 1 214 (-1187) := join (a:=1) (n:=192) (m:=22) (z:=(-1004)) (w:=(-183)) s37361x0_1 s37361x1_2
private theorem p37361x0_1 : Sum (page 37361) 0 32 24623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37361x1_2 : Sum (page 37361) 32 32 (-19881) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37361x0_2 : Sum (page 37361) 0 64 4742 := join (a:=0) (n:=32) (m:=32) (z:=24623) (w:=(-19881)) p37361x0_1 p37361x1_2
private theorem p37361x2_3 : Sum (page 37361) 64 32 (-25355) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37361x3_4 : Sum (page 37361) 96 26 26723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37361x2_4 : Sum (page 37361) 64 58 1368 := join (a:=64) (n:=32) (m:=26) (z:=(-25355)) (w:=26723) p37361x2_3 p37361x3_4
private theorem p37361x0_4 : Sum (page 37361) 0 122 6110 := join (a:=0) (n:=64) (m:=58) (z:=4742) (w:=1368) p37361x0_2 p37361x2_4
private theorem r37361 : Mixed 37361 37362 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1187)) (t:=6110) (by decide +kernel) s37361x0_2 p37361x0_4 (by decide +kernel))
private theorem g37361 : Mixed 37362 37363 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s37363x0_1 : Sum (candidate 37363) 1 192 (-1005) := checked (by decide +kernel)
private theorem s37363x1_2 : Sum (candidate 37363) 193 22 (-179) := checked (by decide +kernel)
private theorem s37363x0_2 : Sum (candidate 37363) 1 214 (-1184) := join (a:=1) (n:=192) (m:=22) (z:=(-1005)) (w:=(-179)) s37363x0_1 s37363x1_2
private theorem p37363x0_1 : Sum (page 37363) 0 32 24642 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37363x1_2 : Sum (page 37363) 32 32 (-19898) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37363x0_2 : Sum (page 37363) 0 64 4744 := join (a:=0) (n:=32) (m:=32) (z:=24642) (w:=(-19898)) p37363x0_1 p37363x1_2
private theorem p37363x2_3 : Sum (page 37363) 64 32 (-25340) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37363x3_4 : Sum (page 37363) 96 26 26703 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37363x2_4 : Sum (page 37363) 64 58 1363 := join (a:=64) (n:=32) (m:=26) (z:=(-25340)) (w:=26703) p37363x2_3 p37363x3_4
private theorem p37363x0_4 : Sum (page 37363) 0 122 6107 := join (a:=0) (n:=64) (m:=58) (z:=4744) (w:=1363) p37363x0_2 p37363x2_4
private theorem r37363 : Mixed 37363 37364 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1184)) (t:=6107) (by decide +kernel) s37363x0_2 p37363x0_4 (by decide +kernel))
private theorem g37363 : Mixed 37364 37369 := from_sparse (skip_interval (n:=5) (w:=0x8058080604) (by decide +kernel))
private theorem s37369x0_1 : Sum (candidate 37369) 1 192 (-995) := checked (by decide +kernel)
private theorem s37369x1_2 : Sum (candidate 37369) 193 22 (-171) := checked (by decide +kernel)
private theorem s37369x0_2 : Sum (candidate 37369) 1 214 (-1166) := join (a:=1) (n:=192) (m:=22) (z:=(-995)) (w:=(-171)) s37369x0_1 s37369x1_2
private theorem p37369x0_1 : Sum (page 37369) 0 32 24605 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37369x1_2 : Sum (page 37369) 32 32 (-19885) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37369x0_2 : Sum (page 37369) 0 64 4720 := join (a:=0) (n:=32) (m:=32) (z:=24605) (w:=(-19885)) p37369x0_1 p37369x1_2
private theorem p37369x2_3 : Sum (page 37369) 64 32 (-25340) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37369x3_4 : Sum (page 37369) 96 26 26709 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37369x2_4 : Sum (page 37369) 64 58 1369 := join (a:=64) (n:=32) (m:=26) (z:=(-25340)) (w:=26709) p37369x2_3 p37369x3_4
private theorem p37369x0_4 : Sum (page 37369) 0 122 6089 := join (a:=0) (n:=64) (m:=58) (z:=4720) (w:=1369) p37369x0_2 p37369x2_4
private theorem r37369 : Mixed 37369 37370 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1166)) (t:=6089) (by decide +kernel) s37369x0_2 p37369x0_4 (by decide +kernel))
private theorem g37369 : Mixed 37370 37379 := from_sparse (skip_interval (n:=9) (w:=0x204924fa02038100602) (by decide +kernel))
private theorem s37379x0_1 : Sum (candidate 37379) 1 192 (-1041) := checked (by decide +kernel)
private theorem s37379x1_2 : Sum (candidate 37379) 193 22 (-155) := checked (by decide +kernel)
private theorem s37379x0_2 : Sum (candidate 37379) 1 214 (-1196) := join (a:=1) (n:=192) (m:=22) (z:=(-1041)) (w:=(-155)) s37379x0_1 s37379x1_2
private theorem p37379x0_1 : Sum (page 37379) 0 32 24630 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37379x1_2 : Sum (page 37379) 32 32 (-19771) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37379x0_2 : Sum (page 37379) 0 64 4859 := join (a:=0) (n:=32) (m:=32) (z:=24630) (w:=(-19771)) p37379x0_1 p37379x1_2
private theorem p37379x2_3 : Sum (page 37379) 64 32 (-25411) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37379x3_4 : Sum (page 37379) 96 26 26671 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37379x2_4 : Sum (page 37379) 64 58 1260 := join (a:=64) (n:=32) (m:=26) (z:=(-25411)) (w:=26671) p37379x2_3 p37379x3_4
private theorem p37379x0_4 : Sum (page 37379) 0 122 6119 := join (a:=0) (n:=64) (m:=58) (z:=4859) (w:=1260) p37379x0_2 p37379x2_4
private theorem r37379 : Mixed 37379 37380 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1196)) (t:=6119) (by decide +kernel) s37379x0_2 p37379x0_4 (by decide +kernel))
private theorem g37379 : Mixed 37380 37397 := from_sparse (skip_interval (n:=17) (w:=0x40d8087a10458080604368080a08018083a04) (by decide +kernel))
private theorem s37397x0_1 : Sum (candidate 37397) 1 192 (-1083) := checked (by decide +kernel)
private theorem s37397x1_2 : Sum (candidate 37397) 193 22 (-166) := checked (by decide +kernel)
private theorem s37397x0_2 : Sum (candidate 37397) 1 214 (-1249) := join (a:=1) (n:=192) (m:=22) (z:=(-1083)) (w:=(-166)) s37397x0_1 s37397x1_2
private theorem p37397x0_1 : Sum (page 37397) 0 32 24655 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37397x1_2 : Sum (page 37397) 32 32 (-19796) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37397x0_2 : Sum (page 37397) 0 64 4859 := join (a:=0) (n:=32) (m:=32) (z:=24655) (w:=(-19796)) p37397x0_1 p37397x1_2
private theorem p37397x2_3 : Sum (page 37397) 64 32 (-25348) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37397x3_4 : Sum (page 37397) 96 26 26661 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37397x2_4 : Sum (page 37397) 64 58 1313 := join (a:=64) (n:=32) (m:=26) (z:=(-25348)) (w:=26661) p37397x2_3 p37397x3_4
private theorem p37397x0_4 : Sum (page 37397) 0 122 6172 := join (a:=0) (n:=64) (m:=58) (z:=4859) (w:=1313) p37397x0_2 p37397x2_4
private theorem r37397 : Mixed 37397 37398 := rect_one (certify (K:=214) (blocks:=122) (s:=(-1249)) (t:=6172) (by decide +kernel) s37397x0_2 p37397x0_4 (by decide +kernel))
private theorem g37397 : Mixed 37398 37409 := from_sparse (skip_interval (n:=11) (w:=0x80060202810e202018212a02) (by decide +kernel))
private theorem s37409x0_1 : Sum (candidate 37409) 1 192 (-1116) := checked (by decide +kernel)
private theorem s37409x1_2 : Sum (candidate 37409) 193 21 (-125) := checked (by decide +kernel)
private theorem s37409x0_2 : Sum (candidate 37409) 1 213 (-1241) := join (a:=1) (n:=192) (m:=21) (z:=(-1116)) (w:=(-125)) s37409x0_1 s37409x1_2
private theorem p37409x0_1 : Sum (page 37409) 0 32 24594 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37409x1_2 : Sum (page 37409) 32 32 (-19900) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37409x0_2 : Sum (page 37409) 0 64 4694 := join (a:=0) (n:=32) (m:=32) (z:=24594) (w:=(-19900)) p37409x0_1 p37409x1_2
private theorem p37409x2_3 : Sum (page 37409) 64 32 (-25240) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37409x3_4 : Sum (page 37409) 96 26 26687 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37409x2_4 : Sum (page 37409) 64 58 1447 := join (a:=64) (n:=32) (m:=26) (z:=(-25240)) (w:=26687) p37409x2_3 p37409x3_4
private theorem p37409x0_4 : Sum (page 37409) 0 122 6141 := join (a:=0) (n:=64) (m:=58) (z:=4694) (w:=1447) p37409x0_2 p37409x2_4
private theorem r37409 : Mixed 37409 37410 := rect_one (certify (K:=213) (blocks:=122) (s:=(-1241)) (t:=6141) (by decide +kernel) s37409x0_2 p37409x0_4 (by decide +kernel))
private theorem g37409 : Mixed 37410 37423 := from_sparse (skip_interval (n:=13) (w:=0x20b8100602088200a02048101602) (by decide +kernel))
private theorem s37423x0_1 : Sum (candidate 37423) 1 192 (-1202) := checked (by decide +kernel)
private theorem s37423x1_2 : Sum (candidate 37423) 193 21 (-112) := checked (by decide +kernel)
private theorem s37423x0_2 : Sum (candidate 37423) 1 213 (-1314) := join (a:=1) (n:=192) (m:=21) (z:=(-1202)) (w:=(-112)) s37423x0_1 s37423x1_2
private theorem p37423x0_1 : Sum (page 37423) 0 32 24636 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37423x1_2 : Sum (page 37423) 32 32 (-19874) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37423x0_2 : Sum (page 37423) 0 64 4762 := join (a:=0) (n:=32) (m:=32) (z:=24636) (w:=(-19874)) p37423x0_1 p37423x1_2
private theorem p37423x2_3 : Sum (page 37423) 64 32 (-25274) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37423x3_4 : Sum (page 37423) 96 26 26726 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37423x2_4 : Sum (page 37423) 64 58 1452 := join (a:=64) (n:=32) (m:=26) (z:=(-25274)) (w:=26726) p37423x2_3 p37423x3_4
private theorem p37423x0_4 : Sum (page 37423) 0 122 6214 := join (a:=0) (n:=64) (m:=58) (z:=4762) (w:=1452) p37423x0_2 p37423x2_4
private theorem r37423 : Mixed 37423 37424 := rect_one (certify (K:=213) (blocks:=122) (s:=(-1314)) (t:=6214) (by decide +kernel) s37423x0_2 p37423x0_4 (by decide +kernel))
private theorem g37423 : Mixed 37424 37441 := from_sparse (skip_interval (n:=17) (w:=0x400e8080604028081608048080e04068080610) (by decide +kernel))
private theorem s37441x0_1 : Sum (candidate 37441) 1 192 (-1141) := checked (by decide +kernel)
private theorem s37441x1_2 : Sum (candidate 37441) 193 21 (-61) := checked (by decide +kernel)
private theorem s37441x0_2 : Sum (candidate 37441) 1 213 (-1202) := join (a:=1) (n:=192) (m:=21) (z:=(-1141)) (w:=(-61)) s37441x0_1 s37441x1_2
private theorem p37441x0_1 : Sum (page 37441) 0 32 24585 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37441x1_2 : Sum (page 37441) 32 32 (-19843) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37441x0_2 : Sum (page 37441) 0 64 4742 := join (a:=0) (n:=32) (m:=32) (z:=24585) (w:=(-19843)) p37441x0_1 p37441x1_2
private theorem p37441x2_3 : Sum (page 37441) 64 32 (-25292) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37441x3_4 : Sum (page 37441) 96 26 26652 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37441x2_4 : Sum (page 37441) 64 58 1360 := join (a:=64) (n:=32) (m:=26) (z:=(-25292)) (w:=26652) p37441x2_3 p37441x3_4
private theorem p37441x0_4 : Sum (page 37441) 0 122 6102 := join (a:=0) (n:=64) (m:=58) (z:=4742) (w:=1360) p37441x0_2 p37441x2_4
private theorem r37441 : Mixed 37441 37442 := rect_one (certify (K:=213) (blocks:=122) (s:=(-1202)) (t:=6102) (by decide +kernel) s37441x0_2 p37441x0_4 (by decide +kernel))
private theorem g37441 : Mixed 37442 37447 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s37447x0_1 : Sum (candidate 37447) 1 192 (-1157) := checked (by decide +kernel)
private theorem s37447x1_2 : Sum (candidate 37447) 193 21 (-47) := checked (by decide +kernel)
private theorem s37447x0_2 : Sum (candidate 37447) 1 213 (-1204) := join (a:=1) (n:=192) (m:=21) (z:=(-1157)) (w:=(-47)) s37447x0_1 s37447x1_2
private theorem p37447x0_1 : Sum (page 37447) 0 32 24567 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37447x1_2 : Sum (page 37447) 32 32 (-19806) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37447x0_2 : Sum (page 37447) 0 64 4761 := join (a:=0) (n:=32) (m:=32) (z:=24567) (w:=(-19806)) p37447x0_1 p37447x1_2
private theorem p37447x2_3 : Sum (page 37447) 64 32 (-25294) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37447x3_4 : Sum (page 37447) 96 26 26637 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37447x2_4 : Sum (page 37447) 64 58 1343 := join (a:=64) (n:=32) (m:=26) (z:=(-25294)) (w:=26637) p37447x2_3 p37447x3_4
private theorem p37447x0_4 : Sum (page 37447) 0 122 6104 := join (a:=0) (n:=64) (m:=58) (z:=4761) (w:=1343) p37447x0_2 p37447x2_4
private theorem r37447 : Mixed 37447 37448 := rect_one (certify (K:=213) (blocks:=122) (s:=(-1204)) (t:=6104) (by decide +kernel) s37447x0_2 p37447x0_4 (by decide +kernel))
private theorem g37447 : Mixed 37448 37463 := from_sparse (skip_interval (n:=15) (w:=0x80604178080e10018081a04088083608) (by decide +kernel))
private theorem s37463x0_1 : Sum (candidate 37463) 1 192 (-1161) := checked (by decide +kernel)
private theorem s37463x1_2 : Sum (candidate 37463) 193 21 (-68) := checked (by decide +kernel)
private theorem s37463x0_2 : Sum (candidate 37463) 1 213 (-1229) := join (a:=1) (n:=192) (m:=21) (z:=(-1161)) (w:=(-68)) s37463x0_1 s37463x1_2
private theorem p37463x0_1 : Sum (page 37463) 0 32 24562 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37463x1_2 : Sum (page 37463) 32 32 (-19823) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37463x0_2 : Sum (page 37463) 0 64 4739 := join (a:=0) (n:=32) (m:=32) (z:=24562) (w:=(-19823)) p37463x0_1 p37463x1_2
private theorem p37463x2_3 : Sum (page 37463) 64 32 (-25286) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37463x3_4 : Sum (page 37463) 96 26 26676 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37463x2_4 : Sum (page 37463) 64 58 1390 := join (a:=64) (n:=32) (m:=26) (z:=(-25286)) (w:=26676) p37463x2_3 p37463x3_4
private theorem p37463x0_4 : Sum (page 37463) 0 122 6129 := join (a:=0) (n:=64) (m:=58) (z:=4739) (w:=1390) p37463x0_2 p37463x2_4
private theorem r37463 : Mixed 37463 37464 := rect_one (certify (K:=213) (blocks:=122) (s:=(-1229)) (t:=6129) (by decide +kernel) s37463x0_2 p37463x0_4 (by decide +kernel))
private theorem g37463 : Mixed 37464 37483 := from_sparse (skip_interval (n:=19) (w:=0x84a080180816040c808062003808b204048080a08) (by decide +kernel))
private theorem s37483x0_1 : Sum (candidate 37483) 1 192 (-1206) := checked (by decide +kernel)
private theorem s37483x1_2 : Sum (candidate 37483) 193 21 (-75) := checked (by decide +kernel)
private theorem s37483x0_2 : Sum (candidate 37483) 1 213 (-1281) := join (a:=1) (n:=192) (m:=21) (z:=(-1206)) (w:=(-75)) s37483x0_1 s37483x1_2
private theorem p37483x0_1 : Sum (page 37483) 0 32 24567 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37483x1_2 : Sum (page 37483) 32 32 (-19758) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37483x0_2 : Sum (page 37483) 0 64 4809 := join (a:=0) (n:=32) (m:=32) (z:=24567) (w:=(-19758)) p37483x0_1 p37483x1_2
private theorem p37483x2_3 : Sum (page 37483) 64 32 (-25292) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37483x3_4 : Sum (page 37483) 96 26 26664 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37483x2_4 : Sum (page 37483) 64 58 1372 := join (a:=64) (n:=32) (m:=26) (z:=(-25292)) (w:=26664) p37483x2_3 p37483x3_4
private theorem p37483x0_4 : Sum (page 37483) 0 122 6181 := join (a:=0) (n:=64) (m:=58) (z:=4809) (w:=1372) p37483x0_2 p37483x2_4
private theorem r37483 : Mixed 37483 37484 := rect_one (certify (K:=213) (blocks:=122) (s:=(-1281)) (t:=6181) (by decide +kernel) s37483x0_2 p37483x0_4 (by decide +kernel))
private theorem g37483 : Mixed 37484 37489 := from_sparse (skip_interval (n:=5) (w:=0x10098081204) (by decide +kernel))
private theorem s37489x0_1 : Sum (candidate 37489) 1 192 (-1152) := checked (by decide +kernel)
private theorem s37489x1_2 : Sum (candidate 37489) 193 21 (-71) := checked (by decide +kernel)
private theorem s37489x0_2 : Sum (candidate 37489) 1 213 (-1223) := join (a:=1) (n:=192) (m:=21) (z:=(-1152)) (w:=(-71)) s37489x0_1 s37489x1_2
private theorem p37489x0_1 : Sum (page 37489) 0 32 24537 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37489x1_2 : Sum (page 37489) 32 32 (-19811) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37489x0_2 : Sum (page 37489) 0 64 4726 := join (a:=0) (n:=32) (m:=32) (z:=24537) (w:=(-19811)) p37489x0_1 p37489x1_2
private theorem p37489x2_3 : Sum (page 37489) 64 32 (-25263) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37489x3_4 : Sum (page 37489) 96 26 26660 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37489x2_4 : Sum (page 37489) 64 58 1397 := join (a:=64) (n:=32) (m:=26) (z:=(-25263)) (w:=26660) p37489x2_3 p37489x3_4
private theorem p37489x0_4 : Sum (page 37489) 0 122 6123 := join (a:=0) (n:=64) (m:=58) (z:=4726) (w:=1397) p37489x0_2 p37489x2_4
private theorem r37489 : Mixed 37489 37490 := rect_one (certify (K:=213) (blocks:=122) (s:=(-1223)) (t:=6123) (by decide +kernel) s37489x0_2 p37489x0_4 (by decide +kernel))
private theorem g37489 : Mixed 37490 37493 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s37493x0_1 : Sum (candidate 37493) 1 192 (-1164) := checked (by decide +kernel)
private theorem s37493x1_2 : Sum (candidate 37493) 193 21 (-69) := checked (by decide +kernel)
private theorem s37493x0_2 : Sum (candidate 37493) 1 213 (-1233) := join (a:=1) (n:=192) (m:=21) (z:=(-1164)) (w:=(-69)) s37493x0_1 s37493x1_2
private theorem p37493x0_1 : Sum (page 37493) 0 32 24555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37493x1_2 : Sum (page 37493) 32 32 (-19806) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37493x0_2 : Sum (page 37493) 0 64 4749 := join (a:=0) (n:=32) (m:=32) (z:=24555) (w:=(-19806)) p37493x0_1 p37493x1_2
private theorem p37493x2_3 : Sum (page 37493) 64 32 (-25280) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37493x3_4 : Sum (page 37493) 96 26 26664 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37493x2_4 : Sum (page 37493) 64 58 1384 := join (a:=64) (n:=32) (m:=26) (z:=(-25280)) (w:=26664) p37493x2_3 p37493x3_4
private theorem p37493x0_4 : Sum (page 37493) 0 122 6133 := join (a:=0) (n:=64) (m:=58) (z:=4749) (w:=1384) p37493x0_2 p37493x2_4
private theorem r37493 : Mixed 37493 37494 := rect_one (certify (K:=213) (blocks:=122) (s:=(-1233)) (t:=6133) (by decide +kernel) s37493x0_2 p37493x0_4 (by decide +kernel))
private theorem g37493 : Mixed 37494 37501 := from_sparse (skip_interval (n:=7) (w:=0x100e02018200a02) (by decide +kernel))
private theorem s37501x0_1 : Sum (candidate 37501) 1 192 (-1198) := checked (by decide +kernel)
private theorem s37501x1_2 : Sum (candidate 37501) 193 21 (-53) := checked (by decide +kernel)
private theorem s37501x0_2 : Sum (candidate 37501) 1 213 (-1251) := join (a:=1) (n:=192) (m:=21) (z:=(-1198)) (w:=(-53)) s37501x0_1 s37501x1_2
private theorem p37501x0_1 : Sum (page 37501) 0 32 24547 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37501x1_2 : Sum (page 37501) 32 32 (-19803) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37501x0_2 : Sum (page 37501) 0 64 4744 := join (a:=0) (n:=32) (m:=32) (z:=24547) (w:=(-19803)) p37501x0_1 p37501x1_2
private theorem p37501x2_3 : Sum (page 37501) 64 32 (-25235) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37501x3_4 : Sum (page 37501) 96 26 26642 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37501x2_4 : Sum (page 37501) 64 58 1407 := join (a:=64) (n:=32) (m:=26) (z:=(-25235)) (w:=26642) p37501x2_3 p37501x3_4
private theorem p37501x0_4 : Sum (page 37501) 0 122 6151 := join (a:=0) (n:=64) (m:=58) (z:=4744) (w:=1407) p37501x0_2 p37501x2_4
private theorem r37501 : Mixed 37501 37502 := rect_one (certify (K:=213) (blocks:=122) (s:=(-1251)) (t:=6151) (by decide +kernel) s37501x0_2 p37501x0_4 (by decide +kernel))
private theorem g37501 : Mixed 37502 37507 := from_sparse (skip_interval (n:=5) (w:=0x202a00a202) (by decide +kernel))
private theorem s37507x0_1 : Sum (candidate 37507) 1 192 (-1184) := checked (by decide +kernel)
private theorem s37507x1_2 : Sum (candidate 37507) 193 21 (-35) := checked (by decide +kernel)
private theorem s37507x0_2 : Sum (candidate 37507) 1 213 (-1219) := join (a:=1) (n:=192) (m:=21) (z:=(-1184)) (w:=(-35)) s37507x0_1 s37507x1_2
private theorem p37507x0_1 : Sum (page 37507) 0 32 24503 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37507x1_2 : Sum (page 37507) 32 32 (-19821) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37507x0_2 : Sum (page 37507) 0 64 4682 := join (a:=0) (n:=32) (m:=32) (z:=24503) (w:=(-19821)) p37507x0_1 p37507x1_2
private theorem p37507x2_3 : Sum (page 37507) 64 32 (-25210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37507x3_4 : Sum (page 37507) 96 26 26647 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37507x2_4 : Sum (page 37507) 64 58 1437 := join (a:=64) (n:=32) (m:=26) (z:=(-25210)) (w:=26647) p37507x2_3 p37507x3_4
private theorem p37507x0_4 : Sum (page 37507) 0 122 6119 := join (a:=0) (n:=64) (m:=58) (z:=4682) (w:=1437) p37507x0_2 p37507x2_4
private theorem r37507 : Mixed 37507 37508 := rect_one (certify (K:=213) (blocks:=122) (s:=(-1219)) (t:=6119) (by decide +kernel) s37507x0_2 p37507x0_4 (by decide +kernel))
private theorem g37507 : Mixed 37508 37511 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s37511x0_1 : Sum (candidate 37511) 1 192 (-1223) := checked (by decide +kernel)
private theorem s37511x1_2 : Sum (candidate 37511) 193 21 (-35) := checked (by decide +kernel)
private theorem s37511x0_2 : Sum (candidate 37511) 1 213 (-1258) := join (a:=1) (n:=192) (m:=21) (z:=(-1223)) (w:=(-35)) s37511x0_1 s37511x1_2
private theorem p37511x0_1 : Sum (page 37511) 0 32 24568 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37511x1_2 : Sum (page 37511) 32 32 (-19822) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37511x0_2 : Sum (page 37511) 0 64 4746 := join (a:=0) (n:=32) (m:=32) (z:=24568) (w:=(-19822)) p37511x0_1 p37511x1_2
private theorem p37511x2_3 : Sum (page 37511) 64 32 (-25225) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37511x3_4 : Sum (page 37511) 96 26 26637 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37511x2_4 : Sum (page 37511) 64 58 1412 := join (a:=64) (n:=32) (m:=26) (z:=(-25225)) (w:=26637) p37511x2_3 p37511x3_4
private theorem p37511x0_4 : Sum (page 37511) 0 122 6158 := join (a:=0) (n:=64) (m:=58) (z:=4746) (w:=1412) p37511x0_2 p37511x2_4
private theorem r37511 : Mixed 37511 37512 := rect_one (certify (K:=213) (blocks:=122) (s:=(-1258)) (t:=6158) (by decide +kernel) s37511x0_2 p37511x0_4 (by decide +kernel))
private theorem g37511 : Mixed 37512 37517 := from_sparse (skip_interval (n:=5) (w:=0x4018080e08) (by decide +kernel))
private theorem s37517x0_1 : Sum (candidate 37517) 1 192 (-1225) := checked (by decide +kernel)
private theorem s37517x1_2 : Sum (candidate 37517) 193 23 8 := checked (by decide +kernel)
private theorem s37517x0_2 : Sum (candidate 37517) 1 215 (-1217) := join (a:=1) (n:=192) (m:=23) (z:=(-1225)) (w:=8) s37517x0_1 s37517x1_2
private theorem p37517x0_1 : Sum (page 37517) 0 32 24564 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37517x1_2 : Sum (page 37517) 32 32 (-19788) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37517x0_2 : Sum (page 37517) 0 64 4776 := join (a:=0) (n:=32) (m:=32) (z:=24564) (w:=(-19788)) p37517x0_1 p37517x1_2
private theorem p37517x2_3 : Sum (page 37517) 64 32 (-25217) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37517x3_4 : Sum (page 37517) 96 25 27894 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37517x2_4 : Sum (page 37517) 64 57 2677 := join (a:=64) (n:=32) (m:=25) (z:=(-25217)) (w:=27894) p37517x2_3 p37517x3_4
private theorem p37517x0_4 : Sum (page 37517) 0 121 7453 := join (a:=0) (n:=64) (m:=57) (z:=4776) (w:=2677) p37517x0_2 p37517x2_4
private theorem r37517 : Mixed 37517 37518 := rect_one (certify (K:=215) (blocks:=121) (s:=(-1217)) (t:=7453) (by decide +kernel) s37517x0_2 p37517x0_4 (by decide +kernel))
private theorem g37517 : Mixed 37518 37529 := from_sparse (skip_interval (n:=11) (w:=0x2006020c8113a02048402202) (by decide +kernel))
private theorem s37529x0_1 : Sum (candidate 37529) 1 192 (-1178) := checked (by decide +kernel)
private theorem s37529x1_2 : Sum (candidate 37529) 193 23 9 := checked (by decide +kernel)
private theorem s37529x0_2 : Sum (candidate 37529) 1 215 (-1169) := join (a:=1) (n:=192) (m:=23) (z:=(-1178)) (w:=9) s37529x0_1 s37529x1_2
private theorem p37529x0_1 : Sum (page 37529) 0 32 24520 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37529x1_2 : Sum (page 37529) 32 32 (-19732) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37529x0_2 : Sum (page 37529) 0 64 4788 := join (a:=0) (n:=32) (m:=32) (z:=24520) (w:=(-19732)) p37529x0_1 p37529x1_2
private theorem p37529x2_3 : Sum (page 37529) 64 32 (-25265) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37529x3_4 : Sum (page 37529) 96 25 27882 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37529x2_4 : Sum (page 37529) 64 57 2617 := join (a:=64) (n:=32) (m:=25) (z:=(-25265)) (w:=27882) p37529x2_3 p37529x3_4
private theorem p37529x0_4 : Sum (page 37529) 0 121 7405 := join (a:=0) (n:=64) (m:=57) (z:=4788) (w:=2617) p37529x0_2 p37529x2_4
private theorem r37529 : Mixed 37529 37530 := rect_one (certify (K:=215) (blocks:=121) (s:=(-1169)) (t:=7405) (by decide +kernel) s37529x0_2 p37529x0_4 (by decide +kernel))
private theorem g37529 : Mixed 37530 37537 := from_sparse (skip_interval (n:=7) (w:=0x800a02018101a02) (by decide +kernel))
private theorem s37537x0_1 : Sum (candidate 37537) 1 192 (-1050) := checked (by decide +kernel)
private theorem s37537x1_2 : Sum (candidate 37537) 193 23 (-9) := checked (by decide +kernel)
private theorem s37537x0_2 : Sum (candidate 37537) 1 215 (-1059) := join (a:=1) (n:=192) (m:=23) (z:=(-1050)) (w:=(-9)) s37537x0_1 s37537x1_2
private theorem p37537x0_1 : Sum (page 37537) 0 32 24497 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37537x1_2 : Sum (page 37537) 32 32 (-19754) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37537x0_2 : Sum (page 37537) 0 64 4743 := join (a:=0) (n:=32) (m:=32) (z:=24497) (w:=(-19754)) p37537x0_1 p37537x1_2
private theorem p37537x2_3 : Sum (page 37537) 64 32 (-25289) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37537x3_4 : Sum (page 37537) 96 25 27841 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37537x2_4 : Sum (page 37537) 64 57 2552 := join (a:=64) (n:=32) (m:=25) (z:=(-25289)) (w:=27841) p37537x2_3 p37537x3_4
private theorem p37537x0_4 : Sum (page 37537) 0 121 7295 := join (a:=0) (n:=64) (m:=57) (z:=4743) (w:=2552) p37537x0_2 p37537x2_4
private theorem r37537 : Mixed 37537 37538 := rect_one (certify (K:=215) (blocks:=121) (s:=(-1059)) (t:=7295) (by decide +kernel) s37537x0_2 p37537x0_4 (by decide +kernel))
private theorem g37537 : Mixed 37538 37547 := from_sparse (skip_interval (n:=9) (w:=0x2018201602038101202) (by decide +kernel))
private theorem s37547x0_1 : Sum (candidate 37547) 1 192 (-1167) := checked (by decide +kernel)
private theorem s37547x1_2 : Sum (candidate 37547) 193 22 (-59) := checked (by decide +kernel)
private theorem s37547x0_2 : Sum (candidate 37547) 1 214 (-1226) := join (a:=1) (n:=192) (m:=22) (z:=(-1167)) (w:=(-59)) s37547x0_1 s37547x1_2
private theorem p37547x0_1 : Sum (page 37547) 0 32 24528 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37547x1_2 : Sum (page 37547) 32 32 (-19740) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37547x0_2 : Sum (page 37547) 0 64 4788 := join (a:=0) (n:=32) (m:=32) (z:=24528) (w:=(-19740)) p37547x0_1 p37547x1_2
private theorem p37547x2_3 : Sum (page 37547) 64 32 (-25222) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37547x3_4 : Sum (page 37547) 96 25 27867 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37547x2_4 : Sum (page 37547) 64 57 2645 := join (a:=64) (n:=32) (m:=25) (z:=(-25222)) (w:=27867) p37547x2_3 p37547x3_4
private theorem p37547x0_4 : Sum (page 37547) 0 121 7433 := join (a:=0) (n:=64) (m:=57) (z:=4788) (w:=2645) p37547x0_2 p37547x2_4
private theorem r37547 : Mixed 37547 37548 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1226)) (t:=7433) (by decide +kernel) s37547x0_2 p37547x0_4 (by decide +kernel))
private theorem g37547 : Mixed 37548 37549 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s37549x0_1 : Sum (candidate 37549) 1 192 (-1163) := checked (by decide +kernel)
private theorem s37549x1_2 : Sum (candidate 37549) 193 22 (-44) := checked (by decide +kernel)
private theorem s37549x0_2 : Sum (candidate 37549) 1 214 (-1207) := join (a:=1) (n:=192) (m:=22) (z:=(-1163)) (w:=(-44)) s37549x0_1 s37549x1_2
private theorem p37549x0_1 : Sum (page 37549) 0 32 24507 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37549x1_2 : Sum (page 37549) 32 32 (-19752) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37549x0_2 : Sum (page 37549) 0 64 4755 := join (a:=0) (n:=32) (m:=32) (z:=24507) (w:=(-19752)) p37549x0_1 p37549x1_2
private theorem p37549x2_3 : Sum (page 37549) 64 32 (-25216) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37549x3_4 : Sum (page 37549) 96 25 27875 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37549x2_4 : Sum (page 37549) 64 57 2659 := join (a:=64) (n:=32) (m:=25) (z:=(-25216)) (w:=27875) p37549x2_3 p37549x3_4
private theorem p37549x0_4 : Sum (page 37549) 0 121 7414 := join (a:=0) (n:=64) (m:=57) (z:=4755) (w:=2659) p37549x0_2 p37549x2_4
private theorem r37549 : Mixed 37549 37550 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1207)) (t:=7414) (by decide +kernel) s37549x0_2 p37549x0_4 (by decide +kernel))
private theorem g37549 : Mixed 37550 37561 := from_sparse (skip_interval (n:=11) (w:=0x208e020d8100a02088400602) (by decide +kernel))
private theorem s37561x0_1 : Sum (candidate 37561) 1 192 (-1168) := checked (by decide +kernel)
private theorem s37561x1_2 : Sum (candidate 37561) 193 22 (-42) := checked (by decide +kernel)
private theorem s37561x0_2 : Sum (candidate 37561) 1 214 (-1210) := join (a:=1) (n:=192) (m:=22) (z:=(-1168)) (w:=(-42)) s37561x0_1 s37561x1_2
private theorem p37561x0_1 : Sum (page 37561) 0 32 24560 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37561x1_2 : Sum (page 37561) 32 32 (-19806) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37561x0_2 : Sum (page 37561) 0 64 4754 := join (a:=0) (n:=32) (m:=32) (z:=24560) (w:=(-19806)) p37561x0_1 p37561x1_2
private theorem p37561x2_3 : Sum (page 37561) 64 32 (-25224) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37561x3_4 : Sum (page 37561) 96 25 27887 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37561x2_4 : Sum (page 37561) 64 57 2663 := join (a:=64) (n:=32) (m:=25) (z:=(-25224)) (w:=27887) p37561x2_3 p37561x3_4
private theorem p37561x0_4 : Sum (page 37561) 0 121 7417 := join (a:=0) (n:=64) (m:=57) (z:=4754) (w:=2663) p37561x0_2 p37561x2_4
private theorem r37561 : Mixed 37561 37562 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1210)) (t:=7417) (by decide +kernel) s37561x0_2 p37561x0_4 (by decide +kernel))
private theorem g37561 : Mixed 37562 37567 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s37567x0_1 : Sum (candidate 37567) 1 192 (-1202) := checked (by decide +kernel)
private theorem s37567x1_2 : Sum (candidate 37567) 193 22 (-30) := checked (by decide +kernel)
private theorem s37567x0_2 : Sum (candidate 37567) 1 214 (-1232) := join (a:=1) (n:=192) (m:=22) (z:=(-1202)) (w:=(-30)) s37567x0_1 s37567x1_2
private theorem p37567x0_1 : Sum (page 37567) 0 32 24537 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37567x1_2 : Sum (page 37567) 32 32 (-19747) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37567x0_2 : Sum (page 37567) 0 64 4790 := join (a:=0) (n:=32) (m:=32) (z:=24537) (w:=(-19747)) p37567x0_1 p37567x1_2
private theorem p37567x2_3 : Sum (page 37567) 64 32 (-25212) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37567x3_4 : Sum (page 37567) 96 25 27861 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37567x2_4 : Sum (page 37567) 64 57 2649 := join (a:=64) (n:=32) (m:=25) (z:=(-25212)) (w:=27861) p37567x2_3 p37567x3_4
private theorem p37567x0_4 : Sum (page 37567) 0 121 7439 := join (a:=0) (n:=64) (m:=57) (z:=4790) (w:=2649) p37567x0_2 p37567x2_4
private theorem r37567 : Mixed 37567 37568 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1232)) (t:=7439) (by decide +kernel) s37567x0_2 p37567x0_4 (by decide +kernel))
private theorem g37567 : Mixed 37568 37571 := from_sparse (skip_interval (n:=3) (w:=0x80640) (by decide +kernel))
private theorem s37571x0_1 : Sum (candidate 37571) 1 192 (-1161) := checked (by decide +kernel)
private theorem s37571x1_2 : Sum (candidate 37571) 193 22 (-31) := checked (by decide +kernel)
private theorem s37571x0_2 : Sum (candidate 37571) 1 214 (-1192) := join (a:=1) (n:=192) (m:=22) (z:=(-1161)) (w:=(-31)) s37571x0_1 s37571x1_2
private theorem p37571x0_1 : Sum (page 37571) 0 32 24518 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37571x1_2 : Sum (page 37571) 32 32 (-19738) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37571x0_2 : Sum (page 37571) 0 64 4780 := join (a:=0) (n:=32) (m:=32) (z:=24518) (w:=(-19738)) p37571x0_1 p37571x1_2
private theorem p37571x2_3 : Sum (page 37571) 64 32 (-25248) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37571x3_4 : Sum (page 37571) 96 25 27867 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37571x2_4 : Sum (page 37571) 64 57 2619 := join (a:=64) (n:=32) (m:=25) (z:=(-25248)) (w:=27867) p37571x2_3 p37571x3_4
private theorem p37571x0_4 : Sum (page 37571) 0 121 7399 := join (a:=0) (n:=64) (m:=57) (z:=4780) (w:=2619) p37571x0_2 p37571x2_4
private theorem r37571 : Mixed 37571 37572 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1192)) (t:=7399) (by decide +kernel) s37571x0_2 p37571x0_4 (by decide +kernel))
private theorem g37571 : Mixed 37572 37573 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s37573x0_1 : Sum (candidate 37573) 1 192 (-1178) := checked (by decide +kernel)
private theorem s37573x1_2 : Sum (candidate 37573) 193 22 (-34) := checked (by decide +kernel)
private theorem s37573x0_2 : Sum (candidate 37573) 1 214 (-1212) := join (a:=1) (n:=192) (m:=22) (z:=(-1178)) (w:=(-34)) s37573x0_1 s37573x1_2
private theorem p37573x0_1 : Sum (page 37573) 0 32 24495 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37573x1_2 : Sum (page 37573) 32 32 (-19727) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37573x0_2 : Sum (page 37573) 0 64 4768 := join (a:=0) (n:=32) (m:=32) (z:=24495) (w:=(-19727)) p37573x0_1 p37573x1_2
private theorem p37573x2_3 : Sum (page 37573) 64 32 (-25209) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37573x3_4 : Sum (page 37573) 96 25 27860 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37573x2_4 : Sum (page 37573) 64 57 2651 := join (a:=64) (n:=32) (m:=25) (z:=(-25209)) (w:=27860) p37573x2_3 p37573x3_4
private theorem p37573x0_4 : Sum (page 37573) 0 121 7419 := join (a:=0) (n:=64) (m:=57) (z:=4768) (w:=2651) p37573x0_2 p37573x2_4
private theorem r37573 : Mixed 37573 37574 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1212)) (t:=7419) (by decide +kernel) s37573x0_2 p37573x0_4 (by decide +kernel))
private theorem g37573 : Mixed 37574 37579 := from_sparse (skip_interval (n:=5) (w:=0x21a8201202) (by decide +kernel))
private theorem s37579x0_1 : Sum (candidate 37579) 1 192 (-1146) := checked (by decide +kernel)
private theorem s37579x1_2 : Sum (candidate 37579) 193 22 (-41) := checked (by decide +kernel)
private theorem s37579x0_2 : Sum (candidate 37579) 1 214 (-1187) := join (a:=1) (n:=192) (m:=22) (z:=(-1146)) (w:=(-41)) s37579x0_1 s37579x1_2
private theorem p37579x0_1 : Sum (page 37579) 0 32 24433 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37579x1_2 : Sum (page 37579) 32 32 (-19725) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37579x0_2 : Sum (page 37579) 0 64 4708 := join (a:=0) (n:=32) (m:=32) (z:=24433) (w:=(-19725)) p37579x0_1 p37579x1_2
private theorem p37579x2_3 : Sum (page 37579) 64 32 (-25179) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37579x3_4 : Sum (page 37579) 96 25 27865 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37579x2_4 : Sum (page 37579) 64 57 2686 := join (a:=64) (n:=32) (m:=25) (z:=(-25179)) (w:=27865) p37579x2_3 p37579x3_4
private theorem p37579x0_4 : Sum (page 37579) 0 121 7394 := join (a:=0) (n:=64) (m:=57) (z:=4708) (w:=2686) p37579x0_2 p37579x2_4
private theorem r37579 : Mixed 37579 37580 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1187)) (t:=7394) (by decide +kernel) s37579x0_2 p37579x0_4 (by decide +kernel))
private theorem g37579 : Mixed 37580 37589 := from_sparse (skip_interval (n:=9) (w:=0x4018080a10188080604) (by decide +kernel))
private theorem s37589x0_1 : Sum (candidate 37589) 1 192 (-1207) := checked (by decide +kernel)
private theorem s37589x1_2 : Sum (candidate 37589) 193 22 (-11) := checked (by decide +kernel)
private theorem s37589x0_2 : Sum (candidate 37589) 1 214 (-1218) := join (a:=1) (n:=192) (m:=22) (z:=(-1207)) (w:=(-11)) s37589x0_1 s37589x1_2
private theorem p37589x0_1 : Sum (page 37589) 0 32 24495 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37589x1_2 : Sum (page 37589) 32 32 (-19778) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37589x0_2 : Sum (page 37589) 0 64 4717 := join (a:=0) (n:=32) (m:=32) (z:=24495) (w:=(-19778)) p37589x0_1 p37589x1_2
private theorem p37589x2_3 : Sum (page 37589) 64 32 (-25145) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37589x3_4 : Sum (page 37589) 96 25 27853 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37589x2_4 : Sum (page 37589) 64 57 2708 := join (a:=64) (n:=32) (m:=25) (z:=(-25145)) (w:=27853) p37589x2_3 p37589x3_4
private theorem p37589x0_4 : Sum (page 37589) 0 121 7425 := join (a:=0) (n:=64) (m:=57) (z:=4717) (w:=2708) p37589x0_2 p37589x2_4
private theorem r37589 : Mixed 37589 37590 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1218)) (t:=7425) (by decide +kernel) s37589x0_2 p37589x0_4 (by decide +kernel))
private theorem g37589 : Mixed 37590 37591 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s37591x0_1 : Sum (candidate 37591) 1 192 (-1201) := checked (by decide +kernel)
private theorem s37591x1_2 : Sum (candidate 37591) 193 22 (-3) := checked (by decide +kernel)
private theorem s37591x0_2 : Sum (candidate 37591) 1 214 (-1204) := join (a:=1) (n:=192) (m:=22) (z:=(-1201)) (w:=(-3)) s37591x0_1 s37591x1_2
private theorem p37591x0_1 : Sum (page 37591) 0 32 24496 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37591x1_2 : Sum (page 37591) 32 32 (-19789) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37591x0_2 : Sum (page 37591) 0 64 4707 := join (a:=0) (n:=32) (m:=32) (z:=24496) (w:=(-19789)) p37591x0_1 p37591x1_2
private theorem p37591x2_3 : Sum (page 37591) 64 32 (-25141) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37591x3_4 : Sum (page 37591) 96 25 27845 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37591x2_4 : Sum (page 37591) 64 57 2704 := join (a:=64) (n:=32) (m:=25) (z:=(-25141)) (w:=27845) p37591x2_3 p37591x3_4
private theorem p37591x0_4 : Sum (page 37591) 0 121 7411 := join (a:=0) (n:=64) (m:=57) (z:=4707) (w:=2704) p37591x0_2 p37591x2_4
private theorem r37591 : Mixed 37591 37592 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1204)) (t:=7411) (by decide +kernel) s37591x0_2 p37591x0_4 (by decide +kernel))
private theorem g37591 : Mixed 37592 37607 := from_sparse (skip_interval (n:=15) (w:=0x806040f8082620018080e04028081208) (by decide +kernel))
private theorem s37607x0_1 : Sum (candidate 37607) 1 192 (-1279) := checked (by decide +kernel)
private theorem s37607x1_2 : Sum (candidate 37607) 193 22 35 := checked (by decide +kernel)
private theorem s37607x0_2 : Sum (candidate 37607) 1 214 (-1244) := join (a:=1) (n:=192) (m:=22) (z:=(-1279)) (w:=35) s37607x0_1 s37607x1_2
private theorem p37607x0_1 : Sum (page 37607) 0 32 24522 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37607x1_2 : Sum (page 37607) 32 32 (-19723) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37607x0_2 : Sum (page 37607) 0 64 4799 := join (a:=0) (n:=32) (m:=32) (z:=24522) (w:=(-19723)) p37607x0_1 p37607x1_2
private theorem p37607x2_3 : Sum (page 37607) 64 32 (-25172) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37607x3_4 : Sum (page 37607) 96 25 27824 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37607x2_4 : Sum (page 37607) 64 57 2652 := join (a:=64) (n:=32) (m:=25) (z:=(-25172)) (w:=27824) p37607x2_3 p37607x3_4
private theorem p37607x0_4 : Sum (page 37607) 0 121 7451 := join (a:=0) (n:=64) (m:=57) (z:=4799) (w:=2652) p37607x0_2 p37607x2_4
private theorem r37607 : Mixed 37607 37608 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1244)) (t:=7451) (by decide +kernel) s37607x0_2 p37607x0_4 (by decide +kernel))
private theorem g37607 : Mixed 37608 37619 := from_sparse (skip_interval (n:=11) (w:=0x80610028083a040d8081608) (by decide +kernel))
private theorem s37619x0_1 : Sum (candidate 37619) 1 192 (-1234) := checked (by decide +kernel)
private theorem s37619x1_2 : Sum (candidate 37619) 193 22 74 := checked (by decide +kernel)
private theorem s37619x0_2 : Sum (candidate 37619) 1 214 (-1160) := join (a:=1) (n:=192) (m:=22) (z:=(-1234)) (w:=74) s37619x0_1 s37619x1_2
private theorem p37619x0_1 : Sum (page 37619) 0 32 24427 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37619x1_2 : Sum (page 37619) 32 32 (-19712) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37619x0_2 : Sum (page 37619) 0 64 4715 := join (a:=0) (n:=32) (m:=32) (z:=24427) (w:=(-19712)) p37619x0_1 p37619x1_2
private theorem p37619x2_3 : Sum (page 37619) 64 32 (-25157) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37619x3_4 : Sum (page 37619) 96 25 27809 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37619x2_4 : Sum (page 37619) 64 57 2652 := join (a:=64) (n:=32) (m:=25) (z:=(-25157)) (w:=27809) p37619x2_3 p37619x3_4
private theorem p37619x0_4 : Sum (page 37619) 0 121 7367 := join (a:=0) (n:=64) (m:=57) (z:=4715) (w:=2652) p37619x0_2 p37619x2_4
private theorem r37619 : Mixed 37619 37620 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1160)) (t:=7367) (by decide +kernel) s37619x0_2 p37619x0_4 (by decide +kernel))
private theorem g37619 : Mixed 37620 37633 := from_sparse (skip_interval (n:=13) (w:=0x933c80812045f808fa08018082204) (by decide +kernel))
private theorem s37633x0_1 : Sum (candidate 37633) 1 192 (-1253) := checked (by decide +kernel)
private theorem s37633x1_2 : Sum (candidate 37633) 193 22 72 := checked (by decide +kernel)
private theorem s37633x0_2 : Sum (candidate 37633) 1 214 (-1181) := join (a:=1) (n:=192) (m:=22) (z:=(-1253)) (w:=72) s37633x0_1 s37633x1_2
private theorem p37633x0_1 : Sum (page 37633) 0 32 24468 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37633x1_2 : Sum (page 37633) 32 32 (-19758) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37633x0_2 : Sum (page 37633) 0 64 4710 := join (a:=0) (n:=32) (m:=32) (z:=24468) (w:=(-19758)) p37633x0_1 p37633x1_2
private theorem p37633x2_3 : Sum (page 37633) 64 32 (-25133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37633x3_4 : Sum (page 37633) 96 25 27811 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37633x2_4 : Sum (page 37633) 64 57 2678 := join (a:=64) (n:=32) (m:=25) (z:=(-25133)) (w:=27811) p37633x2_3 p37633x3_4
private theorem p37633x0_4 : Sum (page 37633) 0 121 7388 := join (a:=0) (n:=64) (m:=57) (z:=4710) (w:=2678) p37633x0_2 p37633x2_4
private theorem r37633 : Mixed 37633 37634 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1181)) (t:=7388) (by decide +kernel) s37633x0_2 p37633x0_4 (by decide +kernel))
private theorem g37633 : Mixed 37634 37643 := from_sparse (skip_interval (n:=9) (w:=0x2018200e021e8100602) (by decide +kernel))
private theorem s37643x0_1 : Sum (candidate 37643) 1 192 (-1243) := checked (by decide +kernel)
private theorem s37643x1_2 : Sum (candidate 37643) 193 22 88 := checked (by decide +kernel)
private theorem s37643x0_2 : Sum (candidate 37643) 1 214 (-1155) := join (a:=1) (n:=192) (m:=22) (z:=(-1243)) (w:=88) s37643x0_1 s37643x1_2
private theorem p37643x0_1 : Sum (page 37643) 0 32 24508 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37643x1_2 : Sum (page 37643) 32 32 (-19735) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37643x0_2 : Sum (page 37643) 0 64 4773 := join (a:=0) (n:=32) (m:=32) (z:=24508) (w:=(-19735)) p37643x0_1 p37643x1_2
private theorem p37643x2_3 : Sum (page 37643) 64 32 (-25221) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37643x3_4 : Sum (page 37643) 96 25 27810 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37643x2_4 : Sum (page 37643) 64 57 2589 := join (a:=64) (n:=32) (m:=25) (z:=(-25221)) (w:=27810) p37643x2_3 p37643x3_4
private theorem p37643x0_4 : Sum (page 37643) 0 121 7362 := join (a:=0) (n:=64) (m:=57) (z:=4773) (w:=2589) p37643x0_2 p37643x2_4
private theorem r37643 : Mixed 37643 37644 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1155)) (t:=7362) (by decide +kernel) s37643x0_2 p37643x0_4 (by decide +kernel))
private theorem g37643 : Mixed 37644 37649 := from_sparse (skip_interval (n:=5) (w:=0x10048080a04) (by decide +kernel))
private theorem s37649x0_1 : Sum (candidate 37649) 1 192 (-1247) := checked (by decide +kernel)
private theorem s37649x1_2 : Sum (candidate 37649) 193 22 95 := checked (by decide +kernel)
private theorem s37649x0_2 : Sum (candidate 37649) 1 214 (-1152) := join (a:=1) (n:=192) (m:=22) (z:=(-1247)) (w:=95) s37649x0_1 s37649x1_2
private theorem p37649x0_1 : Sum (page 37649) 0 32 24511 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37649x1_2 : Sum (page 37649) 32 32 (-19704) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37649x0_2 : Sum (page 37649) 0 64 4807 := join (a:=0) (n:=32) (m:=32) (z:=24511) (w:=(-19704)) p37649x0_1 p37649x1_2
private theorem p37649x2_3 : Sum (page 37649) 64 32 (-25247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37649x3_4 : Sum (page 37649) 96 25 27799 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37649x2_4 : Sum (page 37649) 64 57 2552 := join (a:=64) (n:=32) (m:=25) (z:=(-25247)) (w:=27799) p37649x2_3 p37649x3_4
private theorem p37649x0_4 : Sum (page 37649) 0 121 7359 := join (a:=0) (n:=64) (m:=57) (z:=4807) (w:=2552) p37649x0_2 p37649x2_4
private theorem r37649 : Mixed 37649 37650 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1152)) (t:=7359) (by decide +kernel) s37649x0_2 p37649x0_4 (by decide +kernel))
private theorem g37649 : Mixed 37650 37657 := from_sparse (skip_interval (n:=7) (w:=0x200a02018102e02) (by decide +kernel))
private theorem s37657x0_1 : Sum (candidate 37657) 1 192 (-1240) := checked (by decide +kernel)
private theorem s37657x1_2 : Sum (candidate 37657) 193 22 77 := checked (by decide +kernel)
private theorem s37657x0_2 : Sum (candidate 37657) 1 214 (-1163) := join (a:=1) (n:=192) (m:=22) (z:=(-1240)) (w:=77) s37657x0_1 s37657x1_2
private theorem p37657x0_1 : Sum (page 37657) 0 32 24461 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37657x1_2 : Sum (page 37657) 32 32 (-19680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37657x0_2 : Sum (page 37657) 0 64 4781 := join (a:=0) (n:=32) (m:=32) (z:=24461) (w:=(-19680)) p37657x0_1 p37657x1_2
private theorem p37657x2_3 : Sum (page 37657) 64 32 (-25233) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37657x3_4 : Sum (page 37657) 96 25 27822 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37657x2_4 : Sum (page 37657) 64 57 2589 := join (a:=64) (n:=32) (m:=25) (z:=(-25233)) (w:=27822) p37657x2_3 p37657x3_4
private theorem p37657x0_4 : Sum (page 37657) 0 121 7370 := join (a:=0) (n:=64) (m:=57) (z:=4781) (w:=2589) p37657x0_2 p37657x2_4
private theorem r37657 : Mixed 37657 37658 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1163)) (t:=7370) (by decide +kernel) s37657x0_2 p37657x0_4 (by decide +kernel))
private theorem g37657 : Mixed 37658 37663 := from_sparse (skip_interval (n:=5) (w:=0x2068100602) (by decide +kernel))
private theorem s37663x0_1 : Sum (candidate 37663) 1 192 (-1227) := checked (by decide +kernel)
private theorem s37663x1_2 : Sum (candidate 37663) 193 22 89 := checked (by decide +kernel)
private theorem s37663x0_2 : Sum (candidate 37663) 1 214 (-1138) := join (a:=1) (n:=192) (m:=22) (z:=(-1227)) (w:=89) s37663x0_1 s37663x1_2
private theorem p37663x0_1 : Sum (page 37663) 0 32 24394 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37663x1_2 : Sum (page 37663) 32 32 (-19648) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37663x0_2 : Sum (page 37663) 0 64 4746 := join (a:=0) (n:=32) (m:=32) (z:=24394) (w:=(-19648)) p37663x0_1 p37663x1_2
private theorem p37663x2_3 : Sum (page 37663) 64 32 (-25198) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37663x3_4 : Sum (page 37663) 96 25 27797 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37663x2_4 : Sum (page 37663) 64 57 2599 := join (a:=64) (n:=32) (m:=25) (z:=(-25198)) (w:=27797) p37663x2_3 p37663x3_4
private theorem p37663x0_4 : Sum (page 37663) 0 121 7345 := join (a:=0) (n:=64) (m:=57) (z:=4746) (w:=2599) p37663x0_2 p37663x2_4
private theorem r37663 : Mixed 37663 37664 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1138)) (t:=7345) (by decide +kernel) s37663x0_2 p37663x0_4 (by decide +kernel))
private theorem g37663 : Mixed 37664 37691 := from_sparse (skip_interval (n:=27) (w:=0x80608548080a040480862101480806040c808ca08018091604038093620) (by decide +kernel))
private theorem s37691x0_1 : Sum (candidate 37691) 1 192 (-1298) := checked (by decide +kernel)
private theorem s37691x1_2 : Sum (candidate 37691) 193 22 71 := checked (by decide +kernel)
private theorem s37691x0_2 : Sum (candidate 37691) 1 214 (-1227) := join (a:=1) (n:=192) (m:=22) (z:=(-1298)) (w:=71) s37691x0_1 s37691x1_2
private theorem p37691x0_1 : Sum (page 37691) 0 32 24400 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37691x1_2 : Sum (page 37691) 32 32 (-19701) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37691x0_2 : Sum (page 37691) 0 64 4699 := join (a:=0) (n:=32) (m:=32) (z:=24400) (w:=(-19701)) p37691x0_1 p37691x1_2
private theorem p37691x2_3 : Sum (page 37691) 64 32 (-25051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37691x3_4 : Sum (page 37691) 96 25 27786 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37691x2_4 : Sum (page 37691) 64 57 2735 := join (a:=64) (n:=32) (m:=25) (z:=(-25051)) (w:=27786) p37691x2_3 p37691x3_4
private theorem p37691x0_4 : Sum (page 37691) 0 121 7434 := join (a:=0) (n:=64) (m:=57) (z:=4699) (w:=2735) p37691x0_2 p37691x2_4
private theorem r37691 : Mixed 37691 37692 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1227)) (t:=7434) (by decide +kernel) s37691x0_2 p37691x0_4 (by decide +kernel))
private theorem g37691 : Mixed 37692 37693 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s37693x0_1 : Sum (candidate 37693) 1 192 (-1291) := checked (by decide +kernel)
private theorem s37693x1_2 : Sum (candidate 37693) 193 22 77 := checked (by decide +kernel)
private theorem s37693x0_2 : Sum (candidate 37693) 1 214 (-1214) := join (a:=1) (n:=192) (m:=22) (z:=(-1291)) (w:=77) s37693x0_1 s37693x1_2
private theorem p37693x0_1 : Sum (page 37693) 0 32 24394 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37693x1_2 : Sum (page 37693) 32 32 (-19674) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37693x0_2 : Sum (page 37693) 0 64 4720 := join (a:=0) (n:=32) (m:=32) (z:=24394) (w:=(-19674)) p37693x0_1 p37693x1_2
private theorem p37693x2_3 : Sum (page 37693) 64 32 (-25086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37693x3_4 : Sum (page 37693) 96 25 27787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37693x2_4 : Sum (page 37693) 64 57 2701 := join (a:=64) (n:=32) (m:=25) (z:=(-25086)) (w:=27787) p37693x2_3 p37693x3_4
private theorem p37693x0_4 : Sum (page 37693) 0 121 7421 := join (a:=0) (n:=64) (m:=57) (z:=4720) (w:=2701) p37693x0_2 p37693x2_4
private theorem r37693 : Mixed 37693 37694 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1214)) (t:=7421) (by decide +kernel) s37693x0_2 p37693x0_4 (by decide +kernel))
private theorem g37693 : Mixed 37694 37699 := from_sparse (skip_interval (n:=5) (w:=0x2059000602) (by decide +kernel))
private theorem s37699x0_1 : Sum (candidate 37699) 1 192 (-1253) := checked (by decide +kernel)
private theorem s37699x1_2 : Sum (candidate 37699) 193 22 87 := checked (by decide +kernel)
private theorem s37699x0_2 : Sum (candidate 37699) 1 214 (-1166) := join (a:=1) (n:=192) (m:=22) (z:=(-1253)) (w:=87) s37699x0_1 s37699x1_2
private theorem p37699x0_1 : Sum (page 37699) 0 32 24396 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37699x1_2 : Sum (page 37699) 32 32 (-19669) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37699x0_2 : Sum (page 37699) 0 64 4727 := join (a:=0) (n:=32) (m:=32) (z:=24396) (w:=(-19669)) p37699x0_1 p37699x1_2
private theorem p37699x2_3 : Sum (page 37699) 64 32 (-25131) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37699x3_4 : Sum (page 37699) 96 25 27777 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37699x2_4 : Sum (page 37699) 64 57 2646 := join (a:=64) (n:=32) (m:=25) (z:=(-25131)) (w:=27777) p37699x2_3 p37699x3_4
private theorem p37699x0_4 : Sum (page 37699) 0 121 7373 := join (a:=0) (n:=64) (m:=57) (z:=4727) (w:=2646) p37699x0_2 p37699x2_4
private theorem r37699 : Mixed 37699 37700 := rect_one (certify (K:=214) (blocks:=121) (s:=(-1166)) (t:=7373) (by decide +kernel) s37699x0_2 p37699x0_4 (by decide +kernel))
private theorem g37699 : Mixed 37700 37717 := from_sparse (skip_interval (n:=17) (w:=0x4028080610158080e04018080a08128081204) (by decide +kernel))
private theorem s37717x0_1 : Sum (candidate 37717) 1 192 (-1284) := checked (by decide +kernel)
private theorem s37717x1_2 : Sum (candidate 37717) 193 21 63 := checked (by decide +kernel)
private theorem s37717x0_2 : Sum (candidate 37717) 1 213 (-1221) := join (a:=1) (n:=192) (m:=21) (z:=(-1284)) (w:=63) s37717x0_1 s37717x1_2
private theorem p37717x0_1 : Sum (page 37717) 0 32 24384 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37717x1_2 : Sum (page 37717) 32 32 (-19628) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37717x0_2 : Sum (page 37717) 0 64 4756 := join (a:=0) (n:=32) (m:=32) (z:=24384) (w:=(-19628)) p37717x0_1 p37717x1_2
private theorem p37717x2_3 : Sum (page 37717) 64 32 (-25086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37717x3_4 : Sum (page 37717) 96 25 27729 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37717x2_4 : Sum (page 37717) 64 57 2643 := join (a:=64) (n:=32) (m:=25) (z:=(-25086)) (w:=27729) p37717x2_3 p37717x3_4
private theorem p37717x0_4 : Sum (page 37717) 0 121 7399 := join (a:=0) (n:=64) (m:=57) (z:=4756) (w:=2643) p37717x0_2 p37717x2_4
private theorem r37717 : Mixed 37717 37718 := rect_one (certify (K:=213) (blocks:=121) (s:=(-1221)) (t:=7399) (by decide +kernel) s37717x0_2 p37717x0_4 (by decide +kernel))
private theorem g37717 : Mixed 37718 37747 := from_sparse (skip_interval (n:=29) (w:=0x2028400602058101a02048200a023081006020e8803e02018100e02218203602) (by decide +kernel))
private theorem s37747x0_1 : Sum (candidate 37747) 1 192 (-1206) := checked (by decide +kernel)
private theorem s37747x1_2 : Sum (candidate 37747) 193 21 25 := checked (by decide +kernel)
private theorem s37747x0_2 : Sum (candidate 37747) 1 213 (-1181) := join (a:=1) (n:=192) (m:=21) (z:=(-1206)) (w:=25) s37747x0_1 s37747x1_2
private theorem p37747x0_1 : Sum (page 37747) 0 32 24374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37747x1_2 : Sum (page 37747) 32 32 (-19611) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37747x0_2 : Sum (page 37747) 0 64 4763 := join (a:=0) (n:=32) (m:=32) (z:=24374) (w:=(-19611)) p37747x0_1 p37747x1_2
private theorem p37747x2_3 : Sum (page 37747) 64 32 (-25095) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37747x3_4 : Sum (page 37747) 96 25 27691 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37747x2_4 : Sum (page 37747) 64 57 2596 := join (a:=64) (n:=32) (m:=25) (z:=(-25095)) (w:=27691) p37747x2_3 p37747x3_4
private theorem p37747x0_4 : Sum (page 37747) 0 121 7359 := join (a:=0) (n:=64) (m:=57) (z:=4763) (w:=2596) p37747x0_2 p37747x2_4
private theorem r37747 : Mixed 37747 37748 := rect_one (certify (K:=213) (blocks:=121) (s:=(-1181)) (t:=7359) (by decide +kernel) s37747x0_2 p37747x0_4 (by decide +kernel))
private theorem g37747 : Mixed 37748 37781 := from_sparse (skip_interval (n:=33) (w:=0x4018084a100c8083604358096608018080a040580806801e8082204048082608038080604) (by decide +kernel))
private theorem s37781x0_1 : Sum (candidate 37781) 1 192 (-1224) := checked (by decide +kernel)
private theorem s37781x1_2 : Sum (candidate 37781) 193 21 69 := checked (by decide +kernel)
private theorem s37781x0_2 : Sum (candidate 37781) 1 213 (-1155) := join (a:=1) (n:=192) (m:=21) (z:=(-1224)) (w:=69) s37781x0_1 s37781x1_2
private theorem p37781x0_1 : Sum (page 37781) 0 32 24344 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37781x1_2 : Sum (page 37781) 32 32 (-19638) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37781x0_2 : Sum (page 37781) 0 64 4706 := join (a:=0) (n:=32) (m:=32) (z:=24344) (w:=(-19638)) p37781x0_1 p37781x1_2
private theorem p37781x2_3 : Sum (page 37781) 64 32 (-25075) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37781x3_4 : Sum (page 37781) 96 25 27702 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37781x2_4 : Sum (page 37781) 64 57 2627 := join (a:=64) (n:=32) (m:=25) (z:=(-25075)) (w:=27702) p37781x2_3 p37781x3_4
private theorem p37781x0_4 : Sum (page 37781) 0 121 7333 := join (a:=0) (n:=64) (m:=57) (z:=4706) (w:=2627) p37781x0_2 p37781x2_4
private theorem r37781 : Mixed 37781 37782 := rect_one (certify (K:=213) (blocks:=121) (s:=(-1155)) (t:=7333) (by decide +kernel) s37781x0_2 p37781x0_4 (by decide +kernel))
private theorem g37781 : Mixed 37782 37783 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s37783x0_1 : Sum (candidate 37783) 1 192 (-1203) := checked (by decide +kernel)
private theorem s37783x1_2 : Sum (candidate 37783) 193 21 77 := checked (by decide +kernel)
private theorem s37783x0_2 : Sum (candidate 37783) 1 213 (-1126) := join (a:=1) (n:=192) (m:=21) (z:=(-1203)) (w:=77) s37783x0_1 s37783x1_2
private theorem p37783x0_1 : Sum (page 37783) 0 32 24336 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37783x1_2 : Sum (page 37783) 32 32 (-19656) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37783x0_2 : Sum (page 37783) 0 64 4680 := join (a:=0) (n:=32) (m:=32) (z:=24336) (w:=(-19656)) p37783x0_1 p37783x1_2
private theorem p37783x2_3 : Sum (page 37783) 64 32 (-25075) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37783x3_4 : Sum (page 37783) 96 25 27699 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37783x2_4 : Sum (page 37783) 64 57 2624 := join (a:=64) (n:=32) (m:=25) (z:=(-25075)) (w:=27699) p37783x2_3 p37783x3_4
private theorem p37783x0_4 : Sum (page 37783) 0 121 7304 := join (a:=0) (n:=64) (m:=57) (z:=4680) (w:=2624) p37783x0_2 p37783x2_4
private theorem r37783 : Mixed 37783 37784 := rect_one (certify (K:=213) (blocks:=121) (s:=(-1126)) (t:=7304) (by decide +kernel) s37783x0_2 p37783x0_4 (by decide +kernel))
private theorem g37783 : Mixed 37784 37799 := from_sparse (skip_interval (n:=15) (w:=0x80604028080e20048082e040e8080608) (by decide +kernel))
private theorem s37799x0_1 : Sum (candidate 37799) 1 192 (-1252) := checked (by decide +kernel)
private theorem s37799x1_2 : Sum (candidate 37799) 193 21 146 := checked (by decide +kernel)
private theorem s37799x0_2 : Sum (candidate 37799) 1 213 (-1106) := join (a:=1) (n:=192) (m:=21) (z:=(-1252)) (w:=146) s37799x0_1 s37799x1_2
private theorem p37799x0_1 : Sum (page 37799) 0 32 24320 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37799x1_2 : Sum (page 37799) 32 32 (-19670) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37799x0_2 : Sum (page 37799) 0 64 4650 := join (a:=0) (n:=32) (m:=32) (z:=24320) (w:=(-19670)) p37799x0_1 p37799x1_2
private theorem p37799x2_3 : Sum (page 37799) 64 32 (-25040) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37799x3_4 : Sum (page 37799) 96 25 27674 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37799x2_4 : Sum (page 37799) 64 57 2634 := join (a:=64) (n:=32) (m:=25) (z:=(-25040)) (w:=27674) p37799x2_3 p37799x3_4
private theorem p37799x0_4 : Sum (page 37799) 0 121 7284 := join (a:=0) (n:=64) (m:=57) (z:=4650) (w:=2634) p37799x0_2 p37799x2_4
private theorem r37799 : Mixed 37799 37800 := rect_one (certify (K:=213) (blocks:=121) (s:=(-1106)) (t:=7284) (by decide +kernel) s37799x0_2 p37799x0_4 (by decide +kernel))
private theorem g37799 : Mixed 37800 37811 := from_sparse (skip_interval (n:=11) (w:=0x81210038080a0401808ce08) (by decide +kernel))
private theorem s37811x0_1 : Sum (candidate 37811) 1 192 (-1221) := checked (by decide +kernel)
private theorem s37811x1_2 : Sum (candidate 37811) 193 21 135 := checked (by decide +kernel)
private theorem s37811x0_2 : Sum (candidate 37811) 1 213 (-1086) := join (a:=1) (n:=192) (m:=21) (z:=(-1221)) (w:=135) s37811x0_1 s37811x1_2
private theorem p37811x0_1 : Sum (page 37811) 0 32 24356 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37811x1_2 : Sum (page 37811) 32 32 (-19687) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37811x0_2 : Sum (page 37811) 0 64 4669 := join (a:=0) (n:=32) (m:=32) (z:=24356) (w:=(-19687)) p37811x0_1 p37811x1_2
private theorem p37811x2_3 : Sum (page 37811) 64 32 (-25068) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37811x3_4 : Sum (page 37811) 96 25 27663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37811x2_4 : Sum (page 37811) 64 57 2595 := join (a:=64) (n:=32) (m:=25) (z:=(-25068)) (w:=27663) p37811x2_3 p37811x3_4
private theorem p37811x0_4 : Sum (page 37811) 0 121 7264 := join (a:=0) (n:=64) (m:=57) (z:=4669) (w:=2595) p37811x0_2 p37811x2_4
private theorem r37811 : Mixed 37811 37812 := rect_one (certify (K:=213) (blocks:=121) (s:=(-1086)) (t:=7264) (by decide +kernel) s37811x0_2 p37811x0_4 (by decide +kernel))
private theorem g37811 : Mixed 37812 37813 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s37813x0_1 : Sum (candidate 37813) 1 192 (-1268) := checked (by decide +kernel)
private theorem s37813x1_2 : Sum (candidate 37813) 193 21 149 := checked (by decide +kernel)
private theorem s37813x0_2 : Sum (candidate 37813) 1 213 (-1119) := join (a:=1) (n:=192) (m:=21) (z:=(-1268)) (w:=149) s37813x0_1 s37813x1_2
private theorem p37813x0_1 : Sum (page 37813) 0 32 24351 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37813x1_2 : Sum (page 37813) 32 32 (-19673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37813x0_2 : Sum (page 37813) 0 64 4678 := join (a:=0) (n:=32) (m:=32) (z:=24351) (w:=(-19673)) p37813x0_1 p37813x1_2
private theorem p37813x2_3 : Sum (page 37813) 64 32 (-25070) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37813x3_4 : Sum (page 37813) 96 25 27689 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37813x2_4 : Sum (page 37813) 64 57 2619 := join (a:=64) (n:=32) (m:=25) (z:=(-25070)) (w:=27689) p37813x2_3 p37813x3_4
private theorem p37813x0_4 : Sum (page 37813) 0 121 7297 := join (a:=0) (n:=64) (m:=57) (z:=4678) (w:=2619) p37813x0_2 p37813x2_4
private theorem r37813 : Mixed 37813 37814 := rect_one (certify (K:=213) (blocks:=121) (s:=(-1119)) (t:=7297) (by decide +kernel) s37813x0_2 p37813x0_4 (by decide +kernel))
private theorem g37813 : Mixed 37814 37831 := from_sparse (skip_interval (n:=17) (w:=0x205810a2020c900da02018107602068200602) (by decide +kernel))
private theorem h0_1 : Mixed 37337 37338 := r37337
private theorem h1_2 : Mixed 37338 37339 := g37337
private theorem h2_3 : Mixed 37339 37340 := r37339
private theorem h1_3 : Mixed 37338 37340 := mixed_join (b:=37339) h1_2 h2_3
private theorem h0_3 : Mixed 37337 37340 := mixed_join (b:=37338) h0_1 h1_3
private theorem h3_4 : Mixed 37340 37357 := g37339
private theorem h4_5 : Mixed 37357 37358 := r37357
private theorem h5_6 : Mixed 37358 37361 := g37357
private theorem h4_6 : Mixed 37357 37361 := mixed_join (b:=37358) h4_5 h5_6
private theorem h3_6 : Mixed 37340 37361 := mixed_join (b:=37357) h3_4 h4_6
private theorem h0_6 : Mixed 37337 37361 := mixed_join (b:=37340) h0_3 h3_6
private theorem h6_7 : Mixed 37361 37362 := r37361
private theorem h7_8 : Mixed 37362 37363 := g37361
private theorem h8_9 : Mixed 37363 37364 := r37363
private theorem h7_9 : Mixed 37362 37364 := mixed_join (b:=37363) h7_8 h8_9
private theorem h6_9 : Mixed 37361 37364 := mixed_join (b:=37362) h6_7 h7_9
private theorem h9_10 : Mixed 37364 37369 := g37363
private theorem h10_11 : Mixed 37369 37370 := r37369
private theorem h11_12 : Mixed 37370 37379 := g37369
private theorem h10_12 : Mixed 37369 37379 := mixed_join (b:=37370) h10_11 h11_12
private theorem h9_12 : Mixed 37364 37379 := mixed_join (b:=37369) h9_10 h10_12
private theorem h6_12 : Mixed 37361 37379 := mixed_join (b:=37364) h6_9 h9_12
private theorem h0_12 : Mixed 37337 37379 := mixed_join (b:=37361) h0_6 h6_12
private theorem h12_13 : Mixed 37379 37380 := r37379
private theorem h13_14 : Mixed 37380 37397 := g37379
private theorem h14_15 : Mixed 37397 37398 := r37397
private theorem h13_15 : Mixed 37380 37398 := mixed_join (b:=37397) h13_14 h14_15
private theorem h12_15 : Mixed 37379 37398 := mixed_join (b:=37380) h12_13 h13_15
private theorem h15_16 : Mixed 37398 37409 := g37397
private theorem h16_17 : Mixed 37409 37410 := r37409
private theorem h17_18 : Mixed 37410 37423 := g37409
private theorem h16_18 : Mixed 37409 37423 := mixed_join (b:=37410) h16_17 h17_18
private theorem h15_18 : Mixed 37398 37423 := mixed_join (b:=37409) h15_16 h16_18
private theorem h12_18 : Mixed 37379 37423 := mixed_join (b:=37398) h12_15 h15_18
private theorem h18_19 : Mixed 37423 37424 := r37423
private theorem h19_20 : Mixed 37424 37441 := g37423
private theorem h20_21 : Mixed 37441 37442 := r37441
private theorem h19_21 : Mixed 37424 37442 := mixed_join (b:=37441) h19_20 h20_21
private theorem h18_21 : Mixed 37423 37442 := mixed_join (b:=37424) h18_19 h19_21
private theorem h21_22 : Mixed 37442 37447 := g37441
private theorem h22_23 : Mixed 37447 37448 := r37447
private theorem h23_24 : Mixed 37448 37463 := g37447
private theorem h22_24 : Mixed 37447 37463 := mixed_join (b:=37448) h22_23 h23_24
private theorem h21_24 : Mixed 37442 37463 := mixed_join (b:=37447) h21_22 h22_24
private theorem h18_24 : Mixed 37423 37463 := mixed_join (b:=37442) h18_21 h21_24
private theorem h12_24 : Mixed 37379 37463 := mixed_join (b:=37423) h12_18 h18_24
private theorem h0_24 : Mixed 37337 37463 := mixed_join (b:=37379) h0_12 h12_24
private theorem h24_25 : Mixed 37463 37464 := r37463
private theorem h25_26 : Mixed 37464 37483 := g37463
private theorem h26_27 : Mixed 37483 37484 := r37483
private theorem h25_27 : Mixed 37464 37484 := mixed_join (b:=37483) h25_26 h26_27
private theorem h24_27 : Mixed 37463 37484 := mixed_join (b:=37464) h24_25 h25_27
private theorem h27_28 : Mixed 37484 37489 := g37483
private theorem h28_29 : Mixed 37489 37490 := r37489
private theorem h29_30 : Mixed 37490 37493 := g37489
private theorem h28_30 : Mixed 37489 37493 := mixed_join (b:=37490) h28_29 h29_30
private theorem h27_30 : Mixed 37484 37493 := mixed_join (b:=37489) h27_28 h28_30
private theorem h24_30 : Mixed 37463 37493 := mixed_join (b:=37484) h24_27 h27_30
private theorem h30_31 : Mixed 37493 37494 := r37493
private theorem h31_32 : Mixed 37494 37501 := g37493
private theorem h32_33 : Mixed 37501 37502 := r37501
private theorem h31_33 : Mixed 37494 37502 := mixed_join (b:=37501) h31_32 h32_33
private theorem h30_33 : Mixed 37493 37502 := mixed_join (b:=37494) h30_31 h31_33
private theorem h33_34 : Mixed 37502 37507 := g37501
private theorem h34_35 : Mixed 37507 37508 := r37507
private theorem h35_36 : Mixed 37508 37511 := g37507
private theorem h34_36 : Mixed 37507 37511 := mixed_join (b:=37508) h34_35 h35_36
private theorem h33_36 : Mixed 37502 37511 := mixed_join (b:=37507) h33_34 h34_36
private theorem h30_36 : Mixed 37493 37511 := mixed_join (b:=37502) h30_33 h33_36
private theorem h24_36 : Mixed 37463 37511 := mixed_join (b:=37493) h24_30 h30_36
private theorem h36_37 : Mixed 37511 37512 := r37511
private theorem h37_38 : Mixed 37512 37517 := g37511
private theorem h38_39 : Mixed 37517 37518 := r37517
private theorem h37_39 : Mixed 37512 37518 := mixed_join (b:=37517) h37_38 h38_39
private theorem h36_39 : Mixed 37511 37518 := mixed_join (b:=37512) h36_37 h37_39
private theorem h39_40 : Mixed 37518 37529 := g37517
private theorem h40_41 : Mixed 37529 37530 := r37529
private theorem h41_42 : Mixed 37530 37537 := g37529
private theorem h40_42 : Mixed 37529 37537 := mixed_join (b:=37530) h40_41 h41_42
private theorem h39_42 : Mixed 37518 37537 := mixed_join (b:=37529) h39_40 h40_42
private theorem h36_42 : Mixed 37511 37537 := mixed_join (b:=37518) h36_39 h39_42
private theorem h42_43 : Mixed 37537 37538 := r37537
private theorem h43_44 : Mixed 37538 37547 := g37537
private theorem h44_45 : Mixed 37547 37548 := r37547
private theorem h43_45 : Mixed 37538 37548 := mixed_join (b:=37547) h43_44 h44_45
private theorem h42_45 : Mixed 37537 37548 := mixed_join (b:=37538) h42_43 h43_45
private theorem h45_46 : Mixed 37548 37549 := g37547
private theorem h46_47 : Mixed 37549 37550 := r37549
private theorem h47_48 : Mixed 37550 37561 := g37549
private theorem h46_48 : Mixed 37549 37561 := mixed_join (b:=37550) h46_47 h47_48
private theorem h45_48 : Mixed 37548 37561 := mixed_join (b:=37549) h45_46 h46_48
private theorem h42_48 : Mixed 37537 37561 := mixed_join (b:=37548) h42_45 h45_48
private theorem h36_48 : Mixed 37511 37561 := mixed_join (b:=37537) h36_42 h42_48
private theorem h24_48 : Mixed 37463 37561 := mixed_join (b:=37511) h24_36 h36_48
private theorem h0_48 : Mixed 37337 37561 := mixed_join (b:=37463) h0_24 h24_48
private theorem h48_49 : Mixed 37561 37562 := r37561
private theorem h49_50 : Mixed 37562 37567 := g37561
private theorem h50_51 : Mixed 37567 37568 := r37567
private theorem h49_51 : Mixed 37562 37568 := mixed_join (b:=37567) h49_50 h50_51
private theorem h48_51 : Mixed 37561 37568 := mixed_join (b:=37562) h48_49 h49_51
private theorem h51_52 : Mixed 37568 37571 := g37567
private theorem h52_53 : Mixed 37571 37572 := r37571
private theorem h53_54 : Mixed 37572 37573 := g37571
private theorem h52_54 : Mixed 37571 37573 := mixed_join (b:=37572) h52_53 h53_54
private theorem h51_54 : Mixed 37568 37573 := mixed_join (b:=37571) h51_52 h52_54
private theorem h48_54 : Mixed 37561 37573 := mixed_join (b:=37568) h48_51 h51_54
private theorem h54_55 : Mixed 37573 37574 := r37573
private theorem h55_56 : Mixed 37574 37579 := g37573
private theorem h56_57 : Mixed 37579 37580 := r37579
private theorem h55_57 : Mixed 37574 37580 := mixed_join (b:=37579) h55_56 h56_57
private theorem h54_57 : Mixed 37573 37580 := mixed_join (b:=37574) h54_55 h55_57
private theorem h57_58 : Mixed 37580 37589 := g37579
private theorem h58_59 : Mixed 37589 37590 := r37589
private theorem h59_60 : Mixed 37590 37591 := g37589
private theorem h58_60 : Mixed 37589 37591 := mixed_join (b:=37590) h58_59 h59_60
private theorem h57_60 : Mixed 37580 37591 := mixed_join (b:=37589) h57_58 h58_60
private theorem h54_60 : Mixed 37573 37591 := mixed_join (b:=37580) h54_57 h57_60
private theorem h48_60 : Mixed 37561 37591 := mixed_join (b:=37573) h48_54 h54_60
private theorem h60_61 : Mixed 37591 37592 := r37591
private theorem h61_62 : Mixed 37592 37607 := g37591
private theorem h62_63 : Mixed 37607 37608 := r37607
private theorem h61_63 : Mixed 37592 37608 := mixed_join (b:=37607) h61_62 h62_63
private theorem h60_63 : Mixed 37591 37608 := mixed_join (b:=37592) h60_61 h61_63
private theorem h63_64 : Mixed 37608 37619 := g37607
private theorem h64_65 : Mixed 37619 37620 := r37619
private theorem h65_66 : Mixed 37620 37633 := g37619
private theorem h64_66 : Mixed 37619 37633 := mixed_join (b:=37620) h64_65 h65_66
private theorem h63_66 : Mixed 37608 37633 := mixed_join (b:=37619) h63_64 h64_66
private theorem h60_66 : Mixed 37591 37633 := mixed_join (b:=37608) h60_63 h63_66
private theorem h66_67 : Mixed 37633 37634 := r37633
private theorem h67_68 : Mixed 37634 37643 := g37633
private theorem h68_69 : Mixed 37643 37644 := r37643
private theorem h67_69 : Mixed 37634 37644 := mixed_join (b:=37643) h67_68 h68_69
private theorem h66_69 : Mixed 37633 37644 := mixed_join (b:=37634) h66_67 h67_69
private theorem h69_70 : Mixed 37644 37649 := g37643
private theorem h70_71 : Mixed 37649 37650 := r37649
private theorem h71_72 : Mixed 37650 37657 := g37649
private theorem h70_72 : Mixed 37649 37657 := mixed_join (b:=37650) h70_71 h71_72
private theorem h69_72 : Mixed 37644 37657 := mixed_join (b:=37649) h69_70 h70_72
private theorem h66_72 : Mixed 37633 37657 := mixed_join (b:=37644) h66_69 h69_72
private theorem h60_72 : Mixed 37591 37657 := mixed_join (b:=37633) h60_66 h66_72
private theorem h48_72 : Mixed 37561 37657 := mixed_join (b:=37591) h48_60 h60_72
private theorem h72_73 : Mixed 37657 37658 := r37657
private theorem h73_74 : Mixed 37658 37663 := g37657
private theorem h74_75 : Mixed 37663 37664 := r37663
private theorem h73_75 : Mixed 37658 37664 := mixed_join (b:=37663) h73_74 h74_75
private theorem h72_75 : Mixed 37657 37664 := mixed_join (b:=37658) h72_73 h73_75
private theorem h75_76 : Mixed 37664 37691 := g37663
private theorem h76_77 : Mixed 37691 37692 := r37691
private theorem h77_78 : Mixed 37692 37693 := g37691
private theorem h76_78 : Mixed 37691 37693 := mixed_join (b:=37692) h76_77 h77_78
private theorem h75_78 : Mixed 37664 37693 := mixed_join (b:=37691) h75_76 h76_78
private theorem h72_78 : Mixed 37657 37693 := mixed_join (b:=37664) h72_75 h75_78
private theorem h78_79 : Mixed 37693 37694 := r37693
private theorem h79_80 : Mixed 37694 37699 := g37693
private theorem h80_81 : Mixed 37699 37700 := r37699
private theorem h79_81 : Mixed 37694 37700 := mixed_join (b:=37699) h79_80 h80_81
private theorem h78_81 : Mixed 37693 37700 := mixed_join (b:=37694) h78_79 h79_81
private theorem h81_82 : Mixed 37700 37717 := g37699
private theorem h82_83 : Mixed 37717 37718 := r37717
private theorem h83_84 : Mixed 37718 37747 := g37717
private theorem h82_84 : Mixed 37717 37747 := mixed_join (b:=37718) h82_83 h83_84
private theorem h81_84 : Mixed 37700 37747 := mixed_join (b:=37717) h81_82 h82_84
private theorem h78_84 : Mixed 37693 37747 := mixed_join (b:=37700) h78_81 h81_84
private theorem h72_84 : Mixed 37657 37747 := mixed_join (b:=37693) h72_78 h78_84
private theorem h84_85 : Mixed 37747 37748 := r37747
private theorem h85_86 : Mixed 37748 37781 := g37747
private theorem h86_87 : Mixed 37781 37782 := r37781
private theorem h85_87 : Mixed 37748 37782 := mixed_join (b:=37781) h85_86 h86_87
private theorem h84_87 : Mixed 37747 37782 := mixed_join (b:=37748) h84_85 h85_87
private theorem h87_88 : Mixed 37782 37783 := g37781
private theorem h88_89 : Mixed 37783 37784 := r37783
private theorem h89_90 : Mixed 37784 37799 := g37783
private theorem h88_90 : Mixed 37783 37799 := mixed_join (b:=37784) h88_89 h89_90
private theorem h87_90 : Mixed 37782 37799 := mixed_join (b:=37783) h87_88 h88_90
private theorem h84_90 : Mixed 37747 37799 := mixed_join (b:=37782) h84_87 h87_90
private theorem h90_91 : Mixed 37799 37800 := r37799
private theorem h91_92 : Mixed 37800 37811 := g37799
private theorem h92_93 : Mixed 37811 37812 := r37811
private theorem h91_93 : Mixed 37800 37812 := mixed_join (b:=37811) h91_92 h92_93
private theorem h90_93 : Mixed 37799 37812 := mixed_join (b:=37800) h90_91 h91_93
private theorem h93_94 : Mixed 37812 37813 := g37811
private theorem h94_95 : Mixed 37813 37814 := r37813
private theorem h95_96 : Mixed 37814 37831 := g37813
private theorem h94_96 : Mixed 37813 37831 := mixed_join (b:=37814) h94_95 h95_96
private theorem h93_96 : Mixed 37812 37831 := mixed_join (b:=37813) h93_94 h94_96
private theorem h90_96 : Mixed 37799 37831 := mixed_join (b:=37812) h90_93 h93_96
private theorem h84_96 : Mixed 37747 37831 := mixed_join (b:=37799) h84_90 h90_96
private theorem h72_96 : Mixed 37657 37831 := mixed_join (b:=37747) h72_84 h84_96
private theorem h48_96 : Mixed 37561 37831 := mixed_join (b:=37657) h48_72 h72_96
private theorem h0_96 : Mixed 37337 37831 := mixed_join (b:=37561) h0_48 h48_96
public theorem rows : Mixed 37337 37831 := h0_96
end ButheNumeric.Rect.RectGroup084
