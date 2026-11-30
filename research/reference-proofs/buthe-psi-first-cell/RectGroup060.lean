module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup060
private theorem s25523x0_1 : Sum (candidate 25523) 1 192 (-1155) := checked (by decide +kernel)
private theorem s25523x1_2 : Sum (candidate 25523) 193 68 1075 := checked (by decide +kernel)
private theorem s25523x0_2 : Sum (candidate 25523) 1 260 (-80) := join (a:=1) (n:=192) (m:=68) (z:=(-1155)) (w:=1075) s25523x0_1 s25523x1_2
private theorem p25523x0_1 : Sum (page 25523) 0 32 36053 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25523x1_2 : Sum (page 25523) 32 32 (-29004) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25523x0_2 : Sum (page 25523) 0 64 7049 := join (a:=0) (n:=32) (m:=32) (z:=36053) (w:=(-29004)) p25523x0_1 p25523x1_2
private theorem p25523x2_3 : Sum (page 25523) 64 32 (-37150) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25523x3_4 : Sum (page 25523) 96 32 26222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25523x4_5 : Sum (page 25523) 128 19 (-9560) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25523x3_5 : Sum (page 25523) 96 51 16662 := join (a:=96) (n:=32) (m:=19) (z:=26222) (w:=(-9560)) p25523x3_4 p25523x4_5
private theorem p25523x2_5 : Sum (page 25523) 64 83 (-20488) := join (a:=64) (n:=32) (m:=51) (z:=(-37150)) (w:=16662) p25523x2_3 p25523x3_5
private theorem p25523x0_5 : Sum (page 25523) 0 147 (-13439) := join (a:=0) (n:=64) (m:=83) (z:=7049) (w:=(-20488)) p25523x0_2 p25523x2_5
private theorem r25523 : Mixed 25523 25524 := rect_one (certify (K:=260) (blocks:=147) (s:=(-80)) (t:=(-13439)) (by decide +kernel) s25523x0_2 p25523x0_5 (by decide +kernel))
private theorem g25523 : Mixed 25524 25537 := from_sparse (skip_interval (n:=13) (w:=0x400280812043c8086208018083204) (by decide +kernel))
private theorem s25537x0_1 : Sum (candidate 25537) 1 192 (-1348) := checked (by decide +kernel)
private theorem s25537x1_2 : Sum (candidate 25537) 193 68 1137 := checked (by decide +kernel)
private theorem s25537x0_2 : Sum (candidate 25537) 1 260 (-211) := join (a:=1) (n:=192) (m:=68) (z:=(-1348)) (w:=1137) s25537x0_1 s25537x1_2
private theorem p25537x0_1 : Sum (page 25537) 0 32 35991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25537x1_2 : Sum (page 25537) 32 32 (-29081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25537x0_2 : Sum (page 25537) 0 64 6910 := join (a:=0) (n:=32) (m:=32) (z:=35991) (w:=(-29081)) p25537x0_1 p25537x1_2
private theorem p25537x2_3 : Sum (page 25537) 64 32 (-37020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25537x3_4 : Sum (page 25537) 96 32 26361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25537x4_5 : Sum (page 25537) 128 19 (-9559) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25537x3_5 : Sum (page 25537) 96 51 16802 := join (a:=96) (n:=32) (m:=19) (z:=26361) (w:=(-9559)) p25537x3_4 p25537x4_5
private theorem p25537x2_5 : Sum (page 25537) 64 83 (-20218) := join (a:=64) (n:=32) (m:=51) (z:=(-37020)) (w:=16802) p25537x2_3 p25537x3_5
private theorem p25537x0_5 : Sum (page 25537) 0 147 (-13308) := join (a:=0) (n:=64) (m:=83) (z:=6910) (w:=(-20218)) p25537x0_2 p25537x2_5
private theorem r25537 : Mixed 25537 25538 := rect_one (certify (K:=260) (blocks:=147) (s:=(-211)) (t:=(-13308)) (by decide +kernel) s25537x0_2 p25537x0_5 (by decide +kernel))
private theorem g25537 : Mixed 25538 25541 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s25541x0_1 : Sum (candidate 25541) 1 192 (-1409) := checked (by decide +kernel)
private theorem s25541x1_2 : Sum (candidate 25541) 193 68 1105 := checked (by decide +kernel)
private theorem s25541x0_2 : Sum (candidate 25541) 1 260 (-304) := join (a:=1) (n:=192) (m:=68) (z:=(-1409)) (w:=1105) s25541x0_1 s25541x1_2
private theorem p25541x0_1 : Sum (page 25541) 0 32 36033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25541x1_2 : Sum (page 25541) 32 32 (-29096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25541x0_2 : Sum (page 25541) 0 64 6937 := join (a:=0) (n:=32) (m:=32) (z:=36033) (w:=(-29096)) p25541x0_1 p25541x1_2
private theorem p25541x2_3 : Sum (page 25541) 64 32 (-36972) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25541x3_4 : Sum (page 25541) 96 32 26377 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25541x4_5 : Sum (page 25541) 128 19 (-9557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25541x3_5 : Sum (page 25541) 96 51 16820 := join (a:=96) (n:=32) (m:=19) (z:=26377) (w:=(-9557)) p25541x3_4 p25541x4_5
private theorem p25541x2_5 : Sum (page 25541) 64 83 (-20152) := join (a:=64) (n:=32) (m:=51) (z:=(-36972)) (w:=16820) p25541x2_3 p25541x3_5
private theorem p25541x0_5 : Sum (page 25541) 0 147 (-13215) := join (a:=0) (n:=64) (m:=83) (z:=6937) (w:=(-20152)) p25541x0_2 p25541x2_5
private theorem r25541 : Mixed 25541 25542 := rect_one (certify (K:=260) (blocks:=147) (s:=(-304)) (t:=(-13215)) (by decide +kernel) s25541x0_2 p25541x0_5 (by decide +kernel))
private theorem g25541 : Mixed 25542 25561 := from_sparse (skip_interval (n:=19) (w:=0x207a02018100a020584012020e8107602018200e02) (by decide +kernel))
private theorem s25561x0_1 : Sum (candidate 25561) 1 192 (-1273) := checked (by decide +kernel)
private theorem s25561x1_2 : Sum (candidate 25561) 193 67 1112 := checked (by decide +kernel)
private theorem s25561x0_2 : Sum (candidate 25561) 1 259 (-161) := join (a:=1) (n:=192) (m:=67) (z:=(-1273)) (w:=1112) s25561x0_1 s25561x1_2
private theorem p25561x0_1 : Sum (page 25561) 0 32 36033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25561x1_2 : Sum (page 25561) 32 32 (-29001) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25561x0_2 : Sum (page 25561) 0 64 7032 := join (a:=0) (n:=32) (m:=32) (z:=36033) (w:=(-29001)) p25561x0_1 p25561x1_2
private theorem p25561x2_3 : Sum (page 25561) 64 32 (-37108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25561x3_4 : Sum (page 25561) 96 32 26317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25561x4_5 : Sum (page 25561) 128 19 (-9547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25561x3_5 : Sum (page 25561) 96 51 16770 := join (a:=96) (n:=32) (m:=19) (z:=26317) (w:=(-9547)) p25561x3_4 p25561x4_5
private theorem p25561x2_5 : Sum (page 25561) 64 83 (-20338) := join (a:=64) (n:=32) (m:=51) (z:=(-37108)) (w:=16770) p25561x2_3 p25561x3_5
private theorem p25561x0_5 : Sum (page 25561) 0 147 (-13306) := join (a:=0) (n:=64) (m:=83) (z:=7032) (w:=(-20338)) p25561x0_2 p25561x2_5
private theorem r25561 : Mixed 25561 25562 := rect_one (certify (K:=259) (blocks:=147) (s:=(-161)) (t:=(-13306)) (by decide +kernel) s25561x0_2 p25561x0_5 (by decide +kernel))
private theorem g25561 : Mixed 25562 25577 := from_sparse (skip_interval (n:=15) (w:=0x200602358100e020d8804a02028100602) (by decide +kernel))
private theorem s25577x0_1 : Sum (candidate 25577) 1 192 (-1152) := checked (by decide +kernel)
private theorem s25577x1_2 : Sum (candidate 25577) 193 67 1047 := checked (by decide +kernel)
private theorem s25577x0_2 : Sum (candidate 25577) 1 259 (-105) := join (a:=1) (n:=192) (m:=67) (z:=(-1152)) (w:=1047) s25577x0_1 s25577x1_2
private theorem p25577x0_1 : Sum (page 25577) 0 32 36064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25577x1_2 : Sum (page 25577) 32 32 (-29025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25577x0_2 : Sum (page 25577) 0 64 7039 := join (a:=0) (n:=32) (m:=32) (z:=36064) (w:=(-29025)) p25577x0_1 p25577x1_2
private theorem p25577x2_3 : Sum (page 25577) 64 32 (-37069) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25577x3_4 : Sum (page 25577) 96 32 26241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25577x4_5 : Sum (page 25577) 128 19 (-9573) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25577x3_5 : Sum (page 25577) 96 51 16668 := join (a:=96) (n:=32) (m:=19) (z:=26241) (w:=(-9573)) p25577x3_4 p25577x4_5
private theorem p25577x2_5 : Sum (page 25577) 64 83 (-20401) := join (a:=64) (n:=32) (m:=51) (z:=(-37069)) (w:=16668) p25577x2_3 p25577x3_5
private theorem p25577x0_5 : Sum (page 25577) 0 147 (-13362) := join (a:=0) (n:=64) (m:=83) (z:=7039) (w:=(-20401)) p25577x0_2 p25577x2_5
private theorem r25577 : Mixed 25577 25578 := rect_one (certify (K:=259) (blocks:=147) (s:=(-105)) (t:=(-13362)) (by decide +kernel) s25577x0_2 p25577x0_5 (by decide +kernel))
private theorem g25577 : Mixed 25578 25579 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s25579x0_1 : Sum (candidate 25579) 1 192 (-1123) := checked (by decide +kernel)
private theorem s25579x1_2 : Sum (candidate 25579) 193 67 1019 := checked (by decide +kernel)
private theorem s25579x0_2 : Sum (candidate 25579) 1 259 (-104) := join (a:=1) (n:=192) (m:=67) (z:=(-1123)) (w:=1019) s25579x0_1 s25579x1_2
private theorem p25579x0_1 : Sum (page 25579) 0 32 36009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25579x1_2 : Sum (page 25579) 32 32 (-28967) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25579x0_2 : Sum (page 25579) 0 64 7042 := join (a:=0) (n:=32) (m:=32) (z:=36009) (w:=(-28967)) p25579x0_1 p25579x1_2
private theorem p25579x2_3 : Sum (page 25579) 64 32 (-37051) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25579x3_4 : Sum (page 25579) 96 32 26224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25579x4_5 : Sum (page 25579) 128 19 (-9578) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25579x3_5 : Sum (page 25579) 96 51 16646 := join (a:=96) (n:=32) (m:=19) (z:=26224) (w:=(-9578)) p25579x3_4 p25579x4_5
private theorem p25579x2_5 : Sum (page 25579) 64 83 (-20405) := join (a:=64) (n:=32) (m:=51) (z:=(-37051)) (w:=16646) p25579x2_3 p25579x3_5
private theorem p25579x0_5 : Sum (page 25579) 0 147 (-13363) := join (a:=0) (n:=64) (m:=83) (z:=7042) (w:=(-20405)) p25579x0_2 p25579x2_5
private theorem r25579 : Mixed 25579 25580 := rect_one (certify (K:=259) (blocks:=147) (s:=(-104)) (t:=(-13363)) (by decide +kernel) s25579x0_2 p25579x0_5 (by decide +kernel))
private theorem g25579 : Mixed 25580 25583 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s25583x0_1 : Sum (candidate 25583) 1 192 (-1082) := checked (by decide +kernel)
private theorem s25583x1_2 : Sum (candidate 25583) 193 67 1002 := checked (by decide +kernel)
private theorem s25583x0_2 : Sum (candidate 25583) 1 259 (-80) := join (a:=1) (n:=192) (m:=67) (z:=(-1082)) (w:=1002) s25583x0_1 s25583x1_2
private theorem p25583x0_1 : Sum (page 25583) 0 32 35939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25583x1_2 : Sum (page 25583) 32 32 (-29005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25583x0_2 : Sum (page 25583) 0 64 6934 := join (a:=0) (n:=32) (m:=32) (z:=35939) (w:=(-29005)) p25583x0_1 p25583x1_2
private theorem p25583x2_3 : Sum (page 25583) 64 32 (-36972) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25583x3_4 : Sum (page 25583) 96 32 26238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25583x4_5 : Sum (page 25583) 128 19 (-9587) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25583x3_5 : Sum (page 25583) 96 51 16651 := join (a:=96) (n:=32) (m:=19) (z:=26238) (w:=(-9587)) p25583x3_4 p25583x4_5
private theorem p25583x2_5 : Sum (page 25583) 64 83 (-20321) := join (a:=64) (n:=32) (m:=51) (z:=(-36972)) (w:=16651) p25583x2_3 p25583x3_5
private theorem p25583x0_5 : Sum (page 25583) 0 147 (-13387) := join (a:=0) (n:=64) (m:=83) (z:=6934) (w:=(-20321)) p25583x0_2 p25583x2_5
private theorem r25583 : Mixed 25583 25584 := rect_one (certify (K:=259) (blocks:=147) (s:=(-80)) (t:=(-13387)) (by decide +kernel) s25583x0_2 p25583x0_5 (by decide +kernel))
private theorem g25583 : Mixed 25584 25589 := from_sparse (skip_interval (n:=5) (w:=0x4048080a10) (by decide +kernel))
private theorem s25589x0_1 : Sum (candidate 25589) 1 192 (-1035) := checked (by decide +kernel)
private theorem s25589x1_2 : Sum (candidate 25589) 193 67 1027 := checked (by decide +kernel)
private theorem s25589x0_2 : Sum (candidate 25589) 1 259 (-8) := join (a:=1) (n:=192) (m:=67) (z:=(-1035)) (w:=1027) s25589x0_1 s25589x1_2
private theorem p25589x0_1 : Sum (page 25589) 0 32 35979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25589x1_2 : Sum (page 25589) 32 32 (-29049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25589x0_2 : Sum (page 25589) 0 64 6930 := join (a:=0) (n:=32) (m:=32) (z:=35979) (w:=(-29049)) p25589x0_1 p25589x1_2
private theorem p25589x2_3 : Sum (page 25589) 64 32 (-36996) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25589x3_4 : Sum (page 25589) 96 32 26189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25589x4_5 : Sum (page 25589) 128 19 (-9582) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25589x3_5 : Sum (page 25589) 96 51 16607 := join (a:=96) (n:=32) (m:=19) (z:=26189) (w:=(-9582)) p25589x3_4 p25589x4_5
private theorem p25589x2_5 : Sum (page 25589) 64 83 (-20389) := join (a:=64) (n:=32) (m:=51) (z:=(-36996)) (w:=16607) p25589x2_3 p25589x3_5
private theorem p25589x0_5 : Sum (page 25589) 0 147 (-13459) := join (a:=0) (n:=64) (m:=83) (z:=6930) (w:=(-20389)) p25589x0_2 p25589x2_5
private theorem r25589 : Mixed 25589 25590 := rect_one (certify (K:=259) (blocks:=147) (s:=(-8)) (t:=(-13459)) (by decide +kernel) s25589x0_2 p25589x0_5 (by decide +kernel))
private theorem g25589 : Mixed 25590 25601 := from_sparse (skip_interval (n:=11) (w:=0x640602058100a02018213a02) (by decide +kernel))
private theorem s25601x0_1 : Sum (candidate 25601) 1 192 (-1145) := checked (by decide +kernel)
private theorem s25601x1_2 : Sum (candidate 25601) 193 67 952 := checked (by decide +kernel)
private theorem s25601x0_2 : Sum (candidate 25601) 1 259 (-193) := join (a:=1) (n:=192) (m:=67) (z:=(-1145)) (w:=952) s25601x0_1 s25601x1_2
private theorem p25601x0_1 : Sum (page 25601) 0 32 35939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25601x1_2 : Sum (page 25601) 32 32 (-28944) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25601x0_2 : Sum (page 25601) 0 64 6995 := join (a:=0) (n:=32) (m:=32) (z:=35939) (w:=(-28944)) p25601x0_1 p25601x1_2
private theorem p25601x2_3 : Sum (page 25601) 64 32 (-36994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25601x3_4 : Sum (page 25601) 96 32 26263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25601x4_5 : Sum (page 25601) 128 19 (-9538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25601x3_5 : Sum (page 25601) 96 51 16725 := join (a:=96) (n:=32) (m:=19) (z:=26263) (w:=(-9538)) p25601x3_4 p25601x4_5
private theorem p25601x2_5 : Sum (page 25601) 64 83 (-20269) := join (a:=64) (n:=32) (m:=51) (z:=(-36994)) (w:=16725) p25601x2_3 p25601x3_5
private theorem p25601x0_5 : Sum (page 25601) 0 147 (-13274) := join (a:=0) (n:=64) (m:=83) (z:=6995) (w:=(-20269)) p25601x0_2 p25601x2_5
private theorem r25601 : Mixed 25601 25602 := rect_one (certify (K:=259) (blocks:=147) (s:=(-193)) (t:=(-13274)) (by decide +kernel) s25601x0_2 p25601x0_5 (by decide +kernel))
private theorem g25601 : Mixed 25602 25603 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s25603x0_1 : Sum (candidate 25603) 1 192 (-1147) := checked (by decide +kernel)
private theorem s25603x1_2 : Sum (candidate 25603) 193 67 961 := checked (by decide +kernel)
private theorem s25603x0_2 : Sum (candidate 25603) 1 259 (-186) := join (a:=1) (n:=192) (m:=67) (z:=(-1147)) (w:=961) s25603x0_1 s25603x1_2
private theorem p25603x0_1 : Sum (page 25603) 0 32 35942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25603x1_2 : Sum (page 25603) 32 32 (-28959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25603x0_2 : Sum (page 25603) 0 64 6983 := join (a:=0) (n:=32) (m:=32) (z:=35942) (w:=(-28959)) p25603x0_1 p25603x1_2
private theorem p25603x2_3 : Sum (page 25603) 64 32 (-37016) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25603x3_4 : Sum (page 25603) 96 32 26278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25603x4_5 : Sum (page 25603) 128 19 (-9526) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25603x3_5 : Sum (page 25603) 96 51 16752 := join (a:=96) (n:=32) (m:=19) (z:=26278) (w:=(-9526)) p25603x3_4 p25603x4_5
private theorem p25603x2_5 : Sum (page 25603) 64 83 (-20264) := join (a:=64) (n:=32) (m:=51) (z:=(-37016)) (w:=16752) p25603x2_3 p25603x3_5
private theorem p25603x0_5 : Sum (page 25603) 0 147 (-13281) := join (a:=0) (n:=64) (m:=83) (z:=6983) (w:=(-20264)) p25603x0_2 p25603x2_5
private theorem r25603 : Mixed 25603 25604 := rect_one (certify (K:=259) (blocks:=147) (s:=(-186)) (t:=(-13281)) (by decide +kernel) s25603x0_2 p25603x0_5 (by decide +kernel))
private theorem g25603 : Mixed 25604 25609 := from_sparse (skip_interval (n:=5) (w:=0x80e8081204) (by decide +kernel))
private theorem s25609x0_1 : Sum (candidate 25609) 1 192 (-1122) := checked (by decide +kernel)
private theorem s25609x1_2 : Sum (candidate 25609) 193 67 965 := checked (by decide +kernel)
private theorem s25609x0_2 : Sum (candidate 25609) 1 259 (-157) := join (a:=1) (n:=192) (m:=67) (z:=(-1122)) (w:=965) s25609x0_1 s25609x1_2
private theorem p25609x0_1 : Sum (page 25609) 0 32 35990 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25609x1_2 : Sum (page 25609) 32 32 (-28949) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25609x0_2 : Sum (page 25609) 0 64 7041 := join (a:=0) (n:=32) (m:=32) (z:=35990) (w:=(-28949)) p25609x0_1 p25609x1_2
private theorem p25609x2_3 : Sum (page 25609) 64 32 (-37022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25609x3_4 : Sum (page 25609) 96 32 26216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25609x4_5 : Sum (page 25609) 128 19 (-9545) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25609x3_5 : Sum (page 25609) 96 51 16671 := join (a:=96) (n:=32) (m:=19) (z:=26216) (w:=(-9545)) p25609x3_4 p25609x4_5
private theorem p25609x2_5 : Sum (page 25609) 64 83 (-20351) := join (a:=64) (n:=32) (m:=51) (z:=(-37022)) (w:=16671) p25609x2_3 p25609x3_5
private theorem p25609x0_5 : Sum (page 25609) 0 147 (-13310) := join (a:=0) (n:=64) (m:=83) (z:=7041) (w:=(-20351)) p25609x0_2 p25609x2_5
private theorem r25609 : Mixed 25609 25610 := rect_one (certify (K:=259) (blocks:=147) (s:=(-157)) (t:=(-13310)) (by decide +kernel) s25609x0_2 p25609x0_5 (by decide +kernel))
private theorem g25609 : Mixed 25610 25621 := from_sparse (skip_interval (n:=11) (w:=0x101602018400a02038100602) (by decide +kernel))
private theorem s25621x0_1 : Sum (candidate 25621) 1 192 (-1154) := checked (by decide +kernel)
private theorem s25621x1_2 : Sum (candidate 25621) 193 67 989 := checked (by decide +kernel)
private theorem s25621x0_2 : Sum (candidate 25621) 1 259 (-165) := join (a:=1) (n:=192) (m:=67) (z:=(-1154)) (w:=989) s25621x0_1 s25621x1_2
private theorem p25621x0_1 : Sum (page 25621) 0 32 35915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25621x1_2 : Sum (page 25621) 32 32 (-28997) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25621x0_2 : Sum (page 25621) 0 64 6918 := join (a:=0) (n:=32) (m:=32) (z:=35915) (w:=(-28997)) p25621x0_1 p25621x1_2
private theorem p25621x2_3 : Sum (page 25621) 64 32 (-36971) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25621x3_4 : Sum (page 25621) 96 32 26271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25621x4_5 : Sum (page 25621) 128 19 (-9520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25621x3_5 : Sum (page 25621) 96 51 16751 := join (a:=96) (n:=32) (m:=19) (z:=26271) (w:=(-9520)) p25621x3_4 p25621x4_5
private theorem p25621x2_5 : Sum (page 25621) 64 83 (-20220) := join (a:=64) (n:=32) (m:=51) (z:=(-36971)) (w:=16751) p25621x2_3 p25621x3_5
private theorem p25621x0_5 : Sum (page 25621) 0 147 (-13302) := join (a:=0) (n:=64) (m:=83) (z:=6918) (w:=(-20220)) p25621x0_2 p25621x2_5
private theorem r25621 : Mixed 25621 25622 := rect_one (certify (K:=259) (blocks:=147) (s:=(-165)) (t:=(-13302)) (by decide +kernel) s25621x0_2 p25621x0_5 (by decide +kernel))
private theorem g25621 : Mixed 25622 25633 := from_sparse (skip_interval (n:=11) (w:=0x808e02018106202148203602) (by decide +kernel))
private theorem s25633x0_1 : Sum (candidate 25633) 1 192 (-1219) := checked (by decide +kernel)
private theorem s25633x1_2 : Sum (candidate 25633) 193 67 1016 := checked (by decide +kernel)
private theorem s25633x0_2 : Sum (candidate 25633) 1 259 (-203) := join (a:=1) (n:=192) (m:=67) (z:=(-1219)) (w:=1016) s25633x0_1 s25633x1_2
private theorem p25633x0_1 : Sum (page 25633) 0 32 35958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25633x1_2 : Sum (page 25633) 32 32 (-28964) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25633x0_2 : Sum (page 25633) 0 64 6994 := join (a:=0) (n:=32) (m:=32) (z:=35958) (w:=(-28964)) p25633x0_1 p25633x1_2
private theorem p25633x2_3 : Sum (page 25633) 64 32 (-36971) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25633x3_4 : Sum (page 25633) 96 32 26239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25633x4_5 : Sum (page 25633) 128 19 (-9526) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25633x3_5 : Sum (page 25633) 96 51 16713 := join (a:=96) (n:=32) (m:=19) (z:=26239) (w:=(-9526)) p25633x3_4 p25633x4_5
private theorem p25633x2_5 : Sum (page 25633) 64 83 (-20258) := join (a:=64) (n:=32) (m:=51) (z:=(-36971)) (w:=16713) p25633x2_3 p25633x3_5
private theorem p25633x0_5 : Sum (page 25633) 0 147 (-13264) := join (a:=0) (n:=64) (m:=83) (z:=6994) (w:=(-20258)) p25633x0_2 p25633x2_5
private theorem r25633 : Mixed 25633 25634 := rect_one (certify (K:=259) (blocks:=147) (s:=(-203)) (t:=(-13264)) (by decide +kernel) s25633x0_2 p25633x0_5 (by decide +kernel))
private theorem g25633 : Mixed 25634 25639 := from_sparse (skip_interval (n:=5) (w:=0x20f8100602) (by decide +kernel))
private theorem s25639x0_1 : Sum (candidate 25639) 1 192 (-1241) := checked (by decide +kernel)
private theorem s25639x1_2 : Sum (candidate 25639) 193 67 1038 := checked (by decide +kernel)
private theorem s25639x0_2 : Sum (candidate 25639) 1 259 (-203) := join (a:=1) (n:=192) (m:=67) (z:=(-1241)) (w:=1038) s25639x0_1 s25639x1_2
private theorem p25639x0_1 : Sum (page 25639) 0 32 35869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25639x1_2 : Sum (page 25639) 32 32 (-28954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25639x0_2 : Sum (page 25639) 0 64 6915 := join (a:=0) (n:=32) (m:=32) (z:=35869) (w:=(-28954)) p25639x0_1 p25639x1_2
private theorem p25639x2_3 : Sum (page 25639) 64 32 (-36942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25639x3_4 : Sum (page 25639) 96 32 26251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25639x4_5 : Sum (page 25639) 128 19 (-9488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25639x3_5 : Sum (page 25639) 96 51 16763 := join (a:=96) (n:=32) (m:=19) (z:=26251) (w:=(-9488)) p25639x3_4 p25639x4_5
private theorem p25639x2_5 : Sum (page 25639) 64 83 (-20179) := join (a:=64) (n:=32) (m:=51) (z:=(-36942)) (w:=16763) p25639x2_3 p25639x3_5
private theorem p25639x0_5 : Sum (page 25639) 0 147 (-13264) := join (a:=0) (n:=64) (m:=83) (z:=6915) (w:=(-20179)) p25639x0_2 p25639x2_5
private theorem r25639 : Mixed 25639 25640 := rect_one (certify (K:=259) (blocks:=147) (s:=(-203)) (t:=(-13264)) (by decide +kernel) s25639x0_2 p25639x0_5 (by decide +kernel))
private theorem g25639 : Mixed 25640 25643 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s25643x0_1 : Sum (candidate 25643) 1 192 (-1266) := checked (by decide +kernel)
private theorem s25643x1_2 : Sum (candidate 25643) 193 67 1071 := checked (by decide +kernel)
private theorem s25643x0_2 : Sum (candidate 25643) 1 259 (-195) := join (a:=1) (n:=192) (m:=67) (z:=(-1266)) (w:=1071) s25643x0_1 s25643x1_2
private theorem p25643x0_1 : Sum (page 25643) 0 32 35978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25643x1_2 : Sum (page 25643) 32 32 (-28968) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25643x0_2 : Sum (page 25643) 0 64 7010 := join (a:=0) (n:=32) (m:=32) (z:=35978) (w:=(-28968)) p25643x0_1 p25643x1_2
private theorem p25643x2_3 : Sum (page 25643) 64 32 (-36980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25643x3_4 : Sum (page 25643) 96 32 26200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25643x4_5 : Sum (page 25643) 128 19 (-9502) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25643x3_5 : Sum (page 25643) 96 51 16698 := join (a:=96) (n:=32) (m:=19) (z:=26200) (w:=(-9502)) p25643x3_4 p25643x4_5
private theorem p25643x2_5 : Sum (page 25643) 64 83 (-20282) := join (a:=64) (n:=32) (m:=51) (z:=(-36980)) (w:=16698) p25643x2_3 p25643x3_5
private theorem p25643x0_5 : Sum (page 25643) 0 147 (-13272) := join (a:=0) (n:=64) (m:=83) (z:=7010) (w:=(-20282)) p25643x0_2 p25643x2_5
private theorem r25643 : Mixed 25643 25644 := rect_one (certify (K:=259) (blocks:=147) (s:=(-195)) (t:=(-13272)) (by decide +kernel) s25643x0_2 p25643x0_5 (by decide +kernel))
private theorem g25643 : Mixed 25644 25657 := from_sparse (skip_interval (n:=13) (w:=0x8028080604388081a10018080a04) (by decide +kernel))
private theorem s25657x0_1 : Sum (candidate 25657) 1 192 (-1128) := checked (by decide +kernel)
private theorem s25657x1_2 : Sum (candidate 25657) 193 66 1090 := checked (by decide +kernel)
private theorem s25657x0_2 : Sum (candidate 25657) 1 258 (-38) := join (a:=1) (n:=192) (m:=66) (z:=(-1128)) (w:=1090) s25657x0_1 s25657x1_2
private theorem p25657x0_1 : Sum (page 25657) 0 32 35899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25657x1_2 : Sum (page 25657) 32 32 (-28910) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25657x0_2 : Sum (page 25657) 0 64 6989 := join (a:=0) (n:=32) (m:=32) (z:=35899) (w:=(-28910)) p25657x0_1 p25657x1_2
private theorem p25657x2_3 : Sum (page 25657) 64 32 (-36917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25657x3_4 : Sum (page 25657) 96 32 26104 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25657x4_5 : Sum (page 25657) 128 19 (-9553) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25657x3_5 : Sum (page 25657) 96 51 16551 := join (a:=96) (n:=32) (m:=19) (z:=26104) (w:=(-9553)) p25657x3_4 p25657x4_5
private theorem p25657x2_5 : Sum (page 25657) 64 83 (-20366) := join (a:=64) (n:=32) (m:=51) (z:=(-36917)) (w:=16551) p25657x2_3 p25657x3_5
private theorem p25657x0_5 : Sum (page 25657) 0 147 (-13377) := join (a:=0) (n:=64) (m:=83) (z:=6989) (w:=(-20366)) p25657x0_2 p25657x2_5
private theorem r25657 : Mixed 25657 25658 := rect_one (certify (K:=258) (blocks:=147) (s:=(-38)) (t:=(-13377)) (by decide +kernel) s25657x0_2 p25657x0_5 (by decide +kernel))
private theorem g25657 : Mixed 25658 25667 := from_sparse (skip_interval (n:=9) (w:=0x2019001602218101202) (by decide +kernel))
private theorem s25667x0_1 : Sum (candidate 25667) 1 192 (-1184) := checked (by decide +kernel)
private theorem s25667x1_2 : Sum (candidate 25667) 193 66 1116 := checked (by decide +kernel)
private theorem s25667x0_2 : Sum (candidate 25667) 1 258 (-68) := join (a:=1) (n:=192) (m:=66) (z:=(-1184)) (w:=1116) s25667x0_1 s25667x1_2
private theorem p25667x0_1 : Sum (page 25667) 0 32 35885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25667x1_2 : Sum (page 25667) 32 32 (-28937) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25667x0_2 : Sum (page 25667) 0 64 6948 := join (a:=0) (n:=32) (m:=32) (z:=35885) (w:=(-28937)) p25667x0_1 p25667x1_2
private theorem p25667x2_3 : Sum (page 25667) 64 32 (-36917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25667x3_4 : Sum (page 25667) 96 32 26169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25667x4_5 : Sum (page 25667) 128 19 (-9547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25667x3_5 : Sum (page 25667) 96 51 16622 := join (a:=96) (n:=32) (m:=19) (z:=26169) (w:=(-9547)) p25667x3_4 p25667x4_5
private theorem p25667x2_5 : Sum (page 25667) 64 83 (-20295) := join (a:=64) (n:=32) (m:=51) (z:=(-36917)) (w:=16622) p25667x2_3 p25667x3_5
private theorem p25667x0_5 : Sum (page 25667) 0 147 (-13347) := join (a:=0) (n:=64) (m:=83) (z:=6948) (w:=(-20295)) p25667x0_2 p25667x2_5
private theorem r25667 : Mixed 25667 25668 := rect_one (certify (K:=258) (blocks:=147) (s:=(-68)) (t:=(-13347)) (by decide +kernel) s25667x0_2 p25667x0_5 (by decide +kernel))
private theorem g25667 : Mixed 25668 25673 := from_sparse (skip_interval (n:=5) (w:=0x8018080e04) (by decide +kernel))
private theorem s25673x0_1 : Sum (candidate 25673) 1 192 (-1180) := checked (by decide +kernel)
private theorem s25673x1_2 : Sum (candidate 25673) 193 66 1049 := checked (by decide +kernel)
private theorem s25673x0_2 : Sum (candidate 25673) 1 258 (-131) := join (a:=1) (n:=192) (m:=66) (z:=(-1180)) (w:=1049) s25673x0_1 s25673x1_2
private theorem p25673x0_1 : Sum (page 25673) 0 32 35909 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25673x1_2 : Sum (page 25673) 32 32 (-28967) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25673x0_2 : Sum (page 25673) 0 64 6942 := join (a:=0) (n:=32) (m:=32) (z:=35909) (w:=(-28967)) p25673x0_1 p25673x1_2
private theorem p25673x2_3 : Sum (page 25673) 64 32 (-36893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25673x3_4 : Sum (page 25673) 96 32 26190 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25673x4_5 : Sum (page 25673) 128 19 (-9523) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25673x3_5 : Sum (page 25673) 96 51 16667 := join (a:=96) (n:=32) (m:=19) (z:=26190) (w:=(-9523)) p25673x3_4 p25673x4_5
private theorem p25673x2_5 : Sum (page 25673) 64 83 (-20226) := join (a:=64) (n:=32) (m:=51) (z:=(-36893)) (w:=16667) p25673x2_3 p25673x3_5
private theorem p25673x0_5 : Sum (page 25673) 0 147 (-13284) := join (a:=0) (n:=64) (m:=83) (z:=6942) (w:=(-20226)) p25673x0_2 p25673x2_5
private theorem r25673 : Mixed 25673 25674 := rect_one (certify (K:=258) (blocks:=147) (s:=(-131)) (t:=(-13284)) (by decide +kernel) s25673x0_2 p25673x0_5 (by decide +kernel))
private theorem g25673 : Mixed 25674 25679 := from_sparse (skip_interval (n:=5) (w:=0x2288103202) (by decide +kernel))
private theorem s25679x0_1 : Sum (candidate 25679) 1 192 (-1195) := checked (by decide +kernel)
private theorem s25679x1_2 : Sum (candidate 25679) 193 66 1049 := checked (by decide +kernel)
private theorem s25679x0_2 : Sum (candidate 25679) 1 258 (-146) := join (a:=1) (n:=192) (m:=66) (z:=(-1195)) (w:=1049) s25679x0_1 s25679x1_2
private theorem p25679x0_1 : Sum (page 25679) 0 32 35820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25679x1_2 : Sum (page 25679) 32 32 (-28867) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25679x0_2 : Sum (page 25679) 0 64 6953 := join (a:=0) (n:=32) (m:=32) (z:=35820) (w:=(-28867)) p25679x0_1 p25679x1_2
private theorem p25679x2_3 : Sum (page 25679) 64 32 (-36859) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25679x3_4 : Sum (page 25679) 96 32 26179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25679x4_5 : Sum (page 25679) 128 19 (-9542) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25679x3_5 : Sum (page 25679) 96 51 16637 := join (a:=96) (n:=32) (m:=19) (z:=26179) (w:=(-9542)) p25679x3_4 p25679x4_5
private theorem p25679x2_5 : Sum (page 25679) 64 83 (-20222) := join (a:=64) (n:=32) (m:=51) (z:=(-36859)) (w:=16637) p25679x2_3 p25679x3_5
private theorem p25679x0_5 : Sum (page 25679) 0 147 (-13269) := join (a:=0) (n:=64) (m:=83) (z:=6953) (w:=(-20222)) p25679x0_2 p25679x2_5
private theorem r25679 : Mixed 25679 25680 := rect_one (certify (K:=258) (blocks:=147) (s:=(-146)) (t:=(-13269)) (by decide +kernel) s25679x0_2 p25679x0_5 (by decide +kernel))
private theorem g25679 : Mixed 25680 25693 := from_sparse (skip_interval (n:=13) (w:=0x40b8080608088080a04018087a10) (by decide +kernel))
private theorem s25693x0_1 : Sum (candidate 25693) 1 192 (-1179) := checked (by decide +kernel)
private theorem s25693x1_2 : Sum (candidate 25693) 193 66 1037 := checked (by decide +kernel)
private theorem s25693x0_2 : Sum (candidate 25693) 1 258 (-142) := join (a:=1) (n:=192) (m:=66) (z:=(-1179)) (w:=1037) s25693x0_1 s25693x1_2
private theorem p25693x0_1 : Sum (page 25693) 0 32 35881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25693x1_2 : Sum (page 25693) 32 32 (-28878) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25693x0_2 : Sum (page 25693) 0 64 7003 := join (a:=0) (n:=32) (m:=32) (z:=35881) (w:=(-28878)) p25693x0_1 p25693x1_2
private theorem p25693x2_3 : Sum (page 25693) 64 32 (-36924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25693x3_4 : Sum (page 25693) 96 32 26159 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25693x4_5 : Sum (page 25693) 128 19 (-9511) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25693x3_5 : Sum (page 25693) 96 51 16648 := join (a:=96) (n:=32) (m:=19) (z:=26159) (w:=(-9511)) p25693x3_4 p25693x4_5
private theorem p25693x2_5 : Sum (page 25693) 64 83 (-20276) := join (a:=64) (n:=32) (m:=51) (z:=(-36924)) (w:=16648) p25693x2_3 p25693x3_5
private theorem p25693x0_5 : Sum (page 25693) 0 147 (-13273) := join (a:=0) (n:=64) (m:=83) (z:=7003) (w:=(-20276)) p25693x0_2 p25693x2_5
private theorem r25693 : Mixed 25693 25694 := rect_one (certify (K:=258) (blocks:=147) (s:=(-142)) (t:=(-13273)) (by decide +kernel) s25693x0_2 p25693x0_5 (by decide +kernel))
private theorem g25693 : Mixed 25694 25703 := from_sparse (skip_interval (n:=9) (w:=0x2018103e02038801202) (by decide +kernel))
private theorem s25703x0_1 : Sum (candidate 25703) 1 192 (-1125) := checked (by decide +kernel)
private theorem s25703x1_2 : Sum (candidate 25703) 193 66 965 := checked (by decide +kernel)
private theorem s25703x0_2 : Sum (candidate 25703) 1 258 (-160) := join (a:=1) (n:=192) (m:=66) (z:=(-1125)) (w:=965) s25703x0_1 s25703x1_2
private theorem p25703x0_1 : Sum (page 25703) 0 32 35799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25703x1_2 : Sum (page 25703) 32 32 (-28843) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25703x0_2 : Sum (page 25703) 0 64 6956 := join (a:=0) (n:=32) (m:=32) (z:=35799) (w:=(-28843)) p25703x0_1 p25703x1_2
private theorem p25703x2_3 : Sum (page 25703) 64 32 (-36892) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25703x3_4 : Sum (page 25703) 96 32 26169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25703x4_5 : Sum (page 25703) 128 19 (-9488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25703x3_5 : Sum (page 25703) 96 51 16681 := join (a:=96) (n:=32) (m:=19) (z:=26169) (w:=(-9488)) p25703x3_4 p25703x4_5
private theorem p25703x2_5 : Sum (page 25703) 64 83 (-20211) := join (a:=64) (n:=32) (m:=51) (z:=(-36892)) (w:=16681) p25703x2_3 p25703x3_5
private theorem p25703x0_5 : Sum (page 25703) 0 147 (-13255) := join (a:=0) (n:=64) (m:=83) (z:=6956) (w:=(-20211)) p25703x0_2 p25703x2_5
private theorem r25703 : Mixed 25703 25704 := rect_one (certify (K:=258) (blocks:=147) (s:=(-160)) (t:=(-13255)) (by decide +kernel) s25703x0_2 p25703x0_5 (by decide +kernel))
private theorem g25703 : Mixed 25704 25717 := from_sparse (skip_interval (n:=13) (w:=0x4028081210038085e04018080a08) (by decide +kernel))
private theorem s25717x0_1 : Sum (candidate 25717) 1 192 (-1166) := checked (by decide +kernel)
private theorem s25717x1_2 : Sum (candidate 25717) 193 66 1009 := checked (by decide +kernel)
private theorem s25717x0_2 : Sum (candidate 25717) 1 258 (-157) := join (a:=1) (n:=192) (m:=66) (z:=(-1166)) (w:=1009) s25717x0_1 s25717x1_2
private theorem p25717x0_1 : Sum (page 25717) 0 32 35776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25717x1_2 : Sum (page 25717) 32 32 (-28863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25717x0_2 : Sum (page 25717) 0 64 6913 := join (a:=0) (n:=32) (m:=32) (z:=35776) (w:=(-28863)) p25717x0_1 p25717x1_2
private theorem p25717x2_3 : Sum (page 25717) 64 32 (-36837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25717x3_4 : Sum (page 25717) 96 32 26143 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25717x4_5 : Sum (page 25717) 128 19 (-9477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25717x3_5 : Sum (page 25717) 96 51 16666 := join (a:=96) (n:=32) (m:=19) (z:=26143) (w:=(-9477)) p25717x3_4 p25717x4_5
private theorem p25717x2_5 : Sum (page 25717) 64 83 (-20171) := join (a:=64) (n:=32) (m:=51) (z:=(-36837)) (w:=16666) p25717x2_3 p25717x3_5
private theorem p25717x0_5 : Sum (page 25717) 0 147 (-13258) := join (a:=0) (n:=64) (m:=83) (z:=6913) (w:=(-20171)) p25717x0_2 p25717x2_5
private theorem r25717 : Mixed 25717 25718 := rect_one (certify (K:=258) (blocks:=147) (s:=(-157)) (t:=(-13258)) (by decide +kernel) s25717x0_2 p25717x0_5 (by decide +kernel))
private theorem g25717 : Mixed 25718 25733 := from_sparse (skip_interval (n:=15) (w:=0x10360205a001a02018103a022c8200602) (by decide +kernel))
private theorem s25733x0_1 : Sum (candidate 25733) 1 192 (-1160) := checked (by decide +kernel)
private theorem s25733x1_2 : Sum (candidate 25733) 193 66 967 := checked (by decide +kernel)
private theorem s25733x0_2 : Sum (candidate 25733) 1 258 (-193) := join (a:=1) (n:=192) (m:=66) (z:=(-1160)) (w:=967) s25733x0_1 s25733x1_2
private theorem p25733x0_1 : Sum (page 25733) 0 32 35836 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25733x1_2 : Sum (page 25733) 32 32 (-28830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25733x0_2 : Sum (page 25733) 0 64 7006 := join (a:=0) (n:=32) (m:=32) (z:=35836) (w:=(-28830)) p25733x0_1 p25733x1_2
private theorem p25733x2_3 : Sum (page 25733) 64 32 (-36815) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25733x3_4 : Sum (page 25733) 96 32 26050 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25733x4_5 : Sum (page 25733) 128 19 (-9463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25733x3_5 : Sum (page 25733) 96 51 16587 := join (a:=96) (n:=32) (m:=19) (z:=26050) (w:=(-9463)) p25733x3_4 p25733x4_5
private theorem p25733x2_5 : Sum (page 25733) 64 83 (-20228) := join (a:=64) (n:=32) (m:=51) (z:=(-36815)) (w:=16587) p25733x2_3 p25733x3_5
private theorem p25733x0_5 : Sum (page 25733) 0 147 (-13222) := join (a:=0) (n:=64) (m:=83) (z:=7006) (w:=(-20228)) p25733x0_2 p25733x2_5
private theorem r25733 : Mixed 25733 25734 := rect_one (certify (K:=258) (blocks:=147) (s:=(-193)) (t:=(-13222)) (by decide +kernel) s25733x0_2 p25733x0_5 (by decide +kernel))
private theorem g25733 : Mixed 25734 25741 := from_sparse (skip_interval (n:=7) (w:=0x100e02018200a02) (by decide +kernel))
private theorem s25741x0_1 : Sum (candidate 25741) 1 192 (-1141) := checked (by decide +kernel)
private theorem s25741x1_2 : Sum (candidate 25741) 193 66 927 := checked (by decide +kernel)
private theorem s25741x0_2 : Sum (candidate 25741) 1 258 (-214) := join (a:=1) (n:=192) (m:=66) (z:=(-1141)) (w:=927) s25741x0_1 s25741x1_2
private theorem p25741x0_1 : Sum (page 25741) 0 32 35739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25741x1_2 : Sum (page 25741) 32 32 (-28842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25741x0_2 : Sum (page 25741) 0 64 6897 := join (a:=0) (n:=32) (m:=32) (z:=35739) (w:=(-28842)) p25741x0_1 p25741x1_2
private theorem p25741x2_3 : Sum (page 25741) 64 32 (-36753) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25741x3_4 : Sum (page 25741) 96 32 26111 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25741x4_5 : Sum (page 25741) 128 19 (-9456) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25741x3_5 : Sum (page 25741) 96 51 16655 := join (a:=96) (n:=32) (m:=19) (z:=26111) (w:=(-9456)) p25741x3_4 p25741x4_5
private theorem p25741x2_5 : Sum (page 25741) 64 83 (-20098) := join (a:=64) (n:=32) (m:=51) (z:=(-36753)) (w:=16655) p25741x2_3 p25741x3_5
private theorem p25741x0_5 : Sum (page 25741) 0 147 (-13201) := join (a:=0) (n:=64) (m:=83) (z:=6897) (w:=(-20098)) p25741x0_2 p25741x2_5
private theorem r25741 : Mixed 25741 25742 := rect_one (certify (K:=258) (blocks:=147) (s:=(-214)) (t:=(-13201)) (by decide +kernel) s25741x0_2 p25741x0_5 (by decide +kernel))
private theorem g25741 : Mixed 25742 25747 := from_sparse (skip_interval (n:=5) (w:=0x2028400602) (by decide +kernel))
private theorem s25747x0_1 : Sum (candidate 25747) 1 192 (-1101) := checked (by decide +kernel)
private theorem s25747x1_2 : Sum (candidate 25747) 193 66 989 := checked (by decide +kernel)
private theorem s25747x0_2 : Sum (candidate 25747) 1 258 (-112) := join (a:=1) (n:=192) (m:=66) (z:=(-1101)) (w:=989) s25747x0_1 s25747x1_2
private theorem p25747x0_1 : Sum (page 25747) 0 32 35770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25747x1_2 : Sum (page 25747) 32 32 (-28812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25747x0_2 : Sum (page 25747) 0 64 6958 := join (a:=0) (n:=32) (m:=32) (z:=35770) (w:=(-28812)) p25747x0_1 p25747x1_2
private theorem p25747x2_3 : Sum (page 25747) 64 32 (-36823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25747x3_4 : Sum (page 25747) 96 32 26096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25747x4_5 : Sum (page 25747) 128 19 (-9534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25747x3_5 : Sum (page 25747) 96 51 16562 := join (a:=96) (n:=32) (m:=19) (z:=26096) (w:=(-9534)) p25747x3_4 p25747x4_5
private theorem p25747x2_5 : Sum (page 25747) 64 83 (-20261) := join (a:=64) (n:=32) (m:=51) (z:=(-36823)) (w:=16562) p25747x2_3 p25747x3_5
private theorem p25747x0_5 : Sum (page 25747) 0 147 (-13303) := join (a:=0) (n:=64) (m:=83) (z:=6958) (w:=(-20261)) p25747x0_2 p25747x2_5
private theorem r25747 : Mixed 25747 25748 := rect_one (certify (K:=258) (blocks:=147) (s:=(-112)) (t:=(-13303)) (by decide +kernel) s25747x0_2 p25747x0_5 (by decide +kernel))
private theorem g25747 : Mixed 25748 25759 := from_sparse (skip_interval (n:=11) (w:=0x85604018080e08058081204) (by decide +kernel))
private theorem s25759x0_1 : Sum (candidate 25759) 1 192 (-1103) := checked (by decide +kernel)
private theorem s25759x1_2 : Sum (candidate 25759) 193 65 1036 := checked (by decide +kernel)
private theorem s25759x0_2 : Sum (candidate 25759) 1 257 (-67) := join (a:=1) (n:=192) (m:=65) (z:=(-1103)) (w:=1036) s25759x0_1 s25759x1_2
private theorem p25759x0_1 : Sum (page 25759) 0 32 35637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25759x1_2 : Sum (page 25759) 32 32 (-28779) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25759x0_2 : Sum (page 25759) 0 64 6858 := join (a:=0) (n:=32) (m:=32) (z:=35637) (w:=(-28779)) p25759x0_1 p25759x1_2
private theorem p25759x2_3 : Sum (page 25759) 64 32 (-36754) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25759x3_4 : Sum (page 25759) 96 32 26083 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25759x4_5 : Sum (page 25759) 128 19 (-9483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25759x3_5 : Sum (page 25759) 96 51 16600 := join (a:=96) (n:=32) (m:=19) (z:=26083) (w:=(-9483)) p25759x3_4 p25759x4_5
private theorem p25759x2_5 : Sum (page 25759) 64 83 (-20154) := join (a:=64) (n:=32) (m:=51) (z:=(-36754)) (w:=16600) p25759x2_3 p25759x3_5
private theorem p25759x0_5 : Sum (page 25759) 0 147 (-13296) := join (a:=0) (n:=64) (m:=83) (z:=6858) (w:=(-20154)) p25759x0_2 p25759x2_5
private theorem r25759 : Mixed 25759 25760 := rect_one (certify (K:=257) (blocks:=147) (s:=(-67)) (t:=(-13296)) (by decide +kernel) s25759x0_2 p25759x0_5 (by decide +kernel))
private theorem g25759 : Mixed 25760 25763 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s25763x0_1 : Sum (candidate 25763) 1 192 (-1182) := checked (by decide +kernel)
private theorem s25763x1_2 : Sum (candidate 25763) 193 65 1075 := checked (by decide +kernel)
private theorem s25763x0_2 : Sum (candidate 25763) 1 257 (-107) := join (a:=1) (n:=192) (m:=65) (z:=(-1182)) (w:=1075) s25763x0_1 s25763x1_2
private theorem p25763x0_1 : Sum (page 25763) 0 32 35745 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25763x1_2 : Sum (page 25763) 32 32 (-28871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25763x0_2 : Sum (page 25763) 0 64 6874 := join (a:=0) (n:=32) (m:=32) (z:=35745) (w:=(-28871)) p25763x0_1 p25763x1_2
private theorem p25763x2_3 : Sum (page 25763) 64 32 (-36734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25763x3_4 : Sum (page 25763) 96 32 26102 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25763x4_5 : Sum (page 25763) 128 19 (-9498) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25763x3_5 : Sum (page 25763) 96 51 16604 := join (a:=96) (n:=32) (m:=19) (z:=26102) (w:=(-9498)) p25763x3_4 p25763x4_5
private theorem p25763x2_5 : Sum (page 25763) 64 83 (-20130) := join (a:=64) (n:=32) (m:=51) (z:=(-36734)) (w:=16604) p25763x2_3 p25763x3_5
private theorem p25763x0_5 : Sum (page 25763) 0 147 (-13256) := join (a:=0) (n:=64) (m:=83) (z:=6874) (w:=(-20130)) p25763x0_2 p25763x2_5
private theorem r25763 : Mixed 25763 25764 := rect_one (certify (K:=257) (blocks:=147) (s:=(-107)) (t:=(-13256)) (by decide +kernel) s25763x0_2 p25763x0_5 (by decide +kernel))
private theorem g25763 : Mixed 25764 25771 := from_sparse (skip_interval (n:=7) (w:=0x89208048080a04) (by decide +kernel))
private theorem s25771x0_1 : Sum (candidate 25771) 1 192 (-1218) := checked (by decide +kernel)
private theorem s25771x1_2 : Sum (candidate 25771) 193 67 972 := checked (by decide +kernel)
private theorem s25771x0_2 : Sum (candidate 25771) 1 259 (-246) := join (a:=1) (n:=192) (m:=67) (z:=(-1218)) (w:=972) s25771x0_1 s25771x1_2
private theorem p25771x0_1 : Sum (page 25771) 0 32 35709 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25771x1_2 : Sum (page 25771) 32 32 (-28749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25771x0_2 : Sum (page 25771) 0 64 6960 := join (a:=0) (n:=32) (m:=32) (z:=35709) (w:=(-28749)) p25771x0_1 p25771x1_2
private theorem p25771x2_3 : Sum (page 25771) 64 32 (-36792) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25771x3_4 : Sum (page 25771) 96 32 26086 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25771x4_5 : Sum (page 25771) 128 18 (-13878) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25771x3_5 : Sum (page 25771) 96 50 12208 := join (a:=96) (n:=32) (m:=18) (z:=26086) (w:=(-13878)) p25771x3_4 p25771x4_5
private theorem p25771x2_5 : Sum (page 25771) 64 82 (-24584) := join (a:=64) (n:=32) (m:=50) (z:=(-36792)) (w:=12208) p25771x2_3 p25771x3_5
private theorem p25771x0_5 : Sum (page 25771) 0 146 (-17624) := join (a:=0) (n:=64) (m:=82) (z:=6960) (w:=(-24584)) p25771x0_2 p25771x2_5
private theorem r25771 : Mixed 25771 25772 := rect_one (certify (K:=259) (blocks:=146) (s:=(-246)) (t:=(-17624)) (by decide +kernel) s25771x0_2 p25771x0_5 (by decide +kernel))
private theorem g25771 : Mixed 25772 25793 := from_sparse (skip_interval (n:=21) (w:=0x40018082204358083608098080e04018092a100c8080604) (by decide +kernel))
private theorem s25793x0_1 : Sum (candidate 25793) 1 192 (-1256) := checked (by decide +kernel)
private theorem s25793x1_2 : Sum (candidate 25793) 193 67 968 := checked (by decide +kernel)
private theorem s25793x0_2 : Sum (candidate 25793) 1 259 (-288) := join (a:=1) (n:=192) (m:=67) (z:=(-1256)) (w:=968) s25793x0_1 s25793x1_2
private theorem p25793x0_1 : Sum (page 25793) 0 32 35714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25793x1_2 : Sum (page 25793) 32 32 (-28877) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25793x0_2 : Sum (page 25793) 0 64 6837 := join (a:=0) (n:=32) (m:=32) (z:=35714) (w:=(-28877)) p25793x0_1 p25793x1_2
private theorem p25793x2_3 : Sum (page 25793) 64 32 (-36684) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25793x3_4 : Sum (page 25793) 96 32 26107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25793x4_5 : Sum (page 25793) 128 18 (-13842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25793x3_5 : Sum (page 25793) 96 50 12265 := join (a:=96) (n:=32) (m:=18) (z:=26107) (w:=(-13842)) p25793x3_4 p25793x4_5
private theorem p25793x2_5 : Sum (page 25793) 64 82 (-24419) := join (a:=64) (n:=32) (m:=50) (z:=(-36684)) (w:=12265) p25793x2_3 p25793x3_5
private theorem p25793x0_5 : Sum (page 25793) 0 146 (-17582) := join (a:=0) (n:=64) (m:=82) (z:=6837) (w:=(-24419)) p25793x0_2 p25793x2_5
private theorem r25793 : Mixed 25793 25794 := rect_one (certify (K:=259) (blocks:=146) (s:=(-288)) (t:=(-17582)) (by decide +kernel) s25793x0_2 p25793x0_5 (by decide +kernel))
private theorem g25793 : Mixed 25794 25799 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s25799x0_1 : Sum (candidate 25799) 1 192 (-1172) := checked (by decide +kernel)
private theorem s25799x1_2 : Sum (candidate 25799) 193 67 950 := checked (by decide +kernel)
private theorem s25799x0_2 : Sum (candidate 25799) 1 259 (-222) := join (a:=1) (n:=192) (m:=67) (z:=(-1172)) (w:=950) s25799x0_1 s25799x1_2
private theorem p25799x0_1 : Sum (page 25799) 0 32 35606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25799x1_2 : Sum (page 25799) 32 32 (-28759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25799x0_2 : Sum (page 25799) 0 64 6847 := join (a:=0) (n:=32) (m:=32) (z:=35606) (w:=(-28759)) p25799x0_1 p25799x1_2
private theorem p25799x2_3 : Sum (page 25799) 64 32 (-36706) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25799x3_4 : Sum (page 25799) 96 32 26060 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25799x4_5 : Sum (page 25799) 128 18 (-13849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25799x3_5 : Sum (page 25799) 96 50 12211 := join (a:=96) (n:=32) (m:=18) (z:=26060) (w:=(-13849)) p25799x3_4 p25799x4_5
private theorem p25799x2_5 : Sum (page 25799) 64 82 (-24495) := join (a:=64) (n:=32) (m:=50) (z:=(-36706)) (w:=12211) p25799x2_3 p25799x3_5
private theorem p25799x0_5 : Sum (page 25799) 0 146 (-17648) := join (a:=0) (n:=64) (m:=82) (z:=6847) (w:=(-24495)) p25799x0_2 p25799x2_5
private theorem r25799 : Mixed 25799 25800 := rect_one (certify (K:=259) (blocks:=146) (s:=(-222)) (t:=(-17648)) (by decide +kernel) s25799x0_2 p25799x0_5 (by decide +kernel))
private theorem g25799 : Mixed 25800 25801 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s25801x0_1 : Sum (candidate 25801) 1 192 (-1148) := checked (by decide +kernel)
private theorem s25801x1_2 : Sum (candidate 25801) 193 67 890 := checked (by decide +kernel)
private theorem s25801x0_2 : Sum (candidate 25801) 1 259 (-258) := join (a:=1) (n:=192) (m:=67) (z:=(-1148)) (w:=890) s25801x0_1 s25801x1_2
private theorem p25801x0_1 : Sum (page 25801) 0 32 35658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25801x1_2 : Sum (page 25801) 32 32 (-28757) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25801x0_2 : Sum (page 25801) 0 64 6901 := join (a:=0) (n:=32) (m:=32) (z:=35658) (w:=(-28757)) p25801x0_1 p25801x1_2
private theorem p25801x2_3 : Sum (page 25801) 64 32 (-36704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25801x3_4 : Sum (page 25801) 96 32 26048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25801x4_5 : Sum (page 25801) 128 18 (-13857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25801x3_5 : Sum (page 25801) 96 50 12191 := join (a:=96) (n:=32) (m:=18) (z:=26048) (w:=(-13857)) p25801x3_4 p25801x4_5
private theorem p25801x2_5 : Sum (page 25801) 64 82 (-24513) := join (a:=64) (n:=32) (m:=50) (z:=(-36704)) (w:=12191) p25801x2_3 p25801x3_5
private theorem p25801x0_5 : Sum (page 25801) 0 146 (-17612) := join (a:=0) (n:=64) (m:=82) (z:=6901) (w:=(-24513)) p25801x0_2 p25801x2_5
private theorem r25801 : Mixed 25801 25802 := rect_one (certify (K:=259) (blocks:=146) (s:=(-258)) (t:=(-17612)) (by decide +kernel) s25801x0_2 p25801x0_5 (by decide +kernel))
private theorem g25801 : Mixed 25802 25819 := from_sparse (skip_interval (n:=17) (w:=0x2058200602298106a02018410602028101202) (by decide +kernel))
private theorem s25819x0_1 : Sum (candidate 25819) 1 192 (-1167) := checked (by decide +kernel)
private theorem s25819x1_2 : Sum (candidate 25819) 193 67 868 := checked (by decide +kernel)
private theorem s25819x0_2 : Sum (candidate 25819) 1 259 (-299) := join (a:=1) (n:=192) (m:=67) (z:=(-1167)) (w:=868) s25819x0_1 s25819x1_2
private theorem p25819x0_1 : Sum (page 25819) 0 32 35630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25819x1_2 : Sum (page 25819) 32 32 (-28717) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25819x0_2 : Sum (page 25819) 0 64 6913 := join (a:=0) (n:=32) (m:=32) (z:=35630) (w:=(-28717)) p25819x0_1 p25819x1_2
private theorem p25819x2_3 : Sum (page 25819) 64 32 (-36630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25819x3_4 : Sum (page 25819) 96 32 25992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25819x4_5 : Sum (page 25819) 128 18 (-13846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25819x3_5 : Sum (page 25819) 96 50 12146 := join (a:=96) (n:=32) (m:=18) (z:=25992) (w:=(-13846)) p25819x3_4 p25819x4_5
private theorem p25819x2_5 : Sum (page 25819) 64 82 (-24484) := join (a:=64) (n:=32) (m:=50) (z:=(-36630)) (w:=12146) p25819x2_3 p25819x3_5
private theorem p25819x0_5 : Sum (page 25819) 0 146 (-17571) := join (a:=0) (n:=64) (m:=82) (z:=6913) (w:=(-24484)) p25819x0_2 p25819x2_5
private theorem r25819 : Mixed 25819 25820 := rect_one (certify (K:=259) (blocks:=146) (s:=(-299)) (t:=(-17571)) (by decide +kernel) s25819x0_2 p25819x0_5 (by decide +kernel))
private theorem g25819 : Mixed 25820 25841 := from_sparse (skip_interval (n:=21) (w:=0x10288080e04028080608068082e04018083220188081204) (by decide +kernel))
private theorem s25841x0_1 : Sum (candidate 25841) 1 192 (-1096) := checked (by decide +kernel)
private theorem s25841x1_2 : Sum (candidate 25841) 193 66 936 := checked (by decide +kernel)
private theorem s25841x0_2 : Sum (candidate 25841) 1 258 (-160) := join (a:=1) (n:=192) (m:=66) (z:=(-1096)) (w:=936) s25841x0_1 s25841x1_2
private theorem p25841x0_1 : Sum (page 25841) 0 32 35580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25841x1_2 : Sum (page 25841) 32 32 (-28693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25841x0_2 : Sum (page 25841) 0 64 6887 := join (a:=0) (n:=32) (m:=32) (z:=35580) (w:=(-28693)) p25841x0_1 p25841x1_2
private theorem p25841x2_3 : Sum (page 25841) 64 32 (-36662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25841x3_4 : Sum (page 25841) 96 32 25993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25841x4_5 : Sum (page 25841) 128 18 (-13859) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25841x3_5 : Sum (page 25841) 96 50 12134 := join (a:=96) (n:=32) (m:=18) (z:=25993) (w:=(-13859)) p25841x3_4 p25841x4_5
private theorem p25841x2_5 : Sum (page 25841) 64 82 (-24528) := join (a:=64) (n:=32) (m:=50) (z:=(-36662)) (w:=12134) p25841x2_3 p25841x3_5
private theorem p25841x0_5 : Sum (page 25841) 0 146 (-17641) := join (a:=0) (n:=64) (m:=82) (z:=6887) (w:=(-24528)) p25841x0_2 p25841x2_5
private theorem r25841 : Mixed 25841 25842 := rect_one (certify (K:=258) (blocks:=146) (s:=(-160)) (t:=(-17641)) (by decide +kernel) s25841x0_2 p25841x0_5 (by decide +kernel))
private theorem g25841 : Mixed 25842 25847 := from_sparse (skip_interval (n:=5) (w:=0x2018105602) (by decide +kernel))
private theorem s25847x0_1 : Sum (candidate 25847) 1 192 (-1146) := checked (by decide +kernel)
private theorem s25847x1_2 : Sum (candidate 25847) 193 66 912 := checked (by decide +kernel)
private theorem s25847x0_2 : Sum (candidate 25847) 1 258 (-234) := join (a:=1) (n:=192) (m:=66) (z:=(-1146)) (w:=912) s25847x0_1 s25847x1_2
private theorem p25847x0_1 : Sum (page 25847) 0 32 35691 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25847x1_2 : Sum (page 25847) 32 32 (-28696) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25847x0_2 : Sum (page 25847) 0 64 6995 := join (a:=0) (n:=32) (m:=32) (z:=35691) (w:=(-28696)) p25847x0_1 p25847x1_2
private theorem p25847x2_3 : Sum (page 25847) 64 32 (-36659) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25847x3_4 : Sum (page 25847) 96 32 25983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25847x4_5 : Sum (page 25847) 128 18 (-13886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25847x3_5 : Sum (page 25847) 96 50 12097 := join (a:=96) (n:=32) (m:=18) (z:=25983) (w:=(-13886)) p25847x3_4 p25847x4_5
private theorem p25847x2_5 : Sum (page 25847) 64 82 (-24562) := join (a:=64) (n:=32) (m:=50) (z:=(-36659)) (w:=12097) p25847x2_3 p25847x3_5
private theorem p25847x0_5 : Sum (page 25847) 0 146 (-17567) := join (a:=0) (n:=64) (m:=82) (z:=6995) (w:=(-24562)) p25847x0_2 p25847x2_5
private theorem r25847 : Mixed 25847 25848 := rect_one (certify (K:=258) (blocks:=146) (s:=(-234)) (t:=(-17567)) (by decide +kernel) s25847x0_2 p25847x0_5 (by decide +kernel))
private theorem g25847 : Mixed 25848 25849 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s25849x0_1 : Sum (candidate 25849) 1 192 (-1173) := checked (by decide +kernel)
private theorem s25849x1_2 : Sum (candidate 25849) 193 66 916 := checked (by decide +kernel)
private theorem s25849x0_2 : Sum (candidate 25849) 1 258 (-257) := join (a:=1) (n:=192) (m:=66) (z:=(-1173)) (w:=916) s25849x0_1 s25849x1_2
private theorem p25849x0_1 : Sum (page 25849) 0 32 35660 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25849x1_2 : Sum (page 25849) 32 32 (-28631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25849x0_2 : Sum (page 25849) 0 64 7029 := join (a:=0) (n:=32) (m:=32) (z:=35660) (w:=(-28631)) p25849x0_1 p25849x1_2
private theorem p25849x2_3 : Sum (page 25849) 64 32 (-36694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25849x3_4 : Sum (page 25849) 96 32 25993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25849x4_5 : Sum (page 25849) 128 18 (-13872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25849x3_5 : Sum (page 25849) 96 50 12121 := join (a:=96) (n:=32) (m:=18) (z:=25993) (w:=(-13872)) p25849x3_4 p25849x4_5
private theorem p25849x2_5 : Sum (page 25849) 64 82 (-24573) := join (a:=64) (n:=32) (m:=50) (z:=(-36694)) (w:=12121) p25849x2_3 p25849x3_5
private theorem p25849x0_5 : Sum (page 25849) 0 146 (-17544) := join (a:=0) (n:=64) (m:=82) (z:=7029) (w:=(-24573)) p25849x0_2 p25849x2_5
private theorem r25849 : Mixed 25849 25850 := rect_one (certify (K:=258) (blocks:=146) (s:=(-257)) (t:=(-17544)) (by decide +kernel) s25849x0_2 p25849x0_5 (by decide +kernel))
private theorem g25849 : Mixed 25850 25867 := from_sparse (skip_interval (n:=17) (w:=0x2028200602058102602049940a02338100602) (by decide +kernel))
private theorem s25867x0_1 : Sum (candidate 25867) 1 192 (-1110) := checked (by decide +kernel)
private theorem s25867x1_2 : Sum (candidate 25867) 193 66 833 := checked (by decide +kernel)
private theorem s25867x0_2 : Sum (candidate 25867) 1 258 (-277) := join (a:=1) (n:=192) (m:=66) (z:=(-1110)) (w:=833) s25867x0_1 s25867x1_2
private theorem p25867x0_1 : Sum (page 25867) 0 32 35630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25867x1_2 : Sum (page 25867) 32 32 (-28715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25867x0_2 : Sum (page 25867) 0 64 6915 := join (a:=0) (n:=32) (m:=32) (z:=35630) (w:=(-28715)) p25867x0_1 p25867x1_2
private theorem p25867x2_3 : Sum (page 25867) 64 32 (-36640) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25867x3_4 : Sum (page 25867) 96 32 26013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25867x4_5 : Sum (page 25867) 128 18 (-13812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25867x3_5 : Sum (page 25867) 96 50 12201 := join (a:=96) (n:=32) (m:=18) (z:=26013) (w:=(-13812)) p25867x3_4 p25867x4_5
private theorem p25867x2_5 : Sum (page 25867) 64 82 (-24439) := join (a:=64) (n:=32) (m:=50) (z:=(-36640)) (w:=12201) p25867x2_3 p25867x3_5
private theorem p25867x0_5 : Sum (page 25867) 0 146 (-17524) := join (a:=0) (n:=64) (m:=82) (z:=6915) (w:=(-24439)) p25867x0_2 p25867x2_5
private theorem r25867 : Mixed 25867 25868 := rect_one (certify (K:=258) (blocks:=146) (s:=(-277)) (t:=(-17524)) (by decide +kernel) s25867x0_2 p25867x0_5 (by decide +kernel))
private theorem g25867 : Mixed 25868 25873 := from_sparse (skip_interval (n:=5) (w:=0x10148080604) (by decide +kernel))
private theorem s25873x0_1 : Sum (candidate 25873) 1 192 (-1201) := checked (by decide +kernel)
private theorem s25873x1_2 : Sum (candidate 25873) 193 66 889 := checked (by decide +kernel)
private theorem s25873x0_2 : Sum (candidate 25873) 1 258 (-312) := join (a:=1) (n:=192) (m:=66) (z:=(-1201)) (w:=889) s25873x0_1 s25873x1_2
private theorem p25873x0_1 : Sum (page 25873) 0 32 35616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25873x1_2 : Sum (page 25873) 32 32 (-28740) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25873x0_2 : Sum (page 25873) 0 64 6876 := join (a:=0) (n:=32) (m:=32) (z:=35616) (w:=(-28740)) p25873x0_1 p25873x1_2
private theorem p25873x2_3 : Sum (page 25873) 64 32 (-36626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25873x3_4 : Sum (page 25873) 96 32 26042 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25873x4_5 : Sum (page 25873) 128 18 (-13781) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25873x3_5 : Sum (page 25873) 96 50 12261 := join (a:=96) (n:=32) (m:=18) (z:=26042) (w:=(-13781)) p25873x3_4 p25873x4_5
private theorem p25873x2_5 : Sum (page 25873) 64 82 (-24365) := join (a:=64) (n:=32) (m:=50) (z:=(-36626)) (w:=12261) p25873x2_3 p25873x3_5
private theorem p25873x0_5 : Sum (page 25873) 0 146 (-17489) := join (a:=0) (n:=64) (m:=82) (z:=6876) (w:=(-24365)) p25873x0_2 p25873x2_5
private theorem r25873 : Mixed 25873 25874 := rect_one (certify (K:=258) (blocks:=146) (s:=(-312)) (t:=(-17489)) (by decide +kernel) s25873x0_2 p25873x0_5 (by decide +kernel))
private theorem g25873 : Mixed 25874 25889 := from_sparse (skip_interval (n:=15) (w:=0x800602028101602018200e02388101202) (by decide +kernel))
private theorem s25889x0_1 : Sum (candidate 25889) 1 192 (-1188) := checked (by decide +kernel)
private theorem s25889x1_2 : Sum (candidate 25889) 193 66 895 := checked (by decide +kernel)
private theorem s25889x0_2 : Sum (candidate 25889) 1 258 (-293) := join (a:=1) (n:=192) (m:=66) (z:=(-1188)) (w:=895) s25889x0_1 s25889x1_2
private theorem p25889x0_1 : Sum (page 25889) 0 32 35619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25889x1_2 : Sum (page 25889) 32 32 (-28673) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25889x0_2 : Sum (page 25889) 0 64 6946 := join (a:=0) (n:=32) (m:=32) (z:=35619) (w:=(-28673)) p25889x0_1 p25889x1_2
private theorem p25889x2_3 : Sum (page 25889) 64 32 (-36588) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25889x3_4 : Sum (page 25889) 96 32 25936 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25889x4_5 : Sum (page 25889) 128 18 (-13802) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25889x3_5 : Sum (page 25889) 96 50 12134 := join (a:=96) (n:=32) (m:=18) (z:=25936) (w:=(-13802)) p25889x3_4 p25889x4_5
private theorem p25889x2_5 : Sum (page 25889) 64 82 (-24454) := join (a:=64) (n:=32) (m:=50) (z:=(-36588)) (w:=12134) p25889x2_3 p25889x3_5
private theorem p25889x0_5 : Sum (page 25889) 0 146 (-17508) := join (a:=0) (n:=64) (m:=82) (z:=6946) (w:=(-24454)) p25889x0_2 p25889x2_5
private theorem r25889 : Mixed 25889 25890 := rect_one (certify (K:=258) (blocks:=146) (s:=(-293)) (t:=(-17508)) (by decide +kernel) s25889x0_2 p25889x0_5 (by decide +kernel))
private theorem g25889 : Mixed 25890 25903 := from_sparse (skip_interval (n:=13) (w:=0x21d8100602098200a020d8102202) (by decide +kernel))
private theorem s25903x0_1 : Sum (candidate 25903) 1 192 (-1034) := checked (by decide +kernel)
private theorem s25903x1_2 : Sum (candidate 25903) 193 66 890 := checked (by decide +kernel)
private theorem s25903x0_2 : Sum (candidate 25903) 1 258 (-144) := join (a:=1) (n:=192) (m:=66) (z:=(-1034)) (w:=890) s25903x0_1 s25903x1_2
private theorem p25903x0_1 : Sum (page 25903) 0 32 35552 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25903x1_2 : Sum (page 25903) 32 32 (-28675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25903x0_2 : Sum (page 25903) 0 64 6877 := join (a:=0) (n:=32) (m:=32) (z:=35552) (w:=(-28675)) p25903x0_1 p25903x1_2
private theorem p25903x2_3 : Sum (page 25903) 64 32 (-36629) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25903x3_4 : Sum (page 25903) 96 32 25900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25903x4_5 : Sum (page 25903) 128 18 (-13805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25903x3_5 : Sum (page 25903) 96 50 12095 := join (a:=96) (n:=32) (m:=18) (z:=25900) (w:=(-13805)) p25903x3_4 p25903x4_5
private theorem p25903x2_5 : Sum (page 25903) 64 82 (-24534) := join (a:=64) (n:=32) (m:=50) (z:=(-36629)) (w:=12095) p25903x2_3 p25903x3_5
private theorem p25903x0_5 : Sum (page 25903) 0 146 (-17657) := join (a:=0) (n:=64) (m:=82) (z:=6877) (w:=(-24534)) p25903x0_2 p25903x2_5
private theorem r25903 : Mixed 25903 25904 := rect_one (certify (K:=258) (blocks:=146) (s:=(-144)) (t:=(-17657)) (by decide +kernel) s25903x0_2 p25903x0_5 (by decide +kernel))
private theorem g25903 : Mixed 25904 25913 := from_sparse (skip_interval (n:=9) (w:=0x8048081a04038080610) (by decide +kernel))
private theorem s25913x0_1 : Sum (candidate 25913) 1 192 (-1191) := checked (by decide +kernel)
private theorem s25913x1_2 : Sum (candidate 25913) 193 66 896 := checked (by decide +kernel)
private theorem s25913x0_2 : Sum (candidate 25913) 1 258 (-295) := join (a:=1) (n:=192) (m:=66) (z:=(-1191)) (w:=896) s25913x0_1 s25913x1_2
private theorem p25913x0_1 : Sum (page 25913) 0 32 35518 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25913x1_2 : Sum (page 25913) 32 32 (-28595) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25913x0_2 : Sum (page 25913) 0 64 6923 := join (a:=0) (n:=32) (m:=32) (z:=35518) (w:=(-28595)) p25913x0_1 p25913x1_2
private theorem p25913x2_3 : Sum (page 25913) 64 32 (-36564) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25913x3_4 : Sum (page 25913) 96 32 25899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25913x4_5 : Sum (page 25913) 128 18 (-13764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25913x3_5 : Sum (page 25913) 96 50 12135 := join (a:=96) (n:=32) (m:=18) (z:=25899) (w:=(-13764)) p25913x3_4 p25913x4_5
private theorem p25913x2_5 : Sum (page 25913) 64 82 (-24429) := join (a:=64) (n:=32) (m:=50) (z:=(-36564)) (w:=12135) p25913x2_3 p25913x3_5
private theorem p25913x0_5 : Sum (page 25913) 0 146 (-17506) := join (a:=0) (n:=64) (m:=82) (z:=6923) (w:=(-24429)) p25913x0_2 p25913x2_5
private theorem r25913 : Mixed 25913 25914 := rect_one (certify (K:=258) (blocks:=146) (s:=(-295)) (t:=(-17506)) (by decide +kernel) s25913x0_2 p25913x0_5 (by decide +kernel))
private theorem g25913 : Mixed 25914 25919 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s25919x0_1 : Sum (candidate 25919) 1 192 (-1166) := checked (by decide +kernel)
private theorem s25919x1_2 : Sum (candidate 25919) 193 66 897 := checked (by decide +kernel)
private theorem s25919x0_2 : Sum (candidate 25919) 1 258 (-269) := join (a:=1) (n:=192) (m:=66) (z:=(-1166)) (w:=897) s25919x0_1 s25919x1_2
private theorem p25919x0_1 : Sum (page 25919) 0 32 35577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25919x1_2 : Sum (page 25919) 32 32 (-28607) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25919x0_2 : Sum (page 25919) 0 64 6970 := join (a:=0) (n:=32) (m:=32) (z:=35577) (w:=(-28607)) p25919x0_1 p25919x1_2
private theorem p25919x2_3 : Sum (page 25919) 64 32 (-36592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25919x3_4 : Sum (page 25919) 96 32 25900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25919x4_5 : Sum (page 25919) 128 18 (-13810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25919x3_5 : Sum (page 25919) 96 50 12090 := join (a:=96) (n:=32) (m:=18) (z:=25900) (w:=(-13810)) p25919x3_4 p25919x4_5
private theorem p25919x2_5 : Sum (page 25919) 64 82 (-24502) := join (a:=64) (n:=32) (m:=50) (z:=(-36592)) (w:=12090) p25919x2_3 p25919x3_5
private theorem p25919x0_5 : Sum (page 25919) 0 146 (-17532) := join (a:=0) (n:=64) (m:=82) (z:=6970) (w:=(-24502)) p25919x0_2 p25919x2_5
private theorem r25919 : Mixed 25919 25920 := rect_one (certify (K:=258) (blocks:=146) (s:=(-269)) (t:=(-17532)) (by decide +kernel) s25919x0_2 p25919x0_5 (by decide +kernel))
private theorem g25919 : Mixed 25920 25931 := from_sparse (skip_interval (n:=11) (w:=0x81208058083204018086240) (by decide +kernel))
private theorem s25931x0_1 : Sum (candidate 25931) 1 192 (-1190) := checked (by decide +kernel)
private theorem s25931x1_2 : Sum (candidate 25931) 193 65 936 := checked (by decide +kernel)
private theorem s25931x0_2 : Sum (candidate 25931) 1 257 (-254) := join (a:=1) (n:=192) (m:=65) (z:=(-1190)) (w:=936) s25931x0_1 s25931x1_2
private theorem p25931x0_1 : Sum (page 25931) 0 32 35482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25931x1_2 : Sum (page 25931) 32 32 (-28623) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25931x0_2 : Sum (page 25931) 0 64 6859 := join (a:=0) (n:=32) (m:=32) (z:=35482) (w:=(-28623)) p25931x0_1 p25931x1_2
private theorem p25931x2_3 : Sum (page 25931) 64 32 (-36474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25931x3_4 : Sum (page 25931) 96 32 25946 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25931x4_5 : Sum (page 25931) 128 18 (-13809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25931x3_5 : Sum (page 25931) 96 50 12137 := join (a:=96) (n:=32) (m:=18) (z:=25946) (w:=(-13809)) p25931x3_4 p25931x4_5
private theorem p25931x2_5 : Sum (page 25931) 64 82 (-24337) := join (a:=64) (n:=32) (m:=50) (z:=(-36474)) (w:=12137) p25931x2_3 p25931x3_5
private theorem p25931x0_5 : Sum (page 25931) 0 146 (-17478) := join (a:=0) (n:=64) (m:=82) (z:=6859) (w:=(-24337)) p25931x0_2 p25931x2_5
private theorem r25931 : Mixed 25931 25932 := rect_one (certify (K:=257) (blocks:=146) (s:=(-254)) (t:=(-17478)) (by decide +kernel) s25931x0_2 p25931x0_5 (by decide +kernel))
private theorem g25931 : Mixed 25932 25933 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s25933x0_1 : Sum (candidate 25933) 1 192 (-1192) := checked (by decide +kernel)
private theorem s25933x1_2 : Sum (candidate 25933) 193 65 909 := checked (by decide +kernel)
private theorem s25933x0_2 : Sum (candidate 25933) 1 257 (-283) := join (a:=1) (n:=192) (m:=65) (z:=(-1192)) (w:=909) s25933x0_1 s25933x1_2
private theorem p25933x0_1 : Sum (page 25933) 0 32 35485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25933x1_2 : Sum (page 25933) 32 32 (-28624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25933x0_2 : Sum (page 25933) 0 64 6861 := join (a:=0) (n:=32) (m:=32) (z:=35485) (w:=(-28624)) p25933x0_1 p25933x1_2
private theorem p25933x2_3 : Sum (page 25933) 64 32 (-36459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25933x3_4 : Sum (page 25933) 96 32 25958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25933x4_5 : Sum (page 25933) 128 18 (-13809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25933x3_5 : Sum (page 25933) 96 50 12149 := join (a:=96) (n:=32) (m:=18) (z:=25958) (w:=(-13809)) p25933x3_4 p25933x4_5
private theorem p25933x2_5 : Sum (page 25933) 64 82 (-24310) := join (a:=64) (n:=32) (m:=50) (z:=(-36459)) (w:=12149) p25933x2_3 p25933x3_5
private theorem p25933x0_5 : Sum (page 25933) 0 146 (-17449) := join (a:=0) (n:=64) (m:=82) (z:=6861) (w:=(-24310)) p25933x0_2 p25933x2_5
private theorem r25933 : Mixed 25933 25934 := rect_one (certify (K:=257) (blocks:=146) (s:=(-283)) (t:=(-17449)) (by decide +kernel) s25933x0_2 p25933x0_5 (by decide +kernel))
private theorem g25933 : Mixed 25934 25939 := from_sparse (skip_interval (n:=5) (w:=0x2128400602) (by decide +kernel))
private theorem s25939x0_1 : Sum (candidate 25939) 1 192 (-1206) := checked (by decide +kernel)
private theorem s25939x1_2 : Sum (candidate 25939) 193 65 907 := checked (by decide +kernel)
private theorem s25939x0_2 : Sum (candidate 25939) 1 257 (-299) := join (a:=1) (n:=192) (m:=65) (z:=(-1206)) (w:=907) s25939x0_1 s25939x1_2
private theorem p25939x0_1 : Sum (page 25939) 0 32 35561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25939x1_2 : Sum (page 25939) 32 32 (-28660) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25939x0_2 : Sum (page 25939) 0 64 6901 := join (a:=0) (n:=32) (m:=32) (z:=35561) (w:=(-28660)) p25939x0_1 p25939x1_2
private theorem p25939x2_3 : Sum (page 25939) 64 32 (-36465) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25939x3_4 : Sum (page 25939) 96 32 25952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25939x4_5 : Sum (page 25939) 128 18 (-13821) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25939x3_5 : Sum (page 25939) 96 50 12131 := join (a:=96) (n:=32) (m:=18) (z:=25952) (w:=(-13821)) p25939x3_4 p25939x4_5
private theorem p25939x2_5 : Sum (page 25939) 64 82 (-24334) := join (a:=64) (n:=32) (m:=50) (z:=(-36465)) (w:=12131) p25939x2_3 p25939x3_5
private theorem p25939x0_5 : Sum (page 25939) 0 146 (-17433) := join (a:=0) (n:=64) (m:=82) (z:=6901) (w:=(-24334)) p25939x0_2 p25939x2_5
private theorem r25939 : Mixed 25939 25940 := rect_one (certify (K:=257) (blocks:=146) (s:=(-299)) (t:=(-17433)) (by decide +kernel) s25939x0_2 p25939x0_5 (by decide +kernel))
private theorem g25939 : Mixed 25940 25943 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s25943x0_1 : Sum (candidate 25943) 1 192 (-1202) := checked (by decide +kernel)
private theorem s25943x1_2 : Sum (candidate 25943) 193 65 931 := checked (by decide +kernel)
private theorem s25943x0_2 : Sum (candidate 25943) 1 257 (-271) := join (a:=1) (n:=192) (m:=65) (z:=(-1202)) (w:=931) s25943x0_1 s25943x1_2
private theorem p25943x0_1 : Sum (page 25943) 0 32 35435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25943x1_2 : Sum (page 25943) 32 32 (-28595) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25943x0_2 : Sum (page 25943) 0 64 6840 := join (a:=0) (n:=32) (m:=32) (z:=35435) (w:=(-28595)) p25943x0_1 p25943x1_2
private theorem p25943x2_3 : Sum (page 25943) 64 32 (-36463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25943x3_4 : Sum (page 25943) 96 32 25984 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25943x4_5 : Sum (page 25943) 128 18 (-13822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25943x3_5 : Sum (page 25943) 96 50 12162 := join (a:=96) (n:=32) (m:=18) (z:=25984) (w:=(-13822)) p25943x3_4 p25943x4_5
private theorem p25943x2_5 : Sum (page 25943) 64 82 (-24301) := join (a:=64) (n:=32) (m:=50) (z:=(-36463)) (w:=12162) p25943x2_3 p25943x3_5
private theorem p25943x0_5 : Sum (page 25943) 0 146 (-17461) := join (a:=0) (n:=64) (m:=82) (z:=6840) (w:=(-24301)) p25943x0_2 p25943x2_5
private theorem r25943 : Mixed 25943 25944 := rect_one (certify (K:=257) (blocks:=146) (s:=(-271)) (t:=(-17461)) (by decide +kernel) s25943x0_2 p25943x0_5 (by decide +kernel))
private theorem g25943 : Mixed 25944 25951 := from_sparse (skip_interval (n:=7) (w:=0x80e040d8080a08) (by decide +kernel))
private theorem s25951x0_1 : Sum (candidate 25951) 1 192 (-1158) := checked (by decide +kernel)
private theorem s25951x1_2 : Sum (candidate 25951) 193 65 938 := checked (by decide +kernel)
private theorem s25951x0_2 : Sum (candidate 25951) 1 257 (-220) := join (a:=1) (n:=192) (m:=65) (z:=(-1158)) (w:=938) s25951x0_1 s25951x1_2
private theorem p25951x0_1 : Sum (page 25951) 0 32 35486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25951x1_2 : Sum (page 25951) 32 32 (-28571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25951x0_2 : Sum (page 25951) 0 64 6915 := join (a:=0) (n:=32) (m:=32) (z:=35486) (w:=(-28571)) p25951x0_1 p25951x1_2
private theorem p25951x2_3 : Sum (page 25951) 64 32 (-36537) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25951x3_4 : Sum (page 25951) 96 32 25907 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25951x4_5 : Sum (page 25951) 128 18 (-13797) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25951x3_5 : Sum (page 25951) 96 50 12110 := join (a:=96) (n:=32) (m:=18) (z:=25907) (w:=(-13797)) p25951x3_4 p25951x4_5
private theorem p25951x2_5 : Sum (page 25951) 64 82 (-24427) := join (a:=64) (n:=32) (m:=50) (z:=(-36537)) (w:=12110) p25951x2_3 p25951x3_5
private theorem p25951x0_5 : Sum (page 25951) 0 146 (-17512) := join (a:=0) (n:=64) (m:=82) (z:=6915) (w:=(-24427)) p25951x0_2 p25951x2_5
private theorem r25951 : Mixed 25951 25952 := rect_one (certify (K:=257) (blocks:=146) (s:=(-220)) (t:=(-17512)) (by decide +kernel) s25951x0_2 p25951x0_5 (by decide +kernel))
private theorem g25951 : Mixed 25952 25969 := from_sparse (skip_interval (n:=17) (w:=0x100b8081204038081a0801808ca04028080620) (by decide +kernel))
private theorem s25969x0_1 : Sum (candidate 25969) 1 192 (-1167) := checked (by decide +kernel)
private theorem s25969x1_2 : Sum (candidate 25969) 193 65 941 := checked (by decide +kernel)
private theorem s25969x0_2 : Sum (candidate 25969) 1 257 (-226) := join (a:=1) (n:=192) (m:=65) (z:=(-1167)) (w:=941) s25969x0_1 s25969x1_2
private theorem p25969x0_1 : Sum (page 25969) 0 32 35495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25969x1_2 : Sum (page 25969) 32 32 (-28652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25969x0_2 : Sum (page 25969) 0 64 6843 := join (a:=0) (n:=32) (m:=32) (z:=35495) (w:=(-28652)) p25969x0_1 p25969x1_2
private theorem p25969x2_3 : Sum (page 25969) 64 32 (-36499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25969x3_4 : Sum (page 25969) 96 32 25861 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25969x4_5 : Sum (page 25969) 128 18 (-13711) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25969x3_5 : Sum (page 25969) 96 50 12150 := join (a:=96) (n:=32) (m:=18) (z:=25861) (w:=(-13711)) p25969x3_4 p25969x4_5
private theorem p25969x2_5 : Sum (page 25969) 64 82 (-24349) := join (a:=64) (n:=32) (m:=50) (z:=(-36499)) (w:=12150) p25969x2_3 p25969x3_5
private theorem p25969x0_5 : Sum (page 25969) 0 146 (-17506) := join (a:=0) (n:=64) (m:=82) (z:=6843) (w:=(-24349)) p25969x0_2 p25969x2_5
private theorem r25969 : Mixed 25969 25970 := rect_one (certify (K:=257) (blocks:=146) (s:=(-226)) (t:=(-17506)) (by decide +kernel) s25969x0_2 p25969x0_5 (by decide +kernel))
private theorem g25969 : Mixed 25970 25981 := from_sparse (skip_interval (n:=11) (w:=0x10a602018203202098100602) (by decide +kernel))
private theorem s25981x0_1 : Sum (candidate 25981) 1 192 (-1122) := checked (by decide +kernel)
private theorem s25981x1_2 : Sum (candidate 25981) 193 65 883 := checked (by decide +kernel)
private theorem s25981x0_2 : Sum (candidate 25981) 1 257 (-239) := join (a:=1) (n:=192) (m:=65) (z:=(-1122)) (w:=883) s25981x0_1 s25981x1_2
private theorem p25981x0_1 : Sum (page 25981) 0 32 35484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25981x1_2 : Sum (page 25981) 32 32 (-28539) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25981x0_2 : Sum (page 25981) 0 64 6945 := join (a:=0) (n:=32) (m:=32) (z:=35484) (w:=(-28539)) p25981x0_1 p25981x1_2
private theorem p25981x2_3 : Sum (page 25981) 64 32 (-36492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25981x3_4 : Sum (page 25981) 96 32 25805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25981x4_5 : Sum (page 25981) 128 18 (-13751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p25981x3_5 : Sum (page 25981) 96 50 12054 := join (a:=96) (n:=32) (m:=18) (z:=25805) (w:=(-13751)) p25981x3_4 p25981x4_5
private theorem p25981x2_5 : Sum (page 25981) 64 82 (-24438) := join (a:=64) (n:=32) (m:=50) (z:=(-36492)) (w:=12054) p25981x2_3 p25981x3_5
private theorem p25981x0_5 : Sum (page 25981) 0 146 (-17493) := join (a:=0) (n:=64) (m:=82) (z:=6945) (w:=(-24438)) p25981x0_2 p25981x2_5
private theorem r25981 : Mixed 25981 25982 := rect_one (certify (K:=257) (blocks:=146) (s:=(-239)) (t:=(-17493)) (by decide +kernel) s25981x0_2 p25981x0_5 (by decide +kernel))
private theorem g25981 : Mixed 25982 25997 := from_sparse (skip_interval (n:=15) (w:=0x100602058200e02018101a0202a001202) (by decide +kernel))
private theorem h0_1 : Mixed 25523 25524 := r25523
private theorem h1_2 : Mixed 25524 25537 := g25523
private theorem h2_3 : Mixed 25537 25538 := r25537
private theorem h1_3 : Mixed 25524 25538 := mixed_join (b:=25537) h1_2 h2_3
private theorem h0_3 : Mixed 25523 25538 := mixed_join (b:=25524) h0_1 h1_3
private theorem h3_4 : Mixed 25538 25541 := g25537
private theorem h4_5 : Mixed 25541 25542 := r25541
private theorem h5_6 : Mixed 25542 25561 := g25541
private theorem h4_6 : Mixed 25541 25561 := mixed_join (b:=25542) h4_5 h5_6
private theorem h3_6 : Mixed 25538 25561 := mixed_join (b:=25541) h3_4 h4_6
private theorem h0_6 : Mixed 25523 25561 := mixed_join (b:=25538) h0_3 h3_6
private theorem h6_7 : Mixed 25561 25562 := r25561
private theorem h7_8 : Mixed 25562 25577 := g25561
private theorem h8_9 : Mixed 25577 25578 := r25577
private theorem h7_9 : Mixed 25562 25578 := mixed_join (b:=25577) h7_8 h8_9
private theorem h6_9 : Mixed 25561 25578 := mixed_join (b:=25562) h6_7 h7_9
private theorem h9_10 : Mixed 25578 25579 := g25577
private theorem h10_11 : Mixed 25579 25580 := r25579
private theorem h11_12 : Mixed 25580 25583 := g25579
private theorem h10_12 : Mixed 25579 25583 := mixed_join (b:=25580) h10_11 h11_12
private theorem h9_12 : Mixed 25578 25583 := mixed_join (b:=25579) h9_10 h10_12
private theorem h6_12 : Mixed 25561 25583 := mixed_join (b:=25578) h6_9 h9_12
private theorem h0_12 : Mixed 25523 25583 := mixed_join (b:=25561) h0_6 h6_12
private theorem h12_13 : Mixed 25583 25584 := r25583
private theorem h13_14 : Mixed 25584 25589 := g25583
private theorem h14_15 : Mixed 25589 25590 := r25589
private theorem h13_15 : Mixed 25584 25590 := mixed_join (b:=25589) h13_14 h14_15
private theorem h12_15 : Mixed 25583 25590 := mixed_join (b:=25584) h12_13 h13_15
private theorem h15_16 : Mixed 25590 25601 := g25589
private theorem h16_17 : Mixed 25601 25602 := r25601
private theorem h17_18 : Mixed 25602 25603 := g25601
private theorem h16_18 : Mixed 25601 25603 := mixed_join (b:=25602) h16_17 h17_18
private theorem h15_18 : Mixed 25590 25603 := mixed_join (b:=25601) h15_16 h16_18
private theorem h12_18 : Mixed 25583 25603 := mixed_join (b:=25590) h12_15 h15_18
private theorem h18_19 : Mixed 25603 25604 := r25603
private theorem h19_20 : Mixed 25604 25609 := g25603
private theorem h20_21 : Mixed 25609 25610 := r25609
private theorem h19_21 : Mixed 25604 25610 := mixed_join (b:=25609) h19_20 h20_21
private theorem h18_21 : Mixed 25603 25610 := mixed_join (b:=25604) h18_19 h19_21
private theorem h21_22 : Mixed 25610 25621 := g25609
private theorem h22_23 : Mixed 25621 25622 := r25621
private theorem h23_24 : Mixed 25622 25633 := g25621
private theorem h22_24 : Mixed 25621 25633 := mixed_join (b:=25622) h22_23 h23_24
private theorem h21_24 : Mixed 25610 25633 := mixed_join (b:=25621) h21_22 h22_24
private theorem h18_24 : Mixed 25603 25633 := mixed_join (b:=25610) h18_21 h21_24
private theorem h12_24 : Mixed 25583 25633 := mixed_join (b:=25603) h12_18 h18_24
private theorem h0_24 : Mixed 25523 25633 := mixed_join (b:=25583) h0_12 h12_24
private theorem h24_25 : Mixed 25633 25634 := r25633
private theorem h25_26 : Mixed 25634 25639 := g25633
private theorem h26_27 : Mixed 25639 25640 := r25639
private theorem h25_27 : Mixed 25634 25640 := mixed_join (b:=25639) h25_26 h26_27
private theorem h24_27 : Mixed 25633 25640 := mixed_join (b:=25634) h24_25 h25_27
private theorem h27_28 : Mixed 25640 25643 := g25639
private theorem h28_29 : Mixed 25643 25644 := r25643
private theorem h29_30 : Mixed 25644 25657 := g25643
private theorem h28_30 : Mixed 25643 25657 := mixed_join (b:=25644) h28_29 h29_30
private theorem h27_30 : Mixed 25640 25657 := mixed_join (b:=25643) h27_28 h28_30
private theorem h24_30 : Mixed 25633 25657 := mixed_join (b:=25640) h24_27 h27_30
private theorem h30_31 : Mixed 25657 25658 := r25657
private theorem h31_32 : Mixed 25658 25667 := g25657
private theorem h32_33 : Mixed 25667 25668 := r25667
private theorem h31_33 : Mixed 25658 25668 := mixed_join (b:=25667) h31_32 h32_33
private theorem h30_33 : Mixed 25657 25668 := mixed_join (b:=25658) h30_31 h31_33
private theorem h33_34 : Mixed 25668 25673 := g25667
private theorem h34_35 : Mixed 25673 25674 := r25673
private theorem h35_36 : Mixed 25674 25679 := g25673
private theorem h34_36 : Mixed 25673 25679 := mixed_join (b:=25674) h34_35 h35_36
private theorem h33_36 : Mixed 25668 25679 := mixed_join (b:=25673) h33_34 h34_36
private theorem h30_36 : Mixed 25657 25679 := mixed_join (b:=25668) h30_33 h33_36
private theorem h24_36 : Mixed 25633 25679 := mixed_join (b:=25657) h24_30 h30_36
private theorem h36_37 : Mixed 25679 25680 := r25679
private theorem h37_38 : Mixed 25680 25693 := g25679
private theorem h38_39 : Mixed 25693 25694 := r25693
private theorem h37_39 : Mixed 25680 25694 := mixed_join (b:=25693) h37_38 h38_39
private theorem h36_39 : Mixed 25679 25694 := mixed_join (b:=25680) h36_37 h37_39
private theorem h39_40 : Mixed 25694 25703 := g25693
private theorem h40_41 : Mixed 25703 25704 := r25703
private theorem h41_42 : Mixed 25704 25717 := g25703
private theorem h40_42 : Mixed 25703 25717 := mixed_join (b:=25704) h40_41 h41_42
private theorem h39_42 : Mixed 25694 25717 := mixed_join (b:=25703) h39_40 h40_42
private theorem h36_42 : Mixed 25679 25717 := mixed_join (b:=25694) h36_39 h39_42
private theorem h42_43 : Mixed 25717 25718 := r25717
private theorem h43_44 : Mixed 25718 25733 := g25717
private theorem h44_45 : Mixed 25733 25734 := r25733
private theorem h43_45 : Mixed 25718 25734 := mixed_join (b:=25733) h43_44 h44_45
private theorem h42_45 : Mixed 25717 25734 := mixed_join (b:=25718) h42_43 h43_45
private theorem h45_46 : Mixed 25734 25741 := g25733
private theorem h46_47 : Mixed 25741 25742 := r25741
private theorem h47_48 : Mixed 25742 25747 := g25741
private theorem h46_48 : Mixed 25741 25747 := mixed_join (b:=25742) h46_47 h47_48
private theorem h45_48 : Mixed 25734 25747 := mixed_join (b:=25741) h45_46 h46_48
private theorem h42_48 : Mixed 25717 25747 := mixed_join (b:=25734) h42_45 h45_48
private theorem h36_48 : Mixed 25679 25747 := mixed_join (b:=25717) h36_42 h42_48
private theorem h24_48 : Mixed 25633 25747 := mixed_join (b:=25679) h24_36 h36_48
private theorem h0_48 : Mixed 25523 25747 := mixed_join (b:=25633) h0_24 h24_48
private theorem h48_49 : Mixed 25747 25748 := r25747
private theorem h49_50 : Mixed 25748 25759 := g25747
private theorem h50_51 : Mixed 25759 25760 := r25759
private theorem h49_51 : Mixed 25748 25760 := mixed_join (b:=25759) h49_50 h50_51
private theorem h48_51 : Mixed 25747 25760 := mixed_join (b:=25748) h48_49 h49_51
private theorem h51_52 : Mixed 25760 25763 := g25759
private theorem h52_53 : Mixed 25763 25764 := r25763
private theorem h53_54 : Mixed 25764 25771 := g25763
private theorem h52_54 : Mixed 25763 25771 := mixed_join (b:=25764) h52_53 h53_54
private theorem h51_54 : Mixed 25760 25771 := mixed_join (b:=25763) h51_52 h52_54
private theorem h48_54 : Mixed 25747 25771 := mixed_join (b:=25760) h48_51 h51_54
private theorem h54_55 : Mixed 25771 25772 := r25771
private theorem h55_56 : Mixed 25772 25793 := g25771
private theorem h56_57 : Mixed 25793 25794 := r25793
private theorem h55_57 : Mixed 25772 25794 := mixed_join (b:=25793) h55_56 h56_57
private theorem h54_57 : Mixed 25771 25794 := mixed_join (b:=25772) h54_55 h55_57
private theorem h57_58 : Mixed 25794 25799 := g25793
private theorem h58_59 : Mixed 25799 25800 := r25799
private theorem h59_60 : Mixed 25800 25801 := g25799
private theorem h58_60 : Mixed 25799 25801 := mixed_join (b:=25800) h58_59 h59_60
private theorem h57_60 : Mixed 25794 25801 := mixed_join (b:=25799) h57_58 h58_60
private theorem h54_60 : Mixed 25771 25801 := mixed_join (b:=25794) h54_57 h57_60
private theorem h48_60 : Mixed 25747 25801 := mixed_join (b:=25771) h48_54 h54_60
private theorem h60_61 : Mixed 25801 25802 := r25801
private theorem h61_62 : Mixed 25802 25819 := g25801
private theorem h62_63 : Mixed 25819 25820 := r25819
private theorem h61_63 : Mixed 25802 25820 := mixed_join (b:=25819) h61_62 h62_63
private theorem h60_63 : Mixed 25801 25820 := mixed_join (b:=25802) h60_61 h61_63
private theorem h63_64 : Mixed 25820 25841 := g25819
private theorem h64_65 : Mixed 25841 25842 := r25841
private theorem h65_66 : Mixed 25842 25847 := g25841
private theorem h64_66 : Mixed 25841 25847 := mixed_join (b:=25842) h64_65 h65_66
private theorem h63_66 : Mixed 25820 25847 := mixed_join (b:=25841) h63_64 h64_66
private theorem h60_66 : Mixed 25801 25847 := mixed_join (b:=25820) h60_63 h63_66
private theorem h66_67 : Mixed 25847 25848 := r25847
private theorem h67_68 : Mixed 25848 25849 := g25847
private theorem h68_69 : Mixed 25849 25850 := r25849
private theorem h67_69 : Mixed 25848 25850 := mixed_join (b:=25849) h67_68 h68_69
private theorem h66_69 : Mixed 25847 25850 := mixed_join (b:=25848) h66_67 h67_69
private theorem h69_70 : Mixed 25850 25867 := g25849
private theorem h70_71 : Mixed 25867 25868 := r25867
private theorem h71_72 : Mixed 25868 25873 := g25867
private theorem h70_72 : Mixed 25867 25873 := mixed_join (b:=25868) h70_71 h71_72
private theorem h69_72 : Mixed 25850 25873 := mixed_join (b:=25867) h69_70 h70_72
private theorem h66_72 : Mixed 25847 25873 := mixed_join (b:=25850) h66_69 h69_72
private theorem h60_72 : Mixed 25801 25873 := mixed_join (b:=25847) h60_66 h66_72
private theorem h48_72 : Mixed 25747 25873 := mixed_join (b:=25801) h48_60 h60_72
private theorem h72_73 : Mixed 25873 25874 := r25873
private theorem h73_74 : Mixed 25874 25889 := g25873
private theorem h74_75 : Mixed 25889 25890 := r25889
private theorem h73_75 : Mixed 25874 25890 := mixed_join (b:=25889) h73_74 h74_75
private theorem h72_75 : Mixed 25873 25890 := mixed_join (b:=25874) h72_73 h73_75
private theorem h75_76 : Mixed 25890 25903 := g25889
private theorem h76_77 : Mixed 25903 25904 := r25903
private theorem h77_78 : Mixed 25904 25913 := g25903
private theorem h76_78 : Mixed 25903 25913 := mixed_join (b:=25904) h76_77 h77_78
private theorem h75_78 : Mixed 25890 25913 := mixed_join (b:=25903) h75_76 h76_78
private theorem h72_78 : Mixed 25873 25913 := mixed_join (b:=25890) h72_75 h75_78
private theorem h78_79 : Mixed 25913 25914 := r25913
private theorem h79_80 : Mixed 25914 25919 := g25913
private theorem h80_81 : Mixed 25919 25920 := r25919
private theorem h79_81 : Mixed 25914 25920 := mixed_join (b:=25919) h79_80 h80_81
private theorem h78_81 : Mixed 25913 25920 := mixed_join (b:=25914) h78_79 h79_81
private theorem h81_82 : Mixed 25920 25931 := g25919
private theorem h82_83 : Mixed 25931 25932 := r25931
private theorem h83_84 : Mixed 25932 25933 := g25931
private theorem h82_84 : Mixed 25931 25933 := mixed_join (b:=25932) h82_83 h83_84
private theorem h81_84 : Mixed 25920 25933 := mixed_join (b:=25931) h81_82 h82_84
private theorem h78_84 : Mixed 25913 25933 := mixed_join (b:=25920) h78_81 h81_84
private theorem h72_84 : Mixed 25873 25933 := mixed_join (b:=25913) h72_78 h78_84
private theorem h84_85 : Mixed 25933 25934 := r25933
private theorem h85_86 : Mixed 25934 25939 := g25933
private theorem h86_87 : Mixed 25939 25940 := r25939
private theorem h85_87 : Mixed 25934 25940 := mixed_join (b:=25939) h85_86 h86_87
private theorem h84_87 : Mixed 25933 25940 := mixed_join (b:=25934) h84_85 h85_87
private theorem h87_88 : Mixed 25940 25943 := g25939
private theorem h88_89 : Mixed 25943 25944 := r25943
private theorem h89_90 : Mixed 25944 25951 := g25943
private theorem h88_90 : Mixed 25943 25951 := mixed_join (b:=25944) h88_89 h89_90
private theorem h87_90 : Mixed 25940 25951 := mixed_join (b:=25943) h87_88 h88_90
private theorem h84_90 : Mixed 25933 25951 := mixed_join (b:=25940) h84_87 h87_90
private theorem h90_91 : Mixed 25951 25952 := r25951
private theorem h91_92 : Mixed 25952 25969 := g25951
private theorem h92_93 : Mixed 25969 25970 := r25969
private theorem h91_93 : Mixed 25952 25970 := mixed_join (b:=25969) h91_92 h92_93
private theorem h90_93 : Mixed 25951 25970 := mixed_join (b:=25952) h90_91 h91_93
private theorem h93_94 : Mixed 25970 25981 := g25969
private theorem h94_95 : Mixed 25981 25982 := r25981
private theorem h95_96 : Mixed 25982 25997 := g25981
private theorem h94_96 : Mixed 25981 25997 := mixed_join (b:=25982) h94_95 h95_96
private theorem h93_96 : Mixed 25970 25997 := mixed_join (b:=25981) h93_94 h94_96
private theorem h90_96 : Mixed 25951 25997 := mixed_join (b:=25970) h90_93 h93_96
private theorem h84_96 : Mixed 25933 25997 := mixed_join (b:=25951) h84_90 h90_96
private theorem h72_96 : Mixed 25873 25997 := mixed_join (b:=25933) h72_84 h84_96
private theorem h48_96 : Mixed 25747 25997 := mixed_join (b:=25873) h48_72 h72_96
private theorem h0_96 : Mixed 25523 25997 := mixed_join (b:=25747) h0_48 h48_96
public theorem rows : Mixed 25523 25997 := h0_96
end ButheNumeric.Rect.RectGroup060
