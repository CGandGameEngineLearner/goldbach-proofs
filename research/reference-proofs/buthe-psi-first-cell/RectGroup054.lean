module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup054
private theorem s22619x0_1 : Sum (candidate 22619) 1 192 (-552) := checked (by decide +kernel)
private theorem s22619x1_2 : Sum (candidate 22619) 193 84 1503 := checked (by decide +kernel)
private theorem s22619x0_2 : Sum (candidate 22619) 1 276 951 := join (a:=1) (n:=192) (m:=84) (z:=(-552)) (w:=1503) s22619x0_1 s22619x1_2
private theorem p22619x0_1 : Sum (page 22619) 0 32 40694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22619x1_2 : Sum (page 22619) 32 32 (-32806) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22619x0_2 : Sum (page 22619) 0 64 7888 := join (a:=0) (n:=32) (m:=32) (z:=40694) (w:=(-32806)) p22619x0_1 p22619x1_2
private theorem p22619x2_3 : Sum (page 22619) 64 32 (-41891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22619x3_4 : Sum (page 22619) 96 32 29832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22619x4_5 : Sum (page 22619) 128 28 (-15271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22619x3_5 : Sum (page 22619) 96 60 14561 := join (a:=96) (n:=32) (m:=28) (z:=29832) (w:=(-15271)) p22619x3_4 p22619x4_5
private theorem p22619x2_5 : Sum (page 22619) 64 92 (-27330) := join (a:=64) (n:=32) (m:=60) (z:=(-41891)) (w:=14561) p22619x2_3 p22619x3_5
private theorem p22619x0_5 : Sum (page 22619) 0 156 (-19442) := join (a:=0) (n:=64) (m:=92) (z:=7888) (w:=(-27330)) p22619x0_2 p22619x2_5
private theorem r22619 : Mixed 22619 22620 := rect_one (certify (K:=276) (blocks:=156) (s:=951) (t:=(-19442)) (by decide +kernel) s22619x0_2 p22619x0_5 (by decide +kernel))
private theorem g22619 : Mixed 22620 22621 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s22621x0_1 : Sum (candidate 22621) 1 192 (-517) := checked (by decide +kernel)
private theorem s22621x1_2 : Sum (candidate 22621) 193 84 1486 := checked (by decide +kernel)
private theorem s22621x0_2 : Sum (candidate 22621) 1 276 969 := join (a:=1) (n:=192) (m:=84) (z:=(-517)) (w:=1486) s22621x0_1 s22621x1_2
private theorem p22621x0_1 : Sum (page 22621) 0 32 40716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22621x1_2 : Sum (page 22621) 32 32 (-32802) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22621x0_2 : Sum (page 22621) 0 64 7914 := join (a:=0) (n:=32) (m:=32) (z:=40716) (w:=(-32802)) p22621x0_1 p22621x1_2
private theorem p22621x2_3 : Sum (page 22621) 64 32 (-41924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22621x3_4 : Sum (page 22621) 96 32 29819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22621x4_5 : Sum (page 22621) 128 28 (-15269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22621x3_5 : Sum (page 22621) 96 60 14550 := join (a:=96) (n:=32) (m:=28) (z:=29819) (w:=(-15269)) p22621x3_4 p22621x4_5
private theorem p22621x2_5 : Sum (page 22621) 64 92 (-27374) := join (a:=64) (n:=32) (m:=60) (z:=(-41924)) (w:=14550) p22621x2_3 p22621x3_5
private theorem p22621x0_5 : Sum (page 22621) 0 156 (-19460) := join (a:=0) (n:=64) (m:=92) (z:=7914) (w:=(-27374)) p22621x0_2 p22621x2_5
private theorem r22621 : Mixed 22621 22622 := rect_one (certify (K:=276) (blocks:=156) (s:=969) (t:=(-19460)) (by decide +kernel) s22621x0_2 p22621x0_5 (by decide +kernel))
private theorem g22621 : Mixed 22622 22637 := from_sparse (skip_interval (n:=15) (w:=0x101202068200e020181022023e8800602) (by decide +kernel))
private theorem s22637x0_1 : Sum (candidate 22637) 1 192 (-435) := checked (by decide +kernel)
private theorem s22637x1_2 : Sum (candidate 22637) 193 84 1405 := checked (by decide +kernel)
private theorem s22637x0_2 : Sum (candidate 22637) 1 276 970 := join (a:=1) (n:=192) (m:=84) (z:=(-435)) (w:=1405) s22637x0_1 s22637x1_2
private theorem p22637x0_1 : Sum (page 22637) 0 32 40667 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22637x1_2 : Sum (page 22637) 32 32 (-32772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22637x0_2 : Sum (page 22637) 0 64 7895 := join (a:=0) (n:=32) (m:=32) (z:=40667) (w:=(-32772)) p22637x0_1 p22637x1_2
private theorem p22637x2_3 : Sum (page 22637) 64 32 (-41854) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22637x3_4 : Sum (page 22637) 96 32 29679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22637x4_5 : Sum (page 22637) 128 28 (-15181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22637x3_5 : Sum (page 22637) 96 60 14498 := join (a:=96) (n:=32) (m:=28) (z:=29679) (w:=(-15181)) p22637x3_4 p22637x4_5
private theorem p22637x2_5 : Sum (page 22637) 64 92 (-27356) := join (a:=64) (n:=32) (m:=60) (z:=(-41854)) (w:=14498) p22637x2_3 p22637x3_5
private theorem p22637x0_5 : Sum (page 22637) 0 156 (-19461) := join (a:=0) (n:=64) (m:=92) (z:=7895) (w:=(-27356)) p22637x0_2 p22637x2_5
private theorem r22637 : Mixed 22637 22638 := rect_one (certify (K:=276) (blocks:=156) (s:=970) (t:=(-19461)) (by decide +kernel) s22637x0_2 p22637x0_5 (by decide +kernel))
private theorem g22637 : Mixed 22638 22639 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s22639x0_1 : Sum (candidate 22639) 1 192 (-426) := checked (by decide +kernel)
private theorem s22639x1_2 : Sum (candidate 22639) 193 84 1453 := checked (by decide +kernel)
private theorem s22639x0_2 : Sum (candidate 22639) 1 276 1027 := join (a:=1) (n:=192) (m:=84) (z:=(-426)) (w:=1453) s22639x0_1 s22639x1_2
private theorem p22639x0_1 : Sum (page 22639) 0 32 40637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22639x1_2 : Sum (page 22639) 32 32 (-32724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22639x0_2 : Sum (page 22639) 0 64 7913 := join (a:=0) (n:=32) (m:=32) (z:=40637) (w:=(-32724)) p22639x0_1 p22639x1_2
private theorem p22639x2_3 : Sum (page 22639) 64 32 (-41874) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22639x3_4 : Sum (page 22639) 96 32 29646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22639x4_5 : Sum (page 22639) 128 28 (-15203) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22639x3_5 : Sum (page 22639) 96 60 14443 := join (a:=96) (n:=32) (m:=28) (z:=29646) (w:=(-15203)) p22639x3_4 p22639x4_5
private theorem p22639x2_5 : Sum (page 22639) 64 92 (-27431) := join (a:=64) (n:=32) (m:=60) (z:=(-41874)) (w:=14443) p22639x2_3 p22639x3_5
private theorem p22639x0_5 : Sum (page 22639) 0 156 (-19518) := join (a:=0) (n:=64) (m:=92) (z:=7913) (w:=(-27431)) p22639x0_2 p22639x2_5
private theorem r22639 : Mixed 22639 22640 := rect_one (certify (K:=276) (blocks:=156) (s:=1027) (t:=(-19518)) (by decide +kernel) s22639x0_2 p22639x0_5 (by decide +kernel))
private theorem g22639 : Mixed 22640 22643 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s22643x0_1 : Sum (candidate 22643) 1 192 (-474) := checked (by decide +kernel)
private theorem s22643x1_2 : Sum (candidate 22643) 193 84 1481 := checked (by decide +kernel)
private theorem s22643x0_2 : Sum (candidate 22643) 1 276 1007 := join (a:=1) (n:=192) (m:=84) (z:=(-474)) (w:=1481) s22643x0_1 s22643x1_2
private theorem p22643x0_1 : Sum (page 22643) 0 32 40749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22643x1_2 : Sum (page 22643) 32 32 (-32837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22643x0_2 : Sum (page 22643) 0 64 7912 := join (a:=0) (n:=32) (m:=32) (z:=40749) (w:=(-32837)) p22643x0_1 p22643x1_2
private theorem p22643x2_3 : Sum (page 22643) 64 32 (-41864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22643x3_4 : Sum (page 22643) 96 32 29626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22643x4_5 : Sum (page 22643) 128 28 (-15172) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22643x3_5 : Sum (page 22643) 96 60 14454 := join (a:=96) (n:=32) (m:=28) (z:=29626) (w:=(-15172)) p22643x3_4 p22643x4_5
private theorem p22643x2_5 : Sum (page 22643) 64 92 (-27410) := join (a:=64) (n:=32) (m:=60) (z:=(-41864)) (w:=14454) p22643x2_3 p22643x3_5
private theorem p22643x0_5 : Sum (page 22643) 0 156 (-19498) := join (a:=0) (n:=64) (m:=92) (z:=7912) (w:=(-27410)) p22643x0_2 p22643x2_5
private theorem r22643 : Mixed 22643 22644 := rect_one (certify (K:=276) (blocks:=156) (s:=1007) (t:=(-19498)) (by decide +kernel) s22643x0_2 p22643x0_5 (by decide +kernel))
private theorem g22643 : Mixed 22644 22651 := from_sparse (skip_interval (n:=7) (w:=0x81608018080a04) (by decide +kernel))
private theorem s22651x0_1 : Sum (candidate 22651) 1 192 (-410) := checked (by decide +kernel)
private theorem s22651x1_2 : Sum (candidate 22651) 193 84 1457 := checked (by decide +kernel)
private theorem s22651x0_2 : Sum (candidate 22651) 1 276 1047 := join (a:=1) (n:=192) (m:=84) (z:=(-410)) (w:=1457) s22651x0_1 s22651x1_2
private theorem p22651x0_1 : Sum (page 22651) 0 32 40655 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22651x1_2 : Sum (page 22651) 32 32 (-32784) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22651x0_2 : Sum (page 22651) 0 64 7871 := join (a:=0) (n:=32) (m:=32) (z:=40655) (w:=(-32784)) p22651x0_1 p22651x1_2
private theorem p22651x2_3 : Sum (page 22651) 64 32 (-41854) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22651x3_4 : Sum (page 22651) 96 32 29585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22651x4_5 : Sum (page 22651) 128 28 (-15140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22651x3_5 : Sum (page 22651) 96 60 14445 := join (a:=96) (n:=32) (m:=28) (z:=29585) (w:=(-15140)) p22651x3_4 p22651x4_5
private theorem p22651x2_5 : Sum (page 22651) 64 92 (-27409) := join (a:=64) (n:=32) (m:=60) (z:=(-41854)) (w:=14445) p22651x2_3 p22651x3_5
private theorem p22651x0_5 : Sum (page 22651) 0 156 (-19538) := join (a:=0) (n:=64) (m:=92) (z:=7871) (w:=(-27409)) p22651x0_2 p22651x2_5
private theorem r22651 : Mixed 22651 22652 := rect_one (certify (K:=276) (blocks:=156) (s:=1047) (t:=(-19538)) (by decide +kernel) s22651x0_2 p22651x0_5 (by decide +kernel))
private theorem g22651 : Mixed 22652 22669 := from_sparse (skip_interval (n:=17) (w:=0x4098080608418082204018091680028083604) (by decide +kernel))
private theorem s22669x0_1 : Sum (candidate 22669) 1 192 (-475) := checked (by decide +kernel)
private theorem s22669x1_2 : Sum (candidate 22669) 193 84 1453 := checked (by decide +kernel)
private theorem s22669x0_2 : Sum (candidate 22669) 1 276 978 := join (a:=1) (n:=192) (m:=84) (z:=(-475)) (w:=1453) s22669x0_1 s22669x1_2
private theorem p22669x0_1 : Sum (page 22669) 0 32 40612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22669x1_2 : Sum (page 22669) 32 32 (-32719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22669x0_2 : Sum (page 22669) 0 64 7893 := join (a:=0) (n:=32) (m:=32) (z:=40612) (w:=(-32719)) p22669x0_1 p22669x1_2
private theorem p22669x2_3 : Sum (page 22669) 64 32 (-41812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22669x3_4 : Sum (page 22669) 96 32 29685 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22669x4_5 : Sum (page 22669) 128 28 (-15235) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22669x3_5 : Sum (page 22669) 96 60 14450 := join (a:=96) (n:=32) (m:=28) (z:=29685) (w:=(-15235)) p22669x3_4 p22669x4_5
private theorem p22669x2_5 : Sum (page 22669) 64 92 (-27362) := join (a:=64) (n:=32) (m:=60) (z:=(-41812)) (w:=14450) p22669x2_3 p22669x3_5
private theorem p22669x0_5 : Sum (page 22669) 0 156 (-19469) := join (a:=0) (n:=64) (m:=92) (z:=7893) (w:=(-27362)) p22669x0_2 p22669x2_5
private theorem r22669 : Mixed 22669 22670 := rect_one (certify (K:=276) (blocks:=156) (s:=978) (t:=(-19469)) (by decide +kernel) s22669x0_2 p22669x0_5 (by decide +kernel))
private theorem g22669 : Mixed 22670 22679 := from_sparse (skip_interval (n:=9) (w:=0x2018103202038401202) (by decide +kernel))
private theorem s22679x0_1 : Sum (candidate 22679) 1 192 (-628) := checked (by decide +kernel)
private theorem s22679x1_2 : Sum (candidate 22679) 193 84 1438 := checked (by decide +kernel)
private theorem s22679x0_2 : Sum (candidate 22679) 1 276 810 := join (a:=1) (n:=192) (m:=84) (z:=(-628)) (w:=1438) s22679x0_1 s22679x1_2
private theorem p22679x0_1 : Sum (page 22679) 0 32 40633 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22679x1_2 : Sum (page 22679) 32 32 (-32799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22679x0_2 : Sum (page 22679) 0 64 7834 := join (a:=0) (n:=32) (m:=32) (z:=40633) (w:=(-32799)) p22679x0_1 p22679x1_2
private theorem p22679x2_3 : Sum (page 22679) 64 32 (-41746) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22679x3_4 : Sum (page 22679) 96 32 29795 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22679x4_5 : Sum (page 22679) 128 28 (-15184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22679x3_5 : Sum (page 22679) 96 60 14611 := join (a:=96) (n:=32) (m:=28) (z:=29795) (w:=(-15184)) p22679x3_4 p22679x4_5
private theorem p22679x2_5 : Sum (page 22679) 64 92 (-27135) := join (a:=64) (n:=32) (m:=60) (z:=(-41746)) (w:=14611) p22679x2_3 p22679x3_5
private theorem p22679x0_5 : Sum (page 22679) 0 156 (-19301) := join (a:=0) (n:=64) (m:=92) (z:=7834) (w:=(-27135)) p22679x0_2 p22679x2_5
private theorem r22679 : Mixed 22679 22680 := rect_one (certify (K:=276) (blocks:=156) (s:=810) (t:=(-19301)) (by decide +kernel) s22679x0_2 p22679x0_5 (by decide +kernel))
private theorem g22679 : Mixed 22680 22691 := from_sparse (skip_interval (n:=11) (w:=0x81220188080a04018084a08) (by decide +kernel))
private theorem s22691x0_1 : Sum (candidate 22691) 1 192 (-464) := checked (by decide +kernel)
private theorem s22691x1_2 : Sum (candidate 22691) 193 83 1522 := checked (by decide +kernel)
private theorem s22691x0_2 : Sum (candidate 22691) 1 275 1058 := join (a:=1) (n:=192) (m:=83) (z:=(-464)) (w:=1522) s22691x0_1 s22691x1_2
private theorem p22691x0_1 : Sum (page 22691) 0 32 40567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22691x1_2 : Sum (page 22691) 32 32 (-32652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22691x0_2 : Sum (page 22691) 0 64 7915 := join (a:=0) (n:=32) (m:=32) (z:=40567) (w:=(-32652)) p22691x0_1 p22691x1_2
private theorem p22691x2_3 : Sum (page 22691) 64 32 (-41808) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22691x3_4 : Sum (page 22691) 96 32 29627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22691x4_5 : Sum (page 22691) 128 28 (-15216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22691x3_5 : Sum (page 22691) 96 60 14411 := join (a:=96) (n:=32) (m:=28) (z:=29627) (w:=(-15216)) p22691x3_4 p22691x4_5
private theorem p22691x2_5 : Sum (page 22691) 64 92 (-27397) := join (a:=64) (n:=32) (m:=60) (z:=(-41808)) (w:=14411) p22691x2_3 p22691x3_5
private theorem p22691x0_5 : Sum (page 22691) 0 156 (-19482) := join (a:=0) (n:=64) (m:=92) (z:=7915) (w:=(-27397)) p22691x0_2 p22691x2_5
private theorem r22691 : Mixed 22691 22692 := rect_one (certify (K:=275) (blocks:=156) (s:=1058) (t:=(-19482)) (by decide +kernel) s22691x0_2 p22691x0_5 (by decide +kernel))
private theorem g22691 : Mixed 22692 22697 := from_sparse (skip_interval (n:=5) (w:=0x8018081604) (by decide +kernel))
private theorem s22697x0_1 : Sum (candidate 22697) 1 192 (-443) := checked (by decide +kernel)
private theorem s22697x1_2 : Sum (candidate 22697) 193 83 1569 := checked (by decide +kernel)
private theorem s22697x0_2 : Sum (candidate 22697) 1 275 1126 := join (a:=1) (n:=192) (m:=83) (z:=(-443)) (w:=1569) s22697x0_1 s22697x1_2
private theorem p22697x0_1 : Sum (page 22697) 0 32 40517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22697x1_2 : Sum (page 22697) 32 32 (-32662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22697x0_2 : Sum (page 22697) 0 64 7855 := join (a:=0) (n:=32) (m:=32) (z:=40517) (w:=(-32662)) p22697x0_1 p22697x1_2
private theorem p22697x2_3 : Sum (page 22697) 64 32 (-41775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22697x3_4 : Sum (page 22697) 96 32 29584 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22697x4_5 : Sum (page 22697) 128 28 (-15214) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22697x3_5 : Sum (page 22697) 96 60 14370 := join (a:=96) (n:=32) (m:=28) (z:=29584) (w:=(-15214)) p22697x3_4 p22697x4_5
private theorem p22697x2_5 : Sum (page 22697) 64 92 (-27405) := join (a:=64) (n:=32) (m:=60) (z:=(-41775)) (w:=14370) p22697x2_3 p22697x3_5
private theorem p22697x0_5 : Sum (page 22697) 0 156 (-19550) := join (a:=0) (n:=64) (m:=92) (z:=7855) (w:=(-27405)) p22697x0_2 p22697x2_5
private theorem r22697 : Mixed 22697 22698 := rect_one (certify (K:=275) (blocks:=156) (s:=1126) (t:=(-19550)) (by decide +kernel) s22697x0_2 p22697x0_5 (by decide +kernel))
private theorem g22697 : Mixed 22698 22699 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s22699x0_1 : Sum (candidate 22699) 1 192 (-514) := checked (by decide +kernel)
private theorem s22699x1_2 : Sum (candidate 22699) 193 83 1630 := checked (by decide +kernel)
private theorem s22699x0_2 : Sum (candidate 22699) 1 275 1116 := join (a:=1) (n:=192) (m:=83) (z:=(-514)) (w:=1630) s22699x0_1 s22699x1_2
private theorem p22699x0_1 : Sum (page 22699) 0 32 40537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22699x1_2 : Sum (page 22699) 32 32 (-32727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22699x0_2 : Sum (page 22699) 0 64 7810 := join (a:=0) (n:=32) (m:=32) (z:=40537) (w:=(-32727)) p22699x0_1 p22699x1_2
private theorem p22699x2_3 : Sum (page 22699) 64 32 (-41699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22699x3_4 : Sum (page 22699) 96 32 29581 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22699x4_5 : Sum (page 22699) 128 28 (-15232) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22699x3_5 : Sum (page 22699) 96 60 14349 := join (a:=96) (n:=32) (m:=28) (z:=29581) (w:=(-15232)) p22699x3_4 p22699x4_5
private theorem p22699x2_5 : Sum (page 22699) 64 92 (-27350) := join (a:=64) (n:=32) (m:=60) (z:=(-41699)) (w:=14349) p22699x2_3 p22699x3_5
private theorem p22699x0_5 : Sum (page 22699) 0 156 (-19540) := join (a:=0) (n:=64) (m:=92) (z:=7810) (w:=(-27350)) p22699x0_2 p22699x2_5
private theorem r22699 : Mixed 22699 22700 := rect_one (certify (K:=275) (blocks:=156) (s:=1116) (t:=(-19540)) (by decide +kernel) s22699x0_2 p22699x0_5 (by decide +kernel))
private theorem g22699 : Mixed 22700 22709 := from_sparse (skip_interval (n:=9) (w:=0x40d8080a10248080604) (by decide +kernel))
private theorem s22709x0_1 : Sum (candidate 22709) 1 192 (-520) := checked (by decide +kernel)
private theorem s22709x1_2 : Sum (candidate 22709) 193 83 1584 := checked (by decide +kernel)
private theorem s22709x0_2 : Sum (candidate 22709) 1 275 1064 := join (a:=1) (n:=192) (m:=83) (z:=(-520)) (w:=1584) s22709x0_1 s22709x1_2
private theorem p22709x0_1 : Sum (page 22709) 0 32 40538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22709x1_2 : Sum (page 22709) 32 32 (-32683) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22709x0_2 : Sum (page 22709) 0 64 7855 := join (a:=0) (n:=32) (m:=32) (z:=40538) (w:=(-32683)) p22709x0_1 p22709x1_2
private theorem p22709x2_3 : Sum (page 22709) 64 32 (-41683) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22709x3_4 : Sum (page 22709) 96 32 29449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22709x4_5 : Sum (page 22709) 128 28 (-15109) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22709x3_5 : Sum (page 22709) 96 60 14340 := join (a:=96) (n:=32) (m:=28) (z:=29449) (w:=(-15109)) p22709x3_4 p22709x4_5
private theorem p22709x2_5 : Sum (page 22709) 64 92 (-27343) := join (a:=64) (n:=32) (m:=60) (z:=(-41683)) (w:=14340) p22709x2_3 p22709x3_5
private theorem p22709x0_5 : Sum (page 22709) 0 156 (-19488) := join (a:=0) (n:=64) (m:=92) (z:=7855) (w:=(-27343)) p22709x0_2 p22709x2_5
private theorem r22709 : Mixed 22709 22710 := rect_one (certify (K:=275) (blocks:=156) (s:=1064) (t:=(-19488)) (by decide +kernel) s22709x0_2 p22709x0_5 (by decide +kernel))
private theorem g22709 : Mixed 22710 22717 := from_sparse (skip_interval (n:=7) (w:=0x100a02018201a02) (by decide +kernel))
private theorem s22717x0_1 : Sum (candidate 22717) 1 192 (-574) := checked (by decide +kernel)
private theorem s22717x1_2 : Sum (candidate 22717) 193 83 1548 := checked (by decide +kernel)
private theorem s22717x0_2 : Sum (candidate 22717) 1 275 974 := join (a:=1) (n:=192) (m:=83) (z:=(-574)) (w:=1548) s22717x0_1 s22717x1_2
private theorem p22717x0_1 : Sum (page 22717) 0 32 40617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22717x1_2 : Sum (page 22717) 32 32 (-32668) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22717x0_2 : Sum (page 22717) 0 64 7949 := join (a:=0) (n:=32) (m:=32) (z:=40617) (w:=(-32668)) p22717x0_1 p22717x1_2
private theorem p22717x2_3 : Sum (page 22717) 64 32 (-41740) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22717x3_4 : Sum (page 22717) 96 32 29521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22717x4_5 : Sum (page 22717) 128 28 (-15128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22717x3_5 : Sum (page 22717) 96 60 14393 := join (a:=96) (n:=32) (m:=28) (z:=29521) (w:=(-15128)) p22717x3_4 p22717x4_5
private theorem p22717x2_5 : Sum (page 22717) 64 92 (-27347) := join (a:=64) (n:=32) (m:=60) (z:=(-41740)) (w:=14393) p22717x2_3 p22717x3_5
private theorem p22717x0_5 : Sum (page 22717) 0 156 (-19398) := join (a:=0) (n:=64) (m:=92) (z:=7949) (w:=(-27347)) p22717x0_2 p22717x2_5
private theorem r22717 : Mixed 22717 22718 := rect_one (certify (K:=275) (blocks:=156) (s:=974) (t:=(-19398)) (by decide +kernel) s22717x0_2 p22717x0_5 (by decide +kernel))
private theorem g22717 : Mixed 22718 22721 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem s22721x0_1 : Sum (candidate 22721) 1 192 (-619) := checked (by decide +kernel)
private theorem s22721x1_2 : Sum (candidate 22721) 193 83 1572 := checked (by decide +kernel)
private theorem s22721x0_2 : Sum (candidate 22721) 1 275 953 := join (a:=1) (n:=192) (m:=83) (z:=(-619)) (w:=1572) s22721x0_1 s22721x1_2
private theorem p22721x0_1 : Sum (page 22721) 0 32 40542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22721x1_2 : Sum (page 22721) 32 32 (-32703) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22721x0_2 : Sum (page 22721) 0 64 7839 := join (a:=0) (n:=32) (m:=32) (z:=40542) (w:=(-32703)) p22721x0_1 p22721x1_2
private theorem p22721x2_3 : Sum (page 22721) 64 32 (-41760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22721x3_4 : Sum (page 22721) 96 32 29609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22721x4_5 : Sum (page 22721) 128 28 (-15065) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22721x3_5 : Sum (page 22721) 96 60 14544 := join (a:=96) (n:=32) (m:=28) (z:=29609) (w:=(-15065)) p22721x3_4 p22721x4_5
private theorem p22721x2_5 : Sum (page 22721) 64 92 (-27216) := join (a:=64) (n:=32) (m:=60) (z:=(-41760)) (w:=14544) p22721x2_3 p22721x3_5
private theorem p22721x0_5 : Sum (page 22721) 0 156 (-19377) := join (a:=0) (n:=64) (m:=92) (z:=7839) (w:=(-27216)) p22721x0_2 p22721x2_5
private theorem r22721 : Mixed 22721 22722 := rect_one (certify (K:=275) (blocks:=156) (s:=953) (t:=(-19377)) (by decide +kernel) s22721x0_2 p22721x0_5 (by decide +kernel))
private theorem g22721 : Mixed 22722 22727 := from_sparse (skip_interval (n:=5) (w:=0x2048103e02) (by decide +kernel))
private theorem s22727x0_1 : Sum (candidate 22727) 1 192 (-671) := checked (by decide +kernel)
private theorem s22727x1_2 : Sum (candidate 22727) 193 83 1542 := checked (by decide +kernel)
private theorem s22727x0_2 : Sum (candidate 22727) 1 275 871 := join (a:=1) (n:=192) (m:=83) (z:=(-671)) (w:=1542) s22727x0_1 s22727x1_2
private theorem p22727x0_1 : Sum (page 22727) 0 32 40516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22727x1_2 : Sum (page 22727) 32 32 (-32646) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22727x0_2 : Sum (page 22727) 0 64 7870 := join (a:=0) (n:=32) (m:=32) (z:=40516) (w:=(-32646)) p22727x0_1 p22727x1_2
private theorem p22727x2_3 : Sum (page 22727) 64 32 (-41735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22727x3_4 : Sum (page 22727) 96 32 29631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22727x4_5 : Sum (page 22727) 128 28 (-15061) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22727x3_5 : Sum (page 22727) 96 60 14570 := join (a:=96) (n:=32) (m:=28) (z:=29631) (w:=(-15061)) p22727x3_4 p22727x4_5
private theorem p22727x2_5 : Sum (page 22727) 64 92 (-27165) := join (a:=64) (n:=32) (m:=60) (z:=(-41735)) (w:=14570) p22727x2_3 p22727x3_5
private theorem p22727x0_5 : Sum (page 22727) 0 156 (-19295) := join (a:=0) (n:=64) (m:=92) (z:=7870) (w:=(-27165)) p22727x0_2 p22727x2_5
private theorem r22727 : Mixed 22727 22728 := rect_one (certify (K:=275) (blocks:=156) (s:=871) (t:=(-19295)) (by decide +kernel) s22727x0_2 p22727x0_5 (by decide +kernel))
private theorem g22727 : Mixed 22728 22739 := from_sparse (skip_interval (n:=11) (w:=0x8061002808fe04018080e08) (by decide +kernel))
private theorem s22739x0_1 : Sum (candidate 22739) 1 192 (-727) := checked (by decide +kernel)
private theorem s22739x1_2 : Sum (candidate 22739) 193 83 1537 := checked (by decide +kernel)
private theorem s22739x0_2 : Sum (candidate 22739) 1 275 810 := join (a:=1) (n:=192) (m:=83) (z:=(-727)) (w:=1537) s22739x0_1 s22739x1_2
private theorem p22739x0_1 : Sum (page 22739) 0 32 40445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22739x1_2 : Sum (page 22739) 32 32 (-32585) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22739x0_2 : Sum (page 22739) 0 64 7860 := join (a:=0) (n:=32) (m:=32) (z:=40445) (w:=(-32585)) p22739x0_1 p22739x1_2
private theorem p22739x2_3 : Sum (page 22739) 64 32 (-41643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22739x3_4 : Sum (page 22739) 96 32 29703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22739x4_5 : Sum (page 22739) 128 28 (-15154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22739x3_5 : Sum (page 22739) 96 60 14549 := join (a:=96) (n:=32) (m:=28) (z:=29703) (w:=(-15154)) p22739x3_4 p22739x4_5
private theorem p22739x2_5 : Sum (page 22739) 64 92 (-27094) := join (a:=64) (n:=32) (m:=60) (z:=(-41643)) (w:=14549) p22739x2_3 p22739x3_5
private theorem p22739x0_5 : Sum (page 22739) 0 156 (-19234) := join (a:=0) (n:=64) (m:=92) (z:=7860) (w:=(-27094)) p22739x0_2 p22739x2_5
private theorem r22739 : Mixed 22739 22740 := rect_one (certify (K:=275) (blocks:=156) (s:=810) (t:=(-19234)) (by decide +kernel) s22739x0_2 p22739x0_5 (by decide +kernel))
private theorem g22739 : Mixed 22740 22741 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s22741x0_1 : Sum (candidate 22741) 1 192 (-658) := checked (by decide +kernel)
private theorem s22741x1_2 : Sum (candidate 22741) 193 83 1528 := checked (by decide +kernel)
private theorem s22741x0_2 : Sum (candidate 22741) 1 275 870 := join (a:=1) (n:=192) (m:=83) (z:=(-658)) (w:=1528) s22741x0_1 s22741x1_2
private theorem p22741x0_1 : Sum (page 22741) 0 32 40468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22741x1_2 : Sum (page 22741) 32 32 (-32645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22741x0_2 : Sum (page 22741) 0 64 7823 := join (a:=0) (n:=32) (m:=32) (z:=40468) (w:=(-32645)) p22741x0_1 p22741x1_2
private theorem p22741x2_3 : Sum (page 22741) 64 32 (-41650) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22741x3_4 : Sum (page 22741) 96 32 29679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22741x4_5 : Sum (page 22741) 128 28 (-15146) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22741x3_5 : Sum (page 22741) 96 60 14533 := join (a:=96) (n:=32) (m:=28) (z:=29679) (w:=(-15146)) p22741x3_4 p22741x4_5
private theorem p22741x2_5 : Sum (page 22741) 64 92 (-27117) := join (a:=64) (n:=32) (m:=60) (z:=(-41650)) (w:=14533) p22741x2_3 p22741x3_5
private theorem p22741x0_5 : Sum (page 22741) 0 156 (-19294) := join (a:=0) (n:=64) (m:=92) (z:=7823) (w:=(-27117)) p22741x0_2 p22741x2_5
private theorem r22741 : Mixed 22741 22742 := rect_one (certify (K:=275) (blocks:=156) (s:=870) (t:=(-19294)) (by decide +kernel) s22741x0_2 p22741x0_5 (by decide +kernel))
private theorem g22741 : Mixed 22742 22751 := from_sparse (skip_interval (n:=9) (w:=0x2018105602028201202) (by decide +kernel))
private theorem s22751x0_1 : Sum (candidate 22751) 1 192 (-491) := checked (by decide +kernel)
private theorem s22751x1_2 : Sum (candidate 22751) 193 83 1480 := checked (by decide +kernel)
private theorem s22751x0_2 : Sum (candidate 22751) 1 275 989 := join (a:=1) (n:=192) (m:=83) (z:=(-491)) (w:=1480) s22751x0_1 s22751x1_2
private theorem p22751x0_1 : Sum (page 22751) 0 32 40537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22751x1_2 : Sum (page 22751) 32 32 (-32650) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22751x0_2 : Sum (page 22751) 0 64 7887 := join (a:=0) (n:=32) (m:=32) (z:=40537) (w:=(-32650)) p22751x0_1 p22751x1_2
private theorem p22751x2_3 : Sum (page 22751) 64 32 (-41639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22751x3_4 : Sum (page 22751) 96 32 29527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22751x4_5 : Sum (page 22751) 128 28 (-15188) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22751x3_5 : Sum (page 22751) 96 60 14339 := join (a:=96) (n:=32) (m:=28) (z:=29527) (w:=(-15188)) p22751x3_4 p22751x4_5
private theorem p22751x2_5 : Sum (page 22751) 64 92 (-27300) := join (a:=64) (n:=32) (m:=60) (z:=(-41639)) (w:=14339) p22751x2_3 p22751x3_5
private theorem p22751x0_5 : Sum (page 22751) 0 156 (-19413) := join (a:=0) (n:=64) (m:=92) (z:=7887) (w:=(-27300)) p22751x0_2 p22751x2_5
private theorem r22751 : Mixed 22751 22752 := rect_one (certify (K:=275) (blocks:=156) (s:=989) (t:=(-19413)) (by decide +kernel) s22751x0_2 p22751x0_5 (by decide +kernel))
private theorem g22751 : Mixed 22752 22769 := from_sparse (skip_interval (n:=17) (w:=0x10018080a0406808a208058080e04018087a20) (by decide +kernel))
private theorem s22769x0_1 : Sum (candidate 22769) 1 192 (-362) := checked (by decide +kernel)
private theorem s22769x1_2 : Sum (candidate 22769) 193 82 1489 := checked (by decide +kernel)
private theorem s22769x0_2 : Sum (candidate 22769) 1 274 1127 := join (a:=1) (n:=192) (m:=82) (z:=(-362)) (w:=1489) s22769x0_1 s22769x1_2
private theorem p22769x0_1 : Sum (page 22769) 0 32 40468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22769x1_2 : Sum (page 22769) 32 32 (-32524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22769x0_2 : Sum (page 22769) 0 64 7944 := join (a:=0) (n:=32) (m:=32) (z:=40468) (w:=(-32524)) p22769x0_1 p22769x1_2
private theorem p22769x2_3 : Sum (page 22769) 64 32 (-41661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22769x3_4 : Sum (page 22769) 96 32 29399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22769x4_5 : Sum (page 22769) 128 28 (-15166) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22769x3_5 : Sum (page 22769) 96 60 14233 := join (a:=96) (n:=32) (m:=28) (z:=29399) (w:=(-15166)) p22769x3_4 p22769x4_5
private theorem p22769x2_5 : Sum (page 22769) 64 92 (-27428) := join (a:=64) (n:=32) (m:=60) (z:=(-41661)) (w:=14233) p22769x2_3 p22769x3_5
private theorem p22769x0_5 : Sum (page 22769) 0 156 (-19484) := join (a:=0) (n:=64) (m:=92) (z:=7944) (w:=(-27428)) p22769x0_2 p22769x2_5
private theorem r22769 : Mixed 22769 22770 := rect_one (certify (K:=274) (blocks:=156) (s:=1127) (t:=(-19484)) (by decide +kernel) s22769x0_2 p22769x0_5 (by decide +kernel))
private theorem g22769 : Mixed 22770 22777 := from_sparse (skip_interval (n:=7) (w:=0x203202018100e02) (by decide +kernel))
private theorem s22777x0_1 : Sum (candidate 22777) 1 192 (-454) := checked (by decide +kernel)
private theorem s22777x1_2 : Sum (candidate 22777) 193 82 1552 := checked (by decide +kernel)
private theorem s22777x0_2 : Sum (candidate 22777) 1 274 1098 := join (a:=1) (n:=192) (m:=82) (z:=(-454)) (w:=1552) s22777x0_1 s22777x1_2
private theorem p22777x0_1 : Sum (page 22777) 0 32 40454 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22777x1_2 : Sum (page 22777) 32 32 (-32628) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22777x0_2 : Sum (page 22777) 0 64 7826 := join (a:=0) (n:=32) (m:=32) (z:=40454) (w:=(-32628)) p22777x0_1 p22777x1_2
private theorem p22777x2_3 : Sum (page 22777) 64 32 (-41603) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22777x3_4 : Sum (page 22777) 96 32 29462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22777x4_5 : Sum (page 22777) 128 28 (-15140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22777x3_5 : Sum (page 22777) 96 60 14322 := join (a:=96) (n:=32) (m:=28) (z:=29462) (w:=(-15140)) p22777x3_4 p22777x4_5
private theorem p22777x2_5 : Sum (page 22777) 64 92 (-27281) := join (a:=64) (n:=32) (m:=60) (z:=(-41603)) (w:=14322) p22777x2_3 p22777x3_5
private theorem p22777x0_5 : Sum (page 22777) 0 156 (-19455) := join (a:=0) (n:=64) (m:=92) (z:=7826) (w:=(-27281)) p22777x0_2 p22777x2_5
private theorem r22777 : Mixed 22777 22778 := rect_one (certify (K:=274) (blocks:=156) (s:=1098) (t:=(-19455)) (by decide +kernel) s22777x0_2 p22777x0_5 (by decide +kernel))
private theorem g22777 : Mixed 22778 22783 := from_sparse (skip_interval (n:=5) (w:=0x2058101202) (by decide +kernel))
private theorem s22783x0_1 : Sum (candidate 22783) 1 192 (-601) := checked (by decide +kernel)
private theorem s22783x1_2 : Sum (candidate 22783) 193 82 1553 := checked (by decide +kernel)
private theorem s22783x0_2 : Sum (candidate 22783) 1 274 952 := join (a:=1) (n:=192) (m:=82) (z:=(-601)) (w:=1553) s22783x0_1 s22783x1_2
private theorem p22783x0_1 : Sum (page 22783) 0 32 40397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22783x1_2 : Sum (page 22783) 32 32 (-32625) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22783x0_2 : Sum (page 22783) 0 64 7772 := join (a:=0) (n:=32) (m:=32) (z:=40397) (w:=(-32625)) p22783x0_1 p22783x1_2
private theorem p22783x2_3 : Sum (page 22783) 64 32 (-41573) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22783x3_4 : Sum (page 22783) 96 32 29563 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22783x4_5 : Sum (page 22783) 128 28 (-15071) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22783x3_5 : Sum (page 22783) 96 60 14492 := join (a:=96) (n:=32) (m:=28) (z:=29563) (w:=(-15071)) p22783x3_4 p22783x4_5
private theorem p22783x2_5 : Sum (page 22783) 64 92 (-27081) := join (a:=64) (n:=32) (m:=60) (z:=(-41573)) (w:=14492) p22783x2_3 p22783x3_5
private theorem p22783x0_5 : Sum (page 22783) 0 156 (-19309) := join (a:=0) (n:=64) (m:=92) (z:=7772) (w:=(-27081)) p22783x0_2 p22783x2_5
private theorem r22783 : Mixed 22783 22784 := rect_one (certify (K:=274) (blocks:=156) (s:=952) (t:=(-19309)) (by decide +kernel) s22783x0_2 p22783x0_5 (by decide +kernel))
private theorem g22783 : Mixed 22784 22787 := from_sparse (skip_interval (n:=3) (w:=0x80659) (by decide +kernel))
private theorem s22787x0_1 : Sum (candidate 22787) 1 192 (-722) := checked (by decide +kernel)
private theorem s22787x1_2 : Sum (candidate 22787) 193 82 1540 := checked (by decide +kernel)
private theorem s22787x0_2 : Sum (candidate 22787) 1 274 818 := join (a:=1) (n:=192) (m:=82) (z:=(-722)) (w:=1540) s22787x0_1 s22787x1_2
private theorem p22787x0_1 : Sum (page 22787) 0 32 40441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22787x1_2 : Sum (page 22787) 32 32 (-32574) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22787x0_2 : Sum (page 22787) 0 64 7867 := join (a:=0) (n:=32) (m:=32) (z:=40441) (w:=(-32574)) p22787x0_1 p22787x1_2
private theorem p22787x2_3 : Sum (page 22787) 64 32 (-41574) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22787x3_4 : Sum (page 22787) 96 32 29570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22787x4_5 : Sum (page 22787) 128 28 (-15038) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22787x3_5 : Sum (page 22787) 96 60 14532 := join (a:=96) (n:=32) (m:=28) (z:=29570) (w:=(-15038)) p22787x3_4 p22787x4_5
private theorem p22787x2_5 : Sum (page 22787) 64 92 (-27042) := join (a:=64) (n:=32) (m:=60) (z:=(-41574)) (w:=14532) p22787x2_3 p22787x3_5
private theorem p22787x0_5 : Sum (page 22787) 0 156 (-19175) := join (a:=0) (n:=64) (m:=92) (z:=7867) (w:=(-27042)) p22787x0_2 p22787x2_5
private theorem r22787 : Mixed 22787 22788 := rect_one (certify (K:=274) (blocks:=156) (s:=818) (t:=(-19175)) (by decide +kernel) s22787x0_2 p22787x0_5 (by decide +kernel))
private theorem g22787 : Mixed 22788 22801 := from_sparse (skip_interval (n:=13) (w:=0x10038081204028082e08018081a04) (by decide +kernel))
private theorem s22801x0_1 : Sum (candidate 22801) 1 192 (-740) := checked (by decide +kernel)
private theorem s22801x1_2 : Sum (candidate 22801) 193 82 1588 := checked (by decide +kernel)
private theorem s22801x0_2 : Sum (candidate 22801) 1 274 848 := join (a:=1) (n:=192) (m:=82) (z:=(-740)) (w:=1588) s22801x0_1 s22801x1_2
private theorem p22801x0_1 : Sum (page 22801) 0 32 40354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22801x1_2 : Sum (page 22801) 32 32 (-32547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22801x0_2 : Sum (page 22801) 0 64 7807 := join (a:=0) (n:=32) (m:=32) (z:=40354) (w:=(-32547)) p22801x0_1 p22801x1_2
private theorem p22801x2_3 : Sum (page 22801) 64 32 (-41558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22801x3_4 : Sum (page 22801) 96 32 29545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22801x4_5 : Sum (page 22801) 128 28 (-14999) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22801x3_5 : Sum (page 22801) 96 60 14546 := join (a:=96) (n:=32) (m:=28) (z:=29545) (w:=(-14999)) p22801x3_4 p22801x4_5
private theorem p22801x2_5 : Sum (page 22801) 64 92 (-27012) := join (a:=64) (n:=32) (m:=60) (z:=(-41558)) (w:=14546) p22801x2_3 p22801x3_5
private theorem p22801x0_5 : Sum (page 22801) 0 156 (-19205) := join (a:=0) (n:=64) (m:=92) (z:=7807) (w:=(-27012)) p22801x0_2 p22801x2_5
private theorem r22801 : Mixed 22801 22802 := rect_one (certify (K:=274) (blocks:=156) (s:=848) (t:=(-19205)) (by decide +kernel) s22801x0_2 p22801x0_5 (by decide +kernel))
private theorem g22801 : Mixed 22802 22807 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s22807x0_1 : Sum (candidate 22807) 1 192 (-720) := checked (by decide +kernel)
private theorem s22807x1_2 : Sum (candidate 22807) 193 82 1588 := checked (by decide +kernel)
private theorem s22807x0_2 : Sum (candidate 22807) 1 274 868 := join (a:=1) (n:=192) (m:=82) (z:=(-720)) (w:=1588) s22807x0_1 s22807x1_2
private theorem p22807x0_1 : Sum (page 22807) 0 32 40382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22807x1_2 : Sum (page 22807) 32 32 (-32562) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22807x0_2 : Sum (page 22807) 0 64 7820 := join (a:=0) (n:=32) (m:=32) (z:=40382) (w:=(-32562)) p22807x0_1 p22807x1_2
private theorem p22807x2_3 : Sum (page 22807) 64 32 (-41495) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22807x3_4 : Sum (page 22807) 96 32 29516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22807x4_5 : Sum (page 22807) 128 28 (-15066) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22807x3_5 : Sum (page 22807) 96 60 14450 := join (a:=96) (n:=32) (m:=28) (z:=29516) (w:=(-15066)) p22807x3_4 p22807x4_5
private theorem p22807x2_5 : Sum (page 22807) 64 92 (-27045) := join (a:=64) (n:=32) (m:=60) (z:=(-41495)) (w:=14450) p22807x2_3 p22807x3_5
private theorem p22807x0_5 : Sum (page 22807) 0 156 (-19225) := join (a:=0) (n:=64) (m:=92) (z:=7820) (w:=(-27045)) p22807x0_2 p22807x2_5
private theorem r22807 : Mixed 22807 22808 := rect_one (certify (K:=274) (blocks:=156) (s:=868) (t:=(-19225)) (by decide +kernel) s22807x0_2 p22807x0_5 (by decide +kernel))
private theorem g22807 : Mixed 22808 22811 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s22811x0_1 : Sum (candidate 22811) 1 192 (-673) := checked (by decide +kernel)
private theorem s22811x1_2 : Sum (candidate 22811) 193 82 1638 := checked (by decide +kernel)
private theorem s22811x0_2 : Sum (candidate 22811) 1 274 965 := join (a:=1) (n:=192) (m:=82) (z:=(-673)) (w:=1638) s22811x0_1 s22811x1_2
private theorem p22811x0_1 : Sum (page 22811) 0 32 40377 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22811x1_2 : Sum (page 22811) 32 32 (-32524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22811x0_2 : Sum (page 22811) 0 64 7853 := join (a:=0) (n:=32) (m:=32) (z:=40377) (w:=(-32524)) p22811x0_1 p22811x1_2
private theorem p22811x2_3 : Sum (page 22811) 64 32 (-41530) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22811x3_4 : Sum (page 22811) 96 32 29437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22811x4_5 : Sum (page 22811) 128 28 (-15082) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22811x3_5 : Sum (page 22811) 96 60 14355 := join (a:=96) (n:=32) (m:=28) (z:=29437) (w:=(-15082)) p22811x3_4 p22811x4_5
private theorem p22811x2_5 : Sum (page 22811) 64 92 (-27175) := join (a:=64) (n:=32) (m:=60) (z:=(-41530)) (w:=14355) p22811x2_3 p22811x3_5
private theorem p22811x0_5 : Sum (page 22811) 0 156 (-19322) := join (a:=0) (n:=64) (m:=92) (z:=7853) (w:=(-27175)) p22811x0_2 p22811x2_5
private theorem r22811 : Mixed 22811 22812 := rect_one (certify (K:=274) (blocks:=156) (s:=965) (t:=(-19322)) (by decide +kernel) s22811x0_2 p22811x0_5 (by decide +kernel))
private theorem g22811 : Mixed 22812 22817 := from_sparse (skip_interval (n:=5) (w:=0x200d8080e04) (by decide +kernel))
private theorem s22817x0_1 : Sum (candidate 22817) 1 192 (-624) := checked (by decide +kernel)
private theorem s22817x1_2 : Sum (candidate 22817) 193 82 1639 := checked (by decide +kernel)
private theorem s22817x0_2 : Sum (candidate 22817) 1 274 1015 := join (a:=1) (n:=192) (m:=82) (z:=(-624)) (w:=1639) s22817x0_1 s22817x1_2
private theorem p22817x0_1 : Sum (page 22817) 0 32 40384 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22817x1_2 : Sum (page 22817) 32 32 (-32483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22817x0_2 : Sum (page 22817) 0 64 7901 := join (a:=0) (n:=32) (m:=32) (z:=40384) (w:=(-32483)) p22817x0_1 p22817x1_2
private theorem p22817x2_3 : Sum (page 22817) 64 32 (-41568) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22817x3_4 : Sum (page 22817) 96 32 29373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22817x4_5 : Sum (page 22817) 128 28 (-15078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22817x3_5 : Sum (page 22817) 96 60 14295 := join (a:=96) (n:=32) (m:=28) (z:=29373) (w:=(-15078)) p22817x3_4 p22817x4_5
private theorem p22817x2_5 : Sum (page 22817) 64 92 (-27273) := join (a:=64) (n:=32) (m:=60) (z:=(-41568)) (w:=14295) p22817x2_3 p22817x3_5
private theorem p22817x0_5 : Sum (page 22817) 0 156 (-19372) := join (a:=0) (n:=64) (m:=92) (z:=7901) (w:=(-27273)) p22817x0_2 p22817x2_5
private theorem r22817 : Mixed 22817 22818 := rect_one (certify (K:=274) (blocks:=156) (s:=1015) (t:=(-19372)) (by decide +kernel) s22817x0_2 p22817x0_5 (by decide +kernel))
private theorem g22817 : Mixed 22818 22853 := from_sparse (skip_interval (n:=35) (w:=0x101202249001602018106a02038200602148100a02048409e021281006020c8203a02018102602) (by decide +kernel))
private theorem s22853x0_1 : Sum (candidate 22853) 1 192 (-623) := checked (by decide +kernel)
private theorem s22853x1_2 : Sum (candidate 22853) 193 81 1597 := checked (by decide +kernel)
private theorem s22853x0_2 : Sum (candidate 22853) 1 273 974 := join (a:=1) (n:=192) (m:=81) (z:=(-623)) (w:=1597) s22853x0_1 s22853x1_2
private theorem p22853x0_1 : Sum (page 22853) 0 32 40306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22853x1_2 : Sum (page 22853) 32 32 (-32519) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22853x0_2 : Sum (page 22853) 0 64 7787 := join (a:=0) (n:=32) (m:=32) (z:=40306) (w:=(-32519)) p22853x0_1 p22853x1_2
private theorem p22853x2_3 : Sum (page 22853) 64 32 (-41424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22853x3_4 : Sum (page 22853) 96 32 29475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22853x4_5 : Sum (page 22853) 128 28 (-15102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22853x3_5 : Sum (page 22853) 96 60 14373 := join (a:=96) (n:=32) (m:=28) (z:=29475) (w:=(-15102)) p22853x3_4 p22853x4_5
private theorem p22853x2_5 : Sum (page 22853) 64 92 (-27051) := join (a:=64) (n:=32) (m:=60) (z:=(-41424)) (w:=14373) p22853x2_3 p22853x3_5
private theorem p22853x0_5 : Sum (page 22853) 0 156 (-19264) := join (a:=0) (n:=64) (m:=92) (z:=7787) (w:=(-27051)) p22853x0_2 p22853x2_5
private theorem r22853 : Mixed 22853 22854 := rect_one (certify (K:=273) (blocks:=156) (s:=974) (t:=(-19264)) (by decide +kernel) s22853x0_2 p22853x0_5 (by decide +kernel))
private theorem g22853 : Mixed 22854 22859 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s22859x0_1 : Sum (candidate 22859) 1 192 (-665) := checked (by decide +kernel)
private theorem s22859x1_2 : Sum (candidate 22859) 193 81 1514 := checked (by decide +kernel)
private theorem s22859x0_2 : Sum (candidate 22859) 1 273 849 := join (a:=1) (n:=192) (m:=81) (z:=(-665)) (w:=1514) s22859x0_1 s22859x1_2
private theorem p22859x0_1 : Sum (page 22859) 0 32 40306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22859x1_2 : Sum (page 22859) 32 32 (-32460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22859x0_2 : Sum (page 22859) 0 64 7846 := join (a:=0) (n:=32) (m:=32) (z:=40306) (w:=(-32460)) p22859x0_1 p22859x1_2
private theorem p22859x2_3 : Sum (page 22859) 64 32 (-41442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22859x3_4 : Sum (page 22859) 96 32 29481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22859x4_5 : Sum (page 22859) 128 28 (-15024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22859x3_5 : Sum (page 22859) 96 60 14457 := join (a:=96) (n:=32) (m:=28) (z:=29481) (w:=(-15024)) p22859x3_4 p22859x4_5
private theorem p22859x2_5 : Sum (page 22859) 64 92 (-26985) := join (a:=64) (n:=32) (m:=60) (z:=(-41442)) (w:=14457) p22859x2_3 p22859x3_5
private theorem p22859x0_5 : Sum (page 22859) 0 156 (-19139) := join (a:=0) (n:=64) (m:=92) (z:=7846) (w:=(-26985)) p22859x0_2 p22859x2_5
private theorem r22859 : Mixed 22859 22860 := rect_one (certify (K:=273) (blocks:=156) (s:=849) (t:=(-19139)) (by decide +kernel) s22859x0_2 p22859x0_5 (by decide +kernel))
private theorem g22859 : Mixed 22860 22861 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s22861x0_1 : Sum (candidate 22861) 1 192 (-648) := checked (by decide +kernel)
private theorem s22861x1_2 : Sum (candidate 22861) 193 83 1388 := checked (by decide +kernel)
private theorem s22861x0_2 : Sum (candidate 22861) 1 275 740 := join (a:=1) (n:=192) (m:=83) (z:=(-648)) (w:=1388) s22861x0_1 s22861x1_2
private theorem p22861x0_1 : Sum (page 22861) 0 32 40328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22861x1_2 : Sum (page 22861) 32 32 (-32441) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22861x0_2 : Sum (page 22861) 0 64 7887 := join (a:=0) (n:=32) (m:=32) (z:=40328) (w:=(-32441)) p22861x0_1 p22861x1_2
private theorem p22861x2_3 : Sum (page 22861) 64 32 (-41503) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22861x3_4 : Sum (page 22861) 96 32 29445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22861x4_5 : Sum (page 22861) 128 27 (-13893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22861x3_5 : Sum (page 22861) 96 59 15552 := join (a:=96) (n:=32) (m:=27) (z:=29445) (w:=(-13893)) p22861x3_4 p22861x4_5
private theorem p22861x2_5 : Sum (page 22861) 64 91 (-25951) := join (a:=64) (n:=32) (m:=59) (z:=(-41503)) (w:=15552) p22861x2_3 p22861x3_5
private theorem p22861x0_5 : Sum (page 22861) 0 155 (-18064) := join (a:=0) (n:=64) (m:=91) (z:=7887) (w:=(-25951)) p22861x0_2 p22861x2_5
private theorem r22861 : Mixed 22861 22862 := rect_one (certify (K:=275) (blocks:=155) (s:=740) (t:=(-18064)) (by decide +kernel) s22861x0_2 p22861x0_5 (by decide +kernel))
private theorem g22861 : Mixed 22862 22871 := from_sparse (skip_interval (n:=9) (w:=0x20d8101a02028400602) (by decide +kernel))
private theorem s22871x0_1 : Sum (candidate 22871) 1 192 (-532) := checked (by decide +kernel)
private theorem s22871x1_2 : Sum (candidate 22871) 193 83 1442 := checked (by decide +kernel)
private theorem s22871x0_2 : Sum (candidate 22871) 1 275 910 := join (a:=1) (n:=192) (m:=83) (z:=(-532)) (w:=1442) s22871x0_1 s22871x1_2
private theorem p22871x0_1 : Sum (page 22871) 0 32 40257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22871x1_2 : Sum (page 22871) 32 32 (-32497) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22871x0_2 : Sum (page 22871) 0 64 7760 := join (a:=0) (n:=32) (m:=32) (z:=40257) (w:=(-32497)) p22871x0_1 p22871x1_2
private theorem p22871x2_3 : Sum (page 22871) 64 32 (-41481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22871x3_4 : Sum (page 22871) 96 32 29396 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22871x4_5 : Sum (page 22871) 128 27 (-13909) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22871x3_5 : Sum (page 22871) 96 59 15487 := join (a:=96) (n:=32) (m:=27) (z:=29396) (w:=(-13909)) p22871x3_4 p22871x4_5
private theorem p22871x2_5 : Sum (page 22871) 64 91 (-25994) := join (a:=64) (n:=32) (m:=59) (z:=(-41481)) (w:=15487) p22871x2_3 p22871x3_5
private theorem p22871x0_5 : Sum (page 22871) 0 155 (-18234) := join (a:=0) (n:=64) (m:=91) (z:=7760) (w:=(-25994)) p22871x0_2 p22871x2_5
private theorem r22871 : Mixed 22871 22872 := rect_one (certify (K:=275) (blocks:=155) (s:=910) (t:=(-18234)) (by decide +kernel) s22871x0_2 p22871x0_5 (by decide +kernel))
private theorem g22871 : Mixed 22872 22877 := from_sparse (skip_interval (n:=5) (w:=0x401808b208) (by decide +kernel))
private theorem s22877x0_1 : Sum (candidate 22877) 1 192 (-518) := checked (by decide +kernel)
private theorem s22877x1_2 : Sum (candidate 22877) 193 83 1398 := checked (by decide +kernel)
private theorem s22877x0_2 : Sum (candidate 22877) 1 275 880 := join (a:=1) (n:=192) (m:=83) (z:=(-518)) (w:=1398) s22877x0_1 s22877x1_2
private theorem p22877x0_1 : Sum (page 22877) 0 32 40287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22877x1_2 : Sum (page 22877) 32 32 (-32448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22877x0_2 : Sum (page 22877) 0 64 7839 := join (a:=0) (n:=32) (m:=32) (z:=40287) (w:=(-32448)) p22877x0_1 p22877x1_2
private theorem p22877x2_3 : Sum (page 22877) 64 32 (-41417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22877x3_4 : Sum (page 22877) 96 32 29327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22877x4_5 : Sum (page 22877) 128 27 (-13953) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22877x3_5 : Sum (page 22877) 96 59 15374 := join (a:=96) (n:=32) (m:=27) (z:=29327) (w:=(-13953)) p22877x3_4 p22877x4_5
private theorem p22877x2_5 : Sum (page 22877) 64 91 (-26043) := join (a:=64) (n:=32) (m:=59) (z:=(-41417)) (w:=15374) p22877x2_3 p22877x3_5
private theorem p22877x0_5 : Sum (page 22877) 0 155 (-18204) := join (a:=0) (n:=64) (m:=91) (z:=7839) (w:=(-26043)) p22877x0_2 p22877x2_5
private theorem r22877 : Mixed 22877 22878 := rect_one (certify (K:=275) (blocks:=155) (s:=880) (t:=(-18204)) (by decide +kernel) s22877x0_2 p22877x0_5 (by decide +kernel))
private theorem g22877 : Mixed 22878 22901 := from_sparse (skip_interval (n:=23) (w:=0x100602038400a02018101602178201202028106202018811202) (by decide +kernel))
private theorem s22901x0_1 : Sum (candidate 22901) 1 192 (-599) := checked (by decide +kernel)
private theorem s22901x1_2 : Sum (candidate 22901) 193 83 1462 := checked (by decide +kernel)
private theorem s22901x0_2 : Sum (candidate 22901) 1 275 863 := join (a:=1) (n:=192) (m:=83) (z:=(-599)) (w:=1462) s22901x0_1 s22901x1_2
private theorem p22901x0_1 : Sum (page 22901) 0 32 40178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22901x1_2 : Sum (page 22901) 32 32 (-32431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22901x0_2 : Sum (page 22901) 0 64 7747 := join (a:=0) (n:=32) (m:=32) (z:=40178) (w:=(-32431)) p22901x0_1 p22901x1_2
private theorem p22901x2_3 : Sum (page 22901) 64 32 (-41335) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22901x3_4 : Sum (page 22901) 96 32 29394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22901x4_5 : Sum (page 22901) 128 27 (-13993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22901x3_5 : Sum (page 22901) 96 59 15401 := join (a:=96) (n:=32) (m:=27) (z:=29394) (w:=(-13993)) p22901x3_4 p22901x4_5
private theorem p22901x2_5 : Sum (page 22901) 64 91 (-25934) := join (a:=64) (n:=32) (m:=59) (z:=(-41335)) (w:=15401) p22901x2_3 p22901x3_5
private theorem p22901x0_5 : Sum (page 22901) 0 155 (-18187) := join (a:=0) (n:=64) (m:=91) (z:=7747) (w:=(-25934)) p22901x0_2 p22901x2_5
private theorem r22901 : Mixed 22901 22902 := rect_one (certify (K:=275) (blocks:=155) (s:=863) (t:=(-18187)) (by decide +kernel) s22901x0_2 p22901x0_5 (by decide +kernel))
private theorem g22901 : Mixed 22902 22907 := from_sparse (skip_interval (n:=5) (w:=0x2048204a02) (by decide +kernel))
private theorem s22907x0_1 : Sum (candidate 22907) 1 192 (-579) := checked (by decide +kernel)
private theorem s22907x1_2 : Sum (candidate 22907) 193 83 1458 := checked (by decide +kernel)
private theorem s22907x0_2 : Sum (candidate 22907) 1 275 879 := join (a:=1) (n:=192) (m:=83) (z:=(-579)) (w:=1458) s22907x0_1 s22907x1_2
private theorem p22907x0_1 : Sum (page 22907) 0 32 40257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22907x1_2 : Sum (page 22907) 32 32 (-32363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22907x0_2 : Sum (page 22907) 0 64 7894 := join (a:=0) (n:=32) (m:=32) (z:=40257) (w:=(-32363)) p22907x0_1 p22907x1_2
private theorem p22907x2_3 : Sum (page 22907) 64 32 (-41412) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22907x3_4 : Sum (page 22907) 96 32 29321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22907x4_5 : Sum (page 22907) 128 27 (-14006) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22907x3_5 : Sum (page 22907) 96 59 15315 := join (a:=96) (n:=32) (m:=27) (z:=29321) (w:=(-14006)) p22907x3_4 p22907x4_5
private theorem p22907x2_5 : Sum (page 22907) 64 91 (-26097) := join (a:=64) (n:=32) (m:=59) (z:=(-41412)) (w:=15315) p22907x2_3 p22907x3_5
private theorem p22907x0_5 : Sum (page 22907) 0 155 (-18203) := join (a:=0) (n:=64) (m:=91) (z:=7894) (w:=(-26097)) p22907x0_2 p22907x2_5
private theorem r22907 : Mixed 22907 22908 := rect_one (certify (K:=275) (blocks:=155) (s:=879) (t:=(-18203)) (by decide +kernel) s22907x0_2 p22907x0_5 (by decide +kernel))
private theorem g22907 : Mixed 22908 22921 := from_sparse (skip_interval (n:=13) (w:=0x8068080604028081680018083e04) (by decide +kernel))
private theorem s22921x0_1 : Sum (candidate 22921) 1 192 (-732) := checked (by decide +kernel)
private theorem s22921x1_2 : Sum (candidate 22921) 193 82 1597 := checked (by decide +kernel)
private theorem s22921x0_2 : Sum (candidate 22921) 1 274 865 := join (a:=1) (n:=192) (m:=82) (z:=(-732)) (w:=1597) s22921x0_1 s22921x1_2
private theorem p22921x0_1 : Sum (page 22921) 0 32 40224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22921x1_2 : Sum (page 22921) 32 32 (-32437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22921x0_2 : Sum (page 22921) 0 64 7787 := join (a:=0) (n:=32) (m:=32) (z:=40224) (w:=(-32437)) p22921x0_1 p22921x1_2
private theorem p22921x2_3 : Sum (page 22921) 64 32 (-41332) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22921x3_4 : Sum (page 22921) 96 32 29413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22921x4_5 : Sum (page 22921) 128 27 (-13994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22921x3_5 : Sum (page 22921) 96 59 15419 := join (a:=96) (n:=32) (m:=27) (z:=29413) (w:=(-13994)) p22921x3_4 p22921x4_5
private theorem p22921x2_5 : Sum (page 22921) 64 91 (-25913) := join (a:=64) (n:=32) (m:=59) (z:=(-41332)) (w:=15419) p22921x2_3 p22921x3_5
private theorem p22921x0_5 : Sum (page 22921) 0 155 (-18126) := join (a:=0) (n:=64) (m:=91) (z:=7787) (w:=(-25913)) p22921x0_2 p22921x2_5
private theorem r22921 : Mixed 22921 22922 := rect_one (certify (K:=274) (blocks:=155) (s:=865) (t:=(-18126)) (by decide +kernel) s22921x0_2 p22921x0_5 (by decide +kernel))
private theorem g22921 : Mixed 22922 22937 := from_sparse (skip_interval (n:=15) (w:=0x200602088102e0201840ca020c810a202) (by decide +kernel))
private theorem s22937x0_1 : Sum (candidate 22937) 1 192 (-708) := checked (by decide +kernel)
private theorem s22937x1_2 : Sum (candidate 22937) 193 82 1531 := checked (by decide +kernel)
private theorem s22937x0_2 : Sum (candidate 22937) 1 274 823 := join (a:=1) (n:=192) (m:=82) (z:=(-708)) (w:=1531) s22937x0_1 s22937x1_2
private theorem p22937x0_1 : Sum (page 22937) 0 32 40141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22937x1_2 : Sum (page 22937) 32 32 (-32326) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22937x0_2 : Sum (page 22937) 0 64 7815 := join (a:=0) (n:=32) (m:=32) (z:=40141) (w:=(-32326)) p22937x0_1 p22937x1_2
private theorem p22937x2_3 : Sum (page 22937) 64 32 (-41314) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22937x3_4 : Sum (page 22937) 96 32 29241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22937x4_5 : Sum (page 22937) 128 27 (-13826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22937x3_5 : Sum (page 22937) 96 59 15415 := join (a:=96) (n:=32) (m:=27) (z:=29241) (w:=(-13826)) p22937x3_4 p22937x4_5
private theorem p22937x2_5 : Sum (page 22937) 64 91 (-25899) := join (a:=64) (n:=32) (m:=59) (z:=(-41314)) (w:=15415) p22937x2_3 p22937x3_5
private theorem p22937x0_5 : Sum (page 22937) 0 155 (-18084) := join (a:=0) (n:=64) (m:=91) (z:=7815) (w:=(-25899)) p22937x0_2 p22937x2_5
private theorem r22937 : Mixed 22937 22938 := rect_one (certify (K:=274) (blocks:=155) (s:=823) (t:=(-18084)) (by decide +kernel) s22937x0_2 p22937x0_5 (by decide +kernel))
private theorem g22937 : Mixed 22938 22943 := from_sparse (skip_interval (n:=5) (w:=0x2048100e02) (by decide +kernel))
private theorem s22943x0_1 : Sum (candidate 22943) 1 192 (-737) := checked (by decide +kernel)
private theorem s22943x1_2 : Sum (candidate 22943) 193 82 1523 := checked (by decide +kernel)
private theorem s22943x0_2 : Sum (candidate 22943) 1 274 786 := join (a:=1) (n:=192) (m:=82) (z:=(-737)) (w:=1523) s22943x0_1 s22943x1_2
private theorem p22943x0_1 : Sum (page 22943) 0 32 40177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22943x1_2 : Sum (page 22943) 32 32 (-32412) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22943x0_2 : Sum (page 22943) 0 64 7765 := join (a:=0) (n:=32) (m:=32) (z:=40177) (w:=(-32412)) p22943x0_1 p22943x1_2
private theorem p22943x2_3 : Sum (page 22943) 64 32 (-41250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22943x3_4 : Sum (page 22943) 96 32 29303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22943x4_5 : Sum (page 22943) 128 27 (-13865) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22943x3_5 : Sum (page 22943) 96 59 15438 := join (a:=96) (n:=32) (m:=27) (z:=29303) (w:=(-13865)) p22943x3_4 p22943x4_5
private theorem p22943x2_5 : Sum (page 22943) 64 91 (-25812) := join (a:=64) (n:=32) (m:=59) (z:=(-41250)) (w:=15438) p22943x2_3 p22943x3_5
private theorem p22943x0_5 : Sum (page 22943) 0 155 (-18047) := join (a:=0) (n:=64) (m:=91) (z:=7765) (w:=(-25812)) p22943x0_2 p22943x2_5
private theorem r22943 : Mixed 22943 22944 := rect_one (certify (K:=274) (blocks:=155) (s:=786) (t:=(-18047)) (by decide +kernel) s22943x0_2 p22943x0_5 (by decide +kernel))
private theorem g22943 : Mixed 22944 22961 := from_sparse (skip_interval (n:=17) (w:=0x100480816040280806081d8086a04018080a20) (by decide +kernel))
private theorem s22961x0_1 : Sum (candidate 22961) 1 192 (-678) := checked (by decide +kernel)
private theorem s22961x1_2 : Sum (candidate 22961) 193 82 1488 := checked (by decide +kernel)
private theorem s22961x0_2 : Sum (candidate 22961) 1 274 810 := join (a:=1) (n:=192) (m:=82) (z:=(-678)) (w:=1488) s22961x0_1 s22961x1_2
private theorem p22961x0_1 : Sum (page 22961) 0 32 40147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22961x1_2 : Sum (page 22961) 32 32 (-32407) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22961x0_2 : Sum (page 22961) 0 64 7740 := join (a:=0) (n:=32) (m:=32) (z:=40147) (w:=(-32407)) p22961x0_1 p22961x1_2
private theorem p22961x2_3 : Sum (page 22961) 64 32 (-41257) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22961x3_4 : Sum (page 22961) 96 32 29314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22961x4_5 : Sum (page 22961) 128 27 (-13868) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22961x3_5 : Sum (page 22961) 96 59 15446 := join (a:=96) (n:=32) (m:=27) (z:=29314) (w:=(-13868)) p22961x3_4 p22961x4_5
private theorem p22961x2_5 : Sum (page 22961) 64 91 (-25811) := join (a:=64) (n:=32) (m:=59) (z:=(-41257)) (w:=15446) p22961x2_3 p22961x3_5
private theorem p22961x0_5 : Sum (page 22961) 0 155 (-18071) := join (a:=0) (n:=64) (m:=91) (z:=7740) (w:=(-25811)) p22961x0_2 p22961x2_5
private theorem r22961 : Mixed 22961 22962 := rect_one (certify (K:=274) (blocks:=155) (s:=810) (t:=(-18071)) (by decide +kernel) s22961x0_2 p22961x0_5 (by decide +kernel))
private theorem g22961 : Mixed 22962 22963 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s22963x0_1 : Sum (candidate 22963) 1 192 (-604) := checked (by decide +kernel)
private theorem s22963x1_2 : Sum (candidate 22963) 193 82 1465 := checked (by decide +kernel)
private theorem s22963x0_2 : Sum (candidate 22963) 1 274 861 := join (a:=1) (n:=192) (m:=82) (z:=(-604)) (w:=1465) s22963x0_1 s22963x1_2
private theorem p22963x0_1 : Sum (page 22963) 0 32 40148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22963x1_2 : Sum (page 22963) 32 32 (-32392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22963x0_2 : Sum (page 22963) 0 64 7756 := join (a:=0) (n:=32) (m:=32) (z:=40148) (w:=(-32392)) p22963x0_1 p22963x1_2
private theorem p22963x2_3 : Sum (page 22963) 64 32 (-41269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22963x3_4 : Sum (page 22963) 96 32 29264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22963x4_5 : Sum (page 22963) 128 27 (-13873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22963x3_5 : Sum (page 22963) 96 59 15391 := join (a:=96) (n:=32) (m:=27) (z:=29264) (w:=(-13873)) p22963x3_4 p22963x4_5
private theorem p22963x2_5 : Sum (page 22963) 64 91 (-25878) := join (a:=64) (n:=32) (m:=59) (z:=(-41269)) (w:=15391) p22963x2_3 p22963x3_5
private theorem p22963x0_5 : Sum (page 22963) 0 155 (-18122) := join (a:=0) (n:=64) (m:=91) (z:=7756) (w:=(-25878)) p22963x0_2 p22963x2_5
private theorem r22963 : Mixed 22963 22964 := rect_one (certify (K:=274) (blocks:=155) (s:=861) (t:=(-18122)) (by decide +kernel) s22963x0_2 p22963x0_5 (by decide +kernel))
private theorem g22963 : Mixed 22964 22973 := from_sparse (skip_interval (n:=9) (w:=0x401808ce08038080604) (by decide +kernel))
private theorem s22973x0_1 : Sum (candidate 22973) 1 192 (-532) := checked (by decide +kernel)
private theorem s22973x1_2 : Sum (candidate 22973) 193 82 1409 := checked (by decide +kernel)
private theorem s22973x0_2 : Sum (candidate 22973) 1 274 877 := join (a:=1) (n:=192) (m:=82) (z:=(-532)) (w:=1409) s22973x0_1 s22973x1_2
private theorem p22973x0_1 : Sum (page 22973) 0 32 40109 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22973x1_2 : Sum (page 22973) 32 32 (-32260) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22973x0_2 : Sum (page 22973) 0 64 7849 := join (a:=0) (n:=32) (m:=32) (z:=40109) (w:=(-32260)) p22973x0_1 p22973x1_2
private theorem p22973x2_3 : Sum (page 22973) 64 32 (-41286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22973x3_4 : Sum (page 22973) 96 32 29195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22973x4_5 : Sum (page 22973) 128 27 (-13896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22973x3_5 : Sum (page 22973) 96 59 15299 := join (a:=96) (n:=32) (m:=27) (z:=29195) (w:=(-13896)) p22973x3_4 p22973x4_5
private theorem p22973x2_5 : Sum (page 22973) 64 91 (-25987) := join (a:=64) (n:=32) (m:=59) (z:=(-41286)) (w:=15299) p22973x2_3 p22973x3_5
private theorem p22973x0_5 : Sum (page 22973) 0 155 (-18138) := join (a:=0) (n:=64) (m:=91) (z:=7849) (w:=(-25987)) p22973x0_2 p22973x2_5
private theorem r22973 : Mixed 22973 22974 := rect_one (certify (K:=274) (blocks:=155) (s:=877) (t:=(-18138)) (by decide +kernel) s22973x0_2 p22973x0_5 (by decide +kernel))
private theorem g22973 : Mixed 22974 22993 := from_sparse (skip_interval (n:=19) (w:=0x40a60201810fe020282006022181016020d9003202) (by decide +kernel))
private theorem s22993x0_1 : Sum (candidate 22993) 1 192 (-595) := checked (by decide +kernel)
private theorem s22993x1_2 : Sum (candidate 22993) 193 82 1435 := checked (by decide +kernel)
private theorem s22993x0_2 : Sum (candidate 22993) 1 274 840 := join (a:=1) (n:=192) (m:=82) (z:=(-595)) (w:=1435) s22993x0_1 s22993x1_2
private theorem p22993x0_1 : Sum (page 22993) 0 32 40050 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22993x1_2 : Sum (page 22993) 32 32 (-32267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22993x0_2 : Sum (page 22993) 0 64 7783 := join (a:=0) (n:=32) (m:=32) (z:=40050) (w:=(-32267)) p22993x0_1 p22993x1_2
private theorem p22993x2_3 : Sum (page 22993) 64 32 (-41199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22993x3_4 : Sum (page 22993) 96 32 29269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22993x4_5 : Sum (page 22993) 128 27 (-13954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22993x3_5 : Sum (page 22993) 96 59 15315 := join (a:=96) (n:=32) (m:=27) (z:=29269) (w:=(-13954)) p22993x3_4 p22993x4_5
private theorem p22993x2_5 : Sum (page 22993) 64 91 (-25884) := join (a:=64) (n:=32) (m:=59) (z:=(-41199)) (w:=15315) p22993x2_3 p22993x3_5
private theorem p22993x0_5 : Sum (page 22993) 0 155 (-18101) := join (a:=0) (n:=64) (m:=91) (z:=7783) (w:=(-25884)) p22993x0_2 p22993x2_5
private theorem r22993 : Mixed 22993 22994 := rect_one (certify (K:=274) (blocks:=155) (s:=840) (t:=(-18101)) (by decide +kernel) s22993x0_2 p22993x0_5 (by decide +kernel))
private theorem g22993 : Mixed 22994 23003 := from_sparse (skip_interval (n:=9) (w:=0x201820da02068101202) (by decide +kernel))
private theorem s23003x0_1 : Sum (candidate 23003) 1 192 (-633) := checked (by decide +kernel)
private theorem s23003x1_2 : Sum (candidate 23003) 193 81 1541 := checked (by decide +kernel)
private theorem s23003x0_2 : Sum (candidate 23003) 1 273 908 := join (a:=1) (n:=192) (m:=81) (z:=(-633)) (w:=1541) s23003x0_1 s23003x1_2
private theorem p23003x0_1 : Sum (page 23003) 0 32 40018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23003x1_2 : Sum (page 23003) 32 32 (-32268) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23003x0_2 : Sum (page 23003) 0 64 7750 := join (a:=0) (n:=32) (m:=32) (z:=40018) (w:=(-32268)) p23003x0_1 p23003x1_2
private theorem p23003x2_3 : Sum (page 23003) 64 32 (-41188) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23003x3_4 : Sum (page 23003) 96 32 29212 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23003x4_5 : Sum (page 23003) 128 27 (-13880) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23003x3_5 : Sum (page 23003) 96 59 15332 := join (a:=96) (n:=32) (m:=27) (z:=29212) (w:=(-13880)) p23003x3_4 p23003x4_5
private theorem p23003x2_5 : Sum (page 23003) 64 91 (-25856) := join (a:=64) (n:=32) (m:=59) (z:=(-41188)) (w:=15332) p23003x2_3 p23003x3_5
private theorem p23003x0_5 : Sum (page 23003) 0 155 (-18106) := join (a:=0) (n:=64) (m:=91) (z:=7750) (w:=(-25856)) p23003x0_2 p23003x2_5
private theorem r23003 : Mixed 23003 23004 := rect_one (certify (K:=273) (blocks:=155) (s:=908) (t:=(-18106)) (by decide +kernel) s23003x0_2 p23003x0_5 (by decide +kernel))
private theorem g23003 : Mixed 23004 23011 := from_sparse (skip_interval (n:=7) (w:=0x80e20018080a04) (by decide +kernel))
private theorem s23011x0_1 : Sum (candidate 23011) 1 192 (-752) := checked (by decide +kernel)
private theorem s23011x1_2 : Sum (candidate 23011) 193 81 1566 := checked (by decide +kernel)
private theorem s23011x0_2 : Sum (candidate 23011) 1 273 814 := join (a:=1) (n:=192) (m:=81) (z:=(-752)) (w:=1566) s23011x0_1 s23011x1_2
private theorem p23011x0_1 : Sum (page 23011) 0 32 39994 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23011x1_2 : Sum (page 23011) 32 32 (-32194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23011x0_2 : Sum (page 23011) 0 64 7800 := join (a:=0) (n:=32) (m:=32) (z:=39994) (w:=(-32194)) p23011x0_1 p23011x1_2
private theorem p23011x2_3 : Sum (page 23011) 64 32 (-41202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23011x3_4 : Sum (page 23011) 96 32 29216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23011x4_5 : Sum (page 23011) 128 27 (-13826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23011x3_5 : Sum (page 23011) 96 59 15390 := join (a:=96) (n:=32) (m:=27) (z:=29216) (w:=(-13826)) p23011x3_4 p23011x4_5
private theorem p23011x2_5 : Sum (page 23011) 64 91 (-25812) := join (a:=64) (n:=32) (m:=59) (z:=(-41202)) (w:=15390) p23011x2_3 p23011x3_5
private theorem p23011x0_5 : Sum (page 23011) 0 155 (-18012) := join (a:=0) (n:=64) (m:=91) (z:=7800) (w:=(-25812)) p23011x0_2 p23011x2_5
private theorem r23011 : Mixed 23011 23012 := rect_one (certify (K:=273) (blocks:=155) (s:=814) (t:=(-18012)) (by decide +kernel) s23011x0_2 p23011x0_5 (by decide +kernel))
private theorem g23011 : Mixed 23012 23017 := from_sparse (skip_interval (n:=5) (w:=0x8028081204) (by decide +kernel))
private theorem s23017x0_1 : Sum (candidate 23017) 1 192 (-757) := checked (by decide +kernel)
private theorem s23017x1_2 : Sum (candidate 23017) 193 81 1576 := checked (by decide +kernel)
private theorem s23017x0_2 : Sum (candidate 23017) 1 273 819 := join (a:=1) (n:=192) (m:=81) (z:=(-757)) (w:=1576) s23017x0_1 s23017x1_2
private theorem p23017x0_1 : Sum (page 23017) 0 32 40019 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23017x1_2 : Sum (page 23017) 32 32 (-32288) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23017x0_2 : Sum (page 23017) 0 64 7731 := join (a:=0) (n:=32) (m:=32) (z:=40019) (w:=(-32288)) p23017x0_1 p23017x1_2
private theorem p23017x2_3 : Sum (page 23017) 64 32 (-41153) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23017x3_4 : Sum (page 23017) 96 32 29249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23017x4_5 : Sum (page 23017) 128 27 (-13844) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23017x3_5 : Sum (page 23017) 96 59 15405 := join (a:=96) (n:=32) (m:=27) (z:=29249) (w:=(-13844)) p23017x3_4 p23017x4_5
private theorem p23017x2_5 : Sum (page 23017) 64 91 (-25748) := join (a:=64) (n:=32) (m:=59) (z:=(-41153)) (w:=15405) p23017x2_3 p23017x3_5
private theorem p23017x0_5 : Sum (page 23017) 0 155 (-18017) := join (a:=0) (n:=64) (m:=91) (z:=7731) (w:=(-25748)) p23017x0_2 p23017x2_5
private theorem r23017 : Mixed 23017 23018 := rect_one (certify (K:=273) (blocks:=155) (s:=819) (t:=(-18017)) (by decide +kernel) s23017x0_2 p23017x0_5 (by decide +kernel))
private theorem g23017 : Mixed 23018 23021 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s23021x0_1 : Sum (candidate 23021) 1 192 (-752) := checked (by decide +kernel)
private theorem s23021x1_2 : Sum (candidate 23021) 193 81 1628 := checked (by decide +kernel)
private theorem s23021x0_2 : Sum (candidate 23021) 1 273 876 := join (a:=1) (n:=192) (m:=81) (z:=(-752)) (w:=1628) s23021x0_1 s23021x1_2
private theorem p23021x0_1 : Sum (page 23021) 0 32 40005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23021x1_2 : Sum (page 23021) 32 32 (-32332) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23021x0_2 : Sum (page 23021) 0 64 7673 := join (a:=0) (n:=32) (m:=32) (z:=40005) (w:=(-32332)) p23021x0_1 p23021x1_2
private theorem p23021x2_3 : Sum (page 23021) 64 32 (-41145) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23021x3_4 : Sum (page 23021) 96 32 29202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23021x4_5 : Sum (page 23021) 128 27 (-13804) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23021x3_5 : Sum (page 23021) 96 59 15398 := join (a:=96) (n:=32) (m:=27) (z:=29202) (w:=(-13804)) p23021x3_4 p23021x4_5
private theorem p23021x2_5 : Sum (page 23021) 64 91 (-25747) := join (a:=64) (n:=32) (m:=59) (z:=(-41145)) (w:=15398) p23021x2_3 p23021x3_5
private theorem p23021x0_5 : Sum (page 23021) 0 155 (-18074) := join (a:=0) (n:=64) (m:=91) (z:=7673) (w:=(-25747)) p23021x0_2 p23021x2_5
private theorem r23021 : Mixed 23021 23022 := rect_one (certify (K:=273) (blocks:=155) (s:=876) (t:=(-18074)) (by decide +kernel) s23021x0_2 p23021x0_5 (by decide +kernel))
private theorem g23021 : Mixed 23022 23027 := from_sparse (skip_interval (n:=5) (w:=0x2018400e02) (by decide +kernel))
private theorem s23027x0_1 : Sum (candidate 23027) 1 192 (-794) := checked (by decide +kernel)
private theorem s23027x1_2 : Sum (candidate 23027) 193 81 1627 := checked (by decide +kernel)
private theorem s23027x0_2 : Sum (candidate 23027) 1 273 833 := join (a:=1) (n:=192) (m:=81) (z:=(-794)) (w:=1627) s23027x0_1 s23027x1_2
private theorem p23027x0_1 : Sum (page 23027) 0 32 40007 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23027x1_2 : Sum (page 23027) 32 32 (-32183) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23027x0_2 : Sum (page 23027) 0 64 7824 := join (a:=0) (n:=32) (m:=32) (z:=40007) (w:=(-32183)) p23027x0_1 p23027x1_2
private theorem p23027x2_3 : Sum (page 23027) 64 32 (-41176) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23027x3_4 : Sum (page 23027) 96 32 29137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23027x4_5 : Sum (page 23027) 128 27 (-13816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23027x3_5 : Sum (page 23027) 96 59 15321 := join (a:=96) (n:=32) (m:=27) (z:=29137) (w:=(-13816)) p23027x3_4 p23027x4_5
private theorem p23027x2_5 : Sum (page 23027) 64 91 (-25855) := join (a:=64) (n:=32) (m:=59) (z:=(-41176)) (w:=15321) p23027x2_3 p23027x3_5
private theorem p23027x0_5 : Sum (page 23027) 0 155 (-18031) := join (a:=0) (n:=64) (m:=91) (z:=7824) (w:=(-25855)) p23027x0_2 p23027x2_5
private theorem r23027 : Mixed 23027 23028 := rect_one (certify (K:=273) (blocks:=155) (s:=833) (t:=(-18031)) (by decide +kernel) s23027x0_2 p23027x0_5 (by decide +kernel))
private theorem g23027 : Mixed 23028 23029 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s23029x0_1 : Sum (candidate 23029) 1 192 (-756) := checked (by decide +kernel)
private theorem s23029x1_2 : Sum (candidate 23029) 193 81 1615 := checked (by decide +kernel)
private theorem s23029x0_2 : Sum (candidate 23029) 1 273 859 := join (a:=1) (n:=192) (m:=81) (z:=(-756)) (w:=1615) s23029x0_1 s23029x1_2
private theorem p23029x0_1 : Sum (page 23029) 0 32 39982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23029x1_2 : Sum (page 23029) 32 32 (-32164) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23029x0_2 : Sum (page 23029) 0 64 7818 := join (a:=0) (n:=32) (m:=32) (z:=39982) (w:=(-32164)) p23029x0_1 p23029x1_2
private theorem p23029x2_3 : Sum (page 23029) 64 32 (-41170) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23029x3_4 : Sum (page 23029) 96 32 29154 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23029x4_5 : Sum (page 23029) 128 27 (-13859) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23029x3_5 : Sum (page 23029) 96 59 15295 := join (a:=96) (n:=32) (m:=27) (z:=29154) (w:=(-13859)) p23029x3_4 p23029x4_5
private theorem p23029x2_5 : Sum (page 23029) 64 91 (-25875) := join (a:=64) (n:=32) (m:=59) (z:=(-41170)) (w:=15295) p23029x2_3 p23029x3_5
private theorem p23029x0_5 : Sum (page 23029) 0 155 (-18057) := join (a:=0) (n:=64) (m:=91) (z:=7818) (w:=(-25875)) p23029x0_2 p23029x2_5
private theorem r23029 : Mixed 23029 23030 := rect_one (certify (K:=273) (blocks:=155) (s:=859) (t:=(-18057)) (by decide +kernel) s23029x0_2 p23029x0_5 (by decide +kernel))
private theorem g23029 : Mixed 23030 23039 := from_sparse (skip_interval (n:=9) (w:=0x2018100a020f8203602) (by decide +kernel))
private theorem s23039x0_1 : Sum (candidate 23039) 1 192 (-814) := checked (by decide +kernel)
private theorem s23039x1_2 : Sum (candidate 23039) 193 81 1655 := checked (by decide +kernel)
private theorem s23039x0_2 : Sum (candidate 23039) 1 273 841 := join (a:=1) (n:=192) (m:=81) (z:=(-814)) (w:=1655) s23039x0_1 s23039x1_2
private theorem p23039x0_1 : Sum (page 23039) 0 32 39948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23039x1_2 : Sum (page 23039) 32 32 (-32131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23039x0_2 : Sum (page 23039) 0 64 7817 := join (a:=0) (n:=32) (m:=32) (z:=39948) (w:=(-32131)) p23039x0_1 p23039x1_2
private theorem p23039x2_3 : Sum (page 23039) 64 32 (-41134) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23039x3_4 : Sum (page 23039) 96 32 29122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23039x4_5 : Sum (page 23039) 128 27 (-13844) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23039x3_5 : Sum (page 23039) 96 59 15278 := join (a:=96) (n:=32) (m:=27) (z:=29122) (w:=(-13844)) p23039x3_4 p23039x4_5
private theorem p23039x2_5 : Sum (page 23039) 64 91 (-25856) := join (a:=64) (n:=32) (m:=59) (z:=(-41134)) (w:=15278) p23039x2_3 p23039x3_5
private theorem p23039x0_5 : Sum (page 23039) 0 155 (-18039) := join (a:=0) (n:=64) (m:=91) (z:=7817) (w:=(-25856)) p23039x0_2 p23039x2_5
private theorem r23039 : Mixed 23039 23040 := rect_one (certify (K:=273) (blocks:=155) (s:=841) (t:=(-18039)) (by decide +kernel) s23039x0_2 p23039x0_5 (by decide +kernel))
private theorem g23039 : Mixed 23040 23041 := from_sparse (skip_interval (n:=1) (w:=0x2d) (by decide +kernel))
private theorem s23041x0_1 : Sum (candidate 23041) 1 192 (-840) := checked (by decide +kernel)
private theorem s23041x1_2 : Sum (candidate 23041) 193 81 1686 := checked (by decide +kernel)
private theorem s23041x0_2 : Sum (candidate 23041) 1 273 846 := join (a:=1) (n:=192) (m:=81) (z:=(-840)) (w:=1686) s23041x0_1 s23041x1_2
private theorem p23041x0_1 : Sum (page 23041) 0 32 39980 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23041x1_2 : Sum (page 23041) 32 32 (-32204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23041x0_2 : Sum (page 23041) 0 64 7776 := join (a:=0) (n:=32) (m:=32) (z:=39980) (w:=(-32204)) p23041x0_1 p23041x1_2
private theorem p23041x2_3 : Sum (page 23041) 64 32 (-41124) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23041x3_4 : Sum (page 23041) 96 32 29168 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23041x4_5 : Sum (page 23041) 128 27 (-13864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p23041x3_5 : Sum (page 23041) 96 59 15304 := join (a:=96) (n:=32) (m:=27) (z:=29168) (w:=(-13864)) p23041x3_4 p23041x4_5
private theorem p23041x2_5 : Sum (page 23041) 64 91 (-25820) := join (a:=64) (n:=32) (m:=59) (z:=(-41124)) (w:=15304) p23041x2_3 p23041x3_5
private theorem p23041x0_5 : Sum (page 23041) 0 155 (-18044) := join (a:=0) (n:=64) (m:=91) (z:=7776) (w:=(-25820)) p23041x0_2 p23041x2_5
private theorem r23041 : Mixed 23041 23042 := rect_one (certify (K:=273) (blocks:=155) (s:=846) (t:=(-18044)) (by decide +kernel) s23041x0_2 p23041x0_5 (by decide +kernel))
private theorem g23041 : Mixed 23042 23053 := from_sparse (skip_interval (n:=11) (w:=0x100e02048202602028100602) (by decide +kernel))
private theorem h0_1 : Mixed 22619 22620 := r22619
private theorem h1_2 : Mixed 22620 22621 := g22619
private theorem h2_3 : Mixed 22621 22622 := r22621
private theorem h1_3 : Mixed 22620 22622 := mixed_join (b:=22621) h1_2 h2_3
private theorem h0_3 : Mixed 22619 22622 := mixed_join (b:=22620) h0_1 h1_3
private theorem h3_4 : Mixed 22622 22637 := g22621
private theorem h4_5 : Mixed 22637 22638 := r22637
private theorem h5_6 : Mixed 22638 22639 := g22637
private theorem h4_6 : Mixed 22637 22639 := mixed_join (b:=22638) h4_5 h5_6
private theorem h3_6 : Mixed 22622 22639 := mixed_join (b:=22637) h3_4 h4_6
private theorem h0_6 : Mixed 22619 22639 := mixed_join (b:=22622) h0_3 h3_6
private theorem h6_7 : Mixed 22639 22640 := r22639
private theorem h7_8 : Mixed 22640 22643 := g22639
private theorem h8_9 : Mixed 22643 22644 := r22643
private theorem h7_9 : Mixed 22640 22644 := mixed_join (b:=22643) h7_8 h8_9
private theorem h6_9 : Mixed 22639 22644 := mixed_join (b:=22640) h6_7 h7_9
private theorem h9_10 : Mixed 22644 22651 := g22643
private theorem h10_11 : Mixed 22651 22652 := r22651
private theorem h11_12 : Mixed 22652 22669 := g22651
private theorem h10_12 : Mixed 22651 22669 := mixed_join (b:=22652) h10_11 h11_12
private theorem h9_12 : Mixed 22644 22669 := mixed_join (b:=22651) h9_10 h10_12
private theorem h6_12 : Mixed 22639 22669 := mixed_join (b:=22644) h6_9 h9_12
private theorem h0_12 : Mixed 22619 22669 := mixed_join (b:=22639) h0_6 h6_12
private theorem h12_13 : Mixed 22669 22670 := r22669
private theorem h13_14 : Mixed 22670 22679 := g22669
private theorem h14_15 : Mixed 22679 22680 := r22679
private theorem h13_15 : Mixed 22670 22680 := mixed_join (b:=22679) h13_14 h14_15
private theorem h12_15 : Mixed 22669 22680 := mixed_join (b:=22670) h12_13 h13_15
private theorem h15_16 : Mixed 22680 22691 := g22679
private theorem h16_17 : Mixed 22691 22692 := r22691
private theorem h17_18 : Mixed 22692 22697 := g22691
private theorem h16_18 : Mixed 22691 22697 := mixed_join (b:=22692) h16_17 h17_18
private theorem h15_18 : Mixed 22680 22697 := mixed_join (b:=22691) h15_16 h16_18
private theorem h12_18 : Mixed 22669 22697 := mixed_join (b:=22680) h12_15 h15_18
private theorem h18_19 : Mixed 22697 22698 := r22697
private theorem h19_20 : Mixed 22698 22699 := g22697
private theorem h20_21 : Mixed 22699 22700 := r22699
private theorem h19_21 : Mixed 22698 22700 := mixed_join (b:=22699) h19_20 h20_21
private theorem h18_21 : Mixed 22697 22700 := mixed_join (b:=22698) h18_19 h19_21
private theorem h21_22 : Mixed 22700 22709 := g22699
private theorem h22_23 : Mixed 22709 22710 := r22709
private theorem h23_24 : Mixed 22710 22717 := g22709
private theorem h22_24 : Mixed 22709 22717 := mixed_join (b:=22710) h22_23 h23_24
private theorem h21_24 : Mixed 22700 22717 := mixed_join (b:=22709) h21_22 h22_24
private theorem h18_24 : Mixed 22697 22717 := mixed_join (b:=22700) h18_21 h21_24
private theorem h12_24 : Mixed 22669 22717 := mixed_join (b:=22697) h12_18 h18_24
private theorem h0_24 : Mixed 22619 22717 := mixed_join (b:=22669) h0_12 h12_24
private theorem h24_25 : Mixed 22717 22718 := r22717
private theorem h25_26 : Mixed 22718 22721 := g22717
private theorem h26_27 : Mixed 22721 22722 := r22721
private theorem h25_27 : Mixed 22718 22722 := mixed_join (b:=22721) h25_26 h26_27
private theorem h24_27 : Mixed 22717 22722 := mixed_join (b:=22718) h24_25 h25_27
private theorem h27_28 : Mixed 22722 22727 := g22721
private theorem h28_29 : Mixed 22727 22728 := r22727
private theorem h29_30 : Mixed 22728 22739 := g22727
private theorem h28_30 : Mixed 22727 22739 := mixed_join (b:=22728) h28_29 h29_30
private theorem h27_30 : Mixed 22722 22739 := mixed_join (b:=22727) h27_28 h28_30
private theorem h24_30 : Mixed 22717 22739 := mixed_join (b:=22722) h24_27 h27_30
private theorem h30_31 : Mixed 22739 22740 := r22739
private theorem h31_32 : Mixed 22740 22741 := g22739
private theorem h32_33 : Mixed 22741 22742 := r22741
private theorem h31_33 : Mixed 22740 22742 := mixed_join (b:=22741) h31_32 h32_33
private theorem h30_33 : Mixed 22739 22742 := mixed_join (b:=22740) h30_31 h31_33
private theorem h33_34 : Mixed 22742 22751 := g22741
private theorem h34_35 : Mixed 22751 22752 := r22751
private theorem h35_36 : Mixed 22752 22769 := g22751
private theorem h34_36 : Mixed 22751 22769 := mixed_join (b:=22752) h34_35 h35_36
private theorem h33_36 : Mixed 22742 22769 := mixed_join (b:=22751) h33_34 h34_36
private theorem h30_36 : Mixed 22739 22769 := mixed_join (b:=22742) h30_33 h33_36
private theorem h24_36 : Mixed 22717 22769 := mixed_join (b:=22739) h24_30 h30_36
private theorem h36_37 : Mixed 22769 22770 := r22769
private theorem h37_38 : Mixed 22770 22777 := g22769
private theorem h38_39 : Mixed 22777 22778 := r22777
private theorem h37_39 : Mixed 22770 22778 := mixed_join (b:=22777) h37_38 h38_39
private theorem h36_39 : Mixed 22769 22778 := mixed_join (b:=22770) h36_37 h37_39
private theorem h39_40 : Mixed 22778 22783 := g22777
private theorem h40_41 : Mixed 22783 22784 := r22783
private theorem h41_42 : Mixed 22784 22787 := g22783
private theorem h40_42 : Mixed 22783 22787 := mixed_join (b:=22784) h40_41 h41_42
private theorem h39_42 : Mixed 22778 22787 := mixed_join (b:=22783) h39_40 h40_42
private theorem h36_42 : Mixed 22769 22787 := mixed_join (b:=22778) h36_39 h39_42
private theorem h42_43 : Mixed 22787 22788 := r22787
private theorem h43_44 : Mixed 22788 22801 := g22787
private theorem h44_45 : Mixed 22801 22802 := r22801
private theorem h43_45 : Mixed 22788 22802 := mixed_join (b:=22801) h43_44 h44_45
private theorem h42_45 : Mixed 22787 22802 := mixed_join (b:=22788) h42_43 h43_45
private theorem h45_46 : Mixed 22802 22807 := g22801
private theorem h46_47 : Mixed 22807 22808 := r22807
private theorem h47_48 : Mixed 22808 22811 := g22807
private theorem h46_48 : Mixed 22807 22811 := mixed_join (b:=22808) h46_47 h47_48
private theorem h45_48 : Mixed 22802 22811 := mixed_join (b:=22807) h45_46 h46_48
private theorem h42_48 : Mixed 22787 22811 := mixed_join (b:=22802) h42_45 h45_48
private theorem h36_48 : Mixed 22769 22811 := mixed_join (b:=22787) h36_42 h42_48
private theorem h24_48 : Mixed 22717 22811 := mixed_join (b:=22769) h24_36 h36_48
private theorem h0_48 : Mixed 22619 22811 := mixed_join (b:=22717) h0_24 h24_48
private theorem h48_49 : Mixed 22811 22812 := r22811
private theorem h49_50 : Mixed 22812 22817 := g22811
private theorem h50_51 : Mixed 22817 22818 := r22817
private theorem h49_51 : Mixed 22812 22818 := mixed_join (b:=22817) h49_50 h50_51
private theorem h48_51 : Mixed 22811 22818 := mixed_join (b:=22812) h48_49 h49_51
private theorem h51_52 : Mixed 22818 22853 := g22817
private theorem h52_53 : Mixed 22853 22854 := r22853
private theorem h53_54 : Mixed 22854 22859 := g22853
private theorem h52_54 : Mixed 22853 22859 := mixed_join (b:=22854) h52_53 h53_54
private theorem h51_54 : Mixed 22818 22859 := mixed_join (b:=22853) h51_52 h52_54
private theorem h48_54 : Mixed 22811 22859 := mixed_join (b:=22818) h48_51 h51_54
private theorem h54_55 : Mixed 22859 22860 := r22859
private theorem h55_56 : Mixed 22860 22861 := g22859
private theorem h56_57 : Mixed 22861 22862 := r22861
private theorem h55_57 : Mixed 22860 22862 := mixed_join (b:=22861) h55_56 h56_57
private theorem h54_57 : Mixed 22859 22862 := mixed_join (b:=22860) h54_55 h55_57
private theorem h57_58 : Mixed 22862 22871 := g22861
private theorem h58_59 : Mixed 22871 22872 := r22871
private theorem h59_60 : Mixed 22872 22877 := g22871
private theorem h58_60 : Mixed 22871 22877 := mixed_join (b:=22872) h58_59 h59_60
private theorem h57_60 : Mixed 22862 22877 := mixed_join (b:=22871) h57_58 h58_60
private theorem h54_60 : Mixed 22859 22877 := mixed_join (b:=22862) h54_57 h57_60
private theorem h48_60 : Mixed 22811 22877 := mixed_join (b:=22859) h48_54 h54_60
private theorem h60_61 : Mixed 22877 22878 := r22877
private theorem h61_62 : Mixed 22878 22901 := g22877
private theorem h62_63 : Mixed 22901 22902 := r22901
private theorem h61_63 : Mixed 22878 22902 := mixed_join (b:=22901) h61_62 h62_63
private theorem h60_63 : Mixed 22877 22902 := mixed_join (b:=22878) h60_61 h61_63
private theorem h63_64 : Mixed 22902 22907 := g22901
private theorem h64_65 : Mixed 22907 22908 := r22907
private theorem h65_66 : Mixed 22908 22921 := g22907
private theorem h64_66 : Mixed 22907 22921 := mixed_join (b:=22908) h64_65 h65_66
private theorem h63_66 : Mixed 22902 22921 := mixed_join (b:=22907) h63_64 h64_66
private theorem h60_66 : Mixed 22877 22921 := mixed_join (b:=22902) h60_63 h63_66
private theorem h66_67 : Mixed 22921 22922 := r22921
private theorem h67_68 : Mixed 22922 22937 := g22921
private theorem h68_69 : Mixed 22937 22938 := r22937
private theorem h67_69 : Mixed 22922 22938 := mixed_join (b:=22937) h67_68 h68_69
private theorem h66_69 : Mixed 22921 22938 := mixed_join (b:=22922) h66_67 h67_69
private theorem h69_70 : Mixed 22938 22943 := g22937
private theorem h70_71 : Mixed 22943 22944 := r22943
private theorem h71_72 : Mixed 22944 22961 := g22943
private theorem h70_72 : Mixed 22943 22961 := mixed_join (b:=22944) h70_71 h71_72
private theorem h69_72 : Mixed 22938 22961 := mixed_join (b:=22943) h69_70 h70_72
private theorem h66_72 : Mixed 22921 22961 := mixed_join (b:=22938) h66_69 h69_72
private theorem h60_72 : Mixed 22877 22961 := mixed_join (b:=22921) h60_66 h66_72
private theorem h48_72 : Mixed 22811 22961 := mixed_join (b:=22877) h48_60 h60_72
private theorem h72_73 : Mixed 22961 22962 := r22961
private theorem h73_74 : Mixed 22962 22963 := g22961
private theorem h74_75 : Mixed 22963 22964 := r22963
private theorem h73_75 : Mixed 22962 22964 := mixed_join (b:=22963) h73_74 h74_75
private theorem h72_75 : Mixed 22961 22964 := mixed_join (b:=22962) h72_73 h73_75
private theorem h75_76 : Mixed 22964 22973 := g22963
private theorem h76_77 : Mixed 22973 22974 := r22973
private theorem h77_78 : Mixed 22974 22993 := g22973
private theorem h76_78 : Mixed 22973 22993 := mixed_join (b:=22974) h76_77 h77_78
private theorem h75_78 : Mixed 22964 22993 := mixed_join (b:=22973) h75_76 h76_78
private theorem h72_78 : Mixed 22961 22993 := mixed_join (b:=22964) h72_75 h75_78
private theorem h78_79 : Mixed 22993 22994 := r22993
private theorem h79_80 : Mixed 22994 23003 := g22993
private theorem h80_81 : Mixed 23003 23004 := r23003
private theorem h79_81 : Mixed 22994 23004 := mixed_join (b:=23003) h79_80 h80_81
private theorem h78_81 : Mixed 22993 23004 := mixed_join (b:=22994) h78_79 h79_81
private theorem h81_82 : Mixed 23004 23011 := g23003
private theorem h82_83 : Mixed 23011 23012 := r23011
private theorem h83_84 : Mixed 23012 23017 := g23011
private theorem h82_84 : Mixed 23011 23017 := mixed_join (b:=23012) h82_83 h83_84
private theorem h81_84 : Mixed 23004 23017 := mixed_join (b:=23011) h81_82 h82_84
private theorem h78_84 : Mixed 22993 23017 := mixed_join (b:=23004) h78_81 h81_84
private theorem h72_84 : Mixed 22961 23017 := mixed_join (b:=22993) h72_78 h78_84
private theorem h84_85 : Mixed 23017 23018 := r23017
private theorem h85_86 : Mixed 23018 23021 := g23017
private theorem h86_87 : Mixed 23021 23022 := r23021
private theorem h85_87 : Mixed 23018 23022 := mixed_join (b:=23021) h85_86 h86_87
private theorem h84_87 : Mixed 23017 23022 := mixed_join (b:=23018) h84_85 h85_87
private theorem h87_88 : Mixed 23022 23027 := g23021
private theorem h88_89 : Mixed 23027 23028 := r23027
private theorem h89_90 : Mixed 23028 23029 := g23027
private theorem h88_90 : Mixed 23027 23029 := mixed_join (b:=23028) h88_89 h89_90
private theorem h87_90 : Mixed 23022 23029 := mixed_join (b:=23027) h87_88 h88_90
private theorem h84_90 : Mixed 23017 23029 := mixed_join (b:=23022) h84_87 h87_90
private theorem h90_91 : Mixed 23029 23030 := r23029
private theorem h91_92 : Mixed 23030 23039 := g23029
private theorem h92_93 : Mixed 23039 23040 := r23039
private theorem h91_93 : Mixed 23030 23040 := mixed_join (b:=23039) h91_92 h92_93
private theorem h90_93 : Mixed 23029 23040 := mixed_join (b:=23030) h90_91 h91_93
private theorem h93_94 : Mixed 23040 23041 := g23039
private theorem h94_95 : Mixed 23041 23042 := r23041
private theorem h95_96 : Mixed 23042 23053 := g23041
private theorem h94_96 : Mixed 23041 23053 := mixed_join (b:=23042) h94_95 h95_96
private theorem h93_96 : Mixed 23040 23053 := mixed_join (b:=23041) h93_94 h94_96
private theorem h90_96 : Mixed 23029 23053 := mixed_join (b:=23040) h90_93 h93_96
private theorem h84_96 : Mixed 23017 23053 := mixed_join (b:=23029) h84_90 h90_96
private theorem h72_96 : Mixed 22961 23053 := mixed_join (b:=23017) h72_84 h84_96
private theorem h48_96 : Mixed 22811 23053 := mixed_join (b:=22961) h48_72 h72_96
private theorem h0_96 : Mixed 22619 23053 := mixed_join (b:=22811) h0_48 h48_96
public theorem rows : Mixed 22619 23053 := h0_96
end ButheNumeric.Rect.RectGroup054
