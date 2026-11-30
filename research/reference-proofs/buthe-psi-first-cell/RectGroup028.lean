module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup028
private theorem s10601x0_1 : Sum (candidate 10601) 1 192 (-1835) := checked (by decide +kernel)
private theorem s10601x1_2 : Sum (candidate 10601) 193 192 2197 := checked (by decide +kernel)
private theorem s10601x2_3 : Sum (candidate 10601) 385 20 (-698) := checked (by decide +kernel)
private theorem s10601x1_3 : Sum (candidate 10601) 193 212 1499 := join (a:=193) (n:=192) (m:=20) (z:=2197) (w:=(-698)) s10601x1_2 s10601x2_3
private theorem s10601x0_3 : Sum (candidate 10601) 1 404 (-336) := join (a:=1) (n:=192) (m:=212) (z:=(-1835)) (w:=1499) s10601x0_1 s10601x1_3
private theorem p10601x0_1 : Sum (page 10601) 0 32 86904 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10601x1_2 : Sum (page 10601) 32 32 (-70040) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10601x0_2 : Sum (page 10601) 0 64 16864 := join (a:=0) (n:=32) (m:=32) (z:=86904) (w:=(-70040)) p10601x0_1 p10601x1_2
private theorem p10601x2_3 : Sum (page 10601) 64 32 (-89411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10601x3_4 : Sum (page 10601) 96 32 63461 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10601x2_4 : Sum (page 10601) 64 64 (-25950) := join (a:=64) (n:=32) (m:=32) (z:=(-89411)) (w:=63461) p10601x2_3 p10601x3_4
private theorem p10601x0_4 : Sum (page 10601) 0 128 (-9086) := join (a:=0) (n:=64) (m:=64) (z:=16864) (w:=(-25950)) p10601x0_2 p10601x2_4
private theorem p10601x4_5 : Sum (page 10601) 128 32 9373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10601x5_6 : Sum (page 10601) 160 32 3108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10601x4_6 : Sum (page 10601) 128 64 12481 := join (a:=128) (n:=32) (m:=32) (z:=9373) (w:=3108) p10601x4_5 p10601x5_6
private theorem p10601x6_7 : Sum (page 10601) 192 32 (-41277) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10601x7_8 : Sum (page 10601) 224 4 9939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10601x6_8 : Sum (page 10601) 192 36 (-31338) := join (a:=192) (n:=32) (m:=4) (z:=(-41277)) (w:=9939) p10601x6_7 p10601x7_8
private theorem p10601x4_8 : Sum (page 10601) 128 100 (-18857) := join (a:=128) (n:=64) (m:=36) (z:=12481) (w:=(-31338)) p10601x4_6 p10601x6_8
private theorem p10601x0_8 : Sum (page 10601) 0 228 (-27943) := join (a:=0) (n:=128) (m:=100) (z:=(-9086)) (w:=(-18857)) p10601x0_4 p10601x4_8
private theorem r10601 : Mixed 10601 10602 := rect_one (certify (K:=404) (blocks:=228) (s:=(-336)) (t:=(-27943)) (by decide +kernel) s10601x0_3 p10601x0_8 (by decide +kernel))
private theorem g10601 : Mixed 10602 10607 := from_sparse (skip_interval (n:=5) (w:=0x2018102e02) (by decide +kernel))
private theorem s10607x0_1 : Sum (candidate 10607) 1 192 (-1785) := checked (by decide +kernel)
private theorem s10607x1_2 : Sum (candidate 10607) 193 192 2336 := checked (by decide +kernel)
private theorem s10607x2_3 : Sum (candidate 10607) 385 19 (-678) := checked (by decide +kernel)
private theorem s10607x1_3 : Sum (candidate 10607) 193 211 1658 := join (a:=193) (n:=192) (m:=19) (z:=2336) (w:=(-678)) s10607x1_2 s10607x2_3
private theorem s10607x0_3 : Sum (candidate 10607) 1 403 (-127) := join (a:=1) (n:=192) (m:=211) (z:=(-1785)) (w:=1658) s10607x0_1 s10607x1_3
private theorem p10607x0_1 : Sum (page 10607) 0 32 86862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10607x1_2 : Sum (page 10607) 32 32 (-70002) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10607x0_2 : Sum (page 10607) 0 64 16860 := join (a:=0) (n:=32) (m:=32) (z:=86862) (w:=(-70002)) p10607x0_1 p10607x1_2
private theorem p10607x2_3 : Sum (page 10607) 64 32 (-89433) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10607x3_4 : Sum (page 10607) 96 32 63420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10607x2_4 : Sum (page 10607) 64 64 (-26013) := join (a:=64) (n:=32) (m:=32) (z:=(-89433)) (w:=63420) p10607x2_3 p10607x3_4
private theorem p10607x0_4 : Sum (page 10607) 0 128 (-9153) := join (a:=0) (n:=64) (m:=64) (z:=16860) (w:=(-26013)) p10607x0_2 p10607x2_4
private theorem p10607x4_5 : Sum (page 10607) 128 32 9412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10607x5_6 : Sum (page 10607) 160 32 3050 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10607x4_6 : Sum (page 10607) 128 64 12462 := join (a:=128) (n:=32) (m:=32) (z:=9412) (w:=3050) p10607x4_5 p10607x5_6
private theorem p10607x6_7 : Sum (page 10607) 192 32 (-41295) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10607x7_8 : Sum (page 10607) 224 4 9904 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10607x6_8 : Sum (page 10607) 192 36 (-31391) := join (a:=192) (n:=32) (m:=4) (z:=(-41295)) (w:=9904) p10607x6_7 p10607x7_8
private theorem p10607x4_8 : Sum (page 10607) 128 100 (-18929) := join (a:=128) (n:=64) (m:=36) (z:=12462) (w:=(-31391)) p10607x4_6 p10607x6_8
private theorem p10607x0_8 : Sum (page 10607) 0 228 (-28082) := join (a:=0) (n:=128) (m:=100) (z:=(-9153)) (w:=(-18929)) p10607x0_4 p10607x4_8
private theorem r10607 : Mixed 10607 10608 := rect_one (certify (K:=403) (blocks:=228) (s:=(-127)) (t:=(-28082)) (by decide +kernel) s10607x0_3 p10607x0_8 (by decide +kernel))
private theorem g10607 : Mixed 10608 10609 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s10609x0_1 : Sum (candidate 10609) 1 192 (-1880) := checked (by decide +kernel)
private theorem s10609x1_2 : Sum (candidate 10609) 193 192 2407 := checked (by decide +kernel)
private theorem s10609x2_3 : Sum (candidate 10609) 385 19 (-718) := checked (by decide +kernel)
private theorem s10609x1_3 : Sum (candidate 10609) 193 211 1689 := join (a:=193) (n:=192) (m:=19) (z:=2407) (w:=(-718)) s10609x1_2 s10609x2_3
private theorem s10609x0_3 : Sum (candidate 10609) 1 403 (-191) := join (a:=1) (n:=192) (m:=211) (z:=(-1880)) (w:=1689) s10609x0_1 s10609x1_3
private theorem p10609x0_1 : Sum (page 10609) 0 32 86837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10609x1_2 : Sum (page 10609) 32 32 (-69975) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10609x0_2 : Sum (page 10609) 0 64 16862 := join (a:=0) (n:=32) (m:=32) (z:=86837) (w:=(-69975)) p10609x0_1 p10609x1_2
private theorem p10609x2_3 : Sum (page 10609) 64 32 (-89361) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10609x3_4 : Sum (page 10609) 96 32 63348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10609x2_4 : Sum (page 10609) 64 64 (-26013) := join (a:=64) (n:=32) (m:=32) (z:=(-89361)) (w:=63348) p10609x2_3 p10609x3_4
private theorem p10609x0_4 : Sum (page 10609) 0 128 (-9151) := join (a:=0) (n:=64) (m:=64) (z:=16862) (w:=(-26013)) p10609x0_2 p10609x2_4
private theorem p10609x4_5 : Sum (page 10609) 128 32 9442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10609x5_6 : Sum (page 10609) 160 32 3039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10609x4_6 : Sum (page 10609) 128 64 12481 := join (a:=128) (n:=32) (m:=32) (z:=9442) (w:=3039) p10609x4_5 p10609x5_6
private theorem p10609x6_7 : Sum (page 10609) 192 32 (-41258) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10609x7_8 : Sum (page 10609) 224 4 9910 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10609x6_8 : Sum (page 10609) 192 36 (-31348) := join (a:=192) (n:=32) (m:=4) (z:=(-41258)) (w:=9910) p10609x6_7 p10609x7_8
private theorem p10609x4_8 : Sum (page 10609) 128 100 (-18867) := join (a:=128) (n:=64) (m:=36) (z:=12481) (w:=(-31348)) p10609x4_6 p10609x6_8
private theorem p10609x0_8 : Sum (page 10609) 0 228 (-28018) := join (a:=0) (n:=128) (m:=100) (z:=(-9151)) (w:=(-18867)) p10609x0_4 p10609x4_8
private theorem r10609 : Mixed 10609 10610 := rect_one (certify (K:=403) (blocks:=228) (s:=(-191)) (t:=(-28018)) (by decide +kernel) s10609x0_3 p10609x0_8 (by decide +kernel))
private theorem g10609 : Mixed 10610 10613 := from_sparse (skip_interval (n:=3) (w:=0x10a202) (by decide +kernel))
private theorem s10613x0_1 : Sum (candidate 10613) 1 192 (-1806) := checked (by decide +kernel)
private theorem s10613x1_2 : Sum (candidate 10613) 193 192 2314 := checked (by decide +kernel)
private theorem s10613x2_3 : Sum (candidate 10613) 385 19 (-693) := checked (by decide +kernel)
private theorem s10613x1_3 : Sum (candidate 10613) 193 211 1621 := join (a:=193) (n:=192) (m:=19) (z:=2314) (w:=(-693)) s10613x1_2 s10613x2_3
private theorem s10613x0_3 : Sum (candidate 10613) 1 403 (-185) := join (a:=1) (n:=192) (m:=211) (z:=(-1806)) (w:=1621) s10613x0_1 s10613x1_3
private theorem p10613x0_1 : Sum (page 10613) 0 32 86796 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10613x1_2 : Sum (page 10613) 32 32 (-69899) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10613x0_2 : Sum (page 10613) 0 64 16897 := join (a:=0) (n:=32) (m:=32) (z:=86796) (w:=(-69899)) p10613x0_1 p10613x1_2
private theorem p10613x2_3 : Sum (page 10613) 64 32 (-89318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10613x3_4 : Sum (page 10613) 96 32 63347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10613x2_4 : Sum (page 10613) 64 64 (-25971) := join (a:=64) (n:=32) (m:=32) (z:=(-89318)) (w:=63347) p10613x2_3 p10613x3_4
private theorem p10613x0_4 : Sum (page 10613) 0 128 (-9074) := join (a:=0) (n:=64) (m:=64) (z:=16897) (w:=(-25971)) p10613x0_2 p10613x2_4
private theorem p10613x4_5 : Sum (page 10613) 128 32 9393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10613x5_6 : Sum (page 10613) 160 32 3013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10613x4_6 : Sum (page 10613) 128 64 12406 := join (a:=128) (n:=32) (m:=32) (z:=9393) (w:=3013) p10613x4_5 p10613x5_6
private theorem p10613x6_7 : Sum (page 10613) 192 32 (-41263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10613x7_8 : Sum (page 10613) 224 4 9907 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10613x6_8 : Sum (page 10613) 192 36 (-31356) := join (a:=192) (n:=32) (m:=4) (z:=(-41263)) (w:=9907) p10613x6_7 p10613x7_8
private theorem p10613x4_8 : Sum (page 10613) 128 100 (-18950) := join (a:=128) (n:=64) (m:=36) (z:=12406) (w:=(-31356)) p10613x4_6 p10613x6_8
private theorem p10613x0_8 : Sum (page 10613) 0 228 (-28024) := join (a:=0) (n:=128) (m:=100) (z:=(-9074)) (w:=(-18950)) p10613x0_4 p10613x4_8
private theorem r10613 : Mixed 10613 10614 := rect_one (certify (K:=403) (blocks:=228) (s:=(-185)) (t:=(-28024)) (by decide +kernel) s10613x0_3 p10613x0_8 (by decide +kernel))
private theorem g10613 : Mixed 10614 10627 := from_sparse (skip_interval (n:=13) (w:=0x20894c0602068100e02018200a02) (by decide +kernel))
private theorem s10627x0_1 : Sum (candidate 10627) 1 192 (-1967) := checked (by decide +kernel)
private theorem s10627x1_2 : Sum (candidate 10627) 193 192 2358 := checked (by decide +kernel)
private theorem s10627x2_3 : Sum (candidate 10627) 385 19 (-704) := checked (by decide +kernel)
private theorem s10627x1_3 : Sum (candidate 10627) 193 211 1654 := join (a:=193) (n:=192) (m:=19) (z:=2358) (w:=(-704)) s10627x1_2 s10627x2_3
private theorem s10627x0_3 : Sum (candidate 10627) 1 403 (-313) := join (a:=1) (n:=192) (m:=211) (z:=(-1967)) (w:=1654) s10627x0_1 s10627x1_3
private theorem p10627x0_1 : Sum (page 10627) 0 32 86602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10627x1_2 : Sum (page 10627) 32 32 (-69814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10627x0_2 : Sum (page 10627) 0 64 16788 := join (a:=0) (n:=32) (m:=32) (z:=86602) (w:=(-69814)) p10627x0_1 p10627x1_2
private theorem p10627x2_3 : Sum (page 10627) 64 32 (-89209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10627x3_4 : Sum (page 10627) 96 32 63274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10627x2_4 : Sum (page 10627) 64 64 (-25935) := join (a:=64) (n:=32) (m:=32) (z:=(-89209)) (w:=63274) p10627x2_3 p10627x3_4
private theorem p10627x0_4 : Sum (page 10627) 0 128 (-9147) := join (a:=0) (n:=64) (m:=64) (z:=16788) (w:=(-25935)) p10627x0_2 p10627x2_4
private theorem p10627x4_5 : Sum (page 10627) 128 32 9450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10627x5_6 : Sum (page 10627) 160 32 3046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10627x4_6 : Sum (page 10627) 128 64 12496 := join (a:=128) (n:=32) (m:=32) (z:=9450) (w:=3046) p10627x4_5 p10627x5_6
private theorem p10627x6_7 : Sum (page 10627) 192 32 (-41160) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10627x7_8 : Sum (page 10627) 224 4 9915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10627x6_8 : Sum (page 10627) 192 36 (-31245) := join (a:=192) (n:=32) (m:=4) (z:=(-41160)) (w:=9915) p10627x6_7 p10627x7_8
private theorem p10627x4_8 : Sum (page 10627) 128 100 (-18749) := join (a:=128) (n:=64) (m:=36) (z:=12496) (w:=(-31245)) p10627x4_6 p10627x6_8
private theorem p10627x0_8 : Sum (page 10627) 0 228 (-27896) := join (a:=0) (n:=128) (m:=100) (z:=(-9147)) (w:=(-18749)) p10627x0_4 p10627x4_8
private theorem r10627 : Mixed 10627 10628 := rect_one (certify (K:=403) (blocks:=228) (s:=(-313)) (t:=(-27896)) (by decide +kernel) s10627x0_3 p10627x0_8 (by decide +kernel))
private theorem g10627 : Mixed 10628 10631 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s10631x0_1 : Sum (candidate 10631) 1 192 (-1894) := checked (by decide +kernel)
private theorem s10631x1_2 : Sum (candidate 10631) 193 192 2255 := checked (by decide +kernel)
private theorem s10631x2_3 : Sum (candidate 10631) 385 18 (-628) := checked (by decide +kernel)
private theorem s10631x1_3 : Sum (candidate 10631) 193 210 1627 := join (a:=193) (n:=192) (m:=18) (z:=2255) (w:=(-628)) s10631x1_2 s10631x2_3
private theorem s10631x0_3 : Sum (candidate 10631) 1 402 (-267) := join (a:=1) (n:=192) (m:=210) (z:=(-1894)) (w:=1627) s10631x0_1 s10631x1_3
private theorem p10631x0_1 : Sum (page 10631) 0 32 86644 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10631x1_2 : Sum (page 10631) 32 32 (-69783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10631x0_2 : Sum (page 10631) 0 64 16861 := join (a:=0) (n:=32) (m:=32) (z:=86644) (w:=(-69783)) p10631x0_1 p10631x1_2
private theorem p10631x2_3 : Sum (page 10631) 64 32 (-89196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10631x3_4 : Sum (page 10631) 96 32 63269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10631x2_4 : Sum (page 10631) 64 64 (-25927) := join (a:=64) (n:=32) (m:=32) (z:=(-89196)) (w:=63269) p10631x2_3 p10631x3_4
private theorem p10631x0_4 : Sum (page 10631) 0 128 (-9066) := join (a:=0) (n:=64) (m:=64) (z:=16861) (w:=(-25927)) p10631x0_2 p10631x2_4
private theorem p10631x4_5 : Sum (page 10631) 128 32 9429 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10631x5_6 : Sum (page 10631) 160 32 3031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10631x4_6 : Sum (page 10631) 128 64 12460 := join (a:=128) (n:=32) (m:=32) (z:=9429) (w:=3031) p10631x4_5 p10631x5_6
private theorem p10631x6_7 : Sum (page 10631) 192 32 (-41142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10631x7_8 : Sum (page 10631) 224 4 9876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10631x6_8 : Sum (page 10631) 192 36 (-31266) := join (a:=192) (n:=32) (m:=4) (z:=(-41142)) (w:=9876) p10631x6_7 p10631x7_8
private theorem p10631x4_8 : Sum (page 10631) 128 100 (-18806) := join (a:=128) (n:=64) (m:=36) (z:=12460) (w:=(-31266)) p10631x4_6 p10631x6_8
private theorem p10631x0_8 : Sum (page 10631) 0 228 (-27872) := join (a:=0) (n:=128) (m:=100) (z:=(-9066)) (w:=(-18806)) p10631x0_4 p10631x4_8
private theorem r10631 : Mixed 10631 10632 := rect_one (certify (K:=402) (blocks:=228) (s:=(-267)) (t:=(-27872)) (by decide +kernel) s10631x0_3 p10631x0_8 (by decide +kernel))
private theorem g10631 : Mixed 10632 10639 := from_sparse (skip_interval (n:=7) (w:=0x81604018083e08) (by decide +kernel))
private theorem s10639x0_1 : Sum (candidate 10639) 1 192 (-1705) := checked (by decide +kernel)
private theorem s10639x1_2 : Sum (candidate 10639) 193 192 2282 := checked (by decide +kernel)
private theorem s10639x2_3 : Sum (candidate 10639) 385 18 (-694) := checked (by decide +kernel)
private theorem s10639x1_3 : Sum (candidate 10639) 193 210 1588 := join (a:=193) (n:=192) (m:=18) (z:=2282) (w:=(-694)) s10639x1_2 s10639x2_3
private theorem s10639x0_3 : Sum (candidate 10639) 1 402 (-117) := join (a:=1) (n:=192) (m:=210) (z:=(-1705)) (w:=1588) s10639x0_1 s10639x1_3
private theorem p10639x0_1 : Sum (page 10639) 0 32 86595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10639x1_2 : Sum (page 10639) 32 32 (-69764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10639x0_2 : Sum (page 10639) 0 64 16831 := join (a:=0) (n:=32) (m:=32) (z:=86595) (w:=(-69764)) p10639x0_1 p10639x1_2
private theorem p10639x2_3 : Sum (page 10639) 64 32 (-89175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10639x3_4 : Sum (page 10639) 96 32 63152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10639x2_4 : Sum (page 10639) 64 64 (-26023) := join (a:=64) (n:=32) (m:=32) (z:=(-89175)) (w:=63152) p10639x2_3 p10639x3_4
private theorem p10639x0_4 : Sum (page 10639) 0 128 (-9192) := join (a:=0) (n:=64) (m:=64) (z:=16831) (w:=(-26023)) p10639x0_2 p10639x2_4
private theorem p10639x4_5 : Sum (page 10639) 128 32 9355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10639x5_6 : Sum (page 10639) 160 32 3102 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10639x4_6 : Sum (page 10639) 128 64 12457 := join (a:=128) (n:=32) (m:=32) (z:=9355) (w:=3102) p10639x4_5 p10639x5_6
private theorem p10639x6_7 : Sum (page 10639) 192 32 (-41176) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10639x7_8 : Sum (page 10639) 224 4 9889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10639x6_8 : Sum (page 10639) 192 36 (-31287) := join (a:=192) (n:=32) (m:=4) (z:=(-41176)) (w:=9889) p10639x6_7 p10639x7_8
private theorem p10639x4_8 : Sum (page 10639) 128 100 (-18830) := join (a:=128) (n:=64) (m:=36) (z:=12457) (w:=(-31287)) p10639x4_6 p10639x6_8
private theorem p10639x0_8 : Sum (page 10639) 0 228 (-28022) := join (a:=0) (n:=128) (m:=100) (z:=(-9192)) (w:=(-18830)) p10639x0_4 p10639x4_8
private theorem r10639 : Mixed 10639 10640 := rect_one (certify (K:=402) (blocks:=228) (s:=(-117)) (t:=(-28022)) (by decide +kernel) s10639x0_3 p10639x0_8 (by decide +kernel))
private theorem g10639 : Mixed 10640 10651 := from_sparse (skip_interval (n:=11) (w:=0x82e08048080a040e8080610) (by decide +kernel))
private theorem s10651x0_1 : Sum (candidate 10651) 1 192 (-1827) := checked (by decide +kernel)
private theorem s10651x1_2 : Sum (candidate 10651) 193 192 2381 := checked (by decide +kernel)
private theorem s10651x2_3 : Sum (candidate 10651) 385 18 (-698) := checked (by decide +kernel)
private theorem s10651x1_3 : Sum (candidate 10651) 193 210 1683 := join (a:=193) (n:=192) (m:=18) (z:=2381) (w:=(-698)) s10651x1_2 s10651x2_3
private theorem s10651x0_3 : Sum (candidate 10651) 1 402 (-144) := join (a:=1) (n:=192) (m:=210) (z:=(-1827)) (w:=1683) s10651x0_1 s10651x1_3
private theorem p10651x0_1 : Sum (page 10651) 0 32 86471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10651x1_2 : Sum (page 10651) 32 32 (-69669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10651x0_2 : Sum (page 10651) 0 64 16802 := join (a:=0) (n:=32) (m:=32) (z:=86471) (w:=(-69669)) p10651x0_1 p10651x1_2
private theorem p10651x2_3 : Sum (page 10651) 64 32 (-89106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10651x3_4 : Sum (page 10651) 96 32 63113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10651x2_4 : Sum (page 10651) 64 64 (-25993) := join (a:=64) (n:=32) (m:=32) (z:=(-89106)) (w:=63113) p10651x2_3 p10651x3_4
private theorem p10651x0_4 : Sum (page 10651) 0 128 (-9191) := join (a:=0) (n:=64) (m:=64) (z:=16802) (w:=(-25993)) p10651x0_2 p10651x2_4
private theorem p10651x4_5 : Sum (page 10651) 128 32 9338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10651x5_6 : Sum (page 10651) 160 32 3040 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10651x4_6 : Sum (page 10651) 128 64 12378 := join (a:=128) (n:=32) (m:=32) (z:=9338) (w:=3040) p10651x4_5 p10651x5_6
private theorem p10651x6_7 : Sum (page 10651) 192 32 (-41075) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10651x7_8 : Sum (page 10651) 224 4 9893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10651x6_8 : Sum (page 10651) 192 36 (-31182) := join (a:=192) (n:=32) (m:=4) (z:=(-41075)) (w:=9893) p10651x6_7 p10651x7_8
private theorem p10651x4_8 : Sum (page 10651) 128 100 (-18804) := join (a:=128) (n:=64) (m:=36) (z:=12378) (w:=(-31182)) p10651x4_6 p10651x6_8
private theorem p10651x0_8 : Sum (page 10651) 0 228 (-27995) := join (a:=0) (n:=128) (m:=100) (z:=(-9191)) (w:=(-18804)) p10651x0_4 p10651x4_8
private theorem r10651 : Mixed 10651 10652 := rect_one (certify (K:=402) (blocks:=228) (s:=(-144)) (t:=(-27995)) (by decide +kernel) s10651x0_3 p10651x0_8 (by decide +kernel))
private theorem g10651 : Mixed 10652 10657 := from_sparse (skip_interval (n:=5) (w:=0x20028080604) (by decide +kernel))
private theorem s10657x0_1 : Sum (candidate 10657) 1 192 (-1814) := checked (by decide +kernel)
private theorem s10657x1_2 : Sum (candidate 10657) 193 192 2211 := checked (by decide +kernel)
private theorem s10657x2_3 : Sum (candidate 10657) 385 17 (-628) := checked (by decide +kernel)
private theorem s10657x1_3 : Sum (candidate 10657) 193 209 1583 := join (a:=193) (n:=192) (m:=17) (z:=2211) (w:=(-628)) s10657x1_2 s10657x2_3
private theorem s10657x0_3 : Sum (candidate 10657) 1 401 (-231) := join (a:=1) (n:=192) (m:=209) (z:=(-1814)) (w:=1583) s10657x0_1 s10657x1_3
private theorem p10657x0_1 : Sum (page 10657) 0 32 86456 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10657x1_2 : Sum (page 10657) 32 32 (-69707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10657x0_2 : Sum (page 10657) 0 64 16749 := join (a:=0) (n:=32) (m:=32) (z:=86456) (w:=(-69707)) p10657x0_1 p10657x1_2
private theorem p10657x2_3 : Sum (page 10657) 64 32 (-88879) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10657x3_4 : Sum (page 10657) 96 32 63130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10657x2_4 : Sum (page 10657) 64 64 (-25749) := join (a:=64) (n:=32) (m:=32) (z:=(-88879)) (w:=63130) p10657x2_3 p10657x3_4
private theorem p10657x0_4 : Sum (page 10657) 0 128 (-9000) := join (a:=0) (n:=64) (m:=64) (z:=16749) (w:=(-25749)) p10657x0_2 p10657x2_4
private theorem p10657x4_5 : Sum (page 10657) 128 32 9342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10657x5_6 : Sum (page 10657) 160 32 3061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10657x4_6 : Sum (page 10657) 128 64 12403 := join (a:=128) (n:=32) (m:=32) (z:=9342) (w:=3061) p10657x4_5 p10657x5_6
private theorem p10657x6_7 : Sum (page 10657) 192 32 (-41093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10657x7_8 : Sum (page 10657) 224 4 9852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10657x6_8 : Sum (page 10657) 192 36 (-31241) := join (a:=192) (n:=32) (m:=4) (z:=(-41093)) (w:=9852) p10657x6_7 p10657x7_8
private theorem p10657x4_8 : Sum (page 10657) 128 100 (-18838) := join (a:=128) (n:=64) (m:=36) (z:=12403) (w:=(-31241)) p10657x4_6 p10657x6_8
private theorem p10657x0_8 : Sum (page 10657) 0 228 (-27838) := join (a:=0) (n:=128) (m:=100) (z:=(-9000)) (w:=(-18838)) p10657x0_4 p10657x4_8
private theorem r10657 : Mixed 10657 10658 := rect_one (certify (K:=401) (blocks:=228) (s:=(-231)) (t:=(-27838)) (by decide +kernel) s10657x0_3 p10657x0_8 (by decide +kernel))
private theorem g10657 : Mixed 10658 10663 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s10663x0_1 : Sum (candidate 10663) 1 192 (-1665) := checked (by decide +kernel)
private theorem s10663x1_2 : Sum (candidate 10663) 193 192 2165 := checked (by decide +kernel)
private theorem s10663x2_3 : Sum (candidate 10663) 385 19 (-866) := checked (by decide +kernel)
private theorem s10663x1_3 : Sum (candidate 10663) 193 211 1299 := join (a:=193) (n:=192) (m:=19) (z:=2165) (w:=(-866)) s10663x1_2 s10663x2_3
private theorem s10663x0_3 : Sum (candidate 10663) 1 403 (-366) := join (a:=1) (n:=192) (m:=211) (z:=(-1665)) (w:=1299) s10663x0_1 s10663x1_3
private theorem p10663x0_1 : Sum (page 10663) 0 32 86373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10663x1_2 : Sum (page 10663) 32 32 (-69605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10663x0_2 : Sum (page 10663) 0 64 16768 := join (a:=0) (n:=32) (m:=32) (z:=86373) (w:=(-69605)) p10663x0_1 p10663x1_2
private theorem p10663x2_3 : Sum (page 10663) 64 32 (-88858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10663x3_4 : Sum (page 10663) 96 32 63022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10663x2_4 : Sum (page 10663) 64 64 (-25836) := join (a:=64) (n:=32) (m:=32) (z:=(-88858)) (w:=63022) p10663x2_3 p10663x3_4
private theorem p10663x0_4 : Sum (page 10663) 0 128 (-9068) := join (a:=0) (n:=64) (m:=64) (z:=16768) (w:=(-25836)) p10663x0_2 p10663x2_4
private theorem p10663x4_5 : Sum (page 10663) 128 32 9399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10663x5_6 : Sum (page 10663) 160 32 2996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10663x4_6 : Sum (page 10663) 128 64 12395 := join (a:=128) (n:=32) (m:=32) (z:=9399) (w:=2996) p10663x4_5 p10663x5_6
private theorem p10663x6_7 : Sum (page 10663) 192 32 (-41066) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10663x7_8 : Sum (page 10663) 224 3 (-4612) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10663x6_8 : Sum (page 10663) 192 35 (-45678) := join (a:=192) (n:=32) (m:=3) (z:=(-41066)) (w:=(-4612)) p10663x6_7 p10663x7_8
private theorem p10663x4_8 : Sum (page 10663) 128 99 (-33283) := join (a:=128) (n:=64) (m:=35) (z:=12395) (w:=(-45678)) p10663x4_6 p10663x6_8
private theorem p10663x0_8 : Sum (page 10663) 0 227 (-42351) := join (a:=0) (n:=128) (m:=99) (z:=(-9068)) (w:=(-33283)) p10663x0_4 p10663x4_8
private theorem r10663 : Mixed 10663 10664 := rect_one (certify (K:=403) (blocks:=227) (s:=(-366)) (t:=(-42351)) (by decide +kernel) s10663x0_3 p10663x0_8 (by decide +kernel))
private theorem g10663 : Mixed 10664 10667 := from_sparse (skip_interval (n:=3) (w:=0x83608) (by decide +kernel))
private theorem s10667x0_1 : Sum (candidate 10667) 1 192 (-1671) := checked (by decide +kernel)
private theorem s10667x1_2 : Sum (candidate 10667) 193 192 2206 := checked (by decide +kernel)
private theorem s10667x2_3 : Sum (candidate 10667) 385 19 (-889) := checked (by decide +kernel)
private theorem s10667x1_3 : Sum (candidate 10667) 193 211 1317 := join (a:=193) (n:=192) (m:=19) (z:=2206) (w:=(-889)) s10667x1_2 s10667x2_3
private theorem s10667x0_3 : Sum (candidate 10667) 1 403 (-354) := join (a:=1) (n:=192) (m:=211) (z:=(-1671)) (w:=1317) s10667x0_1 s10667x1_3
private theorem p10667x0_1 : Sum (page 10667) 0 32 86397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10667x1_2 : Sum (page 10667) 32 32 (-69586) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10667x0_2 : Sum (page 10667) 0 64 16811 := join (a:=0) (n:=32) (m:=32) (z:=86397) (w:=(-69586)) p10667x0_1 p10667x1_2
private theorem p10667x2_3 : Sum (page 10667) 64 32 (-88856) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10667x3_4 : Sum (page 10667) 96 32 63057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10667x2_4 : Sum (page 10667) 64 64 (-25799) := join (a:=64) (n:=32) (m:=32) (z:=(-88856)) (w:=63057) p10667x2_3 p10667x3_4
private theorem p10667x0_4 : Sum (page 10667) 0 128 (-8988) := join (a:=0) (n:=64) (m:=64) (z:=16811) (w:=(-25799)) p10667x0_2 p10667x2_4
private theorem p10667x4_5 : Sum (page 10667) 128 32 9300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10667x5_6 : Sum (page 10667) 160 32 3027 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10667x4_6 : Sum (page 10667) 128 64 12327 := join (a:=128) (n:=32) (m:=32) (z:=9300) (w:=3027) p10667x4_5 p10667x5_6
private theorem p10667x6_7 : Sum (page 10667) 192 32 (-41085) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10667x7_8 : Sum (page 10667) 224 3 (-4617) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10667x6_8 : Sum (page 10667) 192 35 (-45702) := join (a:=192) (n:=32) (m:=3) (z:=(-41085)) (w:=(-4617)) p10667x6_7 p10667x7_8
private theorem p10667x4_8 : Sum (page 10667) 128 99 (-33375) := join (a:=128) (n:=64) (m:=35) (z:=12327) (w:=(-45702)) p10667x4_6 p10667x6_8
private theorem p10667x0_8 : Sum (page 10667) 0 227 (-42363) := join (a:=0) (n:=128) (m:=99) (z:=(-8988)) (w:=(-33375)) p10667x0_4 p10667x4_8
private theorem r10667 : Mixed 10667 10668 := rect_one (certify (K:=403) (blocks:=227) (s:=(-354)) (t:=(-42363)) (by decide +kernel) s10667x0_3 p10667x0_8 (by decide +kernel))
private theorem g10667 : Mixed 10668 10687 := from_sparse (skip_interval (n:=19) (w:=0x80a040480816081d80806040c8081a10018085e04) (by decide +kernel))
private theorem s10687x0_1 : Sum (candidate 10687) 1 192 (-1810) := checked (by decide +kernel)
private theorem s10687x1_2 : Sum (candidate 10687) 193 192 2374 := checked (by decide +kernel)
private theorem s10687x2_3 : Sum (candidate 10687) 385 18 (-826) := checked (by decide +kernel)
private theorem s10687x1_3 : Sum (candidate 10687) 193 210 1548 := join (a:=193) (n:=192) (m:=18) (z:=2374) (w:=(-826)) s10687x1_2 s10687x2_3
private theorem s10687x0_3 : Sum (candidate 10687) 1 402 (-262) := join (a:=1) (n:=192) (m:=210) (z:=(-1810)) (w:=1548) s10687x0_1 s10687x1_3
private theorem p10687x0_1 : Sum (page 10687) 0 32 86157 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10687x1_2 : Sum (page 10687) 32 32 (-69378) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10687x0_2 : Sum (page 10687) 0 64 16779 := join (a:=0) (n:=32) (m:=32) (z:=86157) (w:=(-69378)) p10687x0_1 p10687x1_2
private theorem p10687x2_3 : Sum (page 10687) 64 32 (-88700) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10687x3_4 : Sum (page 10687) 96 32 62877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10687x2_4 : Sum (page 10687) 64 64 (-25823) := join (a:=64) (n:=32) (m:=32) (z:=(-88700)) (w:=62877) p10687x2_3 p10687x3_4
private theorem p10687x0_4 : Sum (page 10687) 0 128 (-9044) := join (a:=0) (n:=64) (m:=64) (z:=16779) (w:=(-25823)) p10687x0_2 p10687x2_4
private theorem p10687x4_5 : Sum (page 10687) 128 32 9315 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10687x5_6 : Sum (page 10687) 160 32 2978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10687x4_6 : Sum (page 10687) 128 64 12293 := join (a:=128) (n:=32) (m:=32) (z:=9315) (w:=2978) p10687x4_5 p10687x5_6
private theorem p10687x6_7 : Sum (page 10687) 192 32 (-40984) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10687x7_8 : Sum (page 10687) 224 3 (-4614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10687x6_8 : Sum (page 10687) 192 35 (-45598) := join (a:=192) (n:=32) (m:=3) (z:=(-40984)) (w:=(-4614)) p10687x6_7 p10687x7_8
private theorem p10687x4_8 : Sum (page 10687) 128 99 (-33305) := join (a:=128) (n:=64) (m:=35) (z:=12293) (w:=(-45598)) p10687x4_6 p10687x6_8
private theorem p10687x0_8 : Sum (page 10687) 0 227 (-42349) := join (a:=0) (n:=128) (m:=99) (z:=(-9044)) (w:=(-33305)) p10687x0_4 p10687x4_8
private theorem r10687 : Mixed 10687 10688 := rect_one (certify (K:=402) (blocks:=227) (s:=(-262)) (t:=(-42349)) (by decide +kernel) s10687x0_3 p10687x0_8 (by decide +kernel))
private theorem g10687 : Mixed 10688 10691 := from_sparse (skip_interval (n:=3) (w:=0x80640) (by decide +kernel))
private theorem s10691x0_1 : Sum (candidate 10691) 1 192 (-1908) := checked (by decide +kernel)
private theorem s10691x1_2 : Sum (candidate 10691) 193 192 2396 := checked (by decide +kernel)
private theorem s10691x2_3 : Sum (candidate 10691) 385 18 (-884) := checked (by decide +kernel)
private theorem s10691x1_3 : Sum (candidate 10691) 193 210 1512 := join (a:=193) (n:=192) (m:=18) (z:=2396) (w:=(-884)) s10691x1_2 s10691x2_3
private theorem s10691x0_3 : Sum (candidate 10691) 1 402 (-396) := join (a:=1) (n:=192) (m:=210) (z:=(-1908)) (w:=1512) s10691x0_1 s10691x1_3
private theorem p10691x0_1 : Sum (page 10691) 0 32 86203 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10691x1_2 : Sum (page 10691) 32 32 (-69518) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10691x0_2 : Sum (page 10691) 0 64 16685 := join (a:=0) (n:=32) (m:=32) (z:=86203) (w:=(-69518)) p10691x0_1 p10691x1_2
private theorem p10691x2_3 : Sum (page 10691) 64 32 (-88754) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10691x3_4 : Sum (page 10691) 96 32 62938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10691x2_4 : Sum (page 10691) 64 64 (-25816) := join (a:=64) (n:=32) (m:=32) (z:=(-88754)) (w:=62938) p10691x2_3 p10691x3_4
private theorem p10691x0_4 : Sum (page 10691) 0 128 (-9131) := join (a:=0) (n:=64) (m:=64) (z:=16685) (w:=(-25816)) p10691x0_2 p10691x2_4
private theorem p10691x4_5 : Sum (page 10691) 128 32 9366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10691x5_6 : Sum (page 10691) 160 32 3068 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10691x4_6 : Sum (page 10691) 128 64 12434 := join (a:=128) (n:=32) (m:=32) (z:=9366) (w:=3068) p10691x4_5 p10691x5_6
private theorem p10691x6_7 : Sum (page 10691) 192 32 (-40926) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10691x7_8 : Sum (page 10691) 224 3 (-4592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10691x6_8 : Sum (page 10691) 192 35 (-45518) := join (a:=192) (n:=32) (m:=3) (z:=(-40926)) (w:=(-4592)) p10691x6_7 p10691x7_8
private theorem p10691x4_8 : Sum (page 10691) 128 99 (-33084) := join (a:=128) (n:=64) (m:=35) (z:=12434) (w:=(-45518)) p10691x4_6 p10691x6_8
private theorem p10691x0_8 : Sum (page 10691) 0 227 (-42215) := join (a:=0) (n:=128) (m:=99) (z:=(-9131)) (w:=(-33084)) p10691x0_4 p10691x4_8
private theorem r10691 : Mixed 10691 10692 := rect_one (certify (K:=402) (blocks:=227) (s:=(-396)) (t:=(-42215)) (by decide +kernel) s10691x0_3 p10691x0_8 (by decide +kernel))
private theorem g10691 : Mixed 10692 10709 := from_sparse (skip_interval (n:=17) (w:=0x4018080a10038081204068082608018084a04) (by decide +kernel))
private theorem s10709x0_1 : Sum (candidate 10709) 1 192 (-1775) := checked (by decide +kernel)
private theorem s10709x1_2 : Sum (candidate 10709) 193 192 2216 := checked (by decide +kernel)
private theorem s10709x2_3 : Sum (candidate 10709) 385 17 (-793) := checked (by decide +kernel)
private theorem s10709x1_3 : Sum (candidate 10709) 193 209 1423 := join (a:=193) (n:=192) (m:=17) (z:=2216) (w:=(-793)) s10709x1_2 s10709x2_3
private theorem s10709x0_3 : Sum (candidate 10709) 1 401 (-352) := join (a:=1) (n:=192) (m:=209) (z:=(-1775)) (w:=1423) s10709x0_1 s10709x1_3
private theorem p10709x0_1 : Sum (page 10709) 0 32 85993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10709x1_2 : Sum (page 10709) 32 32 (-69207) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10709x0_2 : Sum (page 10709) 0 64 16786 := join (a:=0) (n:=32) (m:=32) (z:=85993) (w:=(-69207)) p10709x0_1 p10709x1_2
private theorem p10709x2_3 : Sum (page 10709) 64 32 (-88498) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10709x3_4 : Sum (page 10709) 96 32 62774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10709x2_4 : Sum (page 10709) 64 64 (-25724) := join (a:=64) (n:=32) (m:=32) (z:=(-88498)) (w:=62774) p10709x2_3 p10709x3_4
private theorem p10709x0_4 : Sum (page 10709) 0 128 (-8938) := join (a:=0) (n:=64) (m:=64) (z:=16786) (w:=(-25724)) p10709x0_2 p10709x2_4
private theorem p10709x4_5 : Sum (page 10709) 128 32 9307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10709x5_6 : Sum (page 10709) 160 32 3026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10709x4_6 : Sum (page 10709) 128 64 12333 := join (a:=128) (n:=32) (m:=32) (z:=9307) (w:=3026) p10709x4_5 p10709x5_6
private theorem p10709x6_7 : Sum (page 10709) 192 32 (-40952) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10709x7_8 : Sum (page 10709) 224 3 (-4596) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10709x6_8 : Sum (page 10709) 192 35 (-45548) := join (a:=192) (n:=32) (m:=3) (z:=(-40952)) (w:=(-4596)) p10709x6_7 p10709x7_8
private theorem p10709x4_8 : Sum (page 10709) 128 99 (-33215) := join (a:=128) (n:=64) (m:=35) (z:=12333) (w:=(-45548)) p10709x4_6 p10709x6_8
private theorem p10709x0_8 : Sum (page 10709) 0 227 (-42153) := join (a:=0) (n:=128) (m:=99) (z:=(-8938)) (w:=(-33215)) p10709x0_4 p10709x4_8
private theorem r10709 : Mixed 10709 10710 := rect_one (certify (K:=401) (blocks:=227) (s:=(-352)) (t:=(-42153)) (by decide +kernel) s10709x0_3 p10709x0_8 (by decide +kernel))
private theorem g10709 : Mixed 10710 10711 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s10711x0_1 : Sum (candidate 10711) 1 192 (-1797) := checked (by decide +kernel)
private theorem s10711x1_2 : Sum (candidate 10711) 193 192 2275 := checked (by decide +kernel)
private theorem s10711x2_3 : Sum (candidate 10711) 385 17 (-786) := checked (by decide +kernel)
private theorem s10711x1_3 : Sum (candidate 10711) 193 209 1489 := join (a:=193) (n:=192) (m:=17) (z:=2275) (w:=(-786)) s10711x1_2 s10711x2_3
private theorem s10711x0_3 : Sum (candidate 10711) 1 401 (-308) := join (a:=1) (n:=192) (m:=209) (z:=(-1797)) (w:=1489) s10711x0_1 s10711x1_3
private theorem p10711x0_1 : Sum (page 10711) 0 32 85960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10711x1_2 : Sum (page 10711) 32 32 (-69370) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10711x0_2 : Sum (page 10711) 0 64 16590 := join (a:=0) (n:=32) (m:=32) (z:=85960) (w:=(-69370)) p10711x0_1 p10711x1_2
private theorem p10711x2_3 : Sum (page 10711) 64 32 (-88448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10711x3_4 : Sum (page 10711) 96 32 62781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10711x2_4 : Sum (page 10711) 64 64 (-25667) := join (a:=64) (n:=32) (m:=32) (z:=(-88448)) (w:=62781) p10711x2_3 p10711x3_4
private theorem p10711x0_4 : Sum (page 10711) 0 128 (-9077) := join (a:=0) (n:=64) (m:=64) (z:=16590) (w:=(-25667)) p10711x0_2 p10711x2_4
private theorem p10711x4_5 : Sum (page 10711) 128 32 9357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10711x5_6 : Sum (page 10711) 160 32 3053 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10711x4_6 : Sum (page 10711) 128 64 12410 := join (a:=128) (n:=32) (m:=32) (z:=9357) (w:=3053) p10711x4_5 p10711x5_6
private theorem p10711x6_7 : Sum (page 10711) 192 32 (-40941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10711x7_8 : Sum (page 10711) 224 3 (-4589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10711x6_8 : Sum (page 10711) 192 35 (-45530) := join (a:=192) (n:=32) (m:=3) (z:=(-40941)) (w:=(-4589)) p10711x6_7 p10711x7_8
private theorem p10711x4_8 : Sum (page 10711) 128 99 (-33120) := join (a:=128) (n:=64) (m:=35) (z:=12410) (w:=(-45530)) p10711x4_6 p10711x6_8
private theorem p10711x0_8 : Sum (page 10711) 0 227 (-42197) := join (a:=0) (n:=128) (m:=99) (z:=(-9077)) (w:=(-33120)) p10711x0_4 p10711x4_8
private theorem r10711 : Mixed 10711 10712 := rect_one (certify (K:=401) (blocks:=227) (s:=(-308)) (t:=(-42197)) (by decide +kernel) s10711x0_3 p10711x0_8 (by decide +kernel))
private theorem g10711 : Mixed 10712 10723 := from_sparse (skip_interval (n:=11) (w:=0x88e200d8080e04028080608) (by decide +kernel))
private theorem s10723x0_1 : Sum (candidate 10723) 1 192 (-1662) := checked (by decide +kernel)
private theorem s10723x1_2 : Sum (candidate 10723) 193 192 2201 := checked (by decide +kernel)
private theorem s10723x2_3 : Sum (candidate 10723) 385 17 (-845) := checked (by decide +kernel)
private theorem s10723x1_3 : Sum (candidate 10723) 193 209 1356 := join (a:=193) (n:=192) (m:=17) (z:=2201) (w:=(-845)) s10723x1_2 s10723x2_3
private theorem s10723x0_3 : Sum (candidate 10723) 1 401 (-306) := join (a:=1) (n:=192) (m:=209) (z:=(-1662)) (w:=1356) s10723x0_1 s10723x1_3
private theorem p10723x0_1 : Sum (page 10723) 0 32 85872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10723x1_2 : Sum (page 10723) 32 32 (-69278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10723x0_2 : Sum (page 10723) 0 64 16594 := join (a:=0) (n:=32) (m:=32) (z:=85872) (w:=(-69278)) p10723x0_1 p10723x1_2
private theorem p10723x2_3 : Sum (page 10723) 64 32 (-88419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10723x3_4 : Sum (page 10723) 96 32 62712 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10723x2_4 : Sum (page 10723) 64 64 (-25707) := join (a:=64) (n:=32) (m:=32) (z:=(-88419)) (w:=62712) p10723x2_3 p10723x3_4
private theorem p10723x0_4 : Sum (page 10723) 0 128 (-9113) := join (a:=0) (n:=64) (m:=64) (z:=16594) (w:=(-25707)) p10723x0_2 p10723x2_4
private theorem p10723x4_5 : Sum (page 10723) 128 32 9263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10723x5_6 : Sum (page 10723) 160 32 3015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10723x4_6 : Sum (page 10723) 128 64 12278 := join (a:=128) (n:=32) (m:=32) (z:=9263) (w:=3015) p10723x4_5 p10723x5_6
private theorem p10723x6_7 : Sum (page 10723) 192 32 (-40778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10723x7_8 : Sum (page 10723) 224 3 (-4586) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10723x6_8 : Sum (page 10723) 192 35 (-45364) := join (a:=192) (n:=32) (m:=3) (z:=(-40778)) (w:=(-4586)) p10723x6_7 p10723x7_8
private theorem p10723x4_8 : Sum (page 10723) 128 99 (-33086) := join (a:=128) (n:=64) (m:=35) (z:=12278) (w:=(-45364)) p10723x4_6 p10723x6_8
private theorem p10723x0_8 : Sum (page 10723) 0 227 (-42199) := join (a:=0) (n:=128) (m:=99) (z:=(-9113)) (w:=(-33086)) p10723x0_4 p10723x4_8
private theorem r10723 : Mixed 10723 10724 := rect_one (certify (K:=401) (blocks:=227) (s:=(-306)) (t:=(-42199)) (by decide +kernel) s10723x0_3 p10723x0_8 (by decide +kernel))
private theorem g10723 : Mixed 10724 10729 := from_sparse (skip_interval (n:=5) (w:=0x8088080604) (by decide +kernel))
private theorem s10729x0_1 : Sum (candidate 10729) 1 192 (-1746) := checked (by decide +kernel)
private theorem s10729x1_2 : Sum (candidate 10729) 193 192 2024 := checked (by decide +kernel)
private theorem s10729x2_3 : Sum (candidate 10729) 385 16 (-732) := checked (by decide +kernel)
private theorem s10729x1_3 : Sum (candidate 10729) 193 208 1292 := join (a:=193) (n:=192) (m:=16) (z:=2024) (w:=(-732)) s10729x1_2 s10729x2_3
private theorem s10729x0_3 : Sum (candidate 10729) 1 400 (-454) := join (a:=1) (n:=192) (m:=208) (z:=(-1746)) (w:=1292) s10729x0_1 s10729x1_3
private theorem p10729x0_1 : Sum (page 10729) 0 32 85822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10729x1_2 : Sum (page 10729) 32 32 (-69177) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10729x0_2 : Sum (page 10729) 0 64 16645 := join (a:=0) (n:=32) (m:=32) (z:=85822) (w:=(-69177)) p10729x0_1 p10729x1_2
private theorem p10729x2_3 : Sum (page 10729) 64 32 (-88354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10729x3_4 : Sum (page 10729) 96 32 62723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10729x2_4 : Sum (page 10729) 64 64 (-25631) := join (a:=64) (n:=32) (m:=32) (z:=(-88354)) (w:=62723) p10729x2_3 p10729x3_4
private theorem p10729x0_4 : Sum (page 10729) 0 128 (-8986) := join (a:=0) (n:=64) (m:=64) (z:=16645) (w:=(-25631)) p10729x0_2 p10729x2_4
private theorem p10729x4_5 : Sum (page 10729) 128 32 9320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10729x5_6 : Sum (page 10729) 160 32 3038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10729x4_6 : Sum (page 10729) 128 64 12358 := join (a:=128) (n:=32) (m:=32) (z:=9320) (w:=3038) p10729x4_5 p10729x5_6
private theorem p10729x6_7 : Sum (page 10729) 192 32 (-40761) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10729x7_8 : Sum (page 10729) 224 3 (-4556) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10729x6_8 : Sum (page 10729) 192 35 (-45317) := join (a:=192) (n:=32) (m:=3) (z:=(-40761)) (w:=(-4556)) p10729x6_7 p10729x7_8
private theorem p10729x4_8 : Sum (page 10729) 128 99 (-32959) := join (a:=128) (n:=64) (m:=35) (z:=12358) (w:=(-45317)) p10729x4_6 p10729x6_8
private theorem p10729x0_8 : Sum (page 10729) 0 227 (-41945) := join (a:=0) (n:=128) (m:=99) (z:=(-8986)) (w:=(-32959)) p10729x0_4 p10729x4_8
private theorem r10729 : Mixed 10729 10730 := rect_one (certify (K:=400) (blocks:=227) (s:=(-454)) (t:=(-41945)) (by decide +kernel) s10729x0_3 p10729x0_8 (by decide +kernel))
private theorem g10729 : Mixed 10730 10733 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s10733x0_1 : Sum (candidate 10733) 1 192 (-1647) := checked (by decide +kernel)
private theorem s10733x1_2 : Sum (candidate 10733) 193 192 2058 := checked (by decide +kernel)
private theorem s10733x2_3 : Sum (candidate 10733) 385 16 (-746) := checked (by decide +kernel)
private theorem s10733x1_3 : Sum (candidate 10733) 193 208 1312 := join (a:=193) (n:=192) (m:=16) (z:=2058) (w:=(-746)) s10733x1_2 s10733x2_3
private theorem s10733x0_3 : Sum (candidate 10733) 1 400 (-335) := join (a:=1) (n:=192) (m:=208) (z:=(-1647)) (w:=1312) s10733x0_1 s10733x1_3
private theorem p10733x0_1 : Sum (page 10733) 0 32 85867 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10733x1_2 : Sum (page 10733) 32 32 (-69192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10733x0_2 : Sum (page 10733) 0 64 16675 := join (a:=0) (n:=32) (m:=32) (z:=85867) (w:=(-69192)) p10733x0_1 p10733x1_2
private theorem p10733x2_3 : Sum (page 10733) 64 32 (-88342) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10733x3_4 : Sum (page 10733) 96 32 62693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10733x2_4 : Sum (page 10733) 64 64 (-25649) := join (a:=64) (n:=32) (m:=32) (z:=(-88342)) (w:=62693) p10733x2_3 p10733x3_4
private theorem p10733x0_4 : Sum (page 10733) 0 128 (-8974) := join (a:=0) (n:=64) (m:=64) (z:=16675) (w:=(-25649)) p10733x0_2 p10733x2_4
private theorem p10733x4_5 : Sum (page 10733) 128 32 9311 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10733x5_6 : Sum (page 10733) 160 32 3034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10733x4_6 : Sum (page 10733) 128 64 12345 := join (a:=128) (n:=32) (m:=32) (z:=9311) (w:=3034) p10733x4_5 p10733x5_6
private theorem p10733x6_7 : Sum (page 10733) 192 32 (-40888) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10733x7_8 : Sum (page 10733) 224 3 (-4547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10733x6_8 : Sum (page 10733) 192 35 (-45435) := join (a:=192) (n:=32) (m:=3) (z:=(-40888)) (w:=(-4547)) p10733x6_7 p10733x7_8
private theorem p10733x4_8 : Sum (page 10733) 128 99 (-33090) := join (a:=128) (n:=64) (m:=35) (z:=12345) (w:=(-45435)) p10733x4_6 p10733x6_8
private theorem p10733x0_8 : Sum (page 10733) 0 227 (-42064) := join (a:=0) (n:=128) (m:=99) (z:=(-8974)) (w:=(-33090)) p10733x0_4 p10733x4_8
private theorem r10733 : Mixed 10733 10734 := rect_one (certify (K:=400) (blocks:=227) (s:=(-335)) (t:=(-42064)) (by decide +kernel) s10733x0_3 p10733x0_8 (by decide +kernel))
private theorem g10733 : Mixed 10734 10739 := from_sparse (skip_interval (n:=5) (w:=0x2048400a02) (by decide +kernel))
private theorem s10739x0_1 : Sum (candidate 10739) 1 192 (-1887) := checked (by decide +kernel)
private theorem s10739x1_2 : Sum (candidate 10739) 193 192 2354 := checked (by decide +kernel)
private theorem s10739x2_3 : Sum (candidate 10739) 385 16 (-738) := checked (by decide +kernel)
private theorem s10739x1_3 : Sum (candidate 10739) 193 208 1616 := join (a:=193) (n:=192) (m:=16) (z:=2354) (w:=(-738)) s10739x1_2 s10739x2_3
private theorem s10739x0_3 : Sum (candidate 10739) 1 400 (-271) := join (a:=1) (n:=192) (m:=208) (z:=(-1887)) (w:=1616) s10739x0_1 s10739x1_3
private theorem p10739x0_1 : Sum (page 10739) 0 32 85748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10739x1_2 : Sum (page 10739) 32 32 (-69106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10739x0_2 : Sum (page 10739) 0 64 16642 := join (a:=0) (n:=32) (m:=32) (z:=85748) (w:=(-69106)) p10739x0_1 p10739x1_2
private theorem p10739x2_3 : Sum (page 10739) 64 32 (-88223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10739x3_4 : Sum (page 10739) 96 32 62572 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10739x2_4 : Sum (page 10739) 64 64 (-25651) := join (a:=64) (n:=32) (m:=32) (z:=(-88223)) (w:=62572) p10739x2_3 p10739x3_4
private theorem p10739x0_4 : Sum (page 10739) 0 128 (-9009) := join (a:=0) (n:=64) (m:=64) (z:=16642) (w:=(-25651)) p10739x0_2 p10739x2_4
private theorem p10739x4_5 : Sum (page 10739) 128 32 9234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10739x5_6 : Sum (page 10739) 160 32 2995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10739x4_6 : Sum (page 10739) 128 64 12229 := join (a:=128) (n:=32) (m:=32) (z:=9234) (w:=2995) p10739x4_5 p10739x5_6
private theorem p10739x6_7 : Sum (page 10739) 192 32 (-40765) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10739x7_8 : Sum (page 10739) 224 3 (-4583) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10739x6_8 : Sum (page 10739) 192 35 (-45348) := join (a:=192) (n:=32) (m:=3) (z:=(-40765)) (w:=(-4583)) p10739x6_7 p10739x7_8
private theorem p10739x4_8 : Sum (page 10739) 128 99 (-33119) := join (a:=128) (n:=64) (m:=35) (z:=12229) (w:=(-45348)) p10739x4_6 p10739x6_8
private theorem p10739x0_8 : Sum (page 10739) 0 227 (-42128) := join (a:=0) (n:=128) (m:=99) (z:=(-9009)) (w:=(-33119)) p10739x0_4 p10739x4_8
private theorem r10739 : Mixed 10739 10740 := rect_one (certify (K:=400) (blocks:=227) (s:=(-271)) (t:=(-42128)) (by decide +kernel) s10739x0_3 p10739x0_8 (by decide +kernel))
private theorem g10739 : Mixed 10740 10753 := from_sparse (skip_interval (n:=13) (w:=0x15068080604058080a08018082e04) (by decide +kernel))
private theorem s10753x0_1 : Sum (candidate 10753) 1 192 (-1900) := checked (by decide +kernel)
private theorem s10753x1_2 : Sum (candidate 10753) 193 192 2244 := checked (by decide +kernel)
private theorem s10753x2_3 : Sum (candidate 10753) 385 16 (-811) := checked (by decide +kernel)
private theorem s10753x1_3 : Sum (candidate 10753) 193 208 1433 := join (a:=193) (n:=192) (m:=16) (z:=2244) (w:=(-811)) s10753x1_2 s10753x2_3
private theorem s10753x0_3 : Sum (candidate 10753) 1 400 (-467) := join (a:=1) (n:=192) (m:=208) (z:=(-1900)) (w:=1433) s10753x0_1 s10753x1_3
private theorem p10753x0_1 : Sum (page 10753) 0 32 85578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10753x1_2 : Sum (page 10753) 32 32 (-68968) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10753x0_2 : Sum (page 10753) 0 64 16610 := join (a:=0) (n:=32) (m:=32) (z:=85578) (w:=(-68968)) p10753x0_1 p10753x1_2
private theorem p10753x2_3 : Sum (page 10753) 64 32 (-88135) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10753x3_4 : Sum (page 10753) 96 32 62472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10753x2_4 : Sum (page 10753) 64 64 (-25663) := join (a:=64) (n:=32) (m:=32) (z:=(-88135)) (w:=62472) p10753x2_3 p10753x3_4
private theorem p10753x0_4 : Sum (page 10753) 0 128 (-9053) := join (a:=0) (n:=64) (m:=64) (z:=16610) (w:=(-25663)) p10753x0_2 p10753x2_4
private theorem p10753x4_5 : Sum (page 10753) 128 32 9280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10753x5_6 : Sum (page 10753) 160 32 3043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10753x4_6 : Sum (page 10753) 128 64 12323 := join (a:=128) (n:=32) (m:=32) (z:=9280) (w:=3043) p10753x4_5 p10753x5_6
private theorem p10753x6_7 : Sum (page 10753) 192 32 (-40648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10753x7_8 : Sum (page 10753) 224 3 (-4554) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10753x6_8 : Sum (page 10753) 192 35 (-45202) := join (a:=192) (n:=32) (m:=3) (z:=(-40648)) (w:=(-4554)) p10753x6_7 p10753x7_8
private theorem p10753x4_8 : Sum (page 10753) 128 99 (-32879) := join (a:=128) (n:=64) (m:=35) (z:=12323) (w:=(-45202)) p10753x4_6 p10753x6_8
private theorem p10753x0_8 : Sum (page 10753) 0 227 (-41932) := join (a:=0) (n:=128) (m:=99) (z:=(-9053)) (w:=(-32879)) p10753x0_4 p10753x4_8
private theorem r10753 : Mixed 10753 10754 := rect_one (certify (K:=400) (blocks:=227) (s:=(-467)) (t:=(-41932)) (by decide +kernel) s10753x0_3 p10753x0_8 (by decide +kernel))
private theorem g10753 : Mixed 10754 10771 := from_sparse (skip_interval (n:=17) (w:=0x22c8400602028105e02018200e020f8101202) (by decide +kernel))
private theorem s10771x0_1 : Sum (candidate 10771) 1 192 (-1753) := checked (by decide +kernel)
private theorem s10771x1_2 : Sum (candidate 10771) 193 192 2056 := checked (by decide +kernel)
private theorem s10771x2_3 : Sum (candidate 10771) 385 17 (-1000) := checked (by decide +kernel)
private theorem s10771x1_3 : Sum (candidate 10771) 193 209 1056 := join (a:=193) (n:=192) (m:=17) (z:=2056) (w:=(-1000)) s10771x1_2 s10771x2_3
private theorem s10771x0_3 : Sum (candidate 10771) 1 401 (-697) := join (a:=1) (n:=192) (m:=209) (z:=(-1753)) (w:=1056) s10771x0_1 s10771x1_3
private theorem p10771x0_1 : Sum (page 10771) 0 32 85483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10771x1_2 : Sum (page 10771) 32 32 (-68955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10771x0_2 : Sum (page 10771) 0 64 16528 := join (a:=0) (n:=32) (m:=32) (z:=85483) (w:=(-68955)) p10771x0_1 p10771x1_2
private theorem p10771x2_3 : Sum (page 10771) 64 32 (-87992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10771x3_4 : Sum (page 10771) 96 32 62483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10771x2_4 : Sum (page 10771) 64 64 (-25509) := join (a:=64) (n:=32) (m:=32) (z:=(-87992)) (w:=62483) p10771x2_3 p10771x3_4
private theorem p10771x0_4 : Sum (page 10771) 0 128 (-8981) := join (a:=0) (n:=64) (m:=64) (z:=16528) (w:=(-25509)) p10771x0_2 p10771x2_4
private theorem p10771x4_5 : Sum (page 10771) 128 32 9280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10771x5_6 : Sum (page 10771) 160 32 3039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10771x4_6 : Sum (page 10771) 128 64 12319 := join (a:=128) (n:=32) (m:=32) (z:=9280) (w:=3039) p10771x4_5 p10771x5_6
private theorem p10771x6_7 : Sum (page 10771) 192 32 (-40613) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10771x7_8 : Sum (page 10771) 224 2 (-14959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10771x6_8 : Sum (page 10771) 192 34 (-55572) := join (a:=192) (n:=32) (m:=2) (z:=(-40613)) (w:=(-14959)) p10771x6_7 p10771x7_8
private theorem p10771x4_8 : Sum (page 10771) 128 98 (-43253) := join (a:=128) (n:=64) (m:=34) (z:=12319) (w:=(-55572)) p10771x4_6 p10771x6_8
private theorem p10771x0_8 : Sum (page 10771) 0 226 (-52234) := join (a:=0) (n:=128) (m:=98) (z:=(-8981)) (w:=(-43253)) p10771x0_4 p10771x4_8
private theorem r10771 : Mixed 10771 10772 := rect_one (certify (K:=401) (blocks:=226) (s:=(-697)) (t:=(-52234)) (by decide +kernel) s10771x0_3 p10771x0_8 (by decide +kernel))
private theorem g10771 : Mixed 10772 10781 := from_sparse (skip_interval (n:=9) (w:=0x4018081a080c808a204) (by decide +kernel))
private theorem s10781x0_1 : Sum (candidate 10781) 1 192 (-1624) := checked (by decide +kernel)
private theorem s10781x1_2 : Sum (candidate 10781) 193 192 1992 := checked (by decide +kernel)
private theorem s10781x2_3 : Sum (candidate 10781) 385 16 (-884) := checked (by decide +kernel)
private theorem s10781x1_3 : Sum (candidate 10781) 193 208 1108 := join (a:=193) (n:=192) (m:=16) (z:=1992) (w:=(-884)) s10781x1_2 s10781x2_3
private theorem s10781x0_3 : Sum (candidate 10781) 1 400 (-516) := join (a:=1) (n:=192) (m:=208) (z:=(-1624)) (w:=1108) s10781x0_1 s10781x1_3
private theorem p10781x0_1 : Sum (page 10781) 0 32 85453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10781x1_2 : Sum (page 10781) 32 32 (-68844) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10781x0_2 : Sum (page 10781) 0 64 16609 := join (a:=0) (n:=32) (m:=32) (z:=85453) (w:=(-68844)) p10781x0_1 p10781x1_2
private theorem p10781x2_3 : Sum (page 10781) 64 32 (-87899) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10781x3_4 : Sum (page 10781) 96 32 62330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10781x2_4 : Sum (page 10781) 64 64 (-25569) := join (a:=64) (n:=32) (m:=32) (z:=(-87899)) (w:=62330) p10781x2_3 p10781x3_4
private theorem p10781x0_4 : Sum (page 10781) 0 128 (-8960) := join (a:=0) (n:=64) (m:=64) (z:=16609) (w:=(-25569)) p10781x0_2 p10781x2_4
private theorem p10781x4_5 : Sum (page 10781) 128 32 9257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10781x5_6 : Sum (page 10781) 160 32 3012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10781x4_6 : Sum (page 10781) 128 64 12269 := join (a:=128) (n:=32) (m:=32) (z:=9257) (w:=3012) p10781x4_5 p10781x5_6
private theorem p10781x6_7 : Sum (page 10781) 192 32 (-40667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10781x7_8 : Sum (page 10781) 224 2 (-14925) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10781x6_8 : Sum (page 10781) 192 34 (-55592) := join (a:=192) (n:=32) (m:=2) (z:=(-40667)) (w:=(-14925)) p10781x6_7 p10781x7_8
private theorem p10781x4_8 : Sum (page 10781) 128 98 (-43323) := join (a:=128) (n:=64) (m:=34) (z:=12269) (w:=(-55592)) p10781x4_6 p10781x6_8
private theorem p10781x0_8 : Sum (page 10781) 0 226 (-52283) := join (a:=0) (n:=128) (m:=98) (z:=(-8960)) (w:=(-43323)) p10781x0_4 p10781x4_8
private theorem r10781 : Mixed 10781 10782 := rect_one (certify (K:=400) (blocks:=226) (s:=(-516)) (t:=(-52283)) (by decide +kernel) s10781x0_3 p10781x0_8 (by decide +kernel))
private theorem g10781 : Mixed 10782 10789 := from_sparse (skip_interval (n:=7) (w:=0x100e02018805202) (by decide +kernel))
private theorem s10789x0_1 : Sum (candidate 10789) 1 192 (-1731) := checked (by decide +kernel)
private theorem s10789x1_2 : Sum (candidate 10789) 193 192 2043 := checked (by decide +kernel)
private theorem s10789x2_3 : Sum (candidate 10789) 385 16 (-918) := checked (by decide +kernel)
private theorem s10789x1_3 : Sum (candidate 10789) 193 208 1125 := join (a:=193) (n:=192) (m:=16) (z:=2043) (w:=(-918)) s10789x1_2 s10789x2_3
private theorem s10789x0_3 : Sum (candidate 10789) 1 400 (-606) := join (a:=1) (n:=192) (m:=208) (z:=(-1731)) (w:=1125) s10789x0_1 s10789x1_3
private theorem p10789x0_1 : Sum (page 10789) 0 32 85353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10789x1_2 : Sum (page 10789) 32 32 (-68799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10789x0_2 : Sum (page 10789) 0 64 16554 := join (a:=0) (n:=32) (m:=32) (z:=85353) (w:=(-68799)) p10789x0_1 p10789x1_2
private theorem p10789x2_3 : Sum (page 10789) 64 32 (-87863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10789x3_4 : Sum (page 10789) 96 32 62397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10789x2_4 : Sum (page 10789) 64 64 (-25466) := join (a:=64) (n:=32) (m:=32) (z:=(-87863)) (w:=62397) p10789x2_3 p10789x3_4
private theorem p10789x0_4 : Sum (page 10789) 0 128 (-8912) := join (a:=0) (n:=64) (m:=64) (z:=16554) (w:=(-25466)) p10789x0_2 p10789x2_4
private theorem p10789x4_5 : Sum (page 10789) 128 32 9223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10789x5_6 : Sum (page 10789) 160 32 3043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10789x4_6 : Sum (page 10789) 128 64 12266 := join (a:=128) (n:=32) (m:=32) (z:=9223) (w:=3043) p10789x4_5 p10789x5_6
private theorem p10789x6_7 : Sum (page 10789) 192 32 (-40611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10789x7_8 : Sum (page 10789) 224 2 (-14936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10789x6_8 : Sum (page 10789) 192 34 (-55547) := join (a:=192) (n:=32) (m:=2) (z:=(-40611)) (w:=(-14936)) p10789x6_7 p10789x7_8
private theorem p10789x4_8 : Sum (page 10789) 128 98 (-43281) := join (a:=128) (n:=64) (m:=34) (z:=12266) (w:=(-55547)) p10789x4_6 p10789x6_8
private theorem p10789x0_8 : Sum (page 10789) 0 226 (-52193) := join (a:=0) (n:=128) (m:=98) (z:=(-8912)) (w:=(-43281)) p10789x0_4 p10789x4_8
private theorem r10789 : Mixed 10789 10790 := rect_one (certify (K:=400) (blocks:=226) (s:=(-606)) (t:=(-52193)) (by decide +kernel) s10789x0_3 p10789x0_8 (by decide +kernel))
private theorem g10789 : Mixed 10790 10799 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02158201202) (by decide +kernel))
private theorem s10799x0_1 : Sum (candidate 10799) 1 192 (-1777) := checked (by decide +kernel)
private theorem s10799x1_2 : Sum (candidate 10799) 193 192 2172 := checked (by decide +kernel)
private theorem s10799x2_3 : Sum (candidate 10799) 385 16 (-966) := checked (by decide +kernel)
private theorem s10799x1_3 : Sum (candidate 10799) 193 208 1206 := join (a:=193) (n:=192) (m:=16) (z:=2172) (w:=(-966)) s10799x1_2 s10799x2_3
private theorem s10799x0_3 : Sum (candidate 10799) 1 400 (-571) := join (a:=1) (n:=192) (m:=208) (z:=(-1777)) (w:=1206) s10799x0_1 s10799x1_3
private theorem p10799x0_1 : Sum (page 10799) 0 32 85321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10799x1_2 : Sum (page 10799) 32 32 (-68761) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10799x0_2 : Sum (page 10799) 0 64 16560 := join (a:=0) (n:=32) (m:=32) (z:=85321) (w:=(-68761)) p10799x0_1 p10799x1_2
private theorem p10799x2_3 : Sum (page 10799) 64 32 (-87858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10799x3_4 : Sum (page 10799) 96 32 62296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10799x2_4 : Sum (page 10799) 64 64 (-25562) := join (a:=64) (n:=32) (m:=32) (z:=(-87858)) (w:=62296) p10799x2_3 p10799x3_4
private theorem p10799x0_4 : Sum (page 10799) 0 128 (-9002) := join (a:=0) (n:=64) (m:=64) (z:=16560) (w:=(-25562)) p10799x0_2 p10799x2_4
private theorem p10799x4_5 : Sum (page 10799) 128 32 9209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10799x5_6 : Sum (page 10799) 160 32 3009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10799x4_6 : Sum (page 10799) 128 64 12218 := join (a:=128) (n:=32) (m:=32) (z:=9209) (w:=3009) p10799x4_5 p10799x5_6
private theorem p10799x6_7 : Sum (page 10799) 192 32 (-40522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10799x7_8 : Sum (page 10799) 224 2 (-14922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10799x6_8 : Sum (page 10799) 192 34 (-55444) := join (a:=192) (n:=32) (m:=2) (z:=(-40522)) (w:=(-14922)) p10799x6_7 p10799x7_8
private theorem p10799x4_8 : Sum (page 10799) 128 98 (-43226) := join (a:=128) (n:=64) (m:=34) (z:=12218) (w:=(-55444)) p10799x4_6 p10799x6_8
private theorem p10799x0_8 : Sum (page 10799) 0 226 (-52228) := join (a:=0) (n:=128) (m:=98) (z:=(-9002)) (w:=(-43226)) p10799x0_4 p10799x4_8
private theorem r10799 : Mixed 10799 10800 := rect_one (certify (K:=400) (blocks:=226) (s:=(-571)) (t:=(-52228)) (by decide +kernel) s10799x0_3 p10799x0_8 (by decide +kernel))
private theorem g10799 : Mixed 10800 10831 := from_sparse (skip_interval (n:=31) (w:=0x862040d80832082780806040f8083a40018081604098081208328080a04018080e10) (by decide +kernel))
private theorem s10831x0_1 : Sum (candidate 10831) 1 192 (-1597) := checked (by decide +kernel)
private theorem s10831x1_2 : Sum (candidate 10831) 193 192 1804 := checked (by decide +kernel)
private theorem s10831x2_3 : Sum (candidate 10831) 385 14 (-845) := checked (by decide +kernel)
private theorem s10831x1_3 : Sum (candidate 10831) 193 206 959 := join (a:=193) (n:=192) (m:=14) (z:=1804) (w:=(-845)) s10831x1_2 s10831x2_3
private theorem s10831x0_3 : Sum (candidate 10831) 1 398 (-638) := join (a:=1) (n:=192) (m:=206) (z:=(-1597)) (w:=959) s10831x0_1 s10831x1_3
private theorem p10831x0_1 : Sum (page 10831) 0 32 85015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10831x1_2 : Sum (page 10831) 32 32 (-68558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10831x0_2 : Sum (page 10831) 0 64 16457 := join (a:=0) (n:=32) (m:=32) (z:=85015) (w:=(-68558)) p10831x0_1 p10831x1_2
private theorem p10831x2_3 : Sum (page 10831) 64 32 (-87476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10831x3_4 : Sum (page 10831) 96 32 62172 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10831x2_4 : Sum (page 10831) 64 64 (-25304) := join (a:=64) (n:=32) (m:=32) (z:=(-87476)) (w:=62172) p10831x2_3 p10831x3_4
private theorem p10831x0_4 : Sum (page 10831) 0 128 (-8847) := join (a:=0) (n:=64) (m:=64) (z:=16457) (w:=(-25304)) p10831x0_2 p10831x2_4
private theorem p10831x4_5 : Sum (page 10831) 128 32 9207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10831x5_6 : Sum (page 10831) 160 32 3017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10831x4_6 : Sum (page 10831) 128 64 12224 := join (a:=128) (n:=32) (m:=32) (z:=9207) (w:=3017) p10831x4_5 p10831x5_6
private theorem p10831x6_7 : Sum (page 10831) 192 32 (-40403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10831x7_8 : Sum (page 10831) 224 2 (-14871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10831x6_8 : Sum (page 10831) 192 34 (-55274) := join (a:=192) (n:=32) (m:=2) (z:=(-40403)) (w:=(-14871)) p10831x6_7 p10831x7_8
private theorem p10831x4_8 : Sum (page 10831) 128 98 (-43050) := join (a:=128) (n:=64) (m:=34) (z:=12224) (w:=(-55274)) p10831x4_6 p10831x6_8
private theorem p10831x0_8 : Sum (page 10831) 0 226 (-51897) := join (a:=0) (n:=128) (m:=98) (z:=(-8847)) (w:=(-43050)) p10831x0_4 p10831x4_8
private theorem r10831 : Mixed 10831 10832 := rect_one (certify (K:=398) (blocks:=226) (s:=(-638)) (t:=(-51897)) (by decide +kernel) s10831x0_3 p10831x0_8 (by decide +kernel))
private theorem g10831 : Mixed 10832 10837 := from_sparse (skip_interval (n:=5) (w:=0x4028080610) (by decide +kernel))
private theorem s10837x0_1 : Sum (candidate 10837) 1 192 (-1647) := checked (by decide +kernel)
private theorem s10837x1_2 : Sum (candidate 10837) 193 192 1901 := checked (by decide +kernel)
private theorem s10837x2_3 : Sum (candidate 10837) 385 14 (-798) := checked (by decide +kernel)
private theorem s10837x1_3 : Sum (candidate 10837) 193 206 1103 := join (a:=193) (n:=192) (m:=14) (z:=1901) (w:=(-798)) s10837x1_2 s10837x2_3
private theorem s10837x0_3 : Sum (candidate 10837) 1 398 (-544) := join (a:=1) (n:=192) (m:=206) (z:=(-1647)) (w:=1103) s10837x0_1 s10837x1_3
private theorem p10837x0_1 : Sum (page 10837) 0 32 84998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10837x1_2 : Sum (page 10837) 32 32 (-68481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10837x0_2 : Sum (page 10837) 0 64 16517 := join (a:=0) (n:=32) (m:=32) (z:=84998) (w:=(-68481)) p10837x0_1 p10837x1_2
private theorem p10837x2_3 : Sum (page 10837) 64 32 (-87461) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10837x3_4 : Sum (page 10837) 96 32 62004 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10837x2_4 : Sum (page 10837) 64 64 (-25457) := join (a:=64) (n:=32) (m:=32) (z:=(-87461)) (w:=62004) p10837x2_3 p10837x3_4
private theorem p10837x0_4 : Sum (page 10837) 0 128 (-8940) := join (a:=0) (n:=64) (m:=64) (z:=16517) (w:=(-25457)) p10837x0_2 p10837x2_4
private theorem p10837x4_5 : Sum (page 10837) 128 32 9199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10837x5_6 : Sum (page 10837) 160 32 2983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10837x4_6 : Sum (page 10837) 128 64 12182 := join (a:=128) (n:=32) (m:=32) (z:=9199) (w:=2983) p10837x4_5 p10837x5_6
private theorem p10837x6_7 : Sum (page 10837) 192 32 (-40381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10837x7_8 : Sum (page 10837) 224 2 (-14852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10837x6_8 : Sum (page 10837) 192 34 (-55233) := join (a:=192) (n:=32) (m:=2) (z:=(-40381)) (w:=(-14852)) p10837x6_7 p10837x7_8
private theorem p10837x4_8 : Sum (page 10837) 128 98 (-43051) := join (a:=128) (n:=64) (m:=34) (z:=12182) (w:=(-55233)) p10837x4_6 p10837x6_8
private theorem p10837x0_8 : Sum (page 10837) 0 226 (-51991) := join (a:=0) (n:=128) (m:=98) (z:=(-8940)) (w:=(-43051)) p10837x0_4 p10837x4_8
private theorem r10837 : Mixed 10837 10838 := rect_one (certify (K:=398) (blocks:=226) (s:=(-544)) (t:=(-51991)) (by decide +kernel) s10837x0_3 p10837x0_8 (by decide +kernel))
private theorem g10837 : Mixed 10838 10847 := from_sparse (skip_interval (n:=9) (w:=0x2048100e02128200602) (by decide +kernel))
private theorem s10847x0_1 : Sum (candidate 10847) 1 192 (-1735) := checked (by decide +kernel)
private theorem s10847x1_2 : Sum (candidate 10847) 193 192 2022 := checked (by decide +kernel)
private theorem s10847x2_3 : Sum (candidate 10847) 385 14 (-860) := checked (by decide +kernel)
private theorem s10847x1_3 : Sum (candidate 10847) 193 206 1162 := join (a:=193) (n:=192) (m:=14) (z:=2022) (w:=(-860)) s10847x1_2 s10847x2_3
private theorem s10847x0_3 : Sum (candidate 10847) 1 398 (-573) := join (a:=1) (n:=192) (m:=206) (z:=(-1735)) (w:=1162) s10847x0_1 s10847x1_3
private theorem p10847x0_1 : Sum (page 10847) 0 32 84903 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10847x1_2 : Sum (page 10847) 32 32 (-68412) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10847x0_2 : Sum (page 10847) 0 64 16491 := join (a:=0) (n:=32) (m:=32) (z:=84903) (w:=(-68412)) p10847x0_1 p10847x1_2
private theorem p10847x2_3 : Sum (page 10847) 64 32 (-87437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10847x3_4 : Sum (page 10847) 96 32 62010 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10847x2_4 : Sum (page 10847) 64 64 (-25427) := join (a:=64) (n:=32) (m:=32) (z:=(-87437)) (w:=62010) p10847x2_3 p10847x3_4
private theorem p10847x0_4 : Sum (page 10847) 0 128 (-8936) := join (a:=0) (n:=64) (m:=64) (z:=16491) (w:=(-25427)) p10847x0_2 p10847x2_4
private theorem p10847x4_5 : Sum (page 10847) 128 32 9172 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10847x5_6 : Sum (page 10847) 160 32 3015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10847x4_6 : Sum (page 10847) 128 64 12187 := join (a:=128) (n:=32) (m:=32) (z:=9172) (w:=3015) p10847x4_5 p10847x5_6
private theorem p10847x6_7 : Sum (page 10847) 192 32 (-40357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10847x7_8 : Sum (page 10847) 224 2 (-14856) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10847x6_8 : Sum (page 10847) 192 34 (-55213) := join (a:=192) (n:=32) (m:=2) (z:=(-40357)) (w:=(-14856)) p10847x6_7 p10847x7_8
private theorem p10847x4_8 : Sum (page 10847) 128 98 (-43026) := join (a:=128) (n:=64) (m:=34) (z:=12187) (w:=(-55213)) p10847x4_6 p10847x6_8
private theorem p10847x0_8 : Sum (page 10847) 0 226 (-51962) := join (a:=0) (n:=128) (m:=98) (z:=(-8936)) (w:=(-43026)) p10847x0_4 p10847x4_8
private theorem r10847 : Mixed 10847 10848 := rect_one (certify (K:=398) (blocks:=226) (s:=(-573)) (t:=(-51962)) (by decide +kernel) s10847x0_3 p10847x0_8 (by decide +kernel))
private theorem g10847 : Mixed 10848 10853 := from_sparse (skip_interval (n:=5) (w:=0x4018082620) (by decide +kernel))
private theorem s10853x0_1 : Sum (candidate 10853) 1 192 (-1867) := checked (by decide +kernel)
private theorem s10853x1_2 : Sum (candidate 10853) 193 192 2122 := checked (by decide +kernel)
private theorem s10853x2_3 : Sum (candidate 10853) 385 15 (-1046) := checked (by decide +kernel)
private theorem s10853x1_3 : Sum (candidate 10853) 193 207 1076 := join (a:=193) (n:=192) (m:=15) (z:=2122) (w:=(-1046)) s10853x1_2 s10853x2_3
private theorem s10853x0_3 : Sum (candidate 10853) 1 399 (-791) := join (a:=1) (n:=192) (m:=207) (z:=(-1867)) (w:=1076) s10853x0_1 s10853x1_3
private theorem p10853x0_1 : Sum (page 10853) 0 32 84872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10853x1_2 : Sum (page 10853) 32 32 (-68393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10853x0_2 : Sum (page 10853) 0 64 16479 := join (a:=0) (n:=32) (m:=32) (z:=84872) (w:=(-68393)) p10853x0_1 p10853x1_2
private theorem p10853x2_3 : Sum (page 10853) 64 32 (-87333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10853x3_4 : Sum (page 10853) 96 32 61980 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10853x2_4 : Sum (page 10853) 64 64 (-25353) := join (a:=64) (n:=32) (m:=32) (z:=(-87333)) (w:=61980) p10853x2_3 p10853x3_4
private theorem p10853x0_4 : Sum (page 10853) 0 128 (-8874) := join (a:=0) (n:=64) (m:=64) (z:=16479) (w:=(-25353)) p10853x0_2 p10853x2_4
private theorem p10853x4_5 : Sum (page 10853) 128 32 9211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10853x5_6 : Sum (page 10853) 160 32 3014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10853x4_6 : Sum (page 10853) 128 64 12225 := join (a:=128) (n:=32) (m:=32) (z:=9211) (w:=3014) p10853x4_5 p10853x5_6
private theorem p10853x6_7 : Sum (page 10853) 192 32 (-40391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10853x7_8 : Sum (page 10853) 224 1 (-23614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10853x6_8 : Sum (page 10853) 192 33 (-64005) := join (a:=192) (n:=32) (m:=1) (z:=(-40391)) (w:=(-23614)) p10853x6_7 p10853x7_8
private theorem p10853x4_8 : Sum (page 10853) 128 97 (-51780) := join (a:=128) (n:=64) (m:=33) (z:=12225) (w:=(-64005)) p10853x4_6 p10853x6_8
private theorem p10853x0_8 : Sum (page 10853) 0 225 (-60654) := join (a:=0) (n:=128) (m:=97) (z:=(-8874)) (w:=(-51780)) p10853x0_4 p10853x4_8
private theorem r10853 : Mixed 10853 10854 := rect_one (certify (K:=399) (blocks:=225) (s:=(-791)) (t:=(-60654)) (by decide +kernel) s10853x0_3 p10853x0_8 (by decide +kernel))
private theorem g10853 : Mixed 10854 10859 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s10859x0_1 : Sum (candidate 10859) 1 192 (-1781) := checked (by decide +kernel)
private theorem s10859x1_2 : Sum (candidate 10859) 193 192 2054 := checked (by decide +kernel)
private theorem s10859x2_3 : Sum (candidate 10859) 385 15 (-1095) := checked (by decide +kernel)
private theorem s10859x1_3 : Sum (candidate 10859) 193 207 959 := join (a:=193) (n:=192) (m:=15) (z:=2054) (w:=(-1095)) s10859x1_2 s10859x2_3
private theorem s10859x0_3 : Sum (candidate 10859) 1 399 (-822) := join (a:=1) (n:=192) (m:=207) (z:=(-1781)) (w:=959) s10859x0_1 s10859x1_3
private theorem p10859x0_1 : Sum (page 10859) 0 32 84790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10859x1_2 : Sum (page 10859) 32 32 (-68342) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10859x0_2 : Sum (page 10859) 0 64 16448 := join (a:=0) (n:=32) (m:=32) (z:=84790) (w:=(-68342)) p10859x0_1 p10859x1_2
private theorem p10859x2_3 : Sum (page 10859) 64 32 (-87349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10859x3_4 : Sum (page 10859) 96 32 61965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10859x2_4 : Sum (page 10859) 64 64 (-25384) := join (a:=64) (n:=32) (m:=32) (z:=(-87349)) (w:=61965) p10859x2_3 p10859x3_4
private theorem p10859x0_4 : Sum (page 10859) 0 128 (-8936) := join (a:=0) (n:=64) (m:=64) (z:=16448) (w:=(-25384)) p10859x0_2 p10859x2_4
private theorem p10859x4_5 : Sum (page 10859) 128 32 9229 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10859x5_6 : Sum (page 10859) 160 32 2958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10859x4_6 : Sum (page 10859) 128 64 12187 := join (a:=128) (n:=32) (m:=32) (z:=9229) (w:=2958) p10859x4_5 p10859x5_6
private theorem p10859x6_7 : Sum (page 10859) 192 32 (-40272) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10859x7_8 : Sum (page 10859) 224 1 (-23602) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10859x6_8 : Sum (page 10859) 192 33 (-63874) := join (a:=192) (n:=32) (m:=1) (z:=(-40272)) (w:=(-23602)) p10859x6_7 p10859x7_8
private theorem p10859x4_8 : Sum (page 10859) 128 97 (-51687) := join (a:=128) (n:=64) (m:=33) (z:=12187) (w:=(-63874)) p10859x4_6 p10859x6_8
private theorem p10859x0_8 : Sum (page 10859) 0 225 (-60623) := join (a:=0) (n:=128) (m:=97) (z:=(-8936)) (w:=(-51687)) p10859x0_4 p10859x4_8
private theorem r10859 : Mixed 10859 10860 := rect_one (certify (K:=399) (blocks:=225) (s:=(-822)) (t:=(-60623)) (by decide +kernel) s10859x0_3 p10859x0_8 (by decide +kernel))
private theorem g10859 : Mixed 10860 10861 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s10861x0_1 : Sum (candidate 10861) 1 192 (-1878) := checked (by decide +kernel)
private theorem s10861x1_2 : Sum (candidate 10861) 193 192 2001 := checked (by decide +kernel)
private theorem s10861x2_3 : Sum (candidate 10861) 385 15 (-1037) := checked (by decide +kernel)
private theorem s10861x1_3 : Sum (candidate 10861) 193 207 964 := join (a:=193) (n:=192) (m:=15) (z:=2001) (w:=(-1037)) s10861x1_2 s10861x2_3
private theorem s10861x0_3 : Sum (candidate 10861) 1 399 (-914) := join (a:=1) (n:=192) (m:=207) (z:=(-1878)) (w:=964) s10861x0_1 s10861x1_3
private theorem p10861x0_1 : Sum (page 10861) 0 32 84829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10861x1_2 : Sum (page 10861) 32 32 (-68347) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10861x0_2 : Sum (page 10861) 0 64 16482 := join (a:=0) (n:=32) (m:=32) (z:=84829) (w:=(-68347)) p10861x0_1 p10861x1_2
private theorem p10861x2_3 : Sum (page 10861) 64 32 (-87249) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10861x3_4 : Sum (page 10861) 96 32 61923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10861x2_4 : Sum (page 10861) 64 64 (-25326) := join (a:=64) (n:=32) (m:=32) (z:=(-87249)) (w:=61923) p10861x2_3 p10861x3_4
private theorem p10861x0_4 : Sum (page 10861) 0 128 (-8844) := join (a:=0) (n:=64) (m:=64) (z:=16482) (w:=(-25326)) p10861x0_2 p10861x2_4
private theorem p10861x4_5 : Sum (page 10861) 128 32 9170 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10861x5_6 : Sum (page 10861) 160 32 3002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10861x4_6 : Sum (page 10861) 128 64 12172 := join (a:=128) (n:=32) (m:=32) (z:=9170) (w:=3002) p10861x4_5 p10861x5_6
private theorem p10861x6_7 : Sum (page 10861) 192 32 (-40269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10861x7_8 : Sum (page 10861) 224 1 (-23590) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10861x6_8 : Sum (page 10861) 192 33 (-63859) := join (a:=192) (n:=32) (m:=1) (z:=(-40269)) (w:=(-23590)) p10861x6_7 p10861x7_8
private theorem p10861x4_8 : Sum (page 10861) 128 97 (-51687) := join (a:=128) (n:=64) (m:=33) (z:=12172) (w:=(-63859)) p10861x4_6 p10861x6_8
private theorem p10861x0_8 : Sum (page 10861) 0 225 (-60531) := join (a:=0) (n:=128) (m:=97) (z:=(-8844)) (w:=(-51687)) p10861x0_4 p10861x4_8
private theorem r10861 : Mixed 10861 10862 := rect_one (certify (K:=399) (blocks:=225) (s:=(-914)) (t:=(-60531)) (by decide +kernel) s10861x0_3 p10861x0_8 (by decide +kernel))
private theorem g10861 : Mixed 10862 10867 := from_sparse (skip_interval (n:=5) (w:=0x2028401202) (by decide +kernel))
private theorem s10867x0_1 : Sum (candidate 10867) 1 192 (-1826) := checked (by decide +kernel)
private theorem s10867x1_2 : Sum (candidate 10867) 193 192 2083 := checked (by decide +kernel)
private theorem s10867x2_3 : Sum (candidate 10867) 385 15 (-1042) := checked (by decide +kernel)
private theorem s10867x1_3 : Sum (candidate 10867) 193 207 1041 := join (a:=193) (n:=192) (m:=15) (z:=2083) (w:=(-1042)) s10867x1_2 s10867x2_3
private theorem s10867x0_3 : Sum (candidate 10867) 1 399 (-785) := join (a:=1) (n:=192) (m:=207) (z:=(-1826)) (w:=1041) s10867x0_1 s10867x1_3
private theorem p10867x0_1 : Sum (page 10867) 0 32 84773 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10867x1_2 : Sum (page 10867) 32 32 (-68318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10867x0_2 : Sum (page 10867) 0 64 16455 := join (a:=0) (n:=32) (m:=32) (z:=84773) (w:=(-68318)) p10867x0_1 p10867x1_2
private theorem p10867x2_3 : Sum (page 10867) 64 32 (-87314) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10867x3_4 : Sum (page 10867) 96 32 61848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10867x2_4 : Sum (page 10867) 64 64 (-25466) := join (a:=64) (n:=32) (m:=32) (z:=(-87314)) (w:=61848) p10867x2_3 p10867x3_4
private theorem p10867x0_4 : Sum (page 10867) 0 128 (-9011) := join (a:=0) (n:=64) (m:=64) (z:=16455) (w:=(-25466)) p10867x0_2 p10867x2_4
private theorem p10867x4_5 : Sum (page 10867) 128 32 9189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10867x5_6 : Sum (page 10867) 160 32 3013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10867x4_6 : Sum (page 10867) 128 64 12202 := join (a:=128) (n:=32) (m:=32) (z:=9189) (w:=3013) p10867x4_5 p10867x5_6
private theorem p10867x6_7 : Sum (page 10867) 192 32 (-40266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10867x7_8 : Sum (page 10867) 224 1 (-23585) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10867x6_8 : Sum (page 10867) 192 33 (-63851) := join (a:=192) (n:=32) (m:=1) (z:=(-40266)) (w:=(-23585)) p10867x6_7 p10867x7_8
private theorem p10867x4_8 : Sum (page 10867) 128 97 (-51649) := join (a:=128) (n:=64) (m:=33) (z:=12202) (w:=(-63851)) p10867x4_6 p10867x6_8
private theorem p10867x0_8 : Sum (page 10867) 0 225 (-60660) := join (a:=0) (n:=128) (m:=97) (z:=(-9011)) (w:=(-51649)) p10867x0_4 p10867x4_8
private theorem r10867 : Mixed 10867 10868 := rect_one (certify (K:=399) (blocks:=225) (s:=(-785)) (t:=(-60660)) (by decide +kernel) s10867x0_3 p10867x0_8 (by decide +kernel))
private theorem g10867 : Mixed 10868 10883 := from_sparse (skip_interval (n:=15) (w:=0x8365505808920401808a608038080604) (by decide +kernel))
private theorem s10883x0_1 : Sum (candidate 10883) 1 192 (-1511) := checked (by decide +kernel)
private theorem s10883x1_2 : Sum (candidate 10883) 193 192 1765 := checked (by decide +kernel)
private theorem s10883x2_3 : Sum (candidate 10883) 385 14 (-1067) := checked (by decide +kernel)
private theorem s10883x1_3 : Sum (candidate 10883) 193 206 698 := join (a:=193) (n:=192) (m:=14) (z:=1765) (w:=(-1067)) s10883x1_2 s10883x2_3
private theorem s10883x0_3 : Sum (candidate 10883) 1 398 (-813) := join (a:=1) (n:=192) (m:=206) (z:=(-1511)) (w:=698) s10883x0_1 s10883x1_3
private theorem p10883x0_1 : Sum (page 10883) 0 32 84634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10883x1_2 : Sum (page 10883) 32 32 (-68259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10883x0_2 : Sum (page 10883) 0 64 16375 := join (a:=0) (n:=32) (m:=32) (z:=84634) (w:=(-68259)) p10883x0_1 p10883x1_2
private theorem p10883x2_3 : Sum (page 10883) 64 32 (-87035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10883x3_4 : Sum (page 10883) 96 32 61822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10883x2_4 : Sum (page 10883) 64 64 (-25213) := join (a:=64) (n:=32) (m:=32) (z:=(-87035)) (w:=61822) p10883x2_3 p10883x3_4
private theorem p10883x0_4 : Sum (page 10883) 0 128 (-8838) := join (a:=0) (n:=64) (m:=64) (z:=16375) (w:=(-25213)) p10883x0_2 p10883x2_4
private theorem p10883x4_5 : Sum (page 10883) 128 32 9173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10883x5_6 : Sum (page 10883) 160 32 2945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10883x4_6 : Sum (page 10883) 128 64 12118 := join (a:=128) (n:=32) (m:=32) (z:=9173) (w:=2945) p10883x4_5 p10883x5_6
private theorem p10883x6_7 : Sum (page 10883) 192 32 (-40211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10883x7_8 : Sum (page 10883) 224 1 (-23547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10883x6_8 : Sum (page 10883) 192 33 (-63758) := join (a:=192) (n:=32) (m:=1) (z:=(-40211)) (w:=(-23547)) p10883x6_7 p10883x7_8
private theorem p10883x4_8 : Sum (page 10883) 128 97 (-51640) := join (a:=128) (n:=64) (m:=33) (z:=12118) (w:=(-63758)) p10883x4_6 p10883x6_8
private theorem p10883x0_8 : Sum (page 10883) 0 225 (-60478) := join (a:=0) (n:=128) (m:=97) (z:=(-8838)) (w:=(-51640)) p10883x0_4 p10883x4_8
private theorem r10883 : Mixed 10883 10884 := rect_one (certify (K:=398) (blocks:=225) (s:=(-813)) (t:=(-60478)) (by decide +kernel) s10883x0_3 p10883x0_8 (by decide +kernel))
private theorem g10883 : Mixed 10884 10889 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s10889x0_1 : Sum (candidate 10889) 1 192 (-1482) := checked (by decide +kernel)
private theorem s10889x1_2 : Sum (candidate 10889) 193 192 1697 := checked (by decide +kernel)
private theorem s10889x2_3 : Sum (candidate 10889) 385 14 (-1010) := checked (by decide +kernel)
private theorem s10889x1_3 : Sum (candidate 10889) 193 206 687 := join (a:=193) (n:=192) (m:=14) (z:=1697) (w:=(-1010)) s10889x1_2 s10889x2_3
private theorem s10889x0_3 : Sum (candidate 10889) 1 398 (-795) := join (a:=1) (n:=192) (m:=206) (z:=(-1482)) (w:=687) s10889x0_1 s10889x1_3
private theorem p10889x0_1 : Sum (page 10889) 0 32 84591 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10889x1_2 : Sum (page 10889) 32 32 (-68220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10889x0_2 : Sum (page 10889) 0 64 16371 := join (a:=0) (n:=32) (m:=32) (z:=84591) (w:=(-68220)) p10889x0_1 p10889x1_2
private theorem p10889x2_3 : Sum (page 10889) 64 32 (-87084) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10889x3_4 : Sum (page 10889) 96 32 61769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10889x2_4 : Sum (page 10889) 64 64 (-25315) := join (a:=64) (n:=32) (m:=32) (z:=(-87084)) (w:=61769) p10889x2_3 p10889x3_4
private theorem p10889x0_4 : Sum (page 10889) 0 128 (-8944) := join (a:=0) (n:=64) (m:=64) (z:=16371) (w:=(-25315)) p10889x0_2 p10889x2_4
private theorem p10889x4_5 : Sum (page 10889) 128 32 9193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10889x5_6 : Sum (page 10889) 160 32 3025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10889x4_6 : Sum (page 10889) 128 64 12218 := join (a:=128) (n:=32) (m:=32) (z:=9193) (w:=3025) p10889x4_5 p10889x5_6
private theorem p10889x6_7 : Sum (page 10889) 192 32 (-40238) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10889x7_8 : Sum (page 10889) 224 1 (-23532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10889x6_8 : Sum (page 10889) 192 33 (-63770) := join (a:=192) (n:=32) (m:=1) (z:=(-40238)) (w:=(-23532)) p10889x6_7 p10889x7_8
private theorem p10889x4_8 : Sum (page 10889) 128 97 (-51552) := join (a:=128) (n:=64) (m:=33) (z:=12218) (w:=(-63770)) p10889x4_6 p10889x6_8
private theorem p10889x0_8 : Sum (page 10889) 0 225 (-60496) := join (a:=0) (n:=128) (m:=97) (z:=(-8944)) (w:=(-51552)) p10889x0_4 p10889x4_8
private theorem r10889 : Mixed 10889 10890 := rect_one (certify (K:=398) (blocks:=225) (s:=(-795)) (t:=(-60496)) (by decide +kernel) s10889x0_3 p10889x0_8 (by decide +kernel))
private theorem g10889 : Mixed 10890 10891 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s10891x0_1 : Sum (candidate 10891) 1 192 (-1551) := checked (by decide +kernel)
private theorem s10891x1_2 : Sum (candidate 10891) 193 192 1709 := checked (by decide +kernel)
private theorem s10891x2_3 : Sum (candidate 10891) 385 14 (-1001) := checked (by decide +kernel)
private theorem s10891x1_3 : Sum (candidate 10891) 193 206 708 := join (a:=193) (n:=192) (m:=14) (z:=1709) (w:=(-1001)) s10891x1_2 s10891x2_3
private theorem s10891x0_3 : Sum (candidate 10891) 1 398 (-843) := join (a:=1) (n:=192) (m:=206) (z:=(-1551)) (w:=708) s10891x0_1 s10891x1_3
private theorem p10891x0_1 : Sum (page 10891) 0 32 84559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10891x1_2 : Sum (page 10891) 32 32 (-68126) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10891x0_2 : Sum (page 10891) 0 64 16433 := join (a:=0) (n:=32) (m:=32) (z:=84559) (w:=(-68126)) p10891x0_1 p10891x1_2
private theorem p10891x2_3 : Sum (page 10891) 64 32 (-87048) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10891x3_4 : Sum (page 10891) 96 32 61717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10891x2_4 : Sum (page 10891) 64 64 (-25331) := join (a:=64) (n:=32) (m:=32) (z:=(-87048)) (w:=61717) p10891x2_3 p10891x3_4
private theorem p10891x0_4 : Sum (page 10891) 0 128 (-8898) := join (a:=0) (n:=64) (m:=64) (z:=16433) (w:=(-25331)) p10891x0_2 p10891x2_4
private theorem p10891x4_5 : Sum (page 10891) 128 32 9210 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10891x5_6 : Sum (page 10891) 160 32 2957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10891x4_6 : Sum (page 10891) 128 64 12167 := join (a:=128) (n:=32) (m:=32) (z:=9210) (w:=2957) p10891x4_5 p10891x5_6
private theorem p10891x6_7 : Sum (page 10891) 192 32 (-40185) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10891x7_8 : Sum (page 10891) 224 1 (-23532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10891x6_8 : Sum (page 10891) 192 33 (-63717) := join (a:=192) (n:=32) (m:=1) (z:=(-40185)) (w:=(-23532)) p10891x6_7 p10891x7_8
private theorem p10891x4_8 : Sum (page 10891) 128 97 (-51550) := join (a:=128) (n:=64) (m:=33) (z:=12167) (w:=(-63717)) p10891x4_6 p10891x6_8
private theorem p10891x0_8 : Sum (page 10891) 0 225 (-60448) := join (a:=0) (n:=128) (m:=97) (z:=(-8898)) (w:=(-51550)) p10891x0_4 p10891x4_8
private theorem r10891 : Mixed 10891 10892 := rect_one (certify (K:=398) (blocks:=225) (s:=(-843)) (t:=(-60448)) (by decide +kernel) s10891x0_3 p10891x0_8 (by decide +kernel))
private theorem g10891 : Mixed 10892 10903 := from_sparse (skip_interval (n:=11) (w:=0x81604048082210028080604) (by decide +kernel))
private theorem s10903x0_1 : Sum (candidate 10903) 1 192 (-1915) := checked (by decide +kernel)
private theorem s10903x1_2 : Sum (candidate 10903) 193 192 2119 := checked (by decide +kernel)
private theorem s10903x2_3 : Sum (candidate 10903) 385 14 (-1092) := checked (by decide +kernel)
private theorem s10903x1_3 : Sum (candidate 10903) 193 206 1027 := join (a:=193) (n:=192) (m:=14) (z:=2119) (w:=(-1092)) s10903x1_2 s10903x2_3
private theorem s10903x0_3 : Sum (candidate 10903) 1 398 (-888) := join (a:=1) (n:=192) (m:=206) (z:=(-1915)) (w:=1027) s10903x0_1 s10903x1_3
private theorem p10903x0_1 : Sum (page 10903) 0 32 84464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10903x1_2 : Sum (page 10903) 32 32 (-68119) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10903x0_2 : Sum (page 10903) 0 64 16345 := join (a:=0) (n:=32) (m:=32) (z:=84464) (w:=(-68119)) p10903x0_1 p10903x1_2
private theorem p10903x2_3 : Sum (page 10903) 64 32 (-86923) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10903x3_4 : Sum (page 10903) 96 32 61715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10903x2_4 : Sum (page 10903) 64 64 (-25208) := join (a:=64) (n:=32) (m:=32) (z:=(-86923)) (w:=61715) p10903x2_3 p10903x3_4
private theorem p10903x0_4 : Sum (page 10903) 0 128 (-8863) := join (a:=0) (n:=64) (m:=64) (z:=16345) (w:=(-25208)) p10903x0_2 p10903x2_4
private theorem p10903x4_5 : Sum (page 10903) 128 32 9173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10903x5_6 : Sum (page 10903) 160 32 2961 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10903x4_6 : Sum (page 10903) 128 64 12134 := join (a:=128) (n:=32) (m:=32) (z:=9173) (w:=2961) p10903x4_5 p10903x5_6
private theorem p10903x6_7 : Sum (page 10903) 192 32 (-40162) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10903x7_8 : Sum (page 10903) 224 1 (-23512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10903x6_8 : Sum (page 10903) 192 33 (-63674) := join (a:=192) (n:=32) (m:=1) (z:=(-40162)) (w:=(-23512)) p10903x6_7 p10903x7_8
private theorem p10903x4_8 : Sum (page 10903) 128 97 (-51540) := join (a:=128) (n:=64) (m:=33) (z:=12134) (w:=(-63674)) p10903x4_6 p10903x6_8
private theorem p10903x0_8 : Sum (page 10903) 0 225 (-60403) := join (a:=0) (n:=128) (m:=97) (z:=(-8863)) (w:=(-51540)) p10903x0_4 p10903x4_8
private theorem r10903 : Mixed 10903 10904 := rect_one (certify (K:=398) (blocks:=225) (s:=(-888)) (t:=(-60403)) (by decide +kernel) s10903x0_3 p10903x0_8 (by decide +kernel))
private theorem g10903 : Mixed 10904 10909 := from_sparse (skip_interval (n:=5) (w:=0x4068080608) (by decide +kernel))
private theorem s10909x0_1 : Sum (candidate 10909) 1 192 (-1809) := checked (by decide +kernel)
private theorem s10909x1_2 : Sum (candidate 10909) 193 192 1918 := checked (by decide +kernel)
private theorem s10909x2_3 : Sum (candidate 10909) 385 13 (-988) := checked (by decide +kernel)
private theorem s10909x1_3 : Sum (candidate 10909) 193 205 930 := join (a:=193) (n:=192) (m:=13) (z:=1918) (w:=(-988)) s10909x1_2 s10909x2_3
private theorem s10909x0_3 : Sum (candidate 10909) 1 397 (-879) := join (a:=1) (n:=192) (m:=205) (z:=(-1809)) (w:=930) s10909x0_1 s10909x1_3
private theorem p10909x0_1 : Sum (page 10909) 0 32 84365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10909x1_2 : Sum (page 10909) 32 32 (-68029) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10909x0_2 : Sum (page 10909) 0 64 16336 := join (a:=0) (n:=32) (m:=32) (z:=84365) (w:=(-68029)) p10909x0_1 p10909x1_2
private theorem p10909x2_3 : Sum (page 10909) 64 32 (-86924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10909x3_4 : Sum (page 10909) 96 32 61696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10909x2_4 : Sum (page 10909) 64 64 (-25228) := join (a:=64) (n:=32) (m:=32) (z:=(-86924)) (w:=61696) p10909x2_3 p10909x3_4
private theorem p10909x0_4 : Sum (page 10909) 0 128 (-8892) := join (a:=0) (n:=64) (m:=64) (z:=16336) (w:=(-25228)) p10909x0_2 p10909x2_4
private theorem p10909x4_5 : Sum (page 10909) 128 32 9190 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10909x5_6 : Sum (page 10909) 160 32 3014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10909x4_6 : Sum (page 10909) 128 64 12204 := join (a:=128) (n:=32) (m:=32) (z:=9190) (w:=3014) p10909x4_5 p10909x5_6
private theorem p10909x6_7 : Sum (page 10909) 192 32 (-40078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10909x7_8 : Sum (page 10909) 224 1 (-23492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10909x6_8 : Sum (page 10909) 192 33 (-63570) := join (a:=192) (n:=32) (m:=1) (z:=(-40078)) (w:=(-23492)) p10909x6_7 p10909x7_8
private theorem p10909x4_8 : Sum (page 10909) 128 97 (-51366) := join (a:=128) (n:=64) (m:=33) (z:=12204) (w:=(-63570)) p10909x4_6 p10909x6_8
private theorem p10909x0_8 : Sum (page 10909) 0 225 (-60258) := join (a:=0) (n:=128) (m:=97) (z:=(-8892)) (w:=(-51366)) p10909x0_4 p10909x4_8
private theorem r10909 : Mixed 10909 10910 := rect_one (certify (K:=397) (blocks:=225) (s:=(-879)) (t:=(-60258)) (by decide +kernel) s10909x0_3 p10909x0_8 (by decide +kernel))
private theorem g10909 : Mixed 10910 10937 := from_sparse (skip_interval (n:=27) (w:=0x200a020681022020184062020c8100602218207a02048100a02038800602) (by decide +kernel))
private theorem s10937x0_1 : Sum (candidate 10937) 1 192 (-1571) := checked (by decide +kernel)
private theorem s10937x1_2 : Sum (candidate 10937) 193 192 1644 := checked (by decide +kernel)
private theorem s10937x2_3 : Sum (candidate 10937) 385 12 (-979) := checked (by decide +kernel)
private theorem s10937x1_3 : Sum (candidate 10937) 193 204 665 := join (a:=193) (n:=192) (m:=12) (z:=1644) (w:=(-979)) s10937x1_2 s10937x2_3
private theorem s10937x0_3 : Sum (candidate 10937) 1 396 (-906) := join (a:=1) (n:=192) (m:=204) (z:=(-1571)) (w:=665) s10937x0_1 s10937x1_3
private theorem p10937x0_1 : Sum (page 10937) 0 32 84274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10937x1_2 : Sum (page 10937) 32 32 (-67934) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10937x0_2 : Sum (page 10937) 0 64 16340 := join (a:=0) (n:=32) (m:=32) (z:=84274) (w:=(-67934)) p10937x0_1 p10937x1_2
private theorem p10937x2_3 : Sum (page 10937) 64 32 (-86680) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10937x3_4 : Sum (page 10937) 96 32 61543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10937x2_4 : Sum (page 10937) 64 64 (-25137) := join (a:=64) (n:=32) (m:=32) (z:=(-86680)) (w:=61543) p10937x2_3 p10937x3_4
private theorem p10937x0_4 : Sum (page 10937) 0 128 (-8797) := join (a:=0) (n:=64) (m:=64) (z:=16340) (w:=(-25137)) p10937x0_2 p10937x2_4
private theorem p10937x4_5 : Sum (page 10937) 128 32 9156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10937x5_6 : Sum (page 10937) 160 32 2971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10937x4_6 : Sum (page 10937) 128 64 12127 := join (a:=128) (n:=32) (m:=32) (z:=9156) (w:=2971) p10937x4_5 p10937x5_6
private theorem p10937x6_7 : Sum (page 10937) 192 32 (-39977) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10937x7_8 : Sum (page 10937) 224 1 (-23430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10937x6_8 : Sum (page 10937) 192 33 (-63407) := join (a:=192) (n:=32) (m:=1) (z:=(-39977)) (w:=(-23430)) p10937x6_7 p10937x7_8
private theorem p10937x4_8 : Sum (page 10937) 128 97 (-51280) := join (a:=128) (n:=64) (m:=33) (z:=12127) (w:=(-63407)) p10937x4_6 p10937x6_8
private theorem p10937x0_8 : Sum (page 10937) 0 225 (-60077) := join (a:=0) (n:=128) (m:=97) (z:=(-8797)) (w:=(-51280)) p10937x0_4 p10937x4_8
private theorem r10937 : Mixed 10937 10938 := rect_one (certify (K:=396) (blocks:=225) (s:=(-906)) (t:=(-60077)) (by decide +kernel) s10937x0_3 p10937x0_8 (by decide +kernel))
private theorem g10937 : Mixed 10938 10939 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s10939x0_1 : Sum (candidate 10939) 1 192 (-1489) := checked (by decide +kernel)
private theorem s10939x1_2 : Sum (candidate 10939) 193 192 1489 := checked (by decide +kernel)
private theorem s10939x2_3 : Sum (candidate 10939) 385 12 (-999) := checked (by decide +kernel)
private theorem s10939x1_3 : Sum (candidate 10939) 193 204 490 := join (a:=193) (n:=192) (m:=12) (z:=1489) (w:=(-999)) s10939x1_2 s10939x2_3
private theorem s10939x0_3 : Sum (candidate 10939) 1 396 (-999) := join (a:=1) (n:=192) (m:=204) (z:=(-1489)) (w:=490) s10939x0_1 s10939x1_3
private theorem p10939x0_1 : Sum (page 10939) 0 32 84221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10939x1_2 : Sum (page 10939) 32 32 (-67823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10939x0_2 : Sum (page 10939) 0 64 16398 := join (a:=0) (n:=32) (m:=32) (z:=84221) (w:=(-67823)) p10939x0_1 p10939x1_2
private theorem p10939x2_3 : Sum (page 10939) 64 32 (-86677) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10939x3_4 : Sum (page 10939) 96 32 61520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10939x2_4 : Sum (page 10939) 64 64 (-25157) := join (a:=64) (n:=32) (m:=32) (z:=(-86677)) (w:=61520) p10939x2_3 p10939x3_4
private theorem p10939x0_4 : Sum (page 10939) 0 128 (-8759) := join (a:=0) (n:=64) (m:=64) (z:=16398) (w:=(-25157)) p10939x0_2 p10939x2_4
private theorem p10939x4_5 : Sum (page 10939) 128 32 9169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10939x5_6 : Sum (page 10939) 160 32 2996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10939x4_6 : Sum (page 10939) 128 64 12165 := join (a:=128) (n:=32) (m:=32) (z:=9169) (w:=2996) p10939x4_5 p10939x5_6
private theorem p10939x6_7 : Sum (page 10939) 192 32 (-39967) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10939x7_8 : Sum (page 10939) 224 1 (-23423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10939x6_8 : Sum (page 10939) 192 33 (-63390) := join (a:=192) (n:=32) (m:=1) (z:=(-39967)) (w:=(-23423)) p10939x6_7 p10939x7_8
private theorem p10939x4_8 : Sum (page 10939) 128 97 (-51225) := join (a:=128) (n:=64) (m:=33) (z:=12165) (w:=(-63390)) p10939x4_6 p10939x6_8
private theorem p10939x0_8 : Sum (page 10939) 0 225 (-59984) := join (a:=0) (n:=128) (m:=97) (z:=(-8759)) (w:=(-51225)) p10939x0_4 p10939x4_8
private theorem r10939 : Mixed 10939 10940 := rect_one (certify (K:=396) (blocks:=225) (s:=(-999)) (t:=(-59984)) (by decide +kernel) s10939x0_3 p10939x0_8 (by decide +kernel))
private theorem g10939 : Mixed 10940 10949 := from_sparse (skip_interval (n:=9) (w:=0x4018080a400f8080604) (by decide +kernel))
private theorem s10949x0_1 : Sum (candidate 10949) 1 192 (-1749) := checked (by decide +kernel)
private theorem s10949x1_2 : Sum (candidate 10949) 193 192 1981 := checked (by decide +kernel)
private theorem s10949x2_3 : Sum (candidate 10949) 385 14 (-1185) := checked (by decide +kernel)
private theorem s10949x1_3 : Sum (candidate 10949) 193 206 796 := join (a:=193) (n:=192) (m:=14) (z:=1981) (w:=(-1185)) s10949x1_2 s10949x2_3
private theorem s10949x0_3 : Sum (candidate 10949) 1 398 (-953) := join (a:=1) (n:=192) (m:=206) (z:=(-1749)) (w:=796) s10949x0_1 s10949x1_3
private theorem p10949x0_1 : Sum (page 10949) 0 32 84112 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10949x1_2 : Sum (page 10949) 32 32 (-67809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10949x2_3 : Sum (page 10949) 64 32 (-86604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10949x1_3 : Sum (page 10949) 32 64 (-154413) := join (a:=32) (n:=32) (m:=32) (z:=(-67809)) (w:=(-86604)) p10949x1_2 p10949x2_3
private theorem p10949x0_3 : Sum (page 10949) 0 96 (-70301) := join (a:=0) (n:=32) (m:=64) (z:=84112) (w:=(-154413)) p10949x0_1 p10949x1_3
private theorem p10949x3_4 : Sum (page 10949) 96 32 61434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10949x4_5 : Sum (page 10949) 128 32 9085 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10949x3_5 : Sum (page 10949) 96 64 70519 := join (a:=96) (n:=32) (m:=32) (z:=61434) (w:=9085) p10949x3_4 p10949x4_5
private theorem p10949x5_6 : Sum (page 10949) 160 32 3004 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10949x6_7 : Sum (page 10949) 192 32 (-40078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10949x5_7 : Sum (page 10949) 160 64 (-37074) := join (a:=160) (n:=32) (m:=32) (z:=3004) (w:=(-40078)) p10949x5_6 p10949x6_7
private theorem p10949x3_7 : Sum (page 10949) 96 128 33445 := join (a:=96) (n:=64) (m:=64) (z:=70519) (w:=(-37074)) p10949x3_5 p10949x5_7
private theorem p10949x0_7 : Sum (page 10949) 0 224 (-36856) := join (a:=0) (n:=96) (m:=128) (z:=(-70301)) (w:=33445) p10949x0_3 p10949x3_7
private theorem r10949 : Mixed 10949 10950 := rect_one (certify (K:=398) (blocks:=224) (s:=(-953)) (t:=(-36856)) (by decide +kernel) s10949x0_3 p10949x0_7 (by decide +kernel))
private theorem g10949 : Mixed 10950 10957 := from_sparse (skip_interval (n:=7) (w:=0x100a02048205e02) (by decide +kernel))
private theorem s10957x0_1 : Sum (candidate 10957) 1 192 (-1713) := checked (by decide +kernel)
private theorem s10957x1_2 : Sum (candidate 10957) 193 192 1879 := checked (by decide +kernel)
private theorem s10957x2_3 : Sum (candidate 10957) 385 13 (-1153) := checked (by decide +kernel)
private theorem s10957x1_3 : Sum (candidate 10957) 193 205 726 := join (a:=193) (n:=192) (m:=13) (z:=1879) (w:=(-1153)) s10957x1_2 s10957x2_3
private theorem s10957x0_3 : Sum (candidate 10957) 1 397 (-987) := join (a:=1) (n:=192) (m:=205) (z:=(-1713)) (w:=726) s10957x0_1 s10957x1_3
private theorem p10957x0_1 : Sum (page 10957) 0 32 84049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10957x1_2 : Sum (page 10957) 32 32 (-67755) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10957x2_3 : Sum (page 10957) 64 32 (-86542) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10957x1_3 : Sum (page 10957) 32 64 (-154297) := join (a:=32) (n:=32) (m:=32) (z:=(-67755)) (w:=(-86542)) p10957x1_2 p10957x2_3
private theorem p10957x0_3 : Sum (page 10957) 0 96 (-70248) := join (a:=0) (n:=32) (m:=64) (z:=84049) (w:=(-154297)) p10957x0_1 p10957x1_3
private theorem p10957x3_4 : Sum (page 10957) 96 32 61378 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10957x4_5 : Sum (page 10957) 128 32 9146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10957x3_5 : Sum (page 10957) 96 64 70524 := join (a:=96) (n:=32) (m:=32) (z:=61378) (w:=9146) p10957x3_4 p10957x4_5
private theorem p10957x5_6 : Sum (page 10957) 160 32 2930 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10957x6_7 : Sum (page 10957) 192 32 (-39933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10957x5_7 : Sum (page 10957) 160 64 (-37003) := join (a:=160) (n:=32) (m:=32) (z:=2930) (w:=(-39933)) p10957x5_6 p10957x6_7
private theorem p10957x3_7 : Sum (page 10957) 96 128 33521 := join (a:=96) (n:=64) (m:=64) (z:=70524) (w:=(-37003)) p10957x3_5 p10957x5_7
private theorem p10957x0_7 : Sum (page 10957) 0 224 (-36727) := join (a:=0) (n:=96) (m:=128) (z:=(-70248)) (w:=33521) p10957x0_3 p10957x3_7
private theorem r10957 : Mixed 10957 10958 := rect_one (certify (K:=397) (blocks:=224) (s:=(-987)) (t:=(-36727)) (by decide +kernel) s10957x0_3 p10957x0_7 (by decide +kernel))
private theorem g10957 : Mixed 10958 10973 := from_sparse (skip_interval (n:=15) (w:=0x101202038201602018102602308400602) (by decide +kernel))
private theorem s10973x0_1 : Sum (candidate 10973) 1 192 (-1465) := checked (by decide +kernel)
private theorem s10973x1_2 : Sum (candidate 10973) 193 192 1548 := checked (by decide +kernel)
private theorem s10973x2_3 : Sum (candidate 10973) 385 13 (-1167) := checked (by decide +kernel)
private theorem s10973x1_3 : Sum (candidate 10973) 193 205 381 := join (a:=193) (n:=192) (m:=13) (z:=1548) (w:=(-1167)) s10973x1_2 s10973x2_3
private theorem s10973x0_3 : Sum (candidate 10973) 1 397 (-1084) := join (a:=1) (n:=192) (m:=205) (z:=(-1465)) (w:=381) s10973x0_1 s10973x1_3
private theorem p10973x0_1 : Sum (page 10973) 0 32 83949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10973x1_2 : Sum (page 10973) 32 32 (-67645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10973x2_3 : Sum (page 10973) 64 32 (-86410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10973x1_3 : Sum (page 10973) 32 64 (-154055) := join (a:=32) (n:=32) (m:=32) (z:=(-67645)) (w:=(-86410)) p10973x1_2 p10973x2_3
private theorem p10973x0_3 : Sum (page 10973) 0 96 (-70106) := join (a:=0) (n:=32) (m:=64) (z:=83949) (w:=(-154055)) p10973x0_1 p10973x1_3
private theorem p10973x3_4 : Sum (page 10973) 96 32 61305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10973x4_5 : Sum (page 10973) 128 32 9141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10973x3_5 : Sum (page 10973) 96 64 70446 := join (a:=96) (n:=32) (m:=32) (z:=61305) (w:=9141) p10973x3_4 p10973x4_5
private theorem p10973x5_6 : Sum (page 10973) 160 32 2952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10973x6_7 : Sum (page 10973) 192 32 (-39922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10973x5_7 : Sum (page 10973) 160 64 (-36970) := join (a:=160) (n:=32) (m:=32) (z:=2952) (w:=(-39922)) p10973x5_6 p10973x6_7
private theorem p10973x3_7 : Sum (page 10973) 96 128 33476 := join (a:=96) (n:=64) (m:=64) (z:=70446) (w:=(-36970)) p10973x3_5 p10973x5_7
private theorem p10973x0_7 : Sum (page 10973) 0 224 (-36630) := join (a:=0) (n:=96) (m:=128) (z:=(-70106)) (w:=33476) p10973x0_3 p10973x3_7
private theorem r10973 : Mixed 10973 10974 := rect_one (certify (K:=397) (blocks:=224) (s:=(-1084)) (t:=(-36630)) (by decide +kernel) s10973x0_3 p10973x0_7 (by decide +kernel))
private theorem g10973 : Mixed 10974 10979 := from_sparse (skip_interval (n:=5) (w:=0x2018803202) (by decide +kernel))
private theorem s10979x0_1 : Sum (candidate 10979) 1 192 (-1478) := checked (by decide +kernel)
private theorem s10979x1_2 : Sum (candidate 10979) 193 192 1562 := checked (by decide +kernel)
private theorem s10979x2_3 : Sum (candidate 10979) 385 13 (-1154) := checked (by decide +kernel)
private theorem s10979x1_3 : Sum (candidate 10979) 193 205 408 := join (a:=193) (n:=192) (m:=13) (z:=1562) (w:=(-1154)) s10979x1_2 s10979x2_3
private theorem s10979x0_3 : Sum (candidate 10979) 1 397 (-1070) := join (a:=1) (n:=192) (m:=205) (z:=(-1478)) (w:=408) s10979x0_1 s10979x1_3
private theorem p10979x0_1 : Sum (page 10979) 0 32 83904 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10979x1_2 : Sum (page 10979) 32 32 (-67651) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10979x2_3 : Sum (page 10979) 64 32 (-86357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10979x1_3 : Sum (page 10979) 32 64 (-154008) := join (a:=32) (n:=32) (m:=32) (z:=(-67651)) (w:=(-86357)) p10979x1_2 p10979x2_3
private theorem p10979x0_3 : Sum (page 10979) 0 96 (-70104) := join (a:=0) (n:=32) (m:=64) (z:=83904) (w:=(-154008)) p10979x0_1 p10979x1_3
private theorem p10979x3_4 : Sum (page 10979) 96 32 61266 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10979x4_5 : Sum (page 10979) 128 32 9129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10979x3_5 : Sum (page 10979) 96 64 70395 := join (a:=96) (n:=32) (m:=32) (z:=61266) (w:=9129) p10979x3_4 p10979x4_5
private theorem p10979x5_6 : Sum (page 10979) 160 32 2949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10979x6_7 : Sum (page 10979) 192 32 (-39884) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10979x5_7 : Sum (page 10979) 160 64 (-36935) := join (a:=160) (n:=32) (m:=32) (z:=2949) (w:=(-39884)) p10979x5_6 p10979x6_7
private theorem p10979x3_7 : Sum (page 10979) 96 128 33460 := join (a:=96) (n:=64) (m:=64) (z:=70395) (w:=(-36935)) p10979x3_5 p10979x5_7
private theorem p10979x0_7 : Sum (page 10979) 0 224 (-36644) := join (a:=0) (n:=96) (m:=128) (z:=(-70104)) (w:=33460) p10979x0_3 p10979x3_7
private theorem r10979 : Mixed 10979 10980 := rect_one (certify (K:=397) (blocks:=224) (s:=(-1070)) (t:=(-36644)) (by decide +kernel) s10979x0_3 p10979x0_7 (by decide +kernel))
private theorem g10979 : Mixed 10980 10987 := from_sparse (skip_interval (n:=7) (w:=0x80a08018089e04) (by decide +kernel))
private theorem s10987x0_1 : Sum (candidate 10987) 1 192 (-1571) := checked (by decide +kernel)
private theorem s10987x1_2 : Sum (candidate 10987) 193 192 1733 := checked (by decide +kernel)
private theorem s10987x2_3 : Sum (candidate 10987) 385 12 (-1129) := checked (by decide +kernel)
private theorem s10987x1_3 : Sum (candidate 10987) 193 204 604 := join (a:=193) (n:=192) (m:=12) (z:=1733) (w:=(-1129)) s10987x1_2 s10987x2_3
private theorem s10987x0_3 : Sum (candidate 10987) 1 396 (-967) := join (a:=1) (n:=192) (m:=204) (z:=(-1571)) (w:=604) s10987x0_1 s10987x1_3
private theorem p10987x0_1 : Sum (page 10987) 0 32 83778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10987x1_2 : Sum (page 10987) 32 32 (-67538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10987x2_3 : Sum (page 10987) 64 32 (-86282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10987x1_3 : Sum (page 10987) 32 64 (-153820) := join (a:=32) (n:=32) (m:=32) (z:=(-67538)) (w:=(-86282)) p10987x1_2 p10987x2_3
private theorem p10987x0_3 : Sum (page 10987) 0 96 (-70042) := join (a:=0) (n:=32) (m:=64) (z:=83778) (w:=(-153820)) p10987x0_1 p10987x1_3
private theorem p10987x3_4 : Sum (page 10987) 96 32 61190 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10987x4_5 : Sum (page 10987) 128 32 9044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10987x3_5 : Sum (page 10987) 96 64 70234 := join (a:=96) (n:=32) (m:=32) (z:=61190) (w:=9044) p10987x3_4 p10987x4_5
private theorem p10987x5_6 : Sum (page 10987) 160 32 2986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10987x6_7 : Sum (page 10987) 192 32 (-39830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10987x5_7 : Sum (page 10987) 160 64 (-36844) := join (a:=160) (n:=32) (m:=32) (z:=2986) (w:=(-39830)) p10987x5_6 p10987x6_7
private theorem p10987x3_7 : Sum (page 10987) 96 128 33390 := join (a:=96) (n:=64) (m:=64) (z:=70234) (w:=(-36844)) p10987x3_5 p10987x5_7
private theorem p10987x0_7 : Sum (page 10987) 0 224 (-36652) := join (a:=0) (n:=96) (m:=128) (z:=(-70042)) (w:=33390) p10987x0_3 p10987x3_7
private theorem r10987 : Mixed 10987 10988 := rect_one (certify (K:=396) (blocks:=224) (s:=(-967)) (t:=(-36652)) (by decide +kernel) s10987x0_3 p10987x0_7 (by decide +kernel))
private theorem g10987 : Mixed 10988 10993 := from_sparse (skip_interval (n:=5) (w:=0x100e8083604) (by decide +kernel))
private theorem s10993x0_1 : Sum (candidate 10993) 1 192 (-1517) := checked (by decide +kernel)
private theorem s10993x1_2 : Sum (candidate 10993) 193 192 1591 := checked (by decide +kernel)
private theorem s10993x2_3 : Sum (candidate 10993) 385 12 (-1164) := checked (by decide +kernel)
private theorem s10993x1_3 : Sum (candidate 10993) 193 204 427 := join (a:=193) (n:=192) (m:=12) (z:=1591) (w:=(-1164)) s10993x1_2 s10993x2_3
private theorem s10993x0_3 : Sum (candidate 10993) 1 396 (-1090) := join (a:=1) (n:=192) (m:=204) (z:=(-1517)) (w:=427) s10993x0_1 s10993x1_3
private theorem p10993x0_1 : Sum (page 10993) 0 32 83761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10993x1_2 : Sum (page 10993) 32 32 (-67463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10993x2_3 : Sum (page 10993) 64 32 (-86231) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10993x1_3 : Sum (page 10993) 32 64 (-153694) := join (a:=32) (n:=32) (m:=32) (z:=(-67463)) (w:=(-86231)) p10993x1_2 p10993x2_3
private theorem p10993x0_3 : Sum (page 10993) 0 96 (-69933) := join (a:=0) (n:=32) (m:=64) (z:=83761) (w:=(-153694)) p10993x0_1 p10993x1_3
private theorem p10993x3_4 : Sum (page 10993) 96 32 61139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10993x4_5 : Sum (page 10993) 128 32 9128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10993x3_5 : Sum (page 10993) 96 64 70267 := join (a:=96) (n:=32) (m:=32) (z:=61139) (w:=9128) p10993x3_4 p10993x4_5
private theorem p10993x5_6 : Sum (page 10993) 160 32 2947 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10993x6_7 : Sum (page 10993) 192 32 (-39810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10993x5_7 : Sum (page 10993) 160 64 (-36863) := join (a:=160) (n:=32) (m:=32) (z:=2947) (w:=(-39810)) p10993x5_6 p10993x6_7
private theorem p10993x3_7 : Sum (page 10993) 96 128 33404 := join (a:=96) (n:=64) (m:=64) (z:=70267) (w:=(-36863)) p10993x3_5 p10993x5_7
private theorem p10993x0_7 : Sum (page 10993) 0 224 (-36529) := join (a:=0) (n:=96) (m:=128) (z:=(-69933)) (w:=33404) p10993x0_3 p10993x3_7
private theorem r10993 : Mixed 10993 10994 := rect_one (certify (K:=396) (blocks:=224) (s:=(-1090)) (t:=(-36529)) (by decide +kernel) s10993x0_3 p10993x0_7 (by decide +kernel))
private theorem g10993 : Mixed 10994 11003 := from_sparse (skip_interval (n:=9) (w:=0x2018202202038100602) (by decide +kernel))
private theorem s11003x0_1 : Sum (candidate 11003) 1 192 (-1356) := checked (by decide +kernel)
private theorem s11003x1_2 : Sum (candidate 11003) 193 192 1453 := checked (by decide +kernel)
private theorem s11003x2_3 : Sum (candidate 11003) 385 12 (-1117) := checked (by decide +kernel)
private theorem s11003x1_3 : Sum (candidate 11003) 193 204 336 := join (a:=193) (n:=192) (m:=12) (z:=1453) (w:=(-1117)) s11003x1_2 s11003x2_3
private theorem s11003x0_3 : Sum (candidate 11003) 1 396 (-1020) := join (a:=1) (n:=192) (m:=204) (z:=(-1356)) (w:=336) s11003x0_1 s11003x1_3
private theorem p11003x0_1 : Sum (page 11003) 0 32 83668 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11003x1_2 : Sum (page 11003) 32 32 (-67382) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11003x2_3 : Sum (page 11003) 64 32 (-86113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11003x1_3 : Sum (page 11003) 32 64 (-153495) := join (a:=32) (n:=32) (m:=32) (z:=(-67382)) (w:=(-86113)) p11003x1_2 p11003x2_3
private theorem p11003x0_3 : Sum (page 11003) 0 96 (-69827) := join (a:=0) (n:=32) (m:=64) (z:=83668) (w:=(-153495)) p11003x0_1 p11003x1_3
private theorem p11003x3_4 : Sum (page 11003) 96 32 61133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11003x4_5 : Sum (page 11003) 128 32 8995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11003x3_5 : Sum (page 11003) 96 64 70128 := join (a:=96) (n:=32) (m:=32) (z:=61133) (w:=8995) p11003x3_4 p11003x4_5
private theorem p11003x5_6 : Sum (page 11003) 160 32 2924 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11003x6_7 : Sum (page 11003) 192 32 (-39824) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11003x5_7 : Sum (page 11003) 160 64 (-36900) := join (a:=160) (n:=32) (m:=32) (z:=2924) (w:=(-39824)) p11003x5_6 p11003x6_7
private theorem p11003x3_7 : Sum (page 11003) 96 128 33228 := join (a:=96) (n:=64) (m:=64) (z:=70128) (w:=(-36900)) p11003x3_5 p11003x5_7
private theorem p11003x0_7 : Sum (page 11003) 0 224 (-36599) := join (a:=0) (n:=96) (m:=128) (z:=(-69827)) (w:=33228) p11003x0_3 p11003x3_7
private theorem r11003 : Mixed 11003 11004 := rect_one (certify (K:=396) (blocks:=224) (s:=(-1020)) (t:=(-36599)) (by decide +kernel) s11003x0_3 p11003x0_7 (by decide +kernel))
private theorem g11003 : Mixed 11004 11027 := from_sparse (skip_interval (n:=23) (w:=0x8121024808ce04018082e0802808060403808ca2b048080a04) (by decide +kernel))
private theorem s11027x0_1 : Sum (candidate 11027) 1 192 (-1363) := checked (by decide +kernel)
private theorem s11027x1_2 : Sum (candidate 11027) 193 192 1438 := checked (by decide +kernel)
private theorem s11027x2_3 : Sum (candidate 11027) 385 11 (-1118) := checked (by decide +kernel)
private theorem s11027x1_3 : Sum (candidate 11027) 193 203 320 := join (a:=193) (n:=192) (m:=11) (z:=1438) (w:=(-1118)) s11027x1_2 s11027x2_3
private theorem s11027x0_3 : Sum (candidate 11027) 1 395 (-1043) := join (a:=1) (n:=192) (m:=203) (z:=(-1363)) (w:=320) s11027x0_1 s11027x1_3
private theorem p11027x0_1 : Sum (page 11027) 0 32 83509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11027x1_2 : Sum (page 11027) 32 32 (-67329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11027x2_3 : Sum (page 11027) 64 32 (-86021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11027x1_3 : Sum (page 11027) 32 64 (-153350) := join (a:=32) (n:=32) (m:=32) (z:=(-67329)) (w:=(-86021)) p11027x1_2 p11027x2_3
private theorem p11027x0_3 : Sum (page 11027) 0 96 (-69841) := join (a:=0) (n:=32) (m:=64) (z:=83509) (w:=(-153350)) p11027x0_1 p11027x1_3
private theorem p11027x3_4 : Sum (page 11027) 96 32 60995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11027x4_5 : Sum (page 11027) 128 32 9130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11027x3_5 : Sum (page 11027) 96 64 70125 := join (a:=96) (n:=32) (m:=32) (z:=60995) (w:=9130) p11027x3_4 p11027x4_5
private theorem p11027x5_6 : Sum (page 11027) 160 32 2963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11027x6_7 : Sum (page 11027) 192 32 (-39728) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11027x5_7 : Sum (page 11027) 160 64 (-36765) := join (a:=160) (n:=32) (m:=32) (z:=2963) (w:=(-39728)) p11027x5_6 p11027x6_7
private theorem p11027x3_7 : Sum (page 11027) 96 128 33360 := join (a:=96) (n:=64) (m:=64) (z:=70125) (w:=(-36765)) p11027x3_5 p11027x5_7
private theorem p11027x0_7 : Sum (page 11027) 0 224 (-36481) := join (a:=0) (n:=96) (m:=128) (z:=(-69841)) (w:=33360) p11027x0_3 p11027x3_7
private theorem r11027 : Mixed 11027 11028 := rect_one (certify (K:=395) (blocks:=224) (s:=(-1043)) (t:=(-36481)) (by decide +kernel) s11027x0_3 p11027x0_7 (by decide +kernel))
private theorem g11027 : Mixed 11028 11047 := from_sparse (skip_interval (n:=19) (w:=0x80a040d8087a20038080604028081608018085204) (by decide +kernel))
private theorem s11047x0_1 : Sum (candidate 11047) 1 192 (-1619) := checked (by decide +kernel)
private theorem s11047x1_2 : Sum (candidate 11047) 193 192 1458 := checked (by decide +kernel)
private theorem s11047x2_3 : Sum (candidate 11047) 385 12 (-1169) := checked (by decide +kernel)
private theorem s11047x1_3 : Sum (candidate 11047) 193 204 289 := join (a:=193) (n:=192) (m:=12) (z:=1458) (w:=(-1169)) s11047x1_2 s11047x2_3
private theorem s11047x0_3 : Sum (candidate 11047) 1 396 (-1330) := join (a:=1) (n:=192) (m:=204) (z:=(-1619)) (w:=289) s11047x0_1 s11047x1_3
private theorem p11047x0_1 : Sum (page 11047) 0 32 83353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11047x1_2 : Sum (page 11047) 32 32 (-67100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11047x2_3 : Sum (page 11047) 64 32 (-85777) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11047x1_3 : Sum (page 11047) 32 64 (-152877) := join (a:=32) (n:=32) (m:=32) (z:=(-67100)) (w:=(-85777)) p11047x1_2 p11047x2_3
private theorem p11047x0_3 : Sum (page 11047) 0 96 (-69524) := join (a:=0) (n:=32) (m:=64) (z:=83353) (w:=(-152877)) p11047x0_1 p11047x1_3
private theorem p11047x3_4 : Sum (page 11047) 96 32 60903 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11047x4_5 : Sum (page 11047) 128 32 9109 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11047x3_5 : Sum (page 11047) 96 64 70012 := join (a:=96) (n:=32) (m:=32) (z:=60903) (w:=9109) p11047x3_4 p11047x4_5
private theorem p11047x5_6 : Sum (page 11047) 160 32 2880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11047x6_7 : Sum (page 11047) 192 31 (-19065) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11047x5_7 : Sum (page 11047) 160 63 (-16185) := join (a:=160) (n:=32) (m:=31) (z:=2880) (w:=(-19065)) p11047x5_6 p11047x6_7
private theorem p11047x3_7 : Sum (page 11047) 96 127 53827 := join (a:=96) (n:=64) (m:=63) (z:=70012) (w:=(-16185)) p11047x3_5 p11047x5_7
private theorem p11047x0_7 : Sum (page 11047) 0 223 (-15697) := join (a:=0) (n:=96) (m:=127) (z:=(-69524)) (w:=53827) p11047x0_3 p11047x3_7
private theorem r11047 : Mixed 11047 11048 := rect_one (certify (K:=396) (blocks:=223) (s:=(-1330)) (t:=(-15697)) (by decide +kernel) s11047x0_3 p11047x0_7 (by decide +kernel))
private theorem g11047 : Mixed 11048 11057 := from_sparse (skip_interval (n:=9) (w:=0x10018080e04158080608) (by decide +kernel))
private theorem s11057x0_1 : Sum (candidate 11057) 1 192 (-1318) := checked (by decide +kernel)
private theorem s11057x1_2 : Sum (candidate 11057) 193 192 1442 := checked (by decide +kernel)
private theorem s11057x2_3 : Sum (candidate 11057) 385 12 (-1165) := checked (by decide +kernel)
private theorem s11057x1_3 : Sum (candidate 11057) 193 204 277 := join (a:=193) (n:=192) (m:=12) (z:=1442) (w:=(-1165)) s11057x1_2 s11057x2_3
private theorem s11057x0_3 : Sum (candidate 11057) 1 396 (-1041) := join (a:=1) (n:=192) (m:=204) (z:=(-1318)) (w:=277) s11057x0_1 s11057x1_3
private theorem p11057x0_1 : Sum (page 11057) 0 32 83314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11057x1_2 : Sum (page 11057) 32 32 (-67194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11057x2_3 : Sum (page 11057) 64 32 (-85669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11057x1_3 : Sum (page 11057) 32 64 (-152863) := join (a:=32) (n:=32) (m:=32) (z:=(-67194)) (w:=(-85669)) p11057x1_2 p11057x2_3
private theorem p11057x0_3 : Sum (page 11057) 0 96 (-69549) := join (a:=0) (n:=32) (m:=64) (z:=83314) (w:=(-152863)) p11057x0_1 p11057x1_3
private theorem p11057x3_4 : Sum (page 11057) 96 32 60793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11057x4_5 : Sum (page 11057) 128 32 8993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11057x3_5 : Sum (page 11057) 96 64 69786 := join (a:=96) (n:=32) (m:=32) (z:=60793) (w:=8993) p11057x3_4 p11057x4_5
private theorem p11057x5_6 : Sum (page 11057) 160 32 2898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11057x6_7 : Sum (page 11057) 192 31 (-19121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11057x5_7 : Sum (page 11057) 160 63 (-16223) := join (a:=160) (n:=32) (m:=31) (z:=2898) (w:=(-19121)) p11057x5_6 p11057x6_7
private theorem p11057x3_7 : Sum (page 11057) 96 127 53563 := join (a:=96) (n:=64) (m:=63) (z:=69786) (w:=(-16223)) p11057x3_5 p11057x5_7
private theorem p11057x0_7 : Sum (page 11057) 0 223 (-15986) := join (a:=0) (n:=96) (m:=127) (z:=(-69549)) (w:=53563) p11057x0_3 p11057x3_7
private theorem r11057 : Mixed 11057 11058 := rect_one (certify (K:=396) (blocks:=223) (s:=(-1041)) (t:=(-15986)) (by decide +kernel) s11057x0_3 p11057x0_7 (by decide +kernel))
private theorem g11057 : Mixed 11058 11059 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem h0_1 : Mixed 10601 10602 := r10601
private theorem h1_2 : Mixed 10602 10607 := g10601
private theorem h2_3 : Mixed 10607 10608 := r10607
private theorem h1_3 : Mixed 10602 10608 := mixed_join (b:=10607) h1_2 h2_3
private theorem h0_3 : Mixed 10601 10608 := mixed_join (b:=10602) h0_1 h1_3
private theorem h3_4 : Mixed 10608 10609 := g10607
private theorem h4_5 : Mixed 10609 10610 := r10609
private theorem h5_6 : Mixed 10610 10613 := g10609
private theorem h4_6 : Mixed 10609 10613 := mixed_join (b:=10610) h4_5 h5_6
private theorem h3_6 : Mixed 10608 10613 := mixed_join (b:=10609) h3_4 h4_6
private theorem h0_6 : Mixed 10601 10613 := mixed_join (b:=10608) h0_3 h3_6
private theorem h6_7 : Mixed 10613 10614 := r10613
private theorem h7_8 : Mixed 10614 10627 := g10613
private theorem h8_9 : Mixed 10627 10628 := r10627
private theorem h7_9 : Mixed 10614 10628 := mixed_join (b:=10627) h7_8 h8_9
private theorem h6_9 : Mixed 10613 10628 := mixed_join (b:=10614) h6_7 h7_9
private theorem h9_10 : Mixed 10628 10631 := g10627
private theorem h10_11 : Mixed 10631 10632 := r10631
private theorem h11_12 : Mixed 10632 10639 := g10631
private theorem h10_12 : Mixed 10631 10639 := mixed_join (b:=10632) h10_11 h11_12
private theorem h9_12 : Mixed 10628 10639 := mixed_join (b:=10631) h9_10 h10_12
private theorem h6_12 : Mixed 10613 10639 := mixed_join (b:=10628) h6_9 h9_12
private theorem h0_12 : Mixed 10601 10639 := mixed_join (b:=10613) h0_6 h6_12
private theorem h12_13 : Mixed 10639 10640 := r10639
private theorem h13_14 : Mixed 10640 10651 := g10639
private theorem h14_15 : Mixed 10651 10652 := r10651
private theorem h13_15 : Mixed 10640 10652 := mixed_join (b:=10651) h13_14 h14_15
private theorem h12_15 : Mixed 10639 10652 := mixed_join (b:=10640) h12_13 h13_15
private theorem h15_16 : Mixed 10652 10657 := g10651
private theorem h16_17 : Mixed 10657 10658 := r10657
private theorem h17_18 : Mixed 10658 10663 := g10657
private theorem h16_18 : Mixed 10657 10663 := mixed_join (b:=10658) h16_17 h17_18
private theorem h15_18 : Mixed 10652 10663 := mixed_join (b:=10657) h15_16 h16_18
private theorem h12_18 : Mixed 10639 10663 := mixed_join (b:=10652) h12_15 h15_18
private theorem h18_19 : Mixed 10663 10664 := r10663
private theorem h19_20 : Mixed 10664 10667 := g10663
private theorem h20_21 : Mixed 10667 10668 := r10667
private theorem h19_21 : Mixed 10664 10668 := mixed_join (b:=10667) h19_20 h20_21
private theorem h18_21 : Mixed 10663 10668 := mixed_join (b:=10664) h18_19 h19_21
private theorem h21_22 : Mixed 10668 10687 := g10667
private theorem h22_23 : Mixed 10687 10688 := r10687
private theorem h23_24 : Mixed 10688 10691 := g10687
private theorem h22_24 : Mixed 10687 10691 := mixed_join (b:=10688) h22_23 h23_24
private theorem h21_24 : Mixed 10668 10691 := mixed_join (b:=10687) h21_22 h22_24
private theorem h18_24 : Mixed 10663 10691 := mixed_join (b:=10668) h18_21 h21_24
private theorem h12_24 : Mixed 10639 10691 := mixed_join (b:=10663) h12_18 h18_24
private theorem h0_24 : Mixed 10601 10691 := mixed_join (b:=10639) h0_12 h12_24
private theorem h24_25 : Mixed 10691 10692 := r10691
private theorem h25_26 : Mixed 10692 10709 := g10691
private theorem h26_27 : Mixed 10709 10710 := r10709
private theorem h25_27 : Mixed 10692 10710 := mixed_join (b:=10709) h25_26 h26_27
private theorem h24_27 : Mixed 10691 10710 := mixed_join (b:=10692) h24_25 h25_27
private theorem h27_28 : Mixed 10710 10711 := g10709
private theorem h28_29 : Mixed 10711 10712 := r10711
private theorem h29_30 : Mixed 10712 10723 := g10711
private theorem h28_30 : Mixed 10711 10723 := mixed_join (b:=10712) h28_29 h29_30
private theorem h27_30 : Mixed 10710 10723 := mixed_join (b:=10711) h27_28 h28_30
private theorem h24_30 : Mixed 10691 10723 := mixed_join (b:=10710) h24_27 h27_30
private theorem h30_31 : Mixed 10723 10724 := r10723
private theorem h31_32 : Mixed 10724 10729 := g10723
private theorem h32_33 : Mixed 10729 10730 := r10729
private theorem h31_33 : Mixed 10724 10730 := mixed_join (b:=10729) h31_32 h32_33
private theorem h30_33 : Mixed 10723 10730 := mixed_join (b:=10724) h30_31 h31_33
private theorem h33_34 : Mixed 10730 10733 := g10729
private theorem h34_35 : Mixed 10733 10734 := r10733
private theorem h35_36 : Mixed 10734 10739 := g10733
private theorem h34_36 : Mixed 10733 10739 := mixed_join (b:=10734) h34_35 h35_36
private theorem h33_36 : Mixed 10730 10739 := mixed_join (b:=10733) h33_34 h34_36
private theorem h30_36 : Mixed 10723 10739 := mixed_join (b:=10730) h30_33 h33_36
private theorem h24_36 : Mixed 10691 10739 := mixed_join (b:=10723) h24_30 h30_36
private theorem h36_37 : Mixed 10739 10740 := r10739
private theorem h37_38 : Mixed 10740 10753 := g10739
private theorem h38_39 : Mixed 10753 10754 := r10753
private theorem h37_39 : Mixed 10740 10754 := mixed_join (b:=10753) h37_38 h38_39
private theorem h36_39 : Mixed 10739 10754 := mixed_join (b:=10740) h36_37 h37_39
private theorem h39_40 : Mixed 10754 10771 := g10753
private theorem h40_41 : Mixed 10771 10772 := r10771
private theorem h41_42 : Mixed 10772 10781 := g10771
private theorem h40_42 : Mixed 10771 10781 := mixed_join (b:=10772) h40_41 h41_42
private theorem h39_42 : Mixed 10754 10781 := mixed_join (b:=10771) h39_40 h40_42
private theorem h36_42 : Mixed 10739 10781 := mixed_join (b:=10754) h36_39 h39_42
private theorem h42_43 : Mixed 10781 10782 := r10781
private theorem h43_44 : Mixed 10782 10789 := g10781
private theorem h44_45 : Mixed 10789 10790 := r10789
private theorem h43_45 : Mixed 10782 10790 := mixed_join (b:=10789) h43_44 h44_45
private theorem h42_45 : Mixed 10781 10790 := mixed_join (b:=10782) h42_43 h43_45
private theorem h45_46 : Mixed 10790 10799 := g10789
private theorem h46_47 : Mixed 10799 10800 := r10799
private theorem h47_48 : Mixed 10800 10831 := g10799
private theorem h46_48 : Mixed 10799 10831 := mixed_join (b:=10800) h46_47 h47_48
private theorem h45_48 : Mixed 10790 10831 := mixed_join (b:=10799) h45_46 h46_48
private theorem h42_48 : Mixed 10781 10831 := mixed_join (b:=10790) h42_45 h45_48
private theorem h36_48 : Mixed 10739 10831 := mixed_join (b:=10781) h36_42 h42_48
private theorem h24_48 : Mixed 10691 10831 := mixed_join (b:=10739) h24_36 h36_48
private theorem h0_48 : Mixed 10601 10831 := mixed_join (b:=10691) h0_24 h24_48
private theorem h48_49 : Mixed 10831 10832 := r10831
private theorem h49_50 : Mixed 10832 10837 := g10831
private theorem h50_51 : Mixed 10837 10838 := r10837
private theorem h49_51 : Mixed 10832 10838 := mixed_join (b:=10837) h49_50 h50_51
private theorem h48_51 : Mixed 10831 10838 := mixed_join (b:=10832) h48_49 h49_51
private theorem h51_52 : Mixed 10838 10847 := g10837
private theorem h52_53 : Mixed 10847 10848 := r10847
private theorem h53_54 : Mixed 10848 10853 := g10847
private theorem h52_54 : Mixed 10847 10853 := mixed_join (b:=10848) h52_53 h53_54
private theorem h51_54 : Mixed 10838 10853 := mixed_join (b:=10847) h51_52 h52_54
private theorem h48_54 : Mixed 10831 10853 := mixed_join (b:=10838) h48_51 h51_54
private theorem h54_55 : Mixed 10853 10854 := r10853
private theorem h55_56 : Mixed 10854 10859 := g10853
private theorem h56_57 : Mixed 10859 10860 := r10859
private theorem h55_57 : Mixed 10854 10860 := mixed_join (b:=10859) h55_56 h56_57
private theorem h54_57 : Mixed 10853 10860 := mixed_join (b:=10854) h54_55 h55_57
private theorem h57_58 : Mixed 10860 10861 := g10859
private theorem h58_59 : Mixed 10861 10862 := r10861
private theorem h59_60 : Mixed 10862 10867 := g10861
private theorem h58_60 : Mixed 10861 10867 := mixed_join (b:=10862) h58_59 h59_60
private theorem h57_60 : Mixed 10860 10867 := mixed_join (b:=10861) h57_58 h58_60
private theorem h54_60 : Mixed 10853 10867 := mixed_join (b:=10860) h54_57 h57_60
private theorem h48_60 : Mixed 10831 10867 := mixed_join (b:=10853) h48_54 h54_60
private theorem h60_61 : Mixed 10867 10868 := r10867
private theorem h61_62 : Mixed 10868 10883 := g10867
private theorem h62_63 : Mixed 10883 10884 := r10883
private theorem h61_63 : Mixed 10868 10884 := mixed_join (b:=10883) h61_62 h62_63
private theorem h60_63 : Mixed 10867 10884 := mixed_join (b:=10868) h60_61 h61_63
private theorem h63_64 : Mixed 10884 10889 := g10883
private theorem h64_65 : Mixed 10889 10890 := r10889
private theorem h65_66 : Mixed 10890 10891 := g10889
private theorem h64_66 : Mixed 10889 10891 := mixed_join (b:=10890) h64_65 h65_66
private theorem h63_66 : Mixed 10884 10891 := mixed_join (b:=10889) h63_64 h64_66
private theorem h60_66 : Mixed 10867 10891 := mixed_join (b:=10884) h60_63 h63_66
private theorem h66_67 : Mixed 10891 10892 := r10891
private theorem h67_68 : Mixed 10892 10903 := g10891
private theorem h68_69 : Mixed 10903 10904 := r10903
private theorem h67_69 : Mixed 10892 10904 := mixed_join (b:=10903) h67_68 h68_69
private theorem h66_69 : Mixed 10891 10904 := mixed_join (b:=10892) h66_67 h67_69
private theorem h69_70 : Mixed 10904 10909 := g10903
private theorem h70_71 : Mixed 10909 10910 := r10909
private theorem h71_72 : Mixed 10910 10937 := g10909
private theorem h70_72 : Mixed 10909 10937 := mixed_join (b:=10910) h70_71 h71_72
private theorem h69_72 : Mixed 10904 10937 := mixed_join (b:=10909) h69_70 h70_72
private theorem h66_72 : Mixed 10891 10937 := mixed_join (b:=10904) h66_69 h69_72
private theorem h60_72 : Mixed 10867 10937 := mixed_join (b:=10891) h60_66 h66_72
private theorem h48_72 : Mixed 10831 10937 := mixed_join (b:=10867) h48_60 h60_72
private theorem h72_73 : Mixed 10937 10938 := r10937
private theorem h73_74 : Mixed 10938 10939 := g10937
private theorem h74_75 : Mixed 10939 10940 := r10939
private theorem h73_75 : Mixed 10938 10940 := mixed_join (b:=10939) h73_74 h74_75
private theorem h72_75 : Mixed 10937 10940 := mixed_join (b:=10938) h72_73 h73_75
private theorem h75_76 : Mixed 10940 10949 := g10939
private theorem h76_77 : Mixed 10949 10950 := r10949
private theorem h77_78 : Mixed 10950 10957 := g10949
private theorem h76_78 : Mixed 10949 10957 := mixed_join (b:=10950) h76_77 h77_78
private theorem h75_78 : Mixed 10940 10957 := mixed_join (b:=10949) h75_76 h76_78
private theorem h72_78 : Mixed 10937 10957 := mixed_join (b:=10940) h72_75 h75_78
private theorem h78_79 : Mixed 10957 10958 := r10957
private theorem h79_80 : Mixed 10958 10973 := g10957
private theorem h80_81 : Mixed 10973 10974 := r10973
private theorem h79_81 : Mixed 10958 10974 := mixed_join (b:=10973) h79_80 h80_81
private theorem h78_81 : Mixed 10957 10974 := mixed_join (b:=10958) h78_79 h79_81
private theorem h81_82 : Mixed 10974 10979 := g10973
private theorem h82_83 : Mixed 10979 10980 := r10979
private theorem h83_84 : Mixed 10980 10987 := g10979
private theorem h82_84 : Mixed 10979 10987 := mixed_join (b:=10980) h82_83 h83_84
private theorem h81_84 : Mixed 10974 10987 := mixed_join (b:=10979) h81_82 h82_84
private theorem h78_84 : Mixed 10957 10987 := mixed_join (b:=10974) h78_81 h81_84
private theorem h72_84 : Mixed 10937 10987 := mixed_join (b:=10957) h72_78 h78_84
private theorem h84_85 : Mixed 10987 10988 := r10987
private theorem h85_86 : Mixed 10988 10993 := g10987
private theorem h86_87 : Mixed 10993 10994 := r10993
private theorem h85_87 : Mixed 10988 10994 := mixed_join (b:=10993) h85_86 h86_87
private theorem h84_87 : Mixed 10987 10994 := mixed_join (b:=10988) h84_85 h85_87
private theorem h87_88 : Mixed 10994 11003 := g10993
private theorem h88_89 : Mixed 11003 11004 := r11003
private theorem h89_90 : Mixed 11004 11027 := g11003
private theorem h88_90 : Mixed 11003 11027 := mixed_join (b:=11004) h88_89 h89_90
private theorem h87_90 : Mixed 10994 11027 := mixed_join (b:=11003) h87_88 h88_90
private theorem h84_90 : Mixed 10987 11027 := mixed_join (b:=10994) h84_87 h87_90
private theorem h90_91 : Mixed 11027 11028 := r11027
private theorem h91_92 : Mixed 11028 11047 := g11027
private theorem h92_93 : Mixed 11047 11048 := r11047
private theorem h91_93 : Mixed 11028 11048 := mixed_join (b:=11047) h91_92 h92_93
private theorem h90_93 : Mixed 11027 11048 := mixed_join (b:=11028) h90_91 h91_93
private theorem h93_94 : Mixed 11048 11057 := g11047
private theorem h94_95 : Mixed 11057 11058 := r11057
private theorem h95_96 : Mixed 11058 11059 := g11057
private theorem h94_96 : Mixed 11057 11059 := mixed_join (b:=11058) h94_95 h95_96
private theorem h93_96 : Mixed 11048 11059 := mixed_join (b:=11057) h93_94 h94_96
private theorem h90_96 : Mixed 11027 11059 := mixed_join (b:=11048) h90_93 h93_96
private theorem h84_96 : Mixed 10987 11059 := mixed_join (b:=11027) h84_90 h90_96
private theorem h72_96 : Mixed 10937 11059 := mixed_join (b:=10987) h72_84 h84_96
private theorem h48_96 : Mixed 10831 11059 := mixed_join (b:=10937) h48_72 h72_96
private theorem h0_96 : Mixed 10601 11059 := mixed_join (b:=10831) h0_48 h48_96
public theorem rows : Mixed 10601 11059 := h0_96
end ButheNumeric.Rect.RectGroup028
