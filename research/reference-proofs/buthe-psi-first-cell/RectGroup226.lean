module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup226
private theorem s113341x0_1 : Sum (candidate 113341) 1 123 (-133) := checked (by decide +kernel)
private theorem p113341x0_1 : Sum (page 113341) 0 32 8047 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113341x1_2 : Sum (page 113341) 32 32 (-6506) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113341x2_3 : Sum (page 113341) 64 6 1914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113341x1_3 : Sum (page 113341) 32 38 (-4592) := join (a:=32) (n:=32) (m:=6) (z:=(-6506)) (w:=1914) p113341x1_2 p113341x2_3
private theorem p113341x0_3 : Sum (page 113341) 0 70 3455 := join (a:=0) (n:=32) (m:=38) (z:=8047) (w:=(-4592)) p113341x0_1 p113341x1_3
private theorem r113341 : Mixed 113341 113342 := rect_one (certify (K:=123) (blocks:=70) (s:=(-133)) (t:=3455) (by decide +kernel) s113341x0_1 p113341x0_3 (by decide +kernel))
private theorem g113341 : Mixed 113342 113357 := from_sparse (skip_interval (n:=15) (w:=0x101202838200e02018101a02029000602) (by decide +kernel))
private theorem s113357x0_1 : Sum (candidate 113357) 1 123 (-173) := checked (by decide +kernel)
private theorem p113357x0_1 : Sum (page 113357) 0 32 8082 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113357x1_2 : Sum (page 113357) 32 32 (-6509) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113357x2_3 : Sum (page 113357) 64 6 1922 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113357x1_3 : Sum (page 113357) 32 38 (-4587) := join (a:=32) (n:=32) (m:=6) (z:=(-6509)) (w:=1922) p113357x1_2 p113357x2_3
private theorem p113357x0_3 : Sum (page 113357) 0 70 3495 := join (a:=0) (n:=32) (m:=38) (z:=8082) (w:=(-4587)) p113357x0_1 p113357x1_3
private theorem r113357 : Mixed 113357 113358 := rect_one (certify (K:=123) (blocks:=70) (s:=(-173)) (t:=3495) (by decide +kernel) s113357x0_1 p113357x0_3 (by decide +kernel))
private theorem g113357 : Mixed 113358 113359 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s113359x0_1 : Sum (candidate 113359) 1 123 (-173) := checked (by decide +kernel)
private theorem p113359x0_1 : Sum (page 113359) 0 32 8081 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113359x1_2 : Sum (page 113359) 32 32 (-6501) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113359x2_3 : Sum (page 113359) 64 6 1915 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113359x1_3 : Sum (page 113359) 32 38 (-4586) := join (a:=32) (n:=32) (m:=6) (z:=(-6501)) (w:=1915) p113359x1_2 p113359x2_3
private theorem p113359x0_3 : Sum (page 113359) 0 70 3495 := join (a:=0) (n:=32) (m:=38) (z:=8081) (w:=(-4586)) p113359x0_1 p113359x1_3
private theorem r113359 : Mixed 113359 113360 := rect_one (certify (K:=123) (blocks:=70) (s:=(-173)) (t:=3495) (by decide +kernel) s113359x0_1 p113359x0_3 (by decide +kernel))
private theorem g113359 : Mixed 113360 113363 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s113363x0_1 : Sum (candidate 113363) 1 123 (-153) := checked (by decide +kernel)
private theorem p113363x0_1 : Sum (page 113363) 0 32 8056 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113363x1_2 : Sum (page 113363) 32 32 (-6500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113363x2_3 : Sum (page 113363) 64 6 1919 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113363x1_3 : Sum (page 113363) 32 38 (-4581) := join (a:=32) (n:=32) (m:=6) (z:=(-6500)) (w:=1919) p113363x1_2 p113363x2_3
private theorem p113363x0_3 : Sum (page 113363) 0 70 3475 := join (a:=0) (n:=32) (m:=38) (z:=8056) (w:=(-4581)) p113363x0_1 p113363x1_3
private theorem r113363 : Mixed 113363 113364 := rect_one (certify (K:=123) (blocks:=70) (s:=(-153)) (t:=3475) (by decide +kernel) s113363x0_1 p113363x0_3 (by decide +kernel))
private theorem g113363 : Mixed 113364 113371 := from_sparse (skip_interval (n:=7) (w:=0x89208018080a04) (by decide +kernel))
private theorem s113371x0_1 : Sum (candidate 113371) 1 123 (-146) := checked (by decide +kernel)
private theorem p113371x0_1 : Sum (page 113371) 0 32 8060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113371x1_2 : Sum (page 113371) 32 32 (-6509) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113371x2_3 : Sum (page 113371) 64 6 1917 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113371x1_3 : Sum (page 113371) 32 38 (-4592) := join (a:=32) (n:=32) (m:=6) (z:=(-6509)) (w:=1917) p113371x1_2 p113371x2_3
private theorem p113371x0_3 : Sum (page 113371) 0 70 3468 := join (a:=0) (n:=32) (m:=38) (z:=8060) (w:=(-4592)) p113371x0_1 p113371x1_3
private theorem r113371 : Mixed 113371 113372 := rect_one (certify (K:=123) (blocks:=70) (s:=(-146)) (t:=3468) (by decide +kernel) s113371x0_1 p113371x0_3 (by decide +kernel))
private theorem g113371 : Mixed 113372 113381 := from_sparse (skip_interval (n:=9) (w:=0x401808f2203e8083604) (by decide +kernel))
private theorem s113381x0_1 : Sum (candidate 113381) 1 123 (-128) := checked (by decide +kernel)
private theorem p113381x0_1 : Sum (page 113381) 0 32 8053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113381x1_2 : Sum (page 113381) 32 32 (-6517) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113381x2_3 : Sum (page 113381) 64 6 1914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113381x1_3 : Sum (page 113381) 32 38 (-4603) := join (a:=32) (n:=32) (m:=6) (z:=(-6517)) (w:=1914) p113381x1_2 p113381x2_3
private theorem p113381x0_3 : Sum (page 113381) 0 70 3450 := join (a:=0) (n:=32) (m:=38) (z:=8053) (w:=(-4603)) p113381x0_1 p113381x1_3
private theorem r113381 : Mixed 113381 113382 := rect_one (certify (K:=123) (blocks:=70) (s:=(-128)) (t:=3450) (by decide +kernel) s113381x0_1 p113381x0_3 (by decide +kernel))
private theorem g113381 : Mixed 113382 113383 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s113383x0_1 : Sum (candidate 113383) 1 123 (-133) := checked (by decide +kernel)
private theorem p113383x0_1 : Sum (page 113383) 0 32 8066 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113383x1_2 : Sum (page 113383) 32 32 (-6529) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113383x2_3 : Sum (page 113383) 64 6 1918 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113383x1_3 : Sum (page 113383) 32 38 (-4611) := join (a:=32) (n:=32) (m:=6) (z:=(-6529)) (w:=1918) p113383x1_2 p113383x2_3
private theorem p113383x0_3 : Sum (page 113383) 0 70 3455 := join (a:=0) (n:=32) (m:=38) (z:=8066) (w:=(-4611)) p113383x0_1 p113383x1_3
private theorem r113383 : Mixed 113383 113384 := rect_one (certify (K:=123) (blocks:=70) (s:=(-133)) (t:=3455) (by decide +kernel) s113383x0_1 p113383x0_3 (by decide +kernel))
private theorem g113383 : Mixed 113384 113417 := from_sparse (skip_interval (n:=33) (w:=0x8018082e04098081300038080a04018092e08058080604028080e10048092a04238080608) (by decide +kernel))
private theorem s113417x0_1 : Sum (candidate 113417) 1 123 (-127) := checked (by decide +kernel)
private theorem p113417x0_1 : Sum (page 113417) 0 32 8079 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113417x1_2 : Sum (page 113417) 32 32 (-6545) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113417x2_3 : Sum (page 113417) 64 6 1915 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113417x1_3 : Sum (page 113417) 32 38 (-4630) := join (a:=32) (n:=32) (m:=6) (z:=(-6545)) (w:=1915) p113417x1_2 p113417x2_3
private theorem p113417x0_3 : Sum (page 113417) 0 70 3449 := join (a:=0) (n:=32) (m:=38) (z:=8079) (w:=(-4630)) p113417x0_1 p113417x1_3
private theorem r113417 : Mixed 113417 113418 := rect_one (certify (K:=123) (blocks:=70) (s:=(-127)) (t:=3449) (by decide +kernel) s113417x0_1 p113417x0_3 (by decide +kernel))
private theorem g113417 : Mixed 113418 113437 := from_sparse (skip_interval (n:=19) (w:=0x100a020182086020f81036020c840ca02018103a02) (by decide +kernel))
private theorem s113437x0_1 : Sum (candidate 113437) 1 122 (-160) := checked (by decide +kernel)
private theorem p113437x0_1 : Sum (page 113437) 0 32 8140 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113437x1_2 : Sum (page 113437) 32 32 (-6594) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113437x2_3 : Sum (page 113437) 64 6 1909 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113437x1_3 : Sum (page 113437) 32 38 (-4685) := join (a:=32) (n:=32) (m:=6) (z:=(-6594)) (w:=1909) p113437x1_2 p113437x2_3
private theorem p113437x0_3 : Sum (page 113437) 0 70 3455 := join (a:=0) (n:=32) (m:=38) (z:=8140) (w:=(-4685)) p113437x0_1 p113437x1_3
private theorem r113437 : Mixed 113437 113438 := rect_one (certify (K:=122) (blocks:=70) (s:=(-160)) (t:=3455) (by decide +kernel) s113437x0_1 p113437x0_3 (by decide +kernel))
private theorem g113437 : Mixed 113438 113453 := from_sparse (skip_interval (n:=15) (w:=0x100602038205202048101602088800602) (by decide +kernel))
private theorem s113453x0_1 : Sum (candidate 113453) 1 122 (-132) := checked (by decide +kernel)
private theorem p113453x0_1 : Sum (page 113453) 0 32 8121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113453x1_2 : Sum (page 113453) 32 32 (-6595) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113453x2_3 : Sum (page 113453) 64 6 1901 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113453x1_3 : Sum (page 113453) 32 38 (-4694) := join (a:=32) (n:=32) (m:=6) (z:=(-6595)) (w:=1901) p113453x1_2 p113453x2_3
private theorem p113453x0_3 : Sum (page 113453) 0 70 3427 := join (a:=0) (n:=32) (m:=38) (z:=8121) (w:=(-4694)) p113453x0_1 p113453x1_3
private theorem r113453 : Mixed 113453 113454 := rect_one (certify (K:=122) (blocks:=70) (s:=(-132)) (t:=3427) (by decide +kernel) s113453x0_1 p113453x0_3 (by decide +kernel))
private theorem g113453 : Mixed 113454 113467 := from_sparse (skip_interval (n:=13) (w:=0x2028201202298102e02018400a02) (by decide +kernel))
private theorem s113467x0_1 : Sum (candidate 113467) 1 122 (-132) := checked (by decide +kernel)
private theorem p113467x0_1 : Sum (page 113467) 0 32 8124 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113467x1_2 : Sum (page 113467) 32 32 (-6593) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113467x2_3 : Sum (page 113467) 64 6 1896 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113467x1_3 : Sum (page 113467) 32 38 (-4697) := join (a:=32) (n:=32) (m:=6) (z:=(-6593)) (w:=1896) p113467x1_2 p113467x2_3
private theorem p113467x0_3 : Sum (page 113467) 0 70 3427 := join (a:=0) (n:=32) (m:=38) (z:=8124) (w:=(-4697)) p113467x0_1 p113467x1_3
private theorem r113467 : Mixed 113467 113468 := rect_one (certify (K:=122) (blocks:=70) (s:=(-132)) (t:=3427) (by decide +kernel) s113467x0_1 p113467x0_3 (by decide +kernel))
private theorem g113467 : Mixed 113468 113489 := from_sparse (skip_interval (n:=21) (w:=0x10018080a048d809e608128080e04018086a40748080604) (by decide +kernel))
private theorem s113489x0_1 : Sum (candidate 113489) 1 122 (-131) := checked (by decide +kernel)
private theorem p113489x0_1 : Sum (page 113489) 0 32 8119 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113489x1_2 : Sum (page 113489) 32 32 (-6597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113489x2_3 : Sum (page 113489) 64 6 1904 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113489x1_3 : Sum (page 113489) 32 38 (-4693) := join (a:=32) (n:=32) (m:=6) (z:=(-6597)) (w:=1904) p113489x1_2 p113489x2_3
private theorem p113489x0_3 : Sum (page 113489) 0 70 3426 := join (a:=0) (n:=32) (m:=38) (z:=8119) (w:=(-4693)) p113489x0_1 p113489x1_3
private theorem r113489 : Mixed 113489 113490 := rect_one (certify (K:=122) (blocks:=70) (s:=(-131)) (t:=3426) (by decide +kernel) s113489x0_1 p113489x0_3 (by decide +kernel))
private theorem g113489 : Mixed 113490 113497 := from_sparse (skip_interval (n:=7) (w:=0x200a02018100e02) (by decide +kernel))
private theorem s113497x0_1 : Sum (candidate 113497) 1 122 (-112) := checked (by decide +kernel)
private theorem p113497x0_1 : Sum (page 113497) 0 32 8124 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113497x1_2 : Sum (page 113497) 32 32 (-6620) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113497x2_3 : Sum (page 113497) 64 6 1903 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113497x1_3 : Sum (page 113497) 32 38 (-4717) := join (a:=32) (n:=32) (m:=6) (z:=(-6620)) (w:=1903) p113497x1_2 p113497x2_3
private theorem p113497x0_3 : Sum (page 113497) 0 70 3407 := join (a:=0) (n:=32) (m:=38) (z:=8124) (w:=(-4717)) p113497x0_1 p113497x1_3
private theorem r113497 : Mixed 113497 113498 := rect_one (certify (K:=122) (blocks:=70) (s:=(-112)) (t:=3407) (by decide +kernel) s113497x0_1 p113497x0_3 (by decide +kernel))
private theorem g113497 : Mixed 113498 113501 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s113501x0_1 : Sum (candidate 113501) 1 122 (-135) := checked (by decide +kernel)
private theorem p113501x0_1 : Sum (page 113501) 0 32 8145 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113501x1_2 : Sum (page 113501) 32 32 (-6610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113501x2_3 : Sum (page 113501) 64 6 1895 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113501x1_3 : Sum (page 113501) 32 38 (-4715) := join (a:=32) (n:=32) (m:=6) (z:=(-6610)) (w:=1895) p113501x1_2 p113501x2_3
private theorem p113501x0_3 : Sum (page 113501) 0 70 3430 := join (a:=0) (n:=32) (m:=38) (z:=8145) (w:=(-4715)) p113501x0_1 p113501x1_3
private theorem r113501 : Mixed 113501 113502 := rect_one (certify (K:=122) (blocks:=70) (s:=(-135)) (t:=3430) (by decide +kernel) s113501x0_1 p113501x0_3 (by decide +kernel))
private theorem g113501 : Mixed 113502 113513 := from_sparse (skip_interval (n:=11) (w:=0x20060205811be02018801a02) (by decide +kernel))
private theorem s113513x0_1 : Sum (candidate 113513) 1 122 (-126) := checked (by decide +kernel)
private theorem p113513x0_1 : Sum (page 113513) 0 32 8160 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113513x1_2 : Sum (page 113513) 32 32 (-6627) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113513x2_3 : Sum (page 113513) 64 6 1888 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113513x1_3 : Sum (page 113513) 32 38 (-4739) := join (a:=32) (n:=32) (m:=6) (z:=(-6627)) (w:=1888) p113513x1_2 p113513x2_3
private theorem p113513x0_3 : Sum (page 113513) 0 70 3421 := join (a:=0) (n:=32) (m:=38) (z:=8160) (w:=(-4739)) p113513x0_1 p113513x1_3
private theorem r113513 : Mixed 113513 113514 := rect_one (certify (K:=122) (blocks:=70) (s:=(-126)) (t:=3421) (by decide +kernel) s113513x0_1 p113513x0_3 (by decide +kernel))
private theorem g113513 : Mixed 113514 113537 := from_sparse (skip_interval (n:=23) (w:=0x2003602a5810160201820d6020c81006021e8400e02048100a02) (by decide +kernel))
private theorem s113537x0_1 : Sum (candidate 113537) 1 122 (-77) := checked (by decide +kernel)
private theorem p113537x0_1 : Sum (page 113537) 0 32 8144 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113537x1_2 : Sum (page 113537) 32 32 (-6646) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113537x2_3 : Sum (page 113537) 64 6 1874 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113537x1_3 : Sum (page 113537) 32 38 (-4772) := join (a:=32) (n:=32) (m:=6) (z:=(-6646)) (w:=1874) p113537x1_2 p113537x2_3
private theorem p113537x0_3 : Sum (page 113537) 0 70 3372 := join (a:=0) (n:=32) (m:=38) (z:=8144) (w:=(-4772)) p113537x0_1 p113537x1_3
private theorem r113537 : Mixed 113537 113538 := rect_one (certify (K:=122) (blocks:=70) (s:=(-77)) (t:=3372) (by decide +kernel) s113537x0_1 p113537x0_3 (by decide +kernel))
private theorem g113537 : Mixed 113538 113539 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s113539x0_1 : Sum (candidate 113539) 1 122 (-76) := checked (by decide +kernel)
private theorem p113539x0_1 : Sum (page 113539) 0 32 8133 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113539x1_2 : Sum (page 113539) 32 32 (-6636) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113539x2_3 : Sum (page 113539) 64 6 1874 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113539x1_3 : Sum (page 113539) 32 38 (-4762) := join (a:=32) (n:=32) (m:=6) (z:=(-6636)) (w:=1874) p113539x1_2 p113539x2_3
private theorem p113539x0_3 : Sum (page 113539) 0 70 3371 := join (a:=0) (n:=32) (m:=38) (z:=8133) (w:=(-4762)) p113539x0_1 p113539x1_3
private theorem r113539 : Mixed 113539 113540 := rect_one (certify (K:=122) (blocks:=70) (s:=(-76)) (t:=3371) (by decide +kernel) s113539x0_1 p113539x0_3 (by decide +kernel))
private theorem g113539 : Mixed 113540 113557 := from_sparse (skip_interval (n:=17) (w:=0x40280812100b80a1e04018080a08088080604) (by decide +kernel))
private theorem s113557x0_1 : Sum (candidate 113557) 1 122 (-102) := checked (by decide +kernel)
private theorem p113557x0_1 : Sum (page 113557) 0 32 8148 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113557x1_2 : Sum (page 113557) 32 32 (-6632) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113557x2_3 : Sum (page 113557) 64 6 1881 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113557x1_3 : Sum (page 113557) 32 38 (-4751) := join (a:=32) (n:=32) (m:=6) (z:=(-6632)) (w:=1881) p113557x1_2 p113557x2_3
private theorem p113557x0_3 : Sum (page 113557) 0 70 3397 := join (a:=0) (n:=32) (m:=38) (z:=8148) (w:=(-4751)) p113557x0_1 p113557x1_3
private theorem r113557 : Mixed 113557 113558 := rect_one (certify (K:=122) (blocks:=70) (s:=(-102)) (t:=3397) (by decide +kernel) s113557x0_1 p113557x0_3 (by decide +kernel))
private theorem g113557 : Mixed 113558 113567 := from_sparse (skip_interval (n:=9) (w:=0x2018102602038200602) (by decide +kernel))
private theorem s113567x0_1 : Sum (candidate 113567) 1 122 (-112) := checked (by decide +kernel)
private theorem p113567x0_1 : Sum (page 113567) 0 32 8111 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113567x1_2 : Sum (page 113567) 32 32 (-6585) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113567x2_3 : Sum (page 113567) 64 6 1881 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113567x1_3 : Sum (page 113567) 32 38 (-4704) := join (a:=32) (n:=32) (m:=6) (z:=(-6585)) (w:=1881) p113567x1_2 p113567x2_3
private theorem p113567x0_3 : Sum (page 113567) 0 70 3407 := join (a:=0) (n:=32) (m:=38) (z:=8111) (w:=(-4704)) p113567x0_1 p113567x1_3
private theorem r113567 : Mixed 113567 113568 := rect_one (certify (K:=122) (blocks:=70) (s:=(-112)) (t:=3407) (by decide +kernel) s113567x0_1 p113567x0_3 (by decide +kernel))
private theorem g113567 : Mixed 113568 113569 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s113569x0_1 : Sum (candidate 113569) 1 122 (-125) := checked (by decide +kernel)
private theorem p113569x0_1 : Sum (page 113569) 0 32 8116 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113569x1_2 : Sum (page 113569) 32 32 (-6574) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113569x2_3 : Sum (page 113569) 64 6 1878 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113569x1_3 : Sum (page 113569) 32 38 (-4696) := join (a:=32) (n:=32) (m:=6) (z:=(-6574)) (w:=1878) p113569x1_2 p113569x2_3
private theorem p113569x0_3 : Sum (page 113569) 0 70 3420 := join (a:=0) (n:=32) (m:=38) (z:=8116) (w:=(-4696)) p113569x0_1 p113569x1_3
private theorem r113569 : Mixed 113569 113570 := rect_one (certify (K:=122) (blocks:=70) (s:=(-125)) (t:=3420) (by decide +kernel) s113569x0_1 p113569x0_3 (by decide +kernel))
private theorem g113569 : Mixed 113570 113591 := from_sparse (skip_interval (n:=21) (w:=0x20d810c202028400602068106a02018203202448101202) (by decide +kernel))
private theorem s113591x0_1 : Sum (candidate 113591) 1 122 (-114) := checked (by decide +kernel)
private theorem p113591x0_1 : Sum (page 113591) 0 32 8113 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113591x1_2 : Sum (page 113591) 32 32 (-6592) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113591x2_3 : Sum (page 113591) 64 6 1888 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113591x1_3 : Sum (page 113591) 32 38 (-4704) := join (a:=32) (n:=32) (m:=6) (z:=(-6592)) (w:=1888) p113591x1_2 p113591x2_3
private theorem p113591x0_3 : Sum (page 113591) 0 70 3409 := join (a:=0) (n:=32) (m:=38) (z:=8113) (w:=(-4704)) p113591x0_1 p113591x1_3
private theorem r113591 : Mixed 113591 113592 := rect_one (certify (K:=122) (blocks:=70) (s:=(-114)) (t:=3409) (by decide +kernel) s113591x0_1 p113591x0_3 (by decide +kernel))
private theorem g113591 : Mixed 113592 113621 := from_sparse (skip_interval (n:=29) (w:=0x4018080e1002808060408808ce08048080a04038080640178081604018083a08) (by decide +kernel))
private theorem s113621x0_1 : Sum (candidate 113621) 1 122 (-53) := checked (by decide +kernel)
private theorem p113621x0_1 : Sum (page 113621) 0 32 8072 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113621x1_2 : Sum (page 113621) 32 32 (-6624) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113621x2_3 : Sum (page 113621) 64 6 1900 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113621x1_3 : Sum (page 113621) 32 38 (-4724) := join (a:=32) (n:=32) (m:=6) (z:=(-6624)) (w:=1900) p113621x1_2 p113621x2_3
private theorem p113621x0_3 : Sum (page 113621) 0 70 3348 := join (a:=0) (n:=32) (m:=38) (z:=8072) (w:=(-4724)) p113621x0_1 p113621x1_3
private theorem r113621 : Mixed 113621 113622 := rect_one (certify (K:=122) (blocks:=70) (s:=(-53)) (t:=3348) (by decide +kernel) s113621x0_1 p113621x0_3 (by decide +kernel))
private theorem g113621 : Mixed 113622 113623 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s113623x0_1 : Sum (candidate 113623) 1 122 (-62) := checked (by decide +kernel)
private theorem p113623x0_1 : Sum (page 113623) 0 32 8074 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113623x1_2 : Sum (page 113623) 32 32 (-6612) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113623x2_3 : Sum (page 113623) 64 6 1895 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113623x1_3 : Sum (page 113623) 32 38 (-4717) := join (a:=32) (n:=32) (m:=6) (z:=(-6612)) (w:=1895) p113623x1_2 p113623x2_3
private theorem p113623x0_3 : Sum (page 113623) 0 70 3357 := join (a:=0) (n:=32) (m:=38) (z:=8074) (w:=(-4717)) p113623x0_1 p113623x1_3
private theorem r113623 : Mixed 113623 113624 := rect_one (certify (K:=122) (blocks:=70) (s:=(-62)) (t:=3357) (by decide +kernel) s113623x0_1 p113623x0_3 (by decide +kernel))
private theorem g113623 : Mixed 113624 113647 := from_sparse (skip_interval (n:=23) (w:=0x80a04288081608098080604028081a20018098e04298081208) (by decide +kernel))
private theorem s113647x0_1 : Sum (candidate 113647) 1 122 (-71) := checked (by decide +kernel)
private theorem p113647x0_1 : Sum (page 113647) 0 32 8085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113647x1_2 : Sum (page 113647) 32 32 (-6601) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113647x2_3 : Sum (page 113647) 64 6 1882 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113647x1_3 : Sum (page 113647) 32 38 (-4719) := join (a:=32) (n:=32) (m:=6) (z:=(-6601)) (w:=1882) p113647x1_2 p113647x2_3
private theorem p113647x0_3 : Sum (page 113647) 0 70 3366 := join (a:=0) (n:=32) (m:=38) (z:=8085) (w:=(-4719)) p113647x0_1 p113647x1_3
private theorem r113647 : Mixed 113647 113648 := rect_one (certify (K:=122) (blocks:=70) (s:=(-71)) (t:=3366) (by decide +kernel) s113647x0_1 p113647x0_3 (by decide +kernel))
private theorem g113647 : Mixed 113648 113657 := from_sparse (skip_interval (n:=9) (w:=0x801808b2040e8080610) (by decide +kernel))
private theorem s113657x0_1 : Sum (candidate 113657) 1 122 (-102) := checked (by decide +kernel)
private theorem p113657x0_1 : Sum (page 113657) 0 32 8088 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113657x1_2 : Sum (page 113657) 32 32 (-6579) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113657x2_3 : Sum (page 113657) 64 6 1888 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113657x1_3 : Sum (page 113657) 32 38 (-4691) := join (a:=32) (n:=32) (m:=6) (z:=(-6579)) (w:=1888) p113657x1_2 p113657x2_3
private theorem p113657x0_3 : Sum (page 113657) 0 70 3397 := join (a:=0) (n:=32) (m:=38) (z:=8088) (w:=(-4691)) p113657x0_1 p113657x1_3
private theorem r113657 : Mixed 113657 113658 := rect_one (certify (K:=122) (blocks:=70) (s:=(-102)) (t:=3397) (by decide +kernel) s113657x0_1 p113657x0_3 (by decide +kernel))
private theorem g113657 : Mixed 113658 113683 := from_sparse (skip_interval (n:=25) (w:=0x2278401202098103202018208e02628100602029bc1602048100e02) (by decide +kernel))
private theorem s113683x0_1 : Sum (candidate 113683) 1 122 (-128) := checked (by decide +kernel)
private theorem p113683x0_1 : Sum (page 113683) 0 32 8059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113683x1_2 : Sum (page 113683) 32 32 (-6546) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113683x2_3 : Sum (page 113683) 64 6 1910 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113683x1_3 : Sum (page 113683) 32 38 (-4636) := join (a:=32) (n:=32) (m:=6) (z:=(-6546)) (w:=1910) p113683x1_2 p113683x2_3
private theorem p113683x0_3 : Sum (page 113683) 0 70 3423 := join (a:=0) (n:=32) (m:=38) (z:=8059) (w:=(-4636)) p113683x0_1 p113683x1_3
private theorem r113683 : Mixed 113683 113684 := rect_one (certify (K:=122) (blocks:=70) (s:=(-128)) (t:=3423) (by decide +kernel) s113683x0_1 p113683x0_3 (by decide +kernel))
private theorem g113683 : Mixed 113684 113717 := from_sparse (skip_interval (n:=33) (w:=0x4048082210068080604058080a08018080e04218083620028085204018082e08038080604) (by decide +kernel))
private theorem s113717x0_1 : Sum (candidate 113717) 1 122 (-157) := checked (by decide +kernel)
private theorem p113717x0_1 : Sum (page 113717) 0 32 8051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113717x1_2 : Sum (page 113717) 32 32 (-6497) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113717x2_3 : Sum (page 113717) 64 6 1898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113717x1_3 : Sum (page 113717) 32 38 (-4599) := join (a:=32) (n:=32) (m:=6) (z:=(-6497)) (w:=1898) p113717x1_2 p113717x2_3
private theorem p113717x0_3 : Sum (page 113717) 0 70 3452 := join (a:=0) (n:=32) (m:=38) (z:=8051) (w:=(-4599)) p113717x0_1 p113717x1_3
private theorem r113717 : Mixed 113717 113718 := rect_one (certify (K:=122) (blocks:=70) (s:=(-157)) (t:=3452) (by decide +kernel) s113717x0_1 p113717x0_3 (by decide +kernel))
private theorem g113717 : Mixed 113718 113719 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s113719x0_1 : Sum (candidate 113719) 1 122 (-153) := checked (by decide +kernel)
private theorem p113719x0_1 : Sum (page 113719) 0 32 8052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113719x1_2 : Sum (page 113719) 32 32 (-6500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113719x2_3 : Sum (page 113719) 64 6 1896 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113719x1_3 : Sum (page 113719) 32 38 (-4604) := join (a:=32) (n:=32) (m:=6) (z:=(-6500)) (w:=1896) p113719x1_2 p113719x2_3
private theorem p113719x0_3 : Sum (page 113719) 0 70 3448 := join (a:=0) (n:=32) (m:=38) (z:=8052) (w:=(-4604)) p113719x0_1 p113719x1_3
private theorem r113719 : Mixed 113719 113720 := rect_one (certify (K:=122) (blocks:=70) (s:=(-153)) (t:=3448) (by decide +kernel) s113719x0_1 p113719x0_3 (by decide +kernel))
private theorem g113719 : Mixed 113720 113723 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s113723x0_1 : Sum (candidate 113723) 1 122 (-167) := checked (by decide +kernel)
private theorem p113723x0_1 : Sum (page 113723) 0 32 8061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113723x1_2 : Sum (page 113723) 32 32 (-6499) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113723x2_3 : Sum (page 113723) 64 6 1900 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113723x1_3 : Sum (page 113723) 32 38 (-4599) := join (a:=32) (n:=32) (m:=6) (z:=(-6499)) (w:=1900) p113723x1_2 p113723x2_3
private theorem p113723x0_3 : Sum (page 113723) 0 70 3462 := join (a:=0) (n:=32) (m:=38) (z:=8061) (w:=(-4599)) p113723x0_1 p113723x1_3
private theorem r113723 : Mixed 113723 113724 := rect_one (certify (K:=122) (blocks:=70) (s:=(-167)) (t:=3462) (by decide +kernel) s113723x0_1 p113723x0_3 (by decide +kernel))
private theorem g113723 : Mixed 113724 113731 := from_sparse (skip_interval (n:=7) (w:=0x86240018083204) (by decide +kernel))
private theorem s113731x0_1 : Sum (candidate 113731) 1 122 (-182) := checked (by decide +kernel)
private theorem p113731x0_1 : Sum (page 113731) 0 32 8051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113731x1_2 : Sum (page 113731) 32 32 (-6478) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113731x2_3 : Sum (page 113731) 64 6 1904 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113731x1_3 : Sum (page 113731) 32 38 (-4574) := join (a:=32) (n:=32) (m:=6) (z:=(-6478)) (w:=1904) p113731x1_2 p113731x2_3
private theorem p113731x0_3 : Sum (page 113731) 0 70 3477 := join (a:=0) (n:=32) (m:=38) (z:=8051) (w:=(-4574)) p113731x0_1 p113731x1_3
private theorem r113731 : Mixed 113731 113732 := rect_one (certify (K:=122) (blocks:=70) (s:=(-182)) (t:=3477) (by decide +kernel) s113731x0_1 p113731x0_3 (by decide +kernel))
private theorem g113731 : Mixed 113732 113749 := from_sparse (skip_interval (n:=17) (w:=0x408808061003808d604018095208028081204) (by decide +kernel))
private theorem s113749x0_1 : Sum (candidate 113749) 1 122 (-197) := checked (by decide +kernel)
private theorem p113749x0_1 : Sum (page 113749) 0 32 8051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113749x1_2 : Sum (page 113749) 32 32 (-6461) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113749x2_3 : Sum (page 113749) 64 6 1902 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113749x1_3 : Sum (page 113749) 32 38 (-4559) := join (a:=32) (n:=32) (m:=6) (z:=(-6461)) (w:=1902) p113749x1_2 p113749x2_3
private theorem p113749x0_3 : Sum (page 113749) 0 70 3492 := join (a:=0) (n:=32) (m:=38) (z:=8051) (w:=(-4559)) p113749x0_1 p113749x1_3
private theorem r113749 : Mixed 113749 113750 := rect_one (certify (K:=122) (blocks:=70) (s:=(-197)) (t:=3492) (by decide +kernel) s113749x0_1 p113749x0_3 (by decide +kernel))
private theorem g113749 : Mixed 113750 113759 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02098203602) (by decide +kernel))
private theorem s113759x0_1 : Sum (candidate 113759) 1 122 (-201) := checked (by decide +kernel)
private theorem p113759x0_1 : Sum (page 113759) 0 32 8039 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113759x1_2 : Sum (page 113759) 32 32 (-6436) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113759x2_3 : Sum (page 113759) 64 6 1893 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113759x1_3 : Sum (page 113759) 32 38 (-4543) := join (a:=32) (n:=32) (m:=6) (z:=(-6436)) (w:=1893) p113759x1_2 p113759x2_3
private theorem p113759x0_3 : Sum (page 113759) 0 70 3496 := join (a:=0) (n:=32) (m:=38) (z:=8039) (w:=(-4543)) p113759x0_1 p113759x1_3
private theorem r113759 : Mixed 113759 113760 := rect_one (certify (K:=122) (blocks:=70) (s:=(-201)) (t:=3496) (by decide +kernel) s113759x0_1 p113759x0_3 (by decide +kernel))
private theorem g113759 : Mixed 113760 113761 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s113761x0_1 : Sum (candidate 113761) 1 122 (-227) := checked (by decide +kernel)
private theorem p113761x0_1 : Sum (page 113761) 0 32 8049 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113761x1_2 : Sum (page 113761) 32 32 (-6426) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113761x2_3 : Sum (page 113761) 64 6 1899 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113761x1_3 : Sum (page 113761) 32 38 (-4527) := join (a:=32) (n:=32) (m:=6) (z:=(-6426)) (w:=1899) p113761x1_2 p113761x2_3
private theorem p113761x0_3 : Sum (page 113761) 0 70 3522 := join (a:=0) (n:=32) (m:=38) (z:=8049) (w:=(-4527)) p113761x0_1 p113761x1_3
private theorem r113761 : Mixed 113761 113762 := rect_one (certify (K:=122) (blocks:=70) (s:=(-227)) (t:=3522) (by decide +kernel) s113761x0_1 p113761x0_3 (by decide +kernel))
private theorem g113761 : Mixed 113762 113777 := from_sparse (skip_interval (n:=15) (w:=0x400602058100e02048203a02028100602) (by decide +kernel))
private theorem s113777x0_1 : Sum (candidate 113777) 1 122 (-293) := checked (by decide +kernel)
private theorem p113777x0_1 : Sum (page 113777) 0 32 8087 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113777x1_2 : Sum (page 113777) 32 32 (-6382) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113777x2_3 : Sum (page 113777) 64 6 1883 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113777x1_3 : Sum (page 113777) 32 38 (-4499) := join (a:=32) (n:=32) (m:=6) (z:=(-6382)) (w:=1883) p113777x1_2 p113777x2_3
private theorem p113777x0_3 : Sum (page 113777) 0 70 3588 := join (a:=0) (n:=32) (m:=38) (z:=8087) (w:=(-4499)) p113777x0_1 p113777x1_3
private theorem r113777 : Mixed 113777 113778 := rect_one (certify (K:=122) (blocks:=70) (s:=(-293)) (t:=3588) (by decide +kernel) s113777x0_1 p113777x0_3 (by decide +kernel))
private theorem g113777 : Mixed 113778 113779 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s113779x0_1 : Sum (candidate 113779) 1 122 (-289) := checked (by decide +kernel)
private theorem p113779x0_1 : Sum (page 113779) 0 32 8085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113779x1_2 : Sum (page 113779) 32 32 (-6384) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113779x2_3 : Sum (page 113779) 64 6 1883 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113779x1_3 : Sum (page 113779) 32 38 (-4501) := join (a:=32) (n:=32) (m:=6) (z:=(-6384)) (w:=1883) p113779x1_2 p113779x2_3
private theorem p113779x0_3 : Sum (page 113779) 0 70 3584 := join (a:=0) (n:=32) (m:=38) (z:=8085) (w:=(-4501)) p113779x0_1 p113779x1_3
private theorem r113779 : Mixed 113779 113780 := rect_one (certify (K:=122) (blocks:=70) (s:=(-289)) (t:=3584) (by decide +kernel) s113779x0_1 p113779x0_3 (by decide +kernel))
private theorem g113779 : Mixed 113780 113783 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s113783x0_1 : Sum (candidate 113783) 1 122 (-289) := checked (by decide +kernel)
private theorem p113783x0_1 : Sum (page 113783) 0 32 8097 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113783x1_2 : Sum (page 113783) 32 32 (-6397) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113783x2_3 : Sum (page 113783) 64 6 1884 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113783x1_3 : Sum (page 113783) 32 38 (-4513) := join (a:=32) (n:=32) (m:=6) (z:=(-6397)) (w:=1884) p113783x1_2 p113783x2_3
private theorem p113783x0_3 : Sum (page 113783) 0 70 3584 := join (a:=0) (n:=32) (m:=38) (z:=8097) (w:=(-4513)) p113783x0_1 p113783x1_3
private theorem r113783 : Mixed 113783 113784 := rect_one (certify (K:=122) (blocks:=70) (s:=(-289)) (t:=3584) (by decide +kernel) s113783x0_1 p113783x0_3 (by decide +kernel))
private theorem g113783 : Mixed 113784 113797 := from_sparse (skip_interval (n:=13) (w:=0x4028080680098081a04048080a08) (by decide +kernel))
private theorem s113797x0_1 : Sum (candidate 113797) 1 122 (-279) := checked (by decide +kernel)
private theorem p113797x0_1 : Sum (page 113797) 0 32 8125 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113797x1_2 : Sum (page 113797) 32 32 (-6421) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113797x2_3 : Sum (page 113797) 64 6 1870 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113797x1_3 : Sum (page 113797) 32 38 (-4551) := join (a:=32) (n:=32) (m:=6) (z:=(-6421)) (w:=1870) p113797x1_2 p113797x2_3
private theorem p113797x0_3 : Sum (page 113797) 0 70 3574 := join (a:=0) (n:=32) (m:=38) (z:=8125) (w:=(-4551)) p113797x0_1 p113797x1_3
private theorem r113797 : Mixed 113797 113798 := rect_one (certify (K:=122) (blocks:=70) (s:=(-279)) (t:=3574) (by decide +kernel) s113797x0_1 p113797x0_3 (by decide +kernel))
private theorem g113797 : Mixed 113798 113809 := from_sparse (skip_interval (n:=11) (w:=0x409202288127a020f8200602) (by decide +kernel))
private theorem s113809x0_1 : Sum (candidate 113809) 1 122 (-280) := checked (by decide +kernel)
private theorem p113809x0_1 : Sum (page 113809) 0 32 8147 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113809x1_2 : Sum (page 113809) 32 32 (-6446) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113809x2_3 : Sum (page 113809) 64 6 1874 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113809x1_3 : Sum (page 113809) 32 38 (-4572) := join (a:=32) (n:=32) (m:=6) (z:=(-6446)) (w:=1874) p113809x1_2 p113809x2_3
private theorem p113809x0_3 : Sum (page 113809) 0 70 3575 := join (a:=0) (n:=32) (m:=38) (z:=8147) (w:=(-4572)) p113809x0_1 p113809x1_3
private theorem r113809 : Mixed 113809 113810 := rect_one (certify (K:=122) (blocks:=70) (s:=(-280)) (t:=3575) (by decide +kernel) s113809x0_1 p113809x0_3 (by decide +kernel))
private theorem g113809 : Mixed 113810 113819 := from_sparse (skip_interval (n:=9) (w:=0x2018200a02038100602) (by decide +kernel))
private theorem s113819x0_1 : Sum (candidate 113819) 1 122 (-296) := checked (by decide +kernel)
private theorem p113819x0_1 : Sum (page 113819) 0 32 8167 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113819x1_2 : Sum (page 113819) 32 32 (-6446) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113819x2_3 : Sum (page 113819) 64 6 1870 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113819x1_3 : Sum (page 113819) 32 38 (-4576) := join (a:=32) (n:=32) (m:=6) (z:=(-6446)) (w:=1870) p113819x1_2 p113819x2_3
private theorem p113819x0_3 : Sum (page 113819) 0 70 3591 := join (a:=0) (n:=32) (m:=38) (z:=8167) (w:=(-4576)) p113819x0_1 p113819x1_3
private theorem r113819 : Mixed 113819 113820 := rect_one (certify (K:=122) (blocks:=70) (s:=(-296)) (t:=3591) (by decide +kernel) s113819x0_1 p113819x0_3 (by decide +kernel))
private theorem g113819 : Mixed 113820 113837 := from_sparse (skip_interval (n:=17) (w:=0x40180886082c8080604188083220048085604) (by decide +kernel))
private theorem s113837x0_1 : Sum (candidate 113837) 1 122 (-307) := checked (by decide +kernel)
private theorem p113837x0_1 : Sum (page 113837) 0 32 8170 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113837x1_2 : Sum (page 113837) 32 32 (-6446) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113837x2_3 : Sum (page 113837) 64 6 1878 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113837x1_3 : Sum (page 113837) 32 38 (-4568) := join (a:=32) (n:=32) (m:=6) (z:=(-6446)) (w:=1878) p113837x1_2 p113837x2_3
private theorem p113837x0_3 : Sum (page 113837) 0 70 3602 := join (a:=0) (n:=32) (m:=38) (z:=8170) (w:=(-4568)) p113837x0_1 p113837x1_3
private theorem r113837 : Mixed 113837 113838 := rect_one (certify (K:=122) (blocks:=70) (s:=(-307)) (t:=3602) (by decide +kernel) s113837x0_1 p113837x0_3 (by decide +kernel))
private theorem g113837 : Mixed 113838 113843 := from_sparse (skip_interval (n:=5) (w:=0x2048401602) (by decide +kernel))
private theorem s113843x0_1 : Sum (candidate 113843) 1 122 (-296) := checked (by decide +kernel)
private theorem p113843x0_1 : Sum (page 113843) 0 32 8161 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113843x1_2 : Sum (page 113843) 32 32 (-6450) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113843x2_3 : Sum (page 113843) 64 6 1880 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113843x1_3 : Sum (page 113843) 32 38 (-4570) := join (a:=32) (n:=32) (m:=6) (z:=(-6450)) (w:=1880) p113843x1_2 p113843x2_3
private theorem p113843x0_3 : Sum (page 113843) 0 70 3591 := join (a:=0) (n:=32) (m:=38) (z:=8161) (w:=(-4570)) p113843x0_1 p113843x1_3
private theorem r113843 : Mixed 113843 113844 := rect_one (certify (K:=122) (blocks:=70) (s:=(-296)) (t:=3591) (by decide +kernel) s113843x0_1 p113843x0_3 (by decide +kernel))
private theorem g113843 : Mixed 113844 113891 := from_sparse (skip_interval (n:=47) (w:=0x806201e8080a04018085e088380812043e8082e10018080e040680806080f808f2040d8085240028080604808082208018080a04) (by decide +kernel))
private theorem s113891x0_1 : Sum (candidate 113891) 1 122 (-207) := checked (by decide +kernel)
private theorem p113891x0_1 : Sum (page 113891) 0 32 8057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113891x1_2 : Sum (page 113891) 32 32 (-6448) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113891x2_3 : Sum (page 113891) 64 6 1893 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113891x1_3 : Sum (page 113891) 32 38 (-4555) := join (a:=32) (n:=32) (m:=6) (z:=(-6448)) (w:=1893) p113891x1_2 p113891x2_3
private theorem p113891x0_3 : Sum (page 113891) 0 70 3502 := join (a:=0) (n:=32) (m:=38) (z:=8057) (w:=(-4555)) p113891x0_1 p113891x1_3
private theorem r113891 : Mixed 113891 113892 := rect_one (certify (K:=122) (blocks:=70) (s:=(-207)) (t:=3502) (by decide +kernel) s113891x0_1 p113891x0_3 (by decide +kernel))
private theorem g113891 : Mixed 113892 113899 := from_sparse (skip_interval (n:=7) (w:=0x80e08048081a04) (by decide +kernel))
private theorem s113899x0_1 : Sum (candidate 113899) 1 122 (-180) := checked (by decide +kernel)
private theorem p113899x0_1 : Sum (page 113899) 0 32 8041 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113899x1_2 : Sum (page 113899) 32 32 (-6452) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113899x2_3 : Sum (page 113899) 64 6 1886 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113899x1_3 : Sum (page 113899) 32 38 (-4566) := join (a:=32) (n:=32) (m:=6) (z:=(-6452)) (w:=1886) p113899x1_2 p113899x2_3
private theorem p113899x0_3 : Sum (page 113899) 0 70 3475 := join (a:=0) (n:=32) (m:=38) (z:=8041) (w:=(-4566)) p113899x0_1 p113899x1_3
private theorem r113899 : Mixed 113899 113900 := rect_one (certify (K:=122) (blocks:=70) (s:=(-180)) (t:=3475) (by decide +kernel) s113899x0_1 p113899x0_3 (by decide +kernel))
private theorem g113899 : Mixed 113900 113903 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s113903x0_1 : Sum (candidate 113903) 1 122 (-199) := checked (by decide +kernel)
private theorem p113903x0_1 : Sum (page 113903) 0 32 8056 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113903x1_2 : Sum (page 113903) 32 32 (-6445) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113903x2_3 : Sum (page 113903) 64 6 1883 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113903x1_3 : Sum (page 113903) 32 38 (-4562) := join (a:=32) (n:=32) (m:=6) (z:=(-6445)) (w:=1883) p113903x1_2 p113903x2_3
private theorem p113903x0_3 : Sum (page 113903) 0 70 3494 := join (a:=0) (n:=32) (m:=38) (z:=8056) (w:=(-4562)) p113903x0_1 p113903x1_3
private theorem r113903 : Mixed 113903 113904 := rect_one (certify (K:=122) (blocks:=70) (s:=(-199)) (t:=3494) (by decide +kernel) s113903x0_1 p113903x0_3 (by decide +kernel))
private theorem g113903 : Mixed 113904 113909 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s113909x0_1 : Sum (candidate 113909) 1 122 (-210) := checked (by decide +kernel)
private theorem p113909x0_1 : Sum (page 113909) 0 32 8052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113909x1_2 : Sum (page 113909) 32 32 (-6434) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113909x2_3 : Sum (page 113909) 64 6 1887 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113909x1_3 : Sum (page 113909) 32 38 (-4547) := join (a:=32) (n:=32) (m:=6) (z:=(-6434)) (w:=1887) p113909x1_2 p113909x2_3
private theorem p113909x0_3 : Sum (page 113909) 0 70 3505 := join (a:=0) (n:=32) (m:=38) (z:=8052) (w:=(-4547)) p113909x0_1 p113909x1_3
private theorem r113909 : Mixed 113909 113910 := rect_one (certify (K:=122) (blocks:=70) (s:=(-210)) (t:=3505) (by decide +kernel) s113909x0_1 p113909x0_3 (by decide +kernel))
private theorem g113909 : Mixed 113910 113921 := from_sparse (skip_interval (n:=11) (w:=0x4000602088100a020d8200e02) (by decide +kernel))
private theorem s113921x0_1 : Sum (candidate 113921) 1 122 (-231) := checked (by decide +kernel)
private theorem p113921x0_1 : Sum (page 113921) 0 32 8061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113921x1_2 : Sum (page 113921) 32 32 (-6430) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113921x2_3 : Sum (page 113921) 64 6 1895 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113921x1_3 : Sum (page 113921) 32 38 (-4535) := join (a:=32) (n:=32) (m:=6) (z:=(-6430)) (w:=1895) p113921x1_2 p113921x2_3
private theorem p113921x0_3 : Sum (page 113921) 0 70 3526 := join (a:=0) (n:=32) (m:=38) (z:=8061) (w:=(-4535)) p113921x0_1 p113921x1_3
private theorem r113921 : Mixed 113921 113922 := rect_one (certify (K:=122) (blocks:=70) (s:=(-231)) (t:=3526) (by decide +kernel) s113921x0_1 p113921x0_3 (by decide +kernel))
private theorem g113921 : Mixed 113922 113933 := from_sparse (skip_interval (n:=11) (w:=0x1012021d8201602018104a02) (by decide +kernel))
private theorem s113933x0_1 : Sum (candidate 113933) 1 122 (-233) := checked (by decide +kernel)
private theorem p113933x0_1 : Sum (page 113933) 0 32 8061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113933x1_2 : Sum (page 113933) 32 32 (-6434) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113933x2_3 : Sum (page 113933) 64 6 1901 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113933x1_3 : Sum (page 113933) 32 38 (-4533) := join (a:=32) (n:=32) (m:=6) (z:=(-6434)) (w:=1901) p113933x1_2 p113933x2_3
private theorem p113933x0_3 : Sum (page 113933) 0 70 3528 := join (a:=0) (n:=32) (m:=38) (z:=8061) (w:=(-4533)) p113933x0_1 p113933x1_3
private theorem r113933 : Mixed 113933 113934 := rect_one (certify (K:=122) (blocks:=70) (s:=(-233)) (t:=3528) (by decide +kernel) s113933x0_1 p113933x0_3 (by decide +kernel))
private theorem g113933 : Mixed 113934 113947 := from_sparse (skip_interval (n:=13) (w:=0x20282006020e8100e02018400a02) (by decide +kernel))
private theorem s113947x0_1 : Sum (candidate 113947) 1 122 (-214) := checked (by decide +kernel)
private theorem p113947x0_1 : Sum (page 113947) 0 32 8074 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113947x1_2 : Sum (page 113947) 32 32 (-6457) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113947x2_3 : Sum (page 113947) 64 6 1892 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113947x1_3 : Sum (page 113947) 32 38 (-4565) := join (a:=32) (n:=32) (m:=6) (z:=(-6457)) (w:=1892) p113947x1_2 p113947x2_3
private theorem p113947x0_3 : Sum (page 113947) 0 70 3509 := join (a:=0) (n:=32) (m:=38) (z:=8074) (w:=(-4565)) p113947x0_1 p113947x1_3
private theorem r113947 : Mixed 113947 113948 := rect_one (certify (K:=122) (blocks:=70) (s:=(-214)) (t:=3509) (by decide +kernel) s113947x0_1 p113947x0_3 (by decide +kernel))
private theorem g113947 : Mixed 113948 113957 := from_sparse (skip_interval (n:=9) (w:=0x4018080e20088081204) (by decide +kernel))
private theorem h0_1 : Mixed 113341 113342 := r113341
private theorem h1_2 : Mixed 113342 113357 := g113341
private theorem h2_3 : Mixed 113357 113358 := r113357
private theorem h1_3 : Mixed 113342 113358 := mixed_join (b:=113357) h1_2 h2_3
private theorem h0_3 : Mixed 113341 113358 := mixed_join (b:=113342) h0_1 h1_3
private theorem h3_4 : Mixed 113358 113359 := g113357
private theorem h4_5 : Mixed 113359 113360 := r113359
private theorem h5_6 : Mixed 113360 113363 := g113359
private theorem h4_6 : Mixed 113359 113363 := mixed_join (b:=113360) h4_5 h5_6
private theorem h3_6 : Mixed 113358 113363 := mixed_join (b:=113359) h3_4 h4_6
private theorem h0_6 : Mixed 113341 113363 := mixed_join (b:=113358) h0_3 h3_6
private theorem h6_7 : Mixed 113363 113364 := r113363
private theorem h7_8 : Mixed 113364 113371 := g113363
private theorem h8_9 : Mixed 113371 113372 := r113371
private theorem h7_9 : Mixed 113364 113372 := mixed_join (b:=113371) h7_8 h8_9
private theorem h6_9 : Mixed 113363 113372 := mixed_join (b:=113364) h6_7 h7_9
private theorem h9_10 : Mixed 113372 113381 := g113371
private theorem h10_11 : Mixed 113381 113382 := r113381
private theorem h11_12 : Mixed 113382 113383 := g113381
private theorem h10_12 : Mixed 113381 113383 := mixed_join (b:=113382) h10_11 h11_12
private theorem h9_12 : Mixed 113372 113383 := mixed_join (b:=113381) h9_10 h10_12
private theorem h6_12 : Mixed 113363 113383 := mixed_join (b:=113372) h6_9 h9_12
private theorem h0_12 : Mixed 113341 113383 := mixed_join (b:=113363) h0_6 h6_12
private theorem h12_13 : Mixed 113383 113384 := r113383
private theorem h13_14 : Mixed 113384 113417 := g113383
private theorem h14_15 : Mixed 113417 113418 := r113417
private theorem h13_15 : Mixed 113384 113418 := mixed_join (b:=113417) h13_14 h14_15
private theorem h12_15 : Mixed 113383 113418 := mixed_join (b:=113384) h12_13 h13_15
private theorem h15_16 : Mixed 113418 113437 := g113417
private theorem h16_17 : Mixed 113437 113438 := r113437
private theorem h17_18 : Mixed 113438 113453 := g113437
private theorem h16_18 : Mixed 113437 113453 := mixed_join (b:=113438) h16_17 h17_18
private theorem h15_18 : Mixed 113418 113453 := mixed_join (b:=113437) h15_16 h16_18
private theorem h12_18 : Mixed 113383 113453 := mixed_join (b:=113418) h12_15 h15_18
private theorem h18_19 : Mixed 113453 113454 := r113453
private theorem h19_20 : Mixed 113454 113467 := g113453
private theorem h20_21 : Mixed 113467 113468 := r113467
private theorem h19_21 : Mixed 113454 113468 := mixed_join (b:=113467) h19_20 h20_21
private theorem h18_21 : Mixed 113453 113468 := mixed_join (b:=113454) h18_19 h19_21
private theorem h21_22 : Mixed 113468 113489 := g113467
private theorem h22_23 : Mixed 113489 113490 := r113489
private theorem h23_24 : Mixed 113490 113497 := g113489
private theorem h22_24 : Mixed 113489 113497 := mixed_join (b:=113490) h22_23 h23_24
private theorem h21_24 : Mixed 113468 113497 := mixed_join (b:=113489) h21_22 h22_24
private theorem h18_24 : Mixed 113453 113497 := mixed_join (b:=113468) h18_21 h21_24
private theorem h12_24 : Mixed 113383 113497 := mixed_join (b:=113453) h12_18 h18_24
private theorem h0_24 : Mixed 113341 113497 := mixed_join (b:=113383) h0_12 h12_24
private theorem h24_25 : Mixed 113497 113498 := r113497
private theorem h25_26 : Mixed 113498 113501 := g113497
private theorem h26_27 : Mixed 113501 113502 := r113501
private theorem h25_27 : Mixed 113498 113502 := mixed_join (b:=113501) h25_26 h26_27
private theorem h24_27 : Mixed 113497 113502 := mixed_join (b:=113498) h24_25 h25_27
private theorem h27_28 : Mixed 113502 113513 := g113501
private theorem h28_29 : Mixed 113513 113514 := r113513
private theorem h29_30 : Mixed 113514 113537 := g113513
private theorem h28_30 : Mixed 113513 113537 := mixed_join (b:=113514) h28_29 h29_30
private theorem h27_30 : Mixed 113502 113537 := mixed_join (b:=113513) h27_28 h28_30
private theorem h24_30 : Mixed 113497 113537 := mixed_join (b:=113502) h24_27 h27_30
private theorem h30_31 : Mixed 113537 113538 := r113537
private theorem h31_32 : Mixed 113538 113539 := g113537
private theorem h32_33 : Mixed 113539 113540 := r113539
private theorem h31_33 : Mixed 113538 113540 := mixed_join (b:=113539) h31_32 h32_33
private theorem h30_33 : Mixed 113537 113540 := mixed_join (b:=113538) h30_31 h31_33
private theorem h33_34 : Mixed 113540 113557 := g113539
private theorem h34_35 : Mixed 113557 113558 := r113557
private theorem h35_36 : Mixed 113558 113567 := g113557
private theorem h34_36 : Mixed 113557 113567 := mixed_join (b:=113558) h34_35 h35_36
private theorem h33_36 : Mixed 113540 113567 := mixed_join (b:=113557) h33_34 h34_36
private theorem h30_36 : Mixed 113537 113567 := mixed_join (b:=113540) h30_33 h33_36
private theorem h24_36 : Mixed 113497 113567 := mixed_join (b:=113537) h24_30 h30_36
private theorem h36_37 : Mixed 113567 113568 := r113567
private theorem h37_38 : Mixed 113568 113569 := g113567
private theorem h38_39 : Mixed 113569 113570 := r113569
private theorem h37_39 : Mixed 113568 113570 := mixed_join (b:=113569) h37_38 h38_39
private theorem h36_39 : Mixed 113567 113570 := mixed_join (b:=113568) h36_37 h37_39
private theorem h39_40 : Mixed 113570 113591 := g113569
private theorem h40_41 : Mixed 113591 113592 := r113591
private theorem h41_42 : Mixed 113592 113621 := g113591
private theorem h40_42 : Mixed 113591 113621 := mixed_join (b:=113592) h40_41 h41_42
private theorem h39_42 : Mixed 113570 113621 := mixed_join (b:=113591) h39_40 h40_42
private theorem h36_42 : Mixed 113567 113621 := mixed_join (b:=113570) h36_39 h39_42
private theorem h42_43 : Mixed 113621 113622 := r113621
private theorem h43_44 : Mixed 113622 113623 := g113621
private theorem h44_45 : Mixed 113623 113624 := r113623
private theorem h43_45 : Mixed 113622 113624 := mixed_join (b:=113623) h43_44 h44_45
private theorem h42_45 : Mixed 113621 113624 := mixed_join (b:=113622) h42_43 h43_45
private theorem h45_46 : Mixed 113624 113647 := g113623
private theorem h46_47 : Mixed 113647 113648 := r113647
private theorem h47_48 : Mixed 113648 113657 := g113647
private theorem h46_48 : Mixed 113647 113657 := mixed_join (b:=113648) h46_47 h47_48
private theorem h45_48 : Mixed 113624 113657 := mixed_join (b:=113647) h45_46 h46_48
private theorem h42_48 : Mixed 113621 113657 := mixed_join (b:=113624) h42_45 h45_48
private theorem h36_48 : Mixed 113567 113657 := mixed_join (b:=113621) h36_42 h42_48
private theorem h24_48 : Mixed 113497 113657 := mixed_join (b:=113567) h24_36 h36_48
private theorem h0_48 : Mixed 113341 113657 := mixed_join (b:=113497) h0_24 h24_48
private theorem h48_49 : Mixed 113657 113658 := r113657
private theorem h49_50 : Mixed 113658 113683 := g113657
private theorem h50_51 : Mixed 113683 113684 := r113683
private theorem h49_51 : Mixed 113658 113684 := mixed_join (b:=113683) h49_50 h50_51
private theorem h48_51 : Mixed 113657 113684 := mixed_join (b:=113658) h48_49 h49_51
private theorem h51_52 : Mixed 113684 113717 := g113683
private theorem h52_53 : Mixed 113717 113718 := r113717
private theorem h53_54 : Mixed 113718 113719 := g113717
private theorem h52_54 : Mixed 113717 113719 := mixed_join (b:=113718) h52_53 h53_54
private theorem h51_54 : Mixed 113684 113719 := mixed_join (b:=113717) h51_52 h52_54
private theorem h48_54 : Mixed 113657 113719 := mixed_join (b:=113684) h48_51 h51_54
private theorem h54_55 : Mixed 113719 113720 := r113719
private theorem h55_56 : Mixed 113720 113723 := g113719
private theorem h56_57 : Mixed 113723 113724 := r113723
private theorem h55_57 : Mixed 113720 113724 := mixed_join (b:=113723) h55_56 h56_57
private theorem h54_57 : Mixed 113719 113724 := mixed_join (b:=113720) h54_55 h55_57
private theorem h57_58 : Mixed 113724 113731 := g113723
private theorem h58_59 : Mixed 113731 113732 := r113731
private theorem h59_60 : Mixed 113732 113749 := g113731
private theorem h58_60 : Mixed 113731 113749 := mixed_join (b:=113732) h58_59 h59_60
private theorem h57_60 : Mixed 113724 113749 := mixed_join (b:=113731) h57_58 h58_60
private theorem h54_60 : Mixed 113719 113749 := mixed_join (b:=113724) h54_57 h57_60
private theorem h48_60 : Mixed 113657 113749 := mixed_join (b:=113719) h48_54 h54_60
private theorem h60_61 : Mixed 113749 113750 := r113749
private theorem h61_62 : Mixed 113750 113759 := g113749
private theorem h62_63 : Mixed 113759 113760 := r113759
private theorem h61_63 : Mixed 113750 113760 := mixed_join (b:=113759) h61_62 h62_63
private theorem h60_63 : Mixed 113749 113760 := mixed_join (b:=113750) h60_61 h61_63
private theorem h63_64 : Mixed 113760 113761 := g113759
private theorem h64_65 : Mixed 113761 113762 := r113761
private theorem h65_66 : Mixed 113762 113777 := g113761
private theorem h64_66 : Mixed 113761 113777 := mixed_join (b:=113762) h64_65 h65_66
private theorem h63_66 : Mixed 113760 113777 := mixed_join (b:=113761) h63_64 h64_66
private theorem h60_66 : Mixed 113749 113777 := mixed_join (b:=113760) h60_63 h63_66
private theorem h66_67 : Mixed 113777 113778 := r113777
private theorem h67_68 : Mixed 113778 113779 := g113777
private theorem h68_69 : Mixed 113779 113780 := r113779
private theorem h67_69 : Mixed 113778 113780 := mixed_join (b:=113779) h67_68 h68_69
private theorem h66_69 : Mixed 113777 113780 := mixed_join (b:=113778) h66_67 h67_69
private theorem h69_70 : Mixed 113780 113783 := g113779
private theorem h70_71 : Mixed 113783 113784 := r113783
private theorem h71_72 : Mixed 113784 113797 := g113783
private theorem h70_72 : Mixed 113783 113797 := mixed_join (b:=113784) h70_71 h71_72
private theorem h69_72 : Mixed 113780 113797 := mixed_join (b:=113783) h69_70 h70_72
private theorem h66_72 : Mixed 113777 113797 := mixed_join (b:=113780) h66_69 h69_72
private theorem h60_72 : Mixed 113749 113797 := mixed_join (b:=113777) h60_66 h66_72
private theorem h48_72 : Mixed 113657 113797 := mixed_join (b:=113749) h48_60 h60_72
private theorem h72_73 : Mixed 113797 113798 := r113797
private theorem h73_74 : Mixed 113798 113809 := g113797
private theorem h74_75 : Mixed 113809 113810 := r113809
private theorem h73_75 : Mixed 113798 113810 := mixed_join (b:=113809) h73_74 h74_75
private theorem h72_75 : Mixed 113797 113810 := mixed_join (b:=113798) h72_73 h73_75
private theorem h75_76 : Mixed 113810 113819 := g113809
private theorem h76_77 : Mixed 113819 113820 := r113819
private theorem h77_78 : Mixed 113820 113837 := g113819
private theorem h76_78 : Mixed 113819 113837 := mixed_join (b:=113820) h76_77 h77_78
private theorem h75_78 : Mixed 113810 113837 := mixed_join (b:=113819) h75_76 h76_78
private theorem h72_78 : Mixed 113797 113837 := mixed_join (b:=113810) h72_75 h75_78
private theorem h78_79 : Mixed 113837 113838 := r113837
private theorem h79_80 : Mixed 113838 113843 := g113837
private theorem h80_81 : Mixed 113843 113844 := r113843
private theorem h79_81 : Mixed 113838 113844 := mixed_join (b:=113843) h79_80 h80_81
private theorem h78_81 : Mixed 113837 113844 := mixed_join (b:=113838) h78_79 h79_81
private theorem h81_82 : Mixed 113844 113891 := g113843
private theorem h82_83 : Mixed 113891 113892 := r113891
private theorem h83_84 : Mixed 113892 113899 := g113891
private theorem h82_84 : Mixed 113891 113899 := mixed_join (b:=113892) h82_83 h83_84
private theorem h81_84 : Mixed 113844 113899 := mixed_join (b:=113891) h81_82 h82_84
private theorem h78_84 : Mixed 113837 113899 := mixed_join (b:=113844) h78_81 h81_84
private theorem h72_84 : Mixed 113797 113899 := mixed_join (b:=113837) h72_78 h78_84
private theorem h84_85 : Mixed 113899 113900 := r113899
private theorem h85_86 : Mixed 113900 113903 := g113899
private theorem h86_87 : Mixed 113903 113904 := r113903
private theorem h85_87 : Mixed 113900 113904 := mixed_join (b:=113903) h85_86 h86_87
private theorem h84_87 : Mixed 113899 113904 := mixed_join (b:=113900) h84_85 h85_87
private theorem h87_88 : Mixed 113904 113909 := g113903
private theorem h88_89 : Mixed 113909 113910 := r113909
private theorem h89_90 : Mixed 113910 113921 := g113909
private theorem h88_90 : Mixed 113909 113921 := mixed_join (b:=113910) h88_89 h89_90
private theorem h87_90 : Mixed 113904 113921 := mixed_join (b:=113909) h87_88 h88_90
private theorem h84_90 : Mixed 113899 113921 := mixed_join (b:=113904) h84_87 h87_90
private theorem h90_91 : Mixed 113921 113922 := r113921
private theorem h91_92 : Mixed 113922 113933 := g113921
private theorem h92_93 : Mixed 113933 113934 := r113933
private theorem h91_93 : Mixed 113922 113934 := mixed_join (b:=113933) h91_92 h92_93
private theorem h90_93 : Mixed 113921 113934 := mixed_join (b:=113922) h90_91 h91_93
private theorem h93_94 : Mixed 113934 113947 := g113933
private theorem h94_95 : Mixed 113947 113948 := r113947
private theorem h95_96 : Mixed 113948 113957 := g113947
private theorem h94_96 : Mixed 113947 113957 := mixed_join (b:=113948) h94_95 h95_96
private theorem h93_96 : Mixed 113934 113957 := mixed_join (b:=113947) h93_94 h94_96
private theorem h90_96 : Mixed 113921 113957 := mixed_join (b:=113934) h90_93 h93_96
private theorem h84_96 : Mixed 113899 113957 := mixed_join (b:=113921) h84_90 h90_96
private theorem h72_96 : Mixed 113797 113957 := mixed_join (b:=113899) h72_84 h84_96
private theorem h48_96 : Mixed 113657 113957 := mixed_join (b:=113797) h48_72 h72_96
private theorem h0_96 : Mixed 113341 113957 := mixed_join (b:=113657) h0_48 h48_96
public theorem rows : Mixed 113341 113957 := h0_96
end ButheNumeric.Rect.RectGroup226
