module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup079
private theorem s34781x0_1 : Sum (candidate 34781) 1 192 (-176) := checked (by decide +kernel)
private theorem s34781x1_2 : Sum (candidate 34781) 193 30 (-1457) := checked (by decide +kernel)
private theorem s34781x0_2 : Sum (candidate 34781) 1 222 (-1633) := join (a:=1) (n:=192) (m:=30) (z:=(-176)) (w:=(-1457)) s34781x0_1 s34781x1_2
private theorem p34781x0_1 : Sum (page 34781) 0 32 26423 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34781x1_2 : Sum (page 34781) 32 32 (-21349) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34781x0_2 : Sum (page 34781) 0 64 5074 := join (a:=0) (n:=32) (m:=32) (z:=26423) (w:=(-21349)) p34781x0_1 p34781x1_2
private theorem p34781x2_3 : Sum (page 34781) 64 32 (-27202) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34781x3_4 : Sum (page 34781) 96 30 33308 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34781x2_4 : Sum (page 34781) 64 62 6106 := join (a:=64) (n:=32) (m:=30) (z:=(-27202)) (w:=33308) p34781x2_3 p34781x3_4
private theorem p34781x0_4 : Sum (page 34781) 0 126 11180 := join (a:=0) (n:=64) (m:=62) (z:=5074) (w:=6106) p34781x0_2 p34781x2_4
private theorem r34781 : Mixed 34781 34782 := rect_one (certify (K:=222) (blocks:=126) (s:=(-1633)) (t:=11180) (by decide +kernel) s34781x0_2 p34781x0_4 (by decide +kernel))
private theorem g34781 : Mixed 34782 34807 := from_sparse (skip_interval (n:=25) (w:=0x2028103602068402202018100a02058200602098105602048800e02) (by decide +kernel))
private theorem s34807x0_1 : Sum (candidate 34807) 1 192 (-181) := checked (by decide +kernel)
private theorem s34807x1_2 : Sum (candidate 34807) 193 30 (-1457) := checked (by decide +kernel)
private theorem s34807x0_2 : Sum (candidate 34807) 1 222 (-1638) := join (a:=1) (n:=192) (m:=30) (z:=(-181)) (w:=(-1457)) s34807x0_1 s34807x1_2
private theorem p34807x0_1 : Sum (page 34807) 0 32 26473 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34807x1_2 : Sum (page 34807) 32 32 (-21312) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34807x0_2 : Sum (page 34807) 0 64 5161 := join (a:=0) (n:=32) (m:=32) (z:=26473) (w:=(-21312)) p34807x0_1 p34807x1_2
private theorem p34807x2_3 : Sum (page 34807) 64 32 (-27175) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34807x3_4 : Sum (page 34807) 96 30 33199 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34807x2_4 : Sum (page 34807) 64 62 6024 := join (a:=64) (n:=32) (m:=30) (z:=(-27175)) (w:=33199) p34807x2_3 p34807x3_4
private theorem p34807x0_4 : Sum (page 34807) 0 126 11185 := join (a:=0) (n:=64) (m:=62) (z:=5161) (w:=6024) p34807x0_2 p34807x2_4
private theorem r34807 : Mixed 34807 34808 := rect_one (certify (K:=222) (blocks:=126) (s:=(-1638)) (t:=11185) (by decide +kernel) s34807x0_2 p34807x0_4 (by decide +kernel))
private theorem g34807 : Mixed 34808 34819 := from_sparse (skip_interval (n:=11) (w:=0x84a11018083e04038080608) (by decide +kernel))
private theorem s34819x0_1 : Sum (candidate 34819) 1 192 (-124) := checked (by decide +kernel)
private theorem s34819x1_2 : Sum (candidate 34819) 193 30 (-1465) := checked (by decide +kernel)
private theorem s34819x0_2 : Sum (candidate 34819) 1 222 (-1589) := join (a:=1) (n:=192) (m:=30) (z:=(-124)) (w:=(-1465)) s34819x0_1 s34819x1_2
private theorem p34819x0_1 : Sum (page 34819) 0 32 26383 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34819x1_2 : Sum (page 34819) 32 32 (-21257) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34819x0_2 : Sum (page 34819) 0 64 5126 := join (a:=0) (n:=32) (m:=32) (z:=26383) (w:=(-21257)) p34819x0_1 p34819x1_2
private theorem p34819x2_3 : Sum (page 34819) 64 32 (-27175) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34819x3_4 : Sum (page 34819) 96 30 33185 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34819x2_4 : Sum (page 34819) 64 62 6010 := join (a:=64) (n:=32) (m:=30) (z:=(-27175)) (w:=33185) p34819x2_3 p34819x3_4
private theorem p34819x0_4 : Sum (page 34819) 0 126 11136 := join (a:=0) (n:=64) (m:=62) (z:=5126) (w:=6010) p34819x0_2 p34819x2_4
private theorem r34819 : Mixed 34819 34820 := rect_one (certify (K:=222) (blocks:=126) (s:=(-1589)) (t:=11136) (by decide +kernel) s34819x0_2 p34819x0_4 (by decide +kernel))
private theorem g34819 : Mixed 34820 34841 := from_sparse (skip_interval (n:=21) (w:=0x80480816040280806101e8083a04018083208308081204) (by decide +kernel))
private theorem s34841x0_1 : Sum (candidate 34841) 1 192 (-155) := checked (by decide +kernel)
private theorem s34841x1_2 : Sum (candidate 34841) 193 30 (-1383) := checked (by decide +kernel)
private theorem s34841x0_2 : Sum (candidate 34841) 1 222 (-1538) := join (a:=1) (n:=192) (m:=30) (z:=(-155)) (w:=(-1383)) s34841x0_1 s34841x1_2
private theorem p34841x0_1 : Sum (page 34841) 0 32 26401 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34841x1_2 : Sum (page 34841) 32 32 (-21315) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34841x0_2 : Sum (page 34841) 0 64 5086 := join (a:=0) (n:=32) (m:=32) (z:=26401) (w:=(-21315)) p34841x0_1 p34841x1_2
private theorem p34841x2_3 : Sum (page 34841) 64 32 (-27202) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34841x3_4 : Sum (page 34841) 96 30 33201 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34841x2_4 : Sum (page 34841) 64 62 5999 := join (a:=64) (n:=32) (m:=30) (z:=(-27202)) (w:=33201) p34841x2_3 p34841x3_4
private theorem p34841x0_4 : Sum (page 34841) 0 126 11085 := join (a:=0) (n:=64) (m:=62) (z:=5086) (w:=5999) p34841x0_2 p34841x2_4
private theorem r34841 : Mixed 34841 34842 := rect_one (certify (K:=222) (blocks:=126) (s:=(-1538)) (t:=11085) (by decide +kernel) s34841x0_2 p34841x0_4 (by decide +kernel))
private theorem g34841 : Mixed 34842 34843 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s34843x0_1 : Sum (candidate 34843) 1 192 (-140) := checked (by decide +kernel)
private theorem s34843x1_2 : Sum (candidate 34843) 193 30 (-1409) := checked (by decide +kernel)
private theorem s34843x0_2 : Sum (candidate 34843) 1 222 (-1549) := join (a:=1) (n:=192) (m:=30) (z:=(-140)) (w:=(-1409)) s34843x0_1 s34843x1_2
private theorem p34843x0_1 : Sum (page 34843) 0 32 26430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34843x1_2 : Sum (page 34843) 32 32 (-21324) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34843x0_2 : Sum (page 34843) 0 64 5106 := join (a:=0) (n:=32) (m:=32) (z:=26430) (w:=(-21324)) p34843x0_1 p34843x1_2
private theorem p34843x2_3 : Sum (page 34843) 64 32 (-27218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34843x3_4 : Sum (page 34843) 96 30 33208 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34843x2_4 : Sum (page 34843) 64 62 5990 := join (a:=64) (n:=32) (m:=30) (z:=(-27218)) (w:=33208) p34843x2_3 p34843x3_4
private theorem p34843x0_4 : Sum (page 34843) 0 126 11096 := join (a:=0) (n:=64) (m:=62) (z:=5106) (w:=5990) p34843x0_2 p34843x2_4
private theorem r34843 : Mixed 34843 34844 := rect_one (certify (K:=222) (blocks:=126) (s:=(-1549)) (t:=11096) (by decide +kernel) s34843x0_2 p34843x0_4 (by decide +kernel))
private theorem g34843 : Mixed 34844 34847 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s34847x0_1 : Sum (candidate 34847) 1 192 (-143) := checked (by decide +kernel)
private theorem s34847x1_2 : Sum (candidate 34847) 193 30 (-1397) := checked (by decide +kernel)
private theorem s34847x0_2 : Sum (candidate 34847) 1 222 (-1540) := join (a:=1) (n:=192) (m:=30) (z:=(-143)) (w:=(-1397)) s34847x0_1 s34847x1_2
private theorem p34847x0_1 : Sum (page 34847) 0 32 26390 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34847x1_2 : Sum (page 34847) 32 32 (-21288) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34847x0_2 : Sum (page 34847) 0 64 5102 := join (a:=0) (n:=32) (m:=32) (z:=26390) (w:=(-21288)) p34847x0_1 p34847x1_2
private theorem p34847x2_3 : Sum (page 34847) 64 32 (-27215) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34847x3_4 : Sum (page 34847) 96 30 33200 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34847x2_4 : Sum (page 34847) 64 62 5985 := join (a:=64) (n:=32) (m:=30) (z:=(-27215)) (w:=33200) p34847x2_3 p34847x3_4
private theorem p34847x0_4 : Sum (page 34847) 0 126 11087 := join (a:=0) (n:=64) (m:=62) (z:=5102) (w:=5985) p34847x0_2 p34847x2_4
private theorem r34847 : Mixed 34847 34848 := rect_one (certify (K:=222) (blocks:=126) (s:=(-1540)) (t:=11087) (by decide +kernel) s34847x0_2 p34847x0_4 (by decide +kernel))
private theorem g34847 : Mixed 34848 34849 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s34849x0_1 : Sum (candidate 34849) 1 192 (-149) := checked (by decide +kernel)
private theorem s34849x1_2 : Sum (candidate 34849) 193 30 (-1377) := checked (by decide +kernel)
private theorem s34849x0_2 : Sum (candidate 34849) 1 222 (-1526) := join (a:=1) (n:=192) (m:=30) (z:=(-149)) (w:=(-1377)) s34849x0_1 s34849x1_2
private theorem p34849x0_1 : Sum (page 34849) 0 32 26369 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34849x1_2 : Sum (page 34849) 32 32 (-21270) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34849x0_2 : Sum (page 34849) 0 64 5099 := join (a:=0) (n:=32) (m:=32) (z:=26369) (w:=(-21270)) p34849x0_1 p34849x1_2
private theorem p34849x2_3 : Sum (page 34849) 64 32 (-27210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34849x3_4 : Sum (page 34849) 96 30 33184 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34849x2_4 : Sum (page 34849) 64 62 5974 := join (a:=64) (n:=32) (m:=30) (z:=(-27210)) (w:=33184) p34849x2_3 p34849x3_4
private theorem p34849x0_4 : Sum (page 34849) 0 126 11073 := join (a:=0) (n:=64) (m:=62) (z:=5099) (w:=5974) p34849x0_2 p34849x2_4
private theorem r34849 : Mixed 34849 34850 := rect_one (certify (K:=222) (blocks:=126) (s:=(-1526)) (t:=11073) (by decide +kernel) s34849x0_2 p34849x0_4 (by decide +kernel))
private theorem g34849 : Mixed 34850 34871 := from_sparse (skip_interval (n:=21) (w:=0x2018100e020284006022381016020d8200a02038100602) (by decide +kernel))
private theorem s34871x0_1 : Sum (candidate 34871) 1 192 (-303) := checked (by decide +kernel)
private theorem s34871x1_2 : Sum (candidate 34871) 193 30 (-1347) := checked (by decide +kernel)
private theorem s34871x0_2 : Sum (candidate 34871) 1 222 (-1650) := join (a:=1) (n:=192) (m:=30) (z:=(-303)) (w:=(-1347)) s34871x0_1 s34871x1_2
private theorem p34871x0_1 : Sum (page 34871) 0 32 26409 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34871x1_2 : Sum (page 34871) 32 32 (-21232) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34871x0_2 : Sum (page 34871) 0 64 5177 := join (a:=0) (n:=32) (m:=32) (z:=26409) (w:=(-21232)) p34871x0_1 p34871x1_2
private theorem p34871x2_3 : Sum (page 34871) 64 32 (-27172) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34871x3_4 : Sum (page 34871) 96 30 33192 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34871x2_4 : Sum (page 34871) 64 62 6020 := join (a:=64) (n:=32) (m:=30) (z:=(-27172)) (w:=33192) p34871x2_3 p34871x3_4
private theorem p34871x0_4 : Sum (page 34871) 0 126 11197 := join (a:=0) (n:=64) (m:=62) (z:=5177) (w:=6020) p34871x0_2 p34871x2_4
private theorem r34871 : Mixed 34871 34872 := rect_one (certify (K:=222) (blocks:=126) (s:=(-1650)) (t:=11197) (by decide +kernel) s34871x0_2 p34871x0_4 (by decide +kernel))
private theorem g34871 : Mixed 34872 34877 := from_sparse (skip_interval (n:=5) (w:=0x4048085608) (by decide +kernel))
private theorem s34877x0_1 : Sum (candidate 34877) 1 192 (-240) := checked (by decide +kernel)
private theorem s34877x1_2 : Sum (candidate 34877) 193 30 (-1355) := checked (by decide +kernel)
private theorem s34877x0_2 : Sum (candidate 34877) 1 222 (-1595) := join (a:=1) (n:=192) (m:=30) (z:=(-240)) (w:=(-1355)) s34877x0_1 s34877x1_2
private theorem p34877x0_1 : Sum (page 34877) 0 32 26369 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34877x1_2 : Sum (page 34877) 32 32 (-21203) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34877x0_2 : Sum (page 34877) 0 64 5166 := join (a:=0) (n:=32) (m:=32) (z:=26369) (w:=(-21203)) p34877x0_1 p34877x1_2
private theorem p34877x2_3 : Sum (page 34877) 64 32 (-27161) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34877x3_4 : Sum (page 34877) 96 30 33137 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34877x2_4 : Sum (page 34877) 64 62 5976 := join (a:=64) (n:=32) (m:=30) (z:=(-27161)) (w:=33137) p34877x2_3 p34877x3_4
private theorem p34877x0_4 : Sum (page 34877) 0 126 11142 := join (a:=0) (n:=64) (m:=62) (z:=5166) (w:=5976) p34877x0_2 p34877x2_4
private theorem r34877 : Mixed 34877 34878 := rect_one (certify (K:=222) (blocks:=126) (s:=(-1595)) (t:=11142) (by decide +kernel) s34877x0_2 p34877x0_4 (by decide +kernel))
private theorem g34877 : Mixed 34878 34883 := from_sparse (skip_interval (n:=5) (w:=0x2019001a02) (by decide +kernel))
private theorem s34883x0_1 : Sum (candidate 34883) 1 192 (-233) := checked (by decide +kernel)
private theorem s34883x1_2 : Sum (candidate 34883) 193 30 (-1338) := checked (by decide +kernel)
private theorem s34883x0_2 : Sum (candidate 34883) 1 222 (-1571) := join (a:=1) (n:=192) (m:=30) (z:=(-233)) (w:=(-1338)) s34883x0_1 s34883x1_2
private theorem p34883x0_1 : Sum (page 34883) 0 32 26385 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34883x1_2 : Sum (page 34883) 32 32 (-21262) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34883x0_2 : Sum (page 34883) 0 64 5123 := join (a:=0) (n:=32) (m:=32) (z:=26385) (w:=(-21262)) p34883x0_1 p34883x1_2
private theorem p34883x2_3 : Sum (page 34883) 64 32 (-27119) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34883x3_4 : Sum (page 34883) 96 30 33114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34883x2_4 : Sum (page 34883) 64 62 5995 := join (a:=64) (n:=32) (m:=30) (z:=(-27119)) (w:=33114) p34883x2_3 p34883x3_4
private theorem p34883x0_4 : Sum (page 34883) 0 126 11118 := join (a:=0) (n:=64) (m:=62) (z:=5123) (w:=5995) p34883x0_2 p34883x2_4
private theorem r34883 : Mixed 34883 34884 := rect_one (certify (K:=222) (blocks:=126) (s:=(-1571)) (t:=11118) (by decide +kernel) s34883x0_2 p34883x0_4 (by decide +kernel))
private theorem g34883 : Mixed 34884 34897 := from_sparse (skip_interval (n:=13) (w:=0x100280812040b8091608018080a04) (by decide +kernel))
private theorem s34897x0_1 : Sum (candidate 34897) 1 192 (-256) := checked (by decide +kernel)
private theorem s34897x1_2 : Sum (candidate 34897) 193 30 (-1316) := checked (by decide +kernel)
private theorem s34897x0_2 : Sum (candidate 34897) 1 222 (-1572) := join (a:=1) (n:=192) (m:=30) (z:=(-256)) (w:=(-1316)) s34897x0_1 s34897x1_2
private theorem p34897x0_1 : Sum (page 34897) 0 32 26370 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34897x1_2 : Sum (page 34897) 32 32 (-21300) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34897x0_2 : Sum (page 34897) 0 64 5070 := join (a:=0) (n:=32) (m:=32) (z:=26370) (w:=(-21300)) p34897x0_1 p34897x1_2
private theorem p34897x2_3 : Sum (page 34897) 64 32 (-27099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34897x3_4 : Sum (page 34897) 96 30 33148 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34897x2_4 : Sum (page 34897) 64 62 6049 := join (a:=64) (n:=32) (m:=30) (z:=(-27099)) (w:=33148) p34897x2_3 p34897x3_4
private theorem p34897x0_4 : Sum (page 34897) 0 126 11119 := join (a:=0) (n:=64) (m:=62) (z:=5070) (w:=6049) p34897x0_2 p34897x2_4
private theorem r34897 : Mixed 34897 34898 := rect_one (certify (K:=222) (blocks:=126) (s:=(-1572)) (t:=11119) (by decide +kernel) s34897x0_2 p34897x0_4 (by decide +kernel))
private theorem g34897 : Mixed 34898 34913 := from_sparse (skip_interval (n:=15) (w:=0x80a202038108602018201602088100602) (by decide +kernel))
private theorem s34913x0_1 : Sum (candidate 34913) 1 192 (-307) := checked (by decide +kernel)
private theorem s34913x1_2 : Sum (candidate 34913) 193 29 (-1314) := checked (by decide +kernel)
private theorem s34913x0_2 : Sum (candidate 34913) 1 221 (-1621) := join (a:=1) (n:=192) (m:=29) (z:=(-307)) (w:=(-1314)) s34913x0_1 s34913x1_2
private theorem p34913x0_1 : Sum (page 34913) 0 32 26388 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34913x1_2 : Sum (page 34913) 32 32 (-21247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34913x0_2 : Sum (page 34913) 0 64 5141 := join (a:=0) (n:=32) (m:=32) (z:=26388) (w:=(-21247)) p34913x0_1 p34913x1_2
private theorem p34913x2_3 : Sum (page 34913) 64 32 (-27160) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34913x3_4 : Sum (page 34913) 96 30 33144 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34913x2_4 : Sum (page 34913) 64 62 5984 := join (a:=64) (n:=32) (m:=30) (z:=(-27160)) (w:=33144) p34913x2_3 p34913x3_4
private theorem p34913x0_4 : Sum (page 34913) 0 126 11125 := join (a:=0) (n:=64) (m:=62) (z:=5141) (w:=5984) p34913x0_2 p34913x2_4
private theorem r34913 : Mixed 34913 34914 := rect_one (certify (K:=221) (blocks:=126) (s:=(-1621)) (t:=11125) (by decide +kernel) s34913x0_2 p34913x0_4 (by decide +kernel))
private theorem g34913 : Mixed 34914 34919 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s34919x0_1 : Sum (candidate 34919) 1 192 (-328) := checked (by decide +kernel)
private theorem s34919x1_2 : Sum (candidate 34919) 193 29 (-1340) := checked (by decide +kernel)
private theorem s34919x0_2 : Sum (candidate 34919) 1 221 (-1668) := join (a:=1) (n:=192) (m:=29) (z:=(-328)) (w:=(-1340)) s34919x0_1 s34919x1_2
private theorem p34919x0_1 : Sum (page 34919) 0 32 26359 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34919x1_2 : Sum (page 34919) 32 32 (-21237) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34919x0_2 : Sum (page 34919) 0 64 5122 := join (a:=0) (n:=32) (m:=32) (z:=26359) (w:=(-21237)) p34919x0_1 p34919x1_2
private theorem p34919x2_3 : Sum (page 34919) 64 32 (-27121) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34919x3_4 : Sum (page 34919) 96 30 33171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34919x2_4 : Sum (page 34919) 64 62 6050 := join (a:=64) (n:=32) (m:=30) (z:=(-27121)) (w:=33171) p34919x2_3 p34919x3_4
private theorem p34919x0_4 : Sum (page 34919) 0 126 11172 := join (a:=0) (n:=64) (m:=62) (z:=5122) (w:=6050) p34919x0_2 p34919x2_4
private theorem r34919 : Mixed 34919 34920 := rect_one (certify (K:=221) (blocks:=126) (s:=(-1668)) (t:=11172) (by decide +kernel) s34919x0_2 p34919x0_4 (by decide +kernel))
private theorem g34919 : Mixed 34920 34939 := from_sparse (skip_interval (n:=19) (w:=0x86208018096a040680812101a8083204018085e08) (by decide +kernel))
private theorem s34939x0_1 : Sum (candidate 34939) 1 192 (-222) := checked (by decide +kernel)
private theorem s34939x1_2 : Sum (candidate 34939) 193 29 (-1380) := checked (by decide +kernel)
private theorem s34939x0_2 : Sum (candidate 34939) 1 221 (-1602) := join (a:=1) (n:=192) (m:=29) (z:=(-222)) (w:=(-1380)) s34939x0_1 s34939x1_2
private theorem p34939x0_1 : Sum (page 34939) 0 32 26370 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34939x1_2 : Sum (page 34939) 32 32 (-21297) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34939x0_2 : Sum (page 34939) 0 64 5073 := join (a:=0) (n:=32) (m:=32) (z:=26370) (w:=(-21297)) p34939x0_1 p34939x1_2
private theorem p34939x2_3 : Sum (page 34939) 64 32 (-27100) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34939x3_4 : Sum (page 34939) 96 30 33133 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34939x2_4 : Sum (page 34939) 64 62 6033 := join (a:=64) (n:=32) (m:=30) (z:=(-27100)) (w:=33133) p34939x2_3 p34939x3_4
private theorem p34939x0_4 : Sum (page 34939) 0 126 11106 := join (a:=0) (n:=64) (m:=62) (z:=5073) (w:=6033) p34939x0_2 p34939x2_4
private theorem r34939 : Mixed 34939 34940 := rect_one (certify (K:=221) (blocks:=126) (s:=(-1602)) (t:=11106) (by decide +kernel) s34939x0_2 p34939x0_4 (by decide +kernel))
private theorem g34939 : Mixed 34940 34949 := from_sparse (skip_interval (n:=9) (w:=0x4048080a80298080604) (by decide +kernel))
private theorem s34949x0_1 : Sum (candidate 34949) 1 192 (-200) := checked (by decide +kernel)
private theorem s34949x1_2 : Sum (candidate 34949) 193 29 (-1368) := checked (by decide +kernel)
private theorem s34949x0_2 : Sum (candidate 34949) 1 221 (-1568) := join (a:=1) (n:=192) (m:=29) (z:=(-200)) (w:=(-1368)) s34949x0_1 s34949x1_2
private theorem p34949x0_1 : Sum (page 34949) 0 32 26320 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34949x1_2 : Sum (page 34949) 32 32 (-21235) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34949x0_2 : Sum (page 34949) 0 64 5085 := join (a:=0) (n:=32) (m:=32) (z:=26320) (w:=(-21235)) p34949x0_1 p34949x1_2
private theorem p34949x2_3 : Sum (page 34949) 64 32 (-27082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34949x3_4 : Sum (page 34949) 96 30 33069 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34949x2_4 : Sum (page 34949) 64 62 5987 := join (a:=64) (n:=32) (m:=30) (z:=(-27082)) (w:=33069) p34949x2_3 p34949x3_4
private theorem p34949x0_4 : Sum (page 34949) 0 126 11072 := join (a:=0) (n:=64) (m:=62) (z:=5085) (w:=5987) p34949x0_2 p34949x2_4
private theorem r34949 : Mixed 34949 34950 := rect_one (certify (K:=221) (blocks:=126) (s:=(-1568)) (t:=11072) (by decide +kernel) s34949x0_2 p34949x0_4 (by decide +kernel))
private theorem g34949 : Mixed 34950 34961 := from_sparse (skip_interval (n:=11) (w:=0x400602068100a02018200e02) (by decide +kernel))
private theorem s34961x0_1 : Sum (candidate 34961) 1 192 (-195) := checked (by decide +kernel)
private theorem s34961x1_2 : Sum (candidate 34961) 193 29 (-1384) := checked (by decide +kernel)
private theorem s34961x0_2 : Sum (candidate 34961) 1 221 (-1579) := join (a:=1) (n:=192) (m:=29) (z:=(-195)) (w:=(-1384)) s34961x0_1 s34961x1_2
private theorem p34961x0_1 : Sum (page 34961) 0 32 26313 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34961x1_2 : Sum (page 34961) 32 32 (-21170) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34961x0_2 : Sum (page 34961) 0 64 5143 := join (a:=0) (n:=32) (m:=32) (z:=26313) (w:=(-21170)) p34961x0_1 p34961x1_2
private theorem p34961x2_3 : Sum (page 34961) 64 32 (-27108) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34961x3_4 : Sum (page 34961) 96 30 33048 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34961x2_4 : Sum (page 34961) 64 62 5940 := join (a:=64) (n:=32) (m:=30) (z:=(-27108)) (w:=33048) p34961x2_3 p34961x3_4
private theorem p34961x0_4 : Sum (page 34961) 0 126 11083 := join (a:=0) (n:=64) (m:=62) (z:=5143) (w:=5940) p34961x0_2 p34961x2_4
private theorem r34961 : Mixed 34961 34962 := rect_one (certify (K:=221) (blocks:=126) (s:=(-1579)) (t:=11083) (by decide +kernel) s34961x0_2 p34961x0_4 (by decide +kernel))
private theorem g34961 : Mixed 34962 34963 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s34963x0_1 : Sum (candidate 34963) 1 192 (-184) := checked (by decide +kernel)
private theorem s34963x1_2 : Sum (candidate 34963) 193 29 (-1372) := checked (by decide +kernel)
private theorem s34963x0_2 : Sum (candidate 34963) 1 221 (-1556) := join (a:=1) (n:=192) (m:=29) (z:=(-184)) (w:=(-1372)) s34963x0_1 s34963x1_2
private theorem p34963x0_1 : Sum (page 34963) 0 32 26318 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34963x1_2 : Sum (page 34963) 32 32 (-21173) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34963x0_2 : Sum (page 34963) 0 64 5145 := join (a:=0) (n:=32) (m:=32) (z:=26318) (w:=(-21173)) p34963x0_1 p34963x1_2
private theorem p34963x2_3 : Sum (page 34963) 64 32 (-27122) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34963x3_4 : Sum (page 34963) 96 30 33037 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34963x2_4 : Sum (page 34963) 64 62 5915 := join (a:=64) (n:=32) (m:=30) (z:=(-27122)) (w:=33037) p34963x2_3 p34963x3_4
private theorem p34963x0_4 : Sum (page 34963) 0 126 11060 := join (a:=0) (n:=64) (m:=62) (z:=5145) (w:=5915) p34963x0_2 p34963x2_4
private theorem r34963 : Mixed 34963 34964 := rect_one (certify (K:=221) (blocks:=126) (s:=(-1556)) (t:=11060) (by decide +kernel) s34963x0_2 p34963x0_4 (by decide +kernel))
private theorem g34963 : Mixed 34964 34981 := from_sparse (skip_interval (n:=17) (w:=0x40380806200c808520401808f208248083604) (by decide +kernel))
private theorem s34981x0_1 : Sum (candidate 34981) 1 192 (-186) := checked (by decide +kernel)
private theorem s34981x1_2 : Sum (candidate 34981) 193 29 (-1397) := checked (by decide +kernel)
private theorem s34981x0_2 : Sum (candidate 34981) 1 221 (-1583) := join (a:=1) (n:=192) (m:=29) (z:=(-186)) (w:=(-1397)) s34981x0_1 s34981x1_2
private theorem p34981x0_1 : Sum (page 34981) 0 32 26321 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34981x1_2 : Sum (page 34981) 32 32 (-21260) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34981x0_2 : Sum (page 34981) 0 64 5061 := join (a:=0) (n:=32) (m:=32) (z:=26321) (w:=(-21260)) p34981x0_1 p34981x1_2
private theorem p34981x2_3 : Sum (page 34981) 64 32 (-27054) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34981x3_4 : Sum (page 34981) 96 30 33080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p34981x2_4 : Sum (page 34981) 64 62 6026 := join (a:=64) (n:=32) (m:=30) (z:=(-27054)) (w:=33080) p34981x2_3 p34981x3_4
private theorem p34981x0_4 : Sum (page 34981) 0 126 11087 := join (a:=0) (n:=64) (m:=62) (z:=5061) (w:=6026) p34981x0_2 p34981x2_4
private theorem r34981 : Mixed 34981 34982 := rect_one (certify (K:=221) (blocks:=126) (s:=(-1583)) (t:=11087) (by decide +kernel) s34981x0_2 p34981x0_4 (by decide +kernel))
private theorem g34981 : Mixed 34982 35023 := from_sparse (skip_interval (n:=41) (w:=0x2038103602308200a02018113a02069000602028102202048203e02278100602038401602018107602028201202) (by decide +kernel))
private theorem s35023x0_1 : Sum (candidate 35023) 1 192 (-257) := checked (by decide +kernel)
private theorem s35023x1_2 : Sum (candidate 35023) 193 29 (-1298) := checked (by decide +kernel)
private theorem s35023x0_2 : Sum (candidate 35023) 1 221 (-1555) := join (a:=1) (n:=192) (m:=29) (z:=(-257)) (w:=(-1298)) s35023x0_1 s35023x1_2
private theorem p35023x0_1 : Sum (page 35023) 0 32 26307 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35023x1_2 : Sum (page 35023) 32 32 (-21220) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35023x0_2 : Sum (page 35023) 0 64 5087 := join (a:=0) (n:=32) (m:=32) (z:=26307) (w:=(-21220)) p35023x0_1 p35023x1_2
private theorem p35023x2_3 : Sum (page 35023) 64 32 (-27083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35023x3_4 : Sum (page 35023) 96 30 33055 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35023x2_4 : Sum (page 35023) 64 62 5972 := join (a:=64) (n:=32) (m:=30) (z:=(-27083)) (w:=33055) p35023x2_3 p35023x3_4
private theorem p35023x0_4 : Sum (page 35023) 0 126 11059 := join (a:=0) (n:=64) (m:=62) (z:=5087) (w:=5972) p35023x0_2 p35023x2_4
private theorem r35023 : Mixed 35023 35024 := rect_one (certify (K:=221) (blocks:=126) (s:=(-1555)) (t:=11059) (by decide +kernel) s35023x0_2 p35023x0_4 (by decide +kernel))
private theorem g35023 : Mixed 35024 35027 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s35027x0_1 : Sum (candidate 35027) 1 192 (-285) := checked (by decide +kernel)
private theorem s35027x1_2 : Sum (candidate 35027) 193 29 (-1287) := checked (by decide +kernel)
private theorem s35027x0_2 : Sum (candidate 35027) 1 221 (-1572) := join (a:=1) (n:=192) (m:=29) (z:=(-285)) (w:=(-1287)) s35027x0_1 s35027x1_2
private theorem p35027x0_1 : Sum (page 35027) 0 32 26283 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35027x1_2 : Sum (page 35027) 32 32 (-21200) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35027x0_2 : Sum (page 35027) 0 64 5083 := join (a:=0) (n:=32) (m:=32) (z:=26283) (w:=(-21200)) p35027x0_1 p35027x1_2
private theorem p35027x2_3 : Sum (page 35027) 64 32 (-27056) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35027x3_4 : Sum (page 35027) 96 30 33049 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35027x2_4 : Sum (page 35027) 64 62 5993 := join (a:=64) (n:=32) (m:=30) (z:=(-27056)) (w:=33049) p35027x2_3 p35027x3_4
private theorem p35027x0_4 : Sum (page 35027) 0 126 11076 := join (a:=0) (n:=64) (m:=62) (z:=5083) (w:=5993) p35027x0_2 p35027x2_4
private theorem r35027 : Mixed 35027 35028 := rect_one (certify (K:=221) (blocks:=126) (s:=(-1572)) (t:=11076) (by decide +kernel) s35027x0_2 p35027x0_4 (by decide +kernel))
private theorem g35027 : Mixed 35028 35051 := from_sparse (skip_interval (n:=23) (w:=0x80608328080a04018088620128081204028086a08018082e04) (by decide +kernel))
private theorem s35051x0_1 : Sum (candidate 35051) 1 192 (-312) := checked (by decide +kernel)
private theorem s35051x1_2 : Sum (candidate 35051) 193 29 (-1278) := checked (by decide +kernel)
private theorem s35051x0_2 : Sum (candidate 35051) 1 221 (-1590) := join (a:=1) (n:=192) (m:=29) (z:=(-312)) (w:=(-1278)) s35051x0_1 s35051x1_2
private theorem p35051x0_1 : Sum (page 35051) 0 32 26248 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35051x1_2 : Sum (page 35051) 32 32 (-21149) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35051x0_2 : Sum (page 35051) 0 64 5099 := join (a:=0) (n:=32) (m:=32) (z:=26248) (w:=(-21149)) p35051x0_1 p35051x1_2
private theorem p35051x2_3 : Sum (page 35051) 64 32 (-26992) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35051x3_4 : Sum (page 35051) 96 30 32987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35051x2_4 : Sum (page 35051) 64 62 5995 := join (a:=64) (n:=32) (m:=30) (z:=(-26992)) (w:=32987) p35051x2_3 p35051x3_4
private theorem p35051x0_4 : Sum (page 35051) 0 126 11094 := join (a:=0) (n:=64) (m:=62) (z:=5099) (w:=5995) p35051x0_2 p35051x2_4
private theorem r35051 : Mixed 35051 35052 := rect_one (certify (K:=221) (blocks:=126) (s:=(-1590)) (t:=11094) (by decide +kernel) s35051x0_2 p35051x0_4 (by decide +kernel))
private theorem g35051 : Mixed 35052 35053 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s35053x0_1 : Sum (candidate 35053) 1 192 (-334) := checked (by decide +kernel)
private theorem s35053x1_2 : Sum (candidate 35053) 193 29 (-1281) := checked (by decide +kernel)
private theorem s35053x0_2 : Sum (candidate 35053) 1 221 (-1615) := join (a:=1) (n:=192) (m:=29) (z:=(-334)) (w:=(-1281)) s35053x0_1 s35053x1_2
private theorem p35053x0_1 : Sum (page 35053) 0 32 26264 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35053x1_2 : Sum (page 35053) 32 32 (-21161) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35053x0_2 : Sum (page 35053) 0 64 5103 := join (a:=0) (n:=32) (m:=32) (z:=26264) (w:=(-21161)) p35053x0_1 p35053x1_2
private theorem p35053x2_3 : Sum (page 35053) 64 32 (-26981) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35053x3_4 : Sum (page 35053) 96 30 32997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35053x2_4 : Sum (page 35053) 64 62 6016 := join (a:=64) (n:=32) (m:=30) (z:=(-26981)) (w:=32997) p35053x2_3 p35053x3_4
private theorem p35053x0_4 : Sum (page 35053) 0 126 11119 := join (a:=0) (n:=64) (m:=62) (z:=5103) (w:=6016) p35053x0_2 p35053x2_4
private theorem r35053 : Mixed 35053 35054 := rect_one (certify (K:=221) (blocks:=126) (s:=(-1615)) (t:=11119) (by decide +kernel) s35053x0_2 p35053x0_4 (by decide +kernel))
private theorem g35053 : Mixed 35054 35059 := from_sparse (skip_interval (n:=5) (w:=0x2058401202) (by decide +kernel))
private theorem s35059x0_1 : Sum (candidate 35059) 1 192 (-299) := checked (by decide +kernel)
private theorem s35059x1_2 : Sum (candidate 35059) 193 29 (-1272) := checked (by decide +kernel)
private theorem s35059x0_2 : Sum (candidate 35059) 1 221 (-1571) := join (a:=1) (n:=192) (m:=29) (z:=(-299)) (w:=(-1272)) s35059x0_1 s35059x1_2
private theorem p35059x0_1 : Sum (page 35059) 0 32 26253 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35059x1_2 : Sum (page 35059) 32 32 (-21198) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35059x0_2 : Sum (page 35059) 0 64 5055 := join (a:=0) (n:=32) (m:=32) (z:=26253) (w:=(-21198)) p35059x0_1 p35059x1_2
private theorem p35059x2_3 : Sum (page 35059) 64 32 (-27007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35059x3_4 : Sum (page 35059) 96 30 33027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35059x2_4 : Sum (page 35059) 64 62 6020 := join (a:=64) (n:=32) (m:=30) (z:=(-27007)) (w:=33027) p35059x2_3 p35059x3_4
private theorem p35059x0_4 : Sum (page 35059) 0 126 11075 := join (a:=0) (n:=64) (m:=62) (z:=5055) (w:=6020) p35059x0_2 p35059x2_4
private theorem r35059 : Mixed 35059 35060 := rect_one (certify (K:=221) (blocks:=126) (s:=(-1571)) (t:=11075) (by decide +kernel) s35059x0_2 p35059x0_4 (by decide +kernel))
private theorem g35059 : Mixed 35060 35069 := from_sparse (skip_interval (n:=9) (w:=0x4018080a08038080604) (by decide +kernel))
private theorem s35069x0_1 : Sum (candidate 35069) 1 192 (-353) := checked (by decide +kernel)
private theorem s35069x1_2 : Sum (candidate 35069) 193 29 (-1295) := checked (by decide +kernel)
private theorem s35069x0_2 : Sum (candidate 35069) 1 221 (-1648) := join (a:=1) (n:=192) (m:=29) (z:=(-353)) (w:=(-1295)) s35069x0_1 s35069x1_2
private theorem p35069x0_1 : Sum (page 35069) 0 32 26294 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35069x1_2 : Sum (page 35069) 32 32 (-21155) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35069x0_2 : Sum (page 35069) 0 64 5139 := join (a:=0) (n:=32) (m:=32) (z:=26294) (w:=(-21155)) p35069x0_1 p35069x1_2
private theorem p35069x2_3 : Sum (page 35069) 64 32 (-26963) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35069x3_4 : Sum (page 35069) 96 30 32976 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35069x2_4 : Sum (page 35069) 64 62 6013 := join (a:=64) (n:=32) (m:=30) (z:=(-26963)) (w:=32976) p35069x2_3 p35069x3_4
private theorem p35069x0_4 : Sum (page 35069) 0 126 11152 := join (a:=0) (n:=64) (m:=62) (z:=5139) (w:=6013) p35069x0_2 p35069x2_4
private theorem r35069 : Mixed 35069 35070 := rect_one (certify (K:=221) (blocks:=126) (s:=(-1648)) (t:=11152) (by decide +kernel) s35069x0_2 p35069x0_4 (by decide +kernel))
private theorem g35069 : Mixed 35070 35081 := from_sparse (skip_interval (n:=11) (w:=0x20060203810320228a242202) (by decide +kernel))
private theorem s35081x0_1 : Sum (candidate 35081) 1 192 (-343) := checked (by decide +kernel)
private theorem s35081x1_2 : Sum (candidate 35081) 193 28 (-1284) := checked (by decide +kernel)
private theorem s35081x0_2 : Sum (candidate 35081) 1 220 (-1627) := join (a:=1) (n:=192) (m:=28) (z:=(-343)) (w:=(-1284)) s35081x0_1 s35081x1_2
private theorem p35081x0_1 : Sum (page 35081) 0 32 26211 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35081x1_2 : Sum (page 35081) 32 32 (-21109) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35081x0_2 : Sum (page 35081) 0 64 5102 := join (a:=0) (n:=32) (m:=32) (z:=26211) (w:=(-21109)) p35081x0_1 p35081x1_2
private theorem p35081x2_3 : Sum (page 35081) 64 32 (-26958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35081x3_4 : Sum (page 35081) 96 30 32944 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35081x2_4 : Sum (page 35081) 64 62 5986 := join (a:=64) (n:=32) (m:=30) (z:=(-26958)) (w:=32944) p35081x2_3 p35081x3_4
private theorem p35081x0_4 : Sum (page 35081) 0 126 11088 := join (a:=0) (n:=64) (m:=62) (z:=5102) (w:=5986) p35081x0_2 p35081x2_4
private theorem r35081 : Mixed 35081 35082 := rect_one (certify (K:=220) (blocks:=126) (s:=(-1627)) (t:=11088) (by decide +kernel) s35081x0_2 p35081x0_4 (by decide +kernel))
private theorem g35081 : Mixed 35082 35083 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s35083x0_1 : Sum (candidate 35083) 1 192 (-274) := checked (by decide +kernel)
private theorem s35083x1_2 : Sum (candidate 35083) 193 28 (-1310) := checked (by decide +kernel)
private theorem s35083x0_2 : Sum (candidate 35083) 1 220 (-1584) := join (a:=1) (n:=192) (m:=28) (z:=(-274)) (w:=(-1310)) s35083x0_1 s35083x1_2
private theorem p35083x0_1 : Sum (page 35083) 0 32 26200 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35083x1_2 : Sum (page 35083) 32 32 (-21146) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35083x0_2 : Sum (page 35083) 0 64 5054 := join (a:=0) (n:=32) (m:=32) (z:=26200) (w:=(-21146)) p35083x0_1 p35083x1_2
private theorem p35083x2_3 : Sum (page 35083) 64 32 (-26972) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35083x3_4 : Sum (page 35083) 96 30 32963 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35083x2_4 : Sum (page 35083) 64 62 5991 := join (a:=64) (n:=32) (m:=30) (z:=(-26972)) (w:=32963) p35083x2_3 p35083x3_4
private theorem p35083x0_4 : Sum (page 35083) 0 126 11045 := join (a:=0) (n:=64) (m:=62) (z:=5054) (w:=5991) p35083x0_2 p35083x2_4
private theorem r35083 : Mixed 35083 35084 := rect_one (certify (K:=220) (blocks:=126) (s:=(-1584)) (t:=11045) (by decide +kernel) s35083x0_2 p35083x0_4 (by decide +kernel))
private theorem g35083 : Mixed 35084 35089 := from_sparse (skip_interval (n:=5) (w:=0x10068080604) (by decide +kernel))
private theorem s35089x0_1 : Sum (candidate 35089) 1 192 (-265) := checked (by decide +kernel)
private theorem s35089x1_2 : Sum (candidate 35089) 193 28 (-1319) := checked (by decide +kernel)
private theorem s35089x0_2 : Sum (candidate 35089) 1 220 (-1584) := join (a:=1) (n:=192) (m:=28) (z:=(-265)) (w:=(-1319)) s35089x0_1 s35089x1_2
private theorem p35089x0_1 : Sum (page 35089) 0 32 26286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35089x1_2 : Sum (page 35089) 32 32 (-21143) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35089x0_2 : Sum (page 35089) 0 64 5143 := join (a:=0) (n:=32) (m:=32) (z:=26286) (w:=(-21143)) p35089x0_1 p35089x1_2
private theorem p35089x2_3 : Sum (page 35089) 64 32 (-27040) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35089x3_4 : Sum (page 35089) 96 30 32942 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35089x2_4 : Sum (page 35089) 64 62 5902 := join (a:=64) (n:=32) (m:=30) (z:=(-27040)) (w:=32942) p35089x2_3 p35089x3_4
private theorem p35089x0_4 : Sum (page 35089) 0 126 11045 := join (a:=0) (n:=64) (m:=62) (z:=5143) (w:=5902) p35089x0_2 p35089x2_4
private theorem r35089 : Mixed 35089 35090 := rect_one (certify (K:=220) (blocks:=126) (s:=(-1584)) (t:=11045) (by decide +kernel) s35089x0_2 p35089x0_4 (by decide +kernel))
private theorem g35089 : Mixed 35090 35099 := from_sparse (skip_interval (n:=9) (w:=0x2018200a02098101202) (by decide +kernel))
private theorem s35099x0_1 : Sum (candidate 35099) 1 192 (-183) := checked (by decide +kernel)
private theorem s35099x1_2 : Sum (candidate 35099) 193 28 (-1344) := checked (by decide +kernel)
private theorem s35099x0_2 : Sum (candidate 35099) 1 220 (-1527) := join (a:=1) (n:=192) (m:=28) (z:=(-183)) (w:=(-1344)) s35099x0_1 s35099x1_2
private theorem p35099x0_1 : Sum (page 35099) 0 32 26239 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35099x1_2 : Sum (page 35099) 32 32 (-21140) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35099x0_2 : Sum (page 35099) 0 64 5099 := join (a:=0) (n:=32) (m:=32) (z:=26239) (w:=(-21140)) p35099x0_1 p35099x1_2
private theorem p35099x2_3 : Sum (page 35099) 64 32 (-27031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35099x3_4 : Sum (page 35099) 96 30 32920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35099x2_4 : Sum (page 35099) 64 62 5889 := join (a:=64) (n:=32) (m:=30) (z:=(-27031)) (w:=32920) p35099x2_3 p35099x3_4
private theorem p35099x0_4 : Sum (page 35099) 0 126 10988 := join (a:=0) (n:=64) (m:=62) (z:=5099) (w:=5889) p35099x0_2 p35099x2_4
private theorem r35099 : Mixed 35099 35100 := rect_one (certify (K:=220) (blocks:=126) (s:=(-1527)) (t:=10988) (by decide +kernel) s35099x0_2 p35099x0_4 (by decide +kernel))
private theorem g35099 : Mixed 35100 35107 := from_sparse (skip_interval (n:=7) (w:=0x80a20018081604) (by decide +kernel))
private theorem s35107x0_1 : Sum (candidate 35107) 1 192 (-202) := checked (by decide +kernel)
private theorem s35107x1_2 : Sum (candidate 35107) 193 28 (-1323) := checked (by decide +kernel)
private theorem s35107x0_2 : Sum (candidate 35107) 1 220 (-1525) := join (a:=1) (n:=192) (m:=28) (z:=(-202)) (w:=(-1323)) s35107x0_1 s35107x1_2
private theorem p35107x0_1 : Sum (page 35107) 0 32 26207 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35107x1_2 : Sum (page 35107) 32 32 (-21100) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35107x0_2 : Sum (page 35107) 0 64 5107 := join (a:=0) (n:=32) (m:=32) (z:=26207) (w:=(-21100)) p35107x0_1 p35107x1_2
private theorem p35107x2_3 : Sum (page 35107) 64 32 (-27036) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35107x3_4 : Sum (page 35107) 96 30 32915 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35107x2_4 : Sum (page 35107) 64 62 5879 := join (a:=64) (n:=32) (m:=30) (z:=(-27036)) (w:=32915) p35107x2_3 p35107x3_4
private theorem p35107x0_4 : Sum (page 35107) 0 126 10986 := join (a:=0) (n:=64) (m:=62) (z:=5107) (w:=5879) p35107x0_2 p35107x2_4
private theorem r35107 : Mixed 35107 35108 := rect_one (certify (K:=220) (blocks:=126) (s:=(-1525)) (t:=10986) (by decide +kernel) s35107x0_2 p35107x0_4 (by decide +kernel))
private theorem g35107 : Mixed 35108 35111 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s35111x0_1 : Sum (candidate 35111) 1 192 (-186) := checked (by decide +kernel)
private theorem s35111x1_2 : Sum (candidate 35111) 193 28 (-1304) := checked (by decide +kernel)
private theorem s35111x0_2 : Sum (candidate 35111) 1 220 (-1490) := join (a:=1) (n:=192) (m:=28) (z:=(-186)) (w:=(-1304)) s35111x0_1 s35111x1_2
private theorem p35111x0_1 : Sum (page 35111) 0 32 26209 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35111x1_2 : Sum (page 35111) 32 32 (-21148) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35111x0_2 : Sum (page 35111) 0 64 5061 := join (a:=0) (n:=32) (m:=32) (z:=26209) (w:=(-21148)) p35111x0_1 p35111x1_2
private theorem p35111x2_3 : Sum (page 35111) 64 32 (-27016) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35111x3_4 : Sum (page 35111) 96 30 32906 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35111x2_4 : Sum (page 35111) 64 62 5890 := join (a:=64) (n:=32) (m:=30) (z:=(-27016)) (w:=32906) p35111x2_3 p35111x3_4
private theorem p35111x0_4 : Sum (page 35111) 0 126 10951 := join (a:=0) (n:=64) (m:=62) (z:=5061) (w:=5890) p35111x0_2 p35111x2_4
private theorem r35111 : Mixed 35111 35112 := rect_one (certify (K:=220) (blocks:=126) (s:=(-1490)) (t:=10951) (by decide +kernel) s35111x0_2 p35111x0_4 (by decide +kernel))
private theorem g35111 : Mixed 35112 35117 := from_sparse (skip_interval (n:=5) (w:=0x4018081a08) (by decide +kernel))
private theorem s35117x0_1 : Sum (candidate 35117) 1 192 (-256) := checked (by decide +kernel)
private theorem s35117x1_2 : Sum (candidate 35117) 193 28 (-1287) := checked (by decide +kernel)
private theorem s35117x0_2 : Sum (candidate 35117) 1 220 (-1543) := join (a:=1) (n:=192) (m:=28) (z:=(-256)) (w:=(-1287)) s35117x0_1 s35117x1_2
private theorem p35117x0_1 : Sum (page 35117) 0 32 26175 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35117x1_2 : Sum (page 35117) 32 32 (-21140) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35117x0_2 : Sum (page 35117) 0 64 5035 := join (a:=0) (n:=32) (m:=32) (z:=26175) (w:=(-21140)) p35117x0_1 p35117x1_2
private theorem p35117x2_3 : Sum (page 35117) 64 32 (-26985) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35117x3_4 : Sum (page 35117) 96 30 32954 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35117x2_4 : Sum (page 35117) 64 62 5969 := join (a:=64) (n:=32) (m:=30) (z:=(-26985)) (w:=32954) p35117x2_3 p35117x3_4
private theorem p35117x0_4 : Sum (page 35117) 0 126 11004 := join (a:=0) (n:=64) (m:=62) (z:=5035) (w:=5969) p35117x0_2 p35117x2_4
private theorem r35117 : Mixed 35117 35118 := rect_one (certify (K:=220) (blocks:=126) (s:=(-1543)) (t:=11004) (by decide +kernel) s35117x0_2 p35117x0_4 (by decide +kernel))
private theorem g35117 : Mixed 35118 35129 := from_sparse (skip_interval (n:=11) (w:=0x2036023e8101602018400e02) (by decide +kernel))
private theorem s35129x0_1 : Sum (candidate 35129) 1 192 (-289) := checked (by decide +kernel)
private theorem s35129x1_2 : Sum (candidate 35129) 193 28 (-1324) := checked (by decide +kernel)
private theorem s35129x0_2 : Sum (candidate 35129) 1 220 (-1613) := join (a:=1) (n:=192) (m:=28) (z:=(-289)) (w:=(-1324)) s35129x0_1 s35129x1_2
private theorem p35129x0_1 : Sum (page 35129) 0 32 26242 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35129x1_2 : Sum (page 35129) 32 32 (-21153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35129x0_2 : Sum (page 35129) 0 64 5089 := join (a:=0) (n:=32) (m:=32) (z:=26242) (w:=(-21153)) p35129x0_1 p35129x1_2
private theorem p35129x2_3 : Sum (page 35129) 64 32 (-26960) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35129x3_4 : Sum (page 35129) 96 30 32945 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35129x2_4 : Sum (page 35129) 64 62 5985 := join (a:=64) (n:=32) (m:=30) (z:=(-26960)) (w:=32945) p35129x2_3 p35129x3_4
private theorem p35129x0_4 : Sum (page 35129) 0 126 11074 := join (a:=0) (n:=64) (m:=62) (z:=5089) (w:=5985) p35129x0_2 p35129x2_4
private theorem r35129 : Mixed 35129 35130 := rect_one (certify (K:=220) (blocks:=126) (s:=(-1613)) (t:=11074) (by decide +kernel) s35129x0_2 p35129x0_4 (by decide +kernel))
private theorem g35129 : Mixed 35130 35141 := from_sparse (skip_interval (n:=11) (w:=0x100602149000a02018102602) (by decide +kernel))
private theorem s35141x0_1 : Sum (candidate 35141) 1 192 (-298) := checked (by decide +kernel)
private theorem s35141x1_2 : Sum (candidate 35141) 193 28 (-1327) := checked (by decide +kernel)
private theorem s35141x0_2 : Sum (candidate 35141) 1 220 (-1625) := join (a:=1) (n:=192) (m:=28) (z:=(-298)) (w:=(-1327)) s35141x0_1 s35141x1_2
private theorem p35141x0_1 : Sum (page 35141) 0 32 26154 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35141x1_2 : Sum (page 35141) 32 32 (-21099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35141x0_2 : Sum (page 35141) 0 64 5055 := join (a:=0) (n:=32) (m:=32) (z:=26154) (w:=(-21099)) p35141x0_1 p35141x1_2
private theorem p35141x2_3 : Sum (page 35141) 64 32 (-26926) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35141x3_4 : Sum (page 35141) 96 30 32957 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35141x2_4 : Sum (page 35141) 64 62 6031 := join (a:=64) (n:=32) (m:=30) (z:=(-26926)) (w:=32957) p35141x2_3 p35141x3_4
private theorem p35141x0_4 : Sum (page 35141) 0 126 11086 := join (a:=0) (n:=64) (m:=62) (z:=5055) (w:=6031) p35141x0_2 p35141x2_4
private theorem r35141 : Mixed 35141 35142 := rect_one (certify (K:=220) (blocks:=126) (s:=(-1625)) (t:=11086) (by decide +kernel) s35141x0_2 p35141x0_4 (by decide +kernel))
private theorem g35141 : Mixed 35142 35149 := from_sparse (skip_interval (n:=7) (w:=0x100e0204820e202) (by decide +kernel))
private theorem s35149x0_1 : Sum (candidate 35149) 1 192 (-404) := checked (by decide +kernel)
private theorem s35149x1_2 : Sum (candidate 35149) 193 30 (-1192) := checked (by decide +kernel)
private theorem s35149x0_2 : Sum (candidate 35149) 1 222 (-1596) := join (a:=1) (n:=192) (m:=30) (z:=(-404)) (w:=(-1192)) s35149x0_1 s35149x1_2
private theorem p35149x0_1 : Sum (page 35149) 0 32 26122 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35149x1_2 : Sum (page 35149) 32 32 (-21031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35149x0_2 : Sum (page 35149) 0 64 5091 := join (a:=0) (n:=32) (m:=32) (z:=26122) (w:=(-21031)) p35149x0_1 p35149x1_2
private theorem p35149x2_3 : Sum (page 35149) 64 32 (-26858) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35149x3_4 : Sum (page 35149) 96 29 37350 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35149x2_4 : Sum (page 35149) 64 61 10492 := join (a:=64) (n:=32) (m:=29) (z:=(-26858)) (w:=37350) p35149x2_3 p35149x3_4
private theorem p35149x0_4 : Sum (page 35149) 0 125 15583 := join (a:=0) (n:=64) (m:=61) (z:=5091) (w:=10492) p35149x0_2 p35149x2_4
private theorem r35149 : Mixed 35149 35150 := rect_one (certify (K:=222) (blocks:=125) (s:=(-1596)) (t:=15583) (by decide +kernel) s35149x0_2 p35149x0_4 (by decide +kernel))
private theorem g35149 : Mixed 35150 35153 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s35153x0_1 : Sum (candidate 35153) 1 192 (-395) := checked (by decide +kernel)
private theorem s35153x1_2 : Sum (candidate 35153) 193 30 (-1181) := checked (by decide +kernel)
private theorem s35153x0_2 : Sum (candidate 35153) 1 222 (-1576) := join (a:=1) (n:=192) (m:=30) (z:=(-395)) (w:=(-1181)) s35153x0_1 s35153x1_2
private theorem p35153x0_1 : Sum (page 35153) 0 32 26196 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35153x1_2 : Sum (page 35153) 32 32 (-21072) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35153x0_2 : Sum (page 35153) 0 64 5124 := join (a:=0) (n:=32) (m:=32) (z:=26196) (w:=(-21072)) p35153x0_1 p35153x1_2
private theorem p35153x2_3 : Sum (page 35153) 64 32 (-26881) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35153x3_4 : Sum (page 35153) 96 29 37320 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35153x2_4 : Sum (page 35153) 64 61 10439 := join (a:=64) (n:=32) (m:=29) (z:=(-26881)) (w:=37320) p35153x2_3 p35153x3_4
private theorem p35153x0_4 : Sum (page 35153) 0 125 15563 := join (a:=0) (n:=64) (m:=61) (z:=5124) (w:=10439) p35153x0_2 p35153x2_4
private theorem r35153 : Mixed 35153 35154 := rect_one (certify (K:=222) (blocks:=125) (s:=(-1576)) (t:=15563) (by decide +kernel) s35153x0_2 p35153x0_4 (by decide +kernel))
private theorem g35153 : Mixed 35154 35159 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s35159x0_1 : Sum (candidate 35159) 1 192 (-319) := checked (by decide +kernel)
private theorem s35159x1_2 : Sum (candidate 35159) 193 30 (-1174) := checked (by decide +kernel)
private theorem s35159x0_2 : Sum (candidate 35159) 1 222 (-1493) := join (a:=1) (n:=192) (m:=30) (z:=(-319)) (w:=(-1174)) s35159x0_1 s35159x1_2
private theorem p35159x0_1 : Sum (page 35159) 0 32 26230 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35159x1_2 : Sum (page 35159) 32 32 (-21114) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35159x0_2 : Sum (page 35159) 0 64 5116 := join (a:=0) (n:=32) (m:=32) (z:=26230) (w:=(-21114)) p35159x0_1 p35159x1_2
private theorem p35159x2_3 : Sum (page 35159) 64 32 (-26923) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35159x3_4 : Sum (page 35159) 96 29 37287 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35159x2_4 : Sum (page 35159) 64 61 10364 := join (a:=64) (n:=32) (m:=29) (z:=(-26923)) (w:=37287) p35159x2_3 p35159x3_4
private theorem p35159x0_4 : Sum (page 35159) 0 125 15480 := join (a:=0) (n:=64) (m:=61) (z:=5116) (w:=10364) p35159x0_2 p35159x2_4
private theorem r35159 : Mixed 35159 35160 := rect_one (certify (K:=222) (blocks:=125) (s:=(-1493)) (t:=15480) (by decide +kernel) s35159x0_2 p35159x0_4 (by decide +kernel))
private theorem g35159 : Mixed 35160 35171 := from_sparse (skip_interval (n:=11) (w:=0x80620058080a04048080e08) (by decide +kernel))
private theorem s35171x0_1 : Sum (candidate 35171) 1 192 (-366) := checked (by decide +kernel)
private theorem s35171x1_2 : Sum (candidate 35171) 193 30 (-1174) := checked (by decide +kernel)
private theorem s35171x0_2 : Sum (candidate 35171) 1 222 (-1540) := join (a:=1) (n:=192) (m:=30) (z:=(-366)) (w:=(-1174)) s35171x0_1 s35171x1_2
private theorem p35171x0_1 : Sum (page 35171) 0 32 26194 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35171x1_2 : Sum (page 35171) 32 32 (-21058) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35171x0_2 : Sum (page 35171) 0 64 5136 := join (a:=0) (n:=32) (m:=32) (z:=26194) (w:=(-21058)) p35171x0_1 p35171x1_2
private theorem p35171x2_3 : Sum (page 35171) 64 32 (-26899) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35171x3_4 : Sum (page 35171) 96 29 37290 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35171x2_4 : Sum (page 35171) 64 61 10391 := join (a:=64) (n:=32) (m:=29) (z:=(-26899)) (w:=37290) p35171x2_3 p35171x3_4
private theorem p35171x0_4 : Sum (page 35171) 0 125 15527 := join (a:=0) (n:=64) (m:=61) (z:=5136) (w:=10391) p35171x0_2 p35171x2_4
private theorem r35171 : Mixed 35171 35172 := rect_one (certify (K:=222) (blocks:=125) (s:=(-1540)) (t:=15527) (by decide +kernel) s35171x0_2 p35171x0_4 (by decide +kernel))
private theorem g35171 : Mixed 35172 35201 := from_sparse (skip_interval (n:=29) (w:=0x80048087a04028080608068080e04018080a104b80836043f8083a08018082204) (by decide +kernel))
private theorem s35201x0_1 : Sum (candidate 35201) 1 192 (-374) := checked (by decide +kernel)
private theorem s35201x1_2 : Sum (candidate 35201) 193 29 (-1134) := checked (by decide +kernel)
private theorem s35201x0_2 : Sum (candidate 35201) 1 221 (-1508) := join (a:=1) (n:=192) (m:=29) (z:=(-374)) (w:=(-1134)) s35201x0_1 s35201x1_2
private theorem p35201x0_1 : Sum (page 35201) 0 32 26186 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35201x1_2 : Sum (page 35201) 32 32 (-21079) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35201x0_2 : Sum (page 35201) 0 64 5107 := join (a:=0) (n:=32) (m:=32) (z:=26186) (w:=(-21079)) p35201x0_1 p35201x1_2
private theorem p35201x2_3 : Sum (page 35201) 64 32 (-26964) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35201x3_4 : Sum (page 35201) 96 29 37289 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35201x2_4 : Sum (page 35201) 64 61 10325 := join (a:=64) (n:=32) (m:=29) (z:=(-26964)) (w:=37289) p35201x2_3 p35201x3_4
private theorem p35201x0_4 : Sum (page 35201) 0 125 15432 := join (a:=0) (n:=64) (m:=61) (z:=5107) (w:=10325) p35201x0_2 p35201x2_4
private theorem r35201 : Mixed 35201 35202 := rect_one (certify (K:=221) (blocks:=125) (s:=(-1508)) (t:=15432) (by decide +kernel) s35201x0_2 p35201x0_4 (by decide +kernel))
private theorem g35201 : Mixed 35202 35221 := from_sparse (skip_interval (n:=19) (w:=0x105202048400a020b8100602448202202018100e02) (by decide +kernel))
private theorem s35221x0_1 : Sum (candidate 35221) 1 192 (-281) := checked (by decide +kernel)
private theorem s35221x1_2 : Sum (candidate 35221) 193 29 (-1146) := checked (by decide +kernel)
private theorem s35221x0_2 : Sum (candidate 35221) 1 221 (-1427) := join (a:=1) (n:=192) (m:=29) (z:=(-281)) (w:=(-1146)) s35221x0_1 s35221x1_2
private theorem p35221x0_1 : Sum (page 35221) 0 32 26089 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35221x1_2 : Sum (page 35221) 32 32 (-20998) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35221x0_2 : Sum (page 35221) 0 64 5091 := join (a:=0) (n:=32) (m:=32) (z:=26089) (w:=(-20998)) p35221x0_1 p35221x1_2
private theorem p35221x2_3 : Sum (page 35221) 64 32 (-26882) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35221x3_4 : Sum (page 35221) 96 29 37142 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35221x2_4 : Sum (page 35221) 64 61 10260 := join (a:=64) (n:=32) (m:=29) (z:=(-26882)) (w:=37142) p35221x2_3 p35221x3_4
private theorem p35221x0_4 : Sum (page 35221) 0 125 15351 := join (a:=0) (n:=64) (m:=61) (z:=5091) (w:=10260) p35221x0_2 p35221x2_4
private theorem r35221 : Mixed 35221 35222 := rect_one (certify (K:=221) (blocks:=125) (s:=(-1427)) (t:=15351) (by decide +kernel) s35221x0_2 p35221x0_4 (by decide +kernel))
private theorem g35221 : Mixed 35222 35227 := from_sparse (skip_interval (n:=5) (w:=0x20c8200602) (by decide +kernel))
private theorem s35227x0_1 : Sum (candidate 35227) 1 192 (-295) := checked (by decide +kernel)
private theorem s35227x1_2 : Sum (candidate 35227) 193 29 (-1141) := checked (by decide +kernel)
private theorem s35227x0_2 : Sum (candidate 35227) 1 221 (-1436) := join (a:=1) (n:=192) (m:=29) (z:=(-295)) (w:=(-1141)) s35227x0_1 s35227x1_2
private theorem p35227x0_1 : Sum (page 35227) 0 32 26116 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35227x1_2 : Sum (page 35227) 32 32 (-21080) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35227x0_2 : Sum (page 35227) 0 64 5036 := join (a:=0) (n:=32) (m:=32) (z:=26116) (w:=(-21080)) p35227x0_1 p35227x1_2
private theorem p35227x2_3 : Sum (page 35227) 64 32 (-26865) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35227x3_4 : Sum (page 35227) 96 29 37189 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35227x2_4 : Sum (page 35227) 64 61 10324 := join (a:=64) (n:=32) (m:=29) (z:=(-26865)) (w:=37189) p35227x2_3 p35227x3_4
private theorem p35227x0_4 : Sum (page 35227) 0 125 15360 := join (a:=0) (n:=64) (m:=61) (z:=5036) (w:=10324) p35227x0_2 p35227x2_4
private theorem r35227 : Mixed 35227 35228 := rect_one (certify (K:=221) (blocks:=125) (s:=(-1436)) (t:=15360) (by decide +kernel) s35227x0_2 p35227x0_4 (by decide +kernel))
private theorem g35227 : Mixed 35228 35251 := from_sparse (skip_interval (n:=23) (w:=0x8ca10018080a04068080608418094e04488081620188080604) (by decide +kernel))
private theorem s35251x0_1 : Sum (candidate 35251) 1 192 (-377) := checked (by decide +kernel)
private theorem s35251x1_2 : Sum (candidate 35251) 193 29 (-1136) := checked (by decide +kernel)
private theorem s35251x0_2 : Sum (candidate 35251) 1 221 (-1513) := join (a:=1) (n:=192) (m:=29) (z:=(-377)) (w:=(-1136)) s35251x0_1 s35251x1_2
private theorem p35251x0_1 : Sum (page 35251) 0 32 26072 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35251x1_2 : Sum (page 35251) 32 32 (-21038) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35251x0_2 : Sum (page 35251) 0 64 5034 := join (a:=0) (n:=32) (m:=32) (z:=26072) (w:=(-21038)) p35251x0_1 p35251x1_2
private theorem p35251x2_3 : Sum (page 35251) 64 32 (-26830) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35251x3_4 : Sum (page 35251) 96 29 37233 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35251x2_4 : Sum (page 35251) 64 61 10403 := join (a:=64) (n:=32) (m:=29) (z:=(-26830)) (w:=37233) p35251x2_3 p35251x3_4
private theorem p35251x0_4 : Sum (page 35251) 0 125 15437 := join (a:=0) (n:=64) (m:=61) (z:=5034) (w:=10403) p35251x0_2 p35251x2_4
private theorem r35251 : Mixed 35251 35252 := rect_one (certify (K:=221) (blocks:=125) (s:=(-1513)) (t:=15437) (by decide +kernel) s35251x0_2 p35251x0_4 (by decide +kernel))
private theorem g35251 : Mixed 35252 35257 := from_sparse (skip_interval (n:=5) (w:=0x8028081204) (by decide +kernel))
private theorem s35257x0_1 : Sum (candidate 35257) 1 192 (-319) := checked (by decide +kernel)
private theorem s35257x1_2 : Sum (candidate 35257) 193 29 (-1120) := checked (by decide +kernel)
private theorem s35257x0_2 : Sum (candidate 35257) 1 221 (-1439) := join (a:=1) (n:=192) (m:=29) (z:=(-319)) (w:=(-1120)) s35257x0_1 s35257x1_2
private theorem p35257x0_1 : Sum (page 35257) 0 32 26094 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35257x1_2 : Sum (page 35257) 32 32 (-21067) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35257x0_2 : Sum (page 35257) 0 64 5027 := join (a:=0) (n:=32) (m:=32) (z:=26094) (w:=(-21067)) p35257x0_1 p35257x1_2
private theorem p35257x2_3 : Sum (page 35257) 64 32 (-26880) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35257x3_4 : Sum (page 35257) 96 29 37216 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35257x2_4 : Sum (page 35257) 64 61 10336 := join (a:=64) (n:=32) (m:=29) (z:=(-26880)) (w:=37216) p35257x2_3 p35257x3_4
private theorem p35257x0_4 : Sum (page 35257) 0 125 15363 := join (a:=0) (n:=64) (m:=61) (z:=5027) (w:=10336) p35257x0_2 p35257x2_4
private theorem r35257 : Mixed 35257 35258 := rect_one (certify (K:=221) (blocks:=125) (s:=(-1439)) (t:=15363) (by decide +kernel) s35257x0_2 p35257x0_4 (by decide +kernel))
private theorem g35257 : Mixed 35258 35267 := from_sparse (skip_interval (n:=9) (w:=0x2019016602128100602) (by decide +kernel))
private theorem s35267x0_1 : Sum (candidate 35267) 1 192 (-359) := checked (by decide +kernel)
private theorem s35267x1_2 : Sum (candidate 35267) 193 29 (-1127) := checked (by decide +kernel)
private theorem s35267x0_2 : Sum (candidate 35267) 1 221 (-1486) := join (a:=1) (n:=192) (m:=29) (z:=(-359)) (w:=(-1127)) s35267x0_1 s35267x1_2
private theorem p35267x0_1 : Sum (page 35267) 0 32 26100 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35267x1_2 : Sum (page 35267) 32 32 (-20969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35267x0_2 : Sum (page 35267) 0 64 5131 := join (a:=0) (n:=32) (m:=32) (z:=26100) (w:=(-20969)) p35267x0_1 p35267x1_2
private theorem p35267x2_3 : Sum (page 35267) 64 32 (-26884) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35267x3_4 : Sum (page 35267) 96 29 37163 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35267x2_4 : Sum (page 35267) 64 61 10279 := join (a:=64) (n:=32) (m:=29) (z:=(-26884)) (w:=37163) p35267x2_3 p35267x3_4
private theorem p35267x0_4 : Sum (page 35267) 0 125 15410 := join (a:=0) (n:=64) (m:=61) (z:=5131) (w:=10279) p35267x0_2 p35267x2_4
private theorem r35267 : Mixed 35267 35268 := rect_one (certify (K:=221) (blocks:=125) (s:=(-1486)) (t:=15410) (by decide +kernel) s35267x0_2 p35267x0_4 (by decide +kernel))
private theorem g35267 : Mixed 35268 35279 := from_sparse (skip_interval (n:=11) (w:=0x806040c8080e08048081a04) (by decide +kernel))
private theorem s35279x0_1 : Sum (candidate 35279) 1 192 (-362) := checked (by decide +kernel)
private theorem s35279x1_2 : Sum (candidate 35279) 193 29 (-1137) := checked (by decide +kernel)
private theorem s35279x0_2 : Sum (candidate 35279) 1 221 (-1499) := join (a:=1) (n:=192) (m:=29) (z:=(-362)) (w:=(-1137)) s35279x0_1 s35279x1_2
private theorem p35279x0_1 : Sum (page 35279) 0 32 26100 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35279x1_2 : Sum (page 35279) 32 32 (-21024) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35279x0_2 : Sum (page 35279) 0 64 5076 := join (a:=0) (n:=32) (m:=32) (z:=26100) (w:=(-21024)) p35279x0_1 p35279x1_2
private theorem p35279x2_3 : Sum (page 35279) 64 32 (-26840) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35279x3_4 : Sum (page 35279) 96 29 37187 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35279x2_4 : Sum (page 35279) 64 61 10347 := join (a:=64) (n:=32) (m:=29) (z:=(-26840)) (w:=37187) p35279x2_3 p35279x3_4
private theorem p35279x0_4 : Sum (page 35279) 0 125 15423 := join (a:=0) (n:=64) (m:=61) (z:=5076) (w:=10347) p35279x0_2 p35279x2_4
private theorem r35279 : Mixed 35279 35280 := rect_one (certify (K:=221) (blocks:=125) (s:=(-1499)) (t:=15423) (by decide +kernel) s35279x0_2 p35279x0_4 (by decide +kernel))
private theorem g35279 : Mixed 35280 35281 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s35281x0_1 : Sum (candidate 35281) 1 192 (-344) := checked (by decide +kernel)
private theorem s35281x1_2 : Sum (candidate 35281) 193 29 (-1116) := checked (by decide +kernel)
private theorem s35281x0_2 : Sum (candidate 35281) 1 221 (-1460) := join (a:=1) (n:=192) (m:=29) (z:=(-344)) (w:=(-1116)) s35281x0_1 s35281x1_2
private theorem p35281x0_1 : Sum (page 35281) 0 32 26113 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35281x1_2 : Sum (page 35281) 32 32 (-21010) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35281x0_2 : Sum (page 35281) 0 64 5103 := join (a:=0) (n:=32) (m:=32) (z:=26113) (w:=(-21010)) p35281x0_1 p35281x1_2
private theorem p35281x2_3 : Sum (page 35281) 64 32 (-26890) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35281x3_4 : Sum (page 35281) 96 29 37171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35281x2_4 : Sum (page 35281) 64 61 10281 := join (a:=64) (n:=32) (m:=29) (z:=(-26890)) (w:=37171) p35281x2_3 p35281x3_4
private theorem p35281x0_4 : Sum (page 35281) 0 125 15384 := join (a:=0) (n:=64) (m:=61) (z:=5103) (w:=10281) p35281x0_2 p35281x2_4
private theorem r35281 : Mixed 35281 35282 := rect_one (certify (K:=221) (blocks:=125) (s:=(-1460)) (t:=15384) (by decide +kernel) s35281x0_2 p35281x0_4 (by decide +kernel))
private theorem g35281 : Mixed 35282 35291 := from_sparse (skip_interval (n:=9) (w:=0x20d8200e02028100602) (by decide +kernel))
private theorem s35291x0_1 : Sum (candidate 35291) 1 192 (-342) := checked (by decide +kernel)
private theorem s35291x1_2 : Sum (candidate 35291) 193 29 (-1110) := checked (by decide +kernel)
private theorem s35291x0_2 : Sum (candidate 35291) 1 221 (-1452) := join (a:=1) (n:=192) (m:=29) (z:=(-342)) (w:=(-1110)) s35291x0_1 s35291x1_2
private theorem p35291x0_1 : Sum (page 35291) 0 32 26136 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35291x1_2 : Sum (page 35291) 32 32 (-21135) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35291x0_2 : Sum (page 35291) 0 64 5001 := join (a:=0) (n:=32) (m:=32) (z:=26136) (w:=(-21135)) p35291x0_1 p35291x1_2
private theorem p35291x2_3 : Sum (page 35291) 64 32 (-26800) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35291x3_4 : Sum (page 35291) 96 29 37175 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35291x2_4 : Sum (page 35291) 64 61 10375 := join (a:=64) (n:=32) (m:=29) (z:=(-26800)) (w:=37175) p35291x2_3 p35291x3_4
private theorem p35291x0_4 : Sum (page 35291) 0 125 15376 := join (a:=0) (n:=64) (m:=61) (z:=5001) (w:=10375) p35291x0_2 p35291x2_4
private theorem r35291 : Mixed 35291 35292 := rect_one (certify (K:=221) (blocks:=125) (s:=(-1452)) (t:=15376) (by decide +kernel) s35291x0_2 p35291x0_4 (by decide +kernel))
private theorem g35291 : Mixed 35292 35311 := from_sparse (skip_interval (n:=19) (w:=0x82204048080a08158080604058085e20018083a04) (by decide +kernel))
private theorem s35311x0_1 : Sum (candidate 35311) 1 192 (-325) := checked (by decide +kernel)
private theorem s35311x1_2 : Sum (candidate 35311) 193 29 (-1141) := checked (by decide +kernel)
private theorem s35311x0_2 : Sum (candidate 35311) 1 221 (-1466) := join (a:=1) (n:=192) (m:=29) (z:=(-325)) (w:=(-1141)) s35311x0_1 s35311x1_2
private theorem p35311x0_1 : Sum (page 35311) 0 32 26124 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35311x1_2 : Sum (page 35311) 32 32 (-21019) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35311x0_2 : Sum (page 35311) 0 64 5105 := join (a:=0) (n:=32) (m:=32) (z:=26124) (w:=(-21019)) p35311x0_1 p35311x1_2
private theorem p35311x2_3 : Sum (page 35311) 64 32 (-26837) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35311x3_4 : Sum (page 35311) 96 29 37122 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35311x2_4 : Sum (page 35311) 64 61 10285 := join (a:=64) (n:=32) (m:=29) (z:=(-26837)) (w:=37122) p35311x2_3 p35311x3_4
private theorem p35311x0_4 : Sum (page 35311) 0 125 15390 := join (a:=0) (n:=64) (m:=61) (z:=5105) (w:=10285) p35311x0_2 p35311x2_4
private theorem r35311 : Mixed 35311 35312 := rect_one (certify (K:=221) (blocks:=125) (s:=(-1466)) (t:=15390) (by decide +kernel) s35311x0_2 p35311x0_4 (by decide +kernel))
private theorem g35311 : Mixed 35312 35317 := from_sparse (skip_interval (n:=5) (w:=0x4028080610) (by decide +kernel))
private theorem s35317x0_1 : Sum (candidate 35317) 1 192 (-408) := checked (by decide +kernel)
private theorem s35317x1_2 : Sum (candidate 35317) 193 29 (-1135) := checked (by decide +kernel)
private theorem s35317x0_2 : Sum (candidate 35317) 1 221 (-1543) := join (a:=1) (n:=192) (m:=29) (z:=(-408)) (w:=(-1135)) s35317x0_1 s35317x1_2
private theorem p35317x0_1 : Sum (page 35317) 0 32 26053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35317x1_2 : Sum (page 35317) 32 32 (-20951) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35317x0_2 : Sum (page 35317) 0 64 5102 := join (a:=0) (n:=32) (m:=32) (z:=26053) (w:=(-20951)) p35317x0_1 p35317x1_2
private theorem p35317x2_3 : Sum (page 35317) 64 32 (-26770) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35317x3_4 : Sum (page 35317) 96 29 37135 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35317x2_4 : Sum (page 35317) 64 61 10365 := join (a:=64) (n:=32) (m:=29) (z:=(-26770)) (w:=37135) p35317x2_3 p35317x3_4
private theorem p35317x0_4 : Sum (page 35317) 0 125 15467 := join (a:=0) (n:=64) (m:=61) (z:=5102) (w:=10365) p35317x0_2 p35317x2_4
private theorem r35317 : Mixed 35317 35318 := rect_one (certify (K:=221) (blocks:=125) (s:=(-1543)) (t:=15467) (by decide +kernel) s35317x0_2 p35317x0_4 (by decide +kernel))
private theorem g35317 : Mixed 35318 35323 := from_sparse (skip_interval (n:=5) (w:=0x2058200602) (by decide +kernel))
private theorem h0_1 : Mixed 34781 34782 := r34781
private theorem h1_2 : Mixed 34782 34807 := g34781
private theorem h2_3 : Mixed 34807 34808 := r34807
private theorem h1_3 : Mixed 34782 34808 := mixed_join (b:=34807) h1_2 h2_3
private theorem h0_3 : Mixed 34781 34808 := mixed_join (b:=34782) h0_1 h1_3
private theorem h3_4 : Mixed 34808 34819 := g34807
private theorem h4_5 : Mixed 34819 34820 := r34819
private theorem h5_6 : Mixed 34820 34841 := g34819
private theorem h4_6 : Mixed 34819 34841 := mixed_join (b:=34820) h4_5 h5_6
private theorem h3_6 : Mixed 34808 34841 := mixed_join (b:=34819) h3_4 h4_6
private theorem h0_6 : Mixed 34781 34841 := mixed_join (b:=34808) h0_3 h3_6
private theorem h6_7 : Mixed 34841 34842 := r34841
private theorem h7_8 : Mixed 34842 34843 := g34841
private theorem h8_9 : Mixed 34843 34844 := r34843
private theorem h7_9 : Mixed 34842 34844 := mixed_join (b:=34843) h7_8 h8_9
private theorem h6_9 : Mixed 34841 34844 := mixed_join (b:=34842) h6_7 h7_9
private theorem h9_10 : Mixed 34844 34847 := g34843
private theorem h10_11 : Mixed 34847 34848 := r34847
private theorem h11_12 : Mixed 34848 34849 := g34847
private theorem h10_12 : Mixed 34847 34849 := mixed_join (b:=34848) h10_11 h11_12
private theorem h9_12 : Mixed 34844 34849 := mixed_join (b:=34847) h9_10 h10_12
private theorem h6_12 : Mixed 34841 34849 := mixed_join (b:=34844) h6_9 h9_12
private theorem h0_12 : Mixed 34781 34849 := mixed_join (b:=34841) h0_6 h6_12
private theorem h12_13 : Mixed 34849 34850 := r34849
private theorem h13_14 : Mixed 34850 34871 := g34849
private theorem h14_15 : Mixed 34871 34872 := r34871
private theorem h13_15 : Mixed 34850 34872 := mixed_join (b:=34871) h13_14 h14_15
private theorem h12_15 : Mixed 34849 34872 := mixed_join (b:=34850) h12_13 h13_15
private theorem h15_16 : Mixed 34872 34877 := g34871
private theorem h16_17 : Mixed 34877 34878 := r34877
private theorem h17_18 : Mixed 34878 34883 := g34877
private theorem h16_18 : Mixed 34877 34883 := mixed_join (b:=34878) h16_17 h17_18
private theorem h15_18 : Mixed 34872 34883 := mixed_join (b:=34877) h15_16 h16_18
private theorem h12_18 : Mixed 34849 34883 := mixed_join (b:=34872) h12_15 h15_18
private theorem h18_19 : Mixed 34883 34884 := r34883
private theorem h19_20 : Mixed 34884 34897 := g34883
private theorem h20_21 : Mixed 34897 34898 := r34897
private theorem h19_21 : Mixed 34884 34898 := mixed_join (b:=34897) h19_20 h20_21
private theorem h18_21 : Mixed 34883 34898 := mixed_join (b:=34884) h18_19 h19_21
private theorem h21_22 : Mixed 34898 34913 := g34897
private theorem h22_23 : Mixed 34913 34914 := r34913
private theorem h23_24 : Mixed 34914 34919 := g34913
private theorem h22_24 : Mixed 34913 34919 := mixed_join (b:=34914) h22_23 h23_24
private theorem h21_24 : Mixed 34898 34919 := mixed_join (b:=34913) h21_22 h22_24
private theorem h18_24 : Mixed 34883 34919 := mixed_join (b:=34898) h18_21 h21_24
private theorem h12_24 : Mixed 34849 34919 := mixed_join (b:=34883) h12_18 h18_24
private theorem h0_24 : Mixed 34781 34919 := mixed_join (b:=34849) h0_12 h12_24
private theorem h24_25 : Mixed 34919 34920 := r34919
private theorem h25_26 : Mixed 34920 34939 := g34919
private theorem h26_27 : Mixed 34939 34940 := r34939
private theorem h25_27 : Mixed 34920 34940 := mixed_join (b:=34939) h25_26 h26_27
private theorem h24_27 : Mixed 34919 34940 := mixed_join (b:=34920) h24_25 h25_27
private theorem h27_28 : Mixed 34940 34949 := g34939
private theorem h28_29 : Mixed 34949 34950 := r34949
private theorem h29_30 : Mixed 34950 34961 := g34949
private theorem h28_30 : Mixed 34949 34961 := mixed_join (b:=34950) h28_29 h29_30
private theorem h27_30 : Mixed 34940 34961 := mixed_join (b:=34949) h27_28 h28_30
private theorem h24_30 : Mixed 34919 34961 := mixed_join (b:=34940) h24_27 h27_30
private theorem h30_31 : Mixed 34961 34962 := r34961
private theorem h31_32 : Mixed 34962 34963 := g34961
private theorem h32_33 : Mixed 34963 34964 := r34963
private theorem h31_33 : Mixed 34962 34964 := mixed_join (b:=34963) h31_32 h32_33
private theorem h30_33 : Mixed 34961 34964 := mixed_join (b:=34962) h30_31 h31_33
private theorem h33_34 : Mixed 34964 34981 := g34963
private theorem h34_35 : Mixed 34981 34982 := r34981
private theorem h35_36 : Mixed 34982 35023 := g34981
private theorem h34_36 : Mixed 34981 35023 := mixed_join (b:=34982) h34_35 h35_36
private theorem h33_36 : Mixed 34964 35023 := mixed_join (b:=34981) h33_34 h34_36
private theorem h30_36 : Mixed 34961 35023 := mixed_join (b:=34964) h30_33 h33_36
private theorem h24_36 : Mixed 34919 35023 := mixed_join (b:=34961) h24_30 h30_36
private theorem h36_37 : Mixed 35023 35024 := r35023
private theorem h37_38 : Mixed 35024 35027 := g35023
private theorem h38_39 : Mixed 35027 35028 := r35027
private theorem h37_39 : Mixed 35024 35028 := mixed_join (b:=35027) h37_38 h38_39
private theorem h36_39 : Mixed 35023 35028 := mixed_join (b:=35024) h36_37 h37_39
private theorem h39_40 : Mixed 35028 35051 := g35027
private theorem h40_41 : Mixed 35051 35052 := r35051
private theorem h41_42 : Mixed 35052 35053 := g35051
private theorem h40_42 : Mixed 35051 35053 := mixed_join (b:=35052) h40_41 h41_42
private theorem h39_42 : Mixed 35028 35053 := mixed_join (b:=35051) h39_40 h40_42
private theorem h36_42 : Mixed 35023 35053 := mixed_join (b:=35028) h36_39 h39_42
private theorem h42_43 : Mixed 35053 35054 := r35053
private theorem h43_44 : Mixed 35054 35059 := g35053
private theorem h44_45 : Mixed 35059 35060 := r35059
private theorem h43_45 : Mixed 35054 35060 := mixed_join (b:=35059) h43_44 h44_45
private theorem h42_45 : Mixed 35053 35060 := mixed_join (b:=35054) h42_43 h43_45
private theorem h45_46 : Mixed 35060 35069 := g35059
private theorem h46_47 : Mixed 35069 35070 := r35069
private theorem h47_48 : Mixed 35070 35081 := g35069
private theorem h46_48 : Mixed 35069 35081 := mixed_join (b:=35070) h46_47 h47_48
private theorem h45_48 : Mixed 35060 35081 := mixed_join (b:=35069) h45_46 h46_48
private theorem h42_48 : Mixed 35053 35081 := mixed_join (b:=35060) h42_45 h45_48
private theorem h36_48 : Mixed 35023 35081 := mixed_join (b:=35053) h36_42 h42_48
private theorem h24_48 : Mixed 34919 35081 := mixed_join (b:=35023) h24_36 h36_48
private theorem h0_48 : Mixed 34781 35081 := mixed_join (b:=34919) h0_24 h24_48
private theorem h48_49 : Mixed 35081 35082 := r35081
private theorem h49_50 : Mixed 35082 35083 := g35081
private theorem h50_51 : Mixed 35083 35084 := r35083
private theorem h49_51 : Mixed 35082 35084 := mixed_join (b:=35083) h49_50 h50_51
private theorem h48_51 : Mixed 35081 35084 := mixed_join (b:=35082) h48_49 h49_51
private theorem h51_52 : Mixed 35084 35089 := g35083
private theorem h52_53 : Mixed 35089 35090 := r35089
private theorem h53_54 : Mixed 35090 35099 := g35089
private theorem h52_54 : Mixed 35089 35099 := mixed_join (b:=35090) h52_53 h53_54
private theorem h51_54 : Mixed 35084 35099 := mixed_join (b:=35089) h51_52 h52_54
private theorem h48_54 : Mixed 35081 35099 := mixed_join (b:=35084) h48_51 h51_54
private theorem h54_55 : Mixed 35099 35100 := r35099
private theorem h55_56 : Mixed 35100 35107 := g35099
private theorem h56_57 : Mixed 35107 35108 := r35107
private theorem h55_57 : Mixed 35100 35108 := mixed_join (b:=35107) h55_56 h56_57
private theorem h54_57 : Mixed 35099 35108 := mixed_join (b:=35100) h54_55 h55_57
private theorem h57_58 : Mixed 35108 35111 := g35107
private theorem h58_59 : Mixed 35111 35112 := r35111
private theorem h59_60 : Mixed 35112 35117 := g35111
private theorem h58_60 : Mixed 35111 35117 := mixed_join (b:=35112) h58_59 h59_60
private theorem h57_60 : Mixed 35108 35117 := mixed_join (b:=35111) h57_58 h58_60
private theorem h54_60 : Mixed 35099 35117 := mixed_join (b:=35108) h54_57 h57_60
private theorem h48_60 : Mixed 35081 35117 := mixed_join (b:=35099) h48_54 h54_60
private theorem h60_61 : Mixed 35117 35118 := r35117
private theorem h61_62 : Mixed 35118 35129 := g35117
private theorem h62_63 : Mixed 35129 35130 := r35129
private theorem h61_63 : Mixed 35118 35130 := mixed_join (b:=35129) h61_62 h62_63
private theorem h60_63 : Mixed 35117 35130 := mixed_join (b:=35118) h60_61 h61_63
private theorem h63_64 : Mixed 35130 35141 := g35129
private theorem h64_65 : Mixed 35141 35142 := r35141
private theorem h65_66 : Mixed 35142 35149 := g35141
private theorem h64_66 : Mixed 35141 35149 := mixed_join (b:=35142) h64_65 h65_66
private theorem h63_66 : Mixed 35130 35149 := mixed_join (b:=35141) h63_64 h64_66
private theorem h60_66 : Mixed 35117 35149 := mixed_join (b:=35130) h60_63 h63_66
private theorem h66_67 : Mixed 35149 35150 := r35149
private theorem h67_68 : Mixed 35150 35153 := g35149
private theorem h68_69 : Mixed 35153 35154 := r35153
private theorem h67_69 : Mixed 35150 35154 := mixed_join (b:=35153) h67_68 h68_69
private theorem h66_69 : Mixed 35149 35154 := mixed_join (b:=35150) h66_67 h67_69
private theorem h69_70 : Mixed 35154 35159 := g35153
private theorem h70_71 : Mixed 35159 35160 := r35159
private theorem h71_72 : Mixed 35160 35171 := g35159
private theorem h70_72 : Mixed 35159 35171 := mixed_join (b:=35160) h70_71 h71_72
private theorem h69_72 : Mixed 35154 35171 := mixed_join (b:=35159) h69_70 h70_72
private theorem h66_72 : Mixed 35149 35171 := mixed_join (b:=35154) h66_69 h69_72
private theorem h60_72 : Mixed 35117 35171 := mixed_join (b:=35149) h60_66 h66_72
private theorem h48_72 : Mixed 35081 35171 := mixed_join (b:=35117) h48_60 h60_72
private theorem h72_73 : Mixed 35171 35172 := r35171
private theorem h73_74 : Mixed 35172 35201 := g35171
private theorem h74_75 : Mixed 35201 35202 := r35201
private theorem h73_75 : Mixed 35172 35202 := mixed_join (b:=35201) h73_74 h74_75
private theorem h72_75 : Mixed 35171 35202 := mixed_join (b:=35172) h72_73 h73_75
private theorem h75_76 : Mixed 35202 35221 := g35201
private theorem h76_77 : Mixed 35221 35222 := r35221
private theorem h77_78 : Mixed 35222 35227 := g35221
private theorem h76_78 : Mixed 35221 35227 := mixed_join (b:=35222) h76_77 h77_78
private theorem h75_78 : Mixed 35202 35227 := mixed_join (b:=35221) h75_76 h76_78
private theorem h72_78 : Mixed 35171 35227 := mixed_join (b:=35202) h72_75 h75_78
private theorem h78_79 : Mixed 35227 35228 := r35227
private theorem h79_80 : Mixed 35228 35251 := g35227
private theorem h80_81 : Mixed 35251 35252 := r35251
private theorem h79_81 : Mixed 35228 35252 := mixed_join (b:=35251) h79_80 h80_81
private theorem h78_81 : Mixed 35227 35252 := mixed_join (b:=35228) h78_79 h79_81
private theorem h81_82 : Mixed 35252 35257 := g35251
private theorem h82_83 : Mixed 35257 35258 := r35257
private theorem h83_84 : Mixed 35258 35267 := g35257
private theorem h82_84 : Mixed 35257 35267 := mixed_join (b:=35258) h82_83 h83_84
private theorem h81_84 : Mixed 35252 35267 := mixed_join (b:=35257) h81_82 h82_84
private theorem h78_84 : Mixed 35227 35267 := mixed_join (b:=35252) h78_81 h81_84
private theorem h72_84 : Mixed 35171 35267 := mixed_join (b:=35227) h72_78 h78_84
private theorem h84_85 : Mixed 35267 35268 := r35267
private theorem h85_86 : Mixed 35268 35279 := g35267
private theorem h86_87 : Mixed 35279 35280 := r35279
private theorem h85_87 : Mixed 35268 35280 := mixed_join (b:=35279) h85_86 h86_87
private theorem h84_87 : Mixed 35267 35280 := mixed_join (b:=35268) h84_85 h85_87
private theorem h87_88 : Mixed 35280 35281 := g35279
private theorem h88_89 : Mixed 35281 35282 := r35281
private theorem h89_90 : Mixed 35282 35291 := g35281
private theorem h88_90 : Mixed 35281 35291 := mixed_join (b:=35282) h88_89 h89_90
private theorem h87_90 : Mixed 35280 35291 := mixed_join (b:=35281) h87_88 h88_90
private theorem h84_90 : Mixed 35267 35291 := mixed_join (b:=35280) h84_87 h87_90
private theorem h90_91 : Mixed 35291 35292 := r35291
private theorem h91_92 : Mixed 35292 35311 := g35291
private theorem h92_93 : Mixed 35311 35312 := r35311
private theorem h91_93 : Mixed 35292 35312 := mixed_join (b:=35311) h91_92 h92_93
private theorem h90_93 : Mixed 35291 35312 := mixed_join (b:=35292) h90_91 h91_93
private theorem h93_94 : Mixed 35312 35317 := g35311
private theorem h94_95 : Mixed 35317 35318 := r35317
private theorem h95_96 : Mixed 35318 35323 := g35317
private theorem h94_96 : Mixed 35317 35323 := mixed_join (b:=35318) h94_95 h95_96
private theorem h93_96 : Mixed 35312 35323 := mixed_join (b:=35317) h93_94 h94_96
private theorem h90_96 : Mixed 35291 35323 := mixed_join (b:=35312) h90_93 h93_96
private theorem h84_96 : Mixed 35267 35323 := mixed_join (b:=35291) h84_90 h90_96
private theorem h72_96 : Mixed 35171 35323 := mixed_join (b:=35267) h72_84 h84_96
private theorem h48_96 : Mixed 35081 35323 := mixed_join (b:=35171) h48_72 h72_96
private theorem h0_96 : Mixed 34781 35323 := mixed_join (b:=35081) h0_48 h48_96
public theorem rows : Mixed 34781 35323 := h0_96
end ButheNumeric.Rect.RectGroup079
