module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup124
private theorem s57881x0_1 : Sum (candidate 57881) 1 172 200 := checked (by decide +kernel)
private theorem p57881x0_1 : Sum (page 57881) 0 32 15899 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57881x1_2 : Sum (page 57881) 32 32 (-12830) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57881x0_2 : Sum (page 57881) 0 64 3069 := join (a:=0) (n:=32) (m:=32) (z:=15899) (w:=(-12830)) p57881x0_1 p57881x1_2
private theorem p57881x2_3 : Sum (page 57881) 64 32 (-16369) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57881x3_4 : Sum (page 57881) 96 2 9661 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57881x2_4 : Sum (page 57881) 64 34 (-6708) := join (a:=64) (n:=32) (m:=2) (z:=(-16369)) (w:=9661) p57881x2_3 p57881x3_4
private theorem p57881x0_4 : Sum (page 57881) 0 98 (-3639) := join (a:=0) (n:=64) (m:=34) (z:=3069) (w:=(-6708)) p57881x0_2 p57881x2_4
private theorem r57881 : Mixed 57881 57882 := rect_one (certify (K:=172) (blocks:=98) (s:=200) (t:=(-3639)) (by decide +kernel) s57881x0_1 p57881x0_4 (by decide +kernel))
private theorem g57881 : Mixed 57882 57899 := from_sparse (skip_interval (n:=17) (w:=0x2048200a0205810060206880d602018100e02) (by decide +kernel))
private theorem s57899x0_1 : Sum (candidate 57899) 1 172 151 := checked (by decide +kernel)
private theorem p57899x0_1 : Sum (page 57899) 0 32 15882 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57899x1_2 : Sum (page 57899) 32 32 (-12842) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57899x0_2 : Sum (page 57899) 0 64 3040 := join (a:=0) (n:=32) (m:=32) (z:=15882) (w:=(-12842)) p57899x0_1 p57899x1_2
private theorem p57899x2_3 : Sum (page 57899) 64 32 (-16296) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57899x3_4 : Sum (page 57899) 96 2 9666 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57899x2_4 : Sum (page 57899) 64 34 (-6630) := join (a:=64) (n:=32) (m:=2) (z:=(-16296)) (w:=9666) p57899x2_3 p57899x3_4
private theorem p57899x0_4 : Sum (page 57899) 0 98 (-3590) := join (a:=0) (n:=64) (m:=34) (z:=3040) (w:=(-6630)) p57899x0_2 p57899x2_4
private theorem r57899 : Mixed 57899 57900 := rect_one (certify (K:=172) (blocks:=98) (s:=151) (t:=(-3590)) (by decide +kernel) s57899x0_1 p57899x0_4 (by decide +kernel))
private theorem g57899 : Mixed 57900 57901 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s57901x0_1 : Sum (candidate 57901) 1 172 166 := checked (by decide +kernel)
private theorem p57901x0_1 : Sum (page 57901) 0 32 15878 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57901x1_2 : Sum (page 57901) 32 32 (-12836) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57901x0_2 : Sum (page 57901) 0 64 3042 := join (a:=0) (n:=32) (m:=32) (z:=15878) (w:=(-12836)) p57901x0_1 p57901x1_2
private theorem p57901x2_3 : Sum (page 57901) 64 32 (-16316) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57901x3_4 : Sum (page 57901) 96 2 9669 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57901x2_4 : Sum (page 57901) 64 34 (-6647) := join (a:=64) (n:=32) (m:=2) (z:=(-16316)) (w:=9669) p57901x2_3 p57901x3_4
private theorem p57901x0_4 : Sum (page 57901) 0 98 (-3605) := join (a:=0) (n:=64) (m:=34) (z:=3042) (w:=(-6647)) p57901x0_2 p57901x2_4
private theorem r57901 : Mixed 57901 57902 := rect_one (certify (K:=172) (blocks:=98) (s:=166) (t:=(-3605)) (by decide +kernel) s57901x0_1 p57901x0_4 (by decide +kernel))
private theorem g57901 : Mixed 57902 57917 := from_sparse (skip_interval (n:=15) (w:=0x10a2020e8200e02018109e02028400602) (by decide +kernel))
private theorem s57917x0_1 : Sum (candidate 57917) 1 172 73 := checked (by decide +kernel)
private theorem p57917x0_1 : Sum (page 57917) 0 32 15895 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57917x1_2 : Sum (page 57917) 32 32 (-12799) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57917x0_2 : Sum (page 57917) 0 64 3096 := join (a:=0) (n:=32) (m:=32) (z:=15895) (w:=(-12799)) p57917x0_1 p57917x1_2
private theorem p57917x2_3 : Sum (page 57917) 64 32 (-16276) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57917x3_4 : Sum (page 57917) 96 2 9668 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57917x2_4 : Sum (page 57917) 64 34 (-6608) := join (a:=64) (n:=32) (m:=2) (z:=(-16276)) (w:=9668) p57917x2_3 p57917x3_4
private theorem p57917x0_4 : Sum (page 57917) 0 98 (-3512) := join (a:=0) (n:=64) (m:=34) (z:=3096) (w:=(-6608)) p57917x0_2 p57917x2_4
private theorem r57917 : Mixed 57917 57918 := rect_one (certify (K:=172) (blocks:=98) (s:=73) (t:=(-3512)) (by decide +kernel) s57917x0_1 p57917x0_4 (by decide +kernel))
private theorem g57917 : Mixed 57918 57923 := from_sparse (skip_interval (n:=5) (w:=0x2019002202) (by decide +kernel))
private theorem s57923x0_1 : Sum (candidate 57923) 1 172 95 := checked (by decide +kernel)
private theorem p57923x0_1 : Sum (page 57923) 0 32 15906 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57923x1_2 : Sum (page 57923) 32 32 (-12827) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57923x0_2 : Sum (page 57923) 0 64 3079 := join (a:=0) (n:=32) (m:=32) (z:=15906) (w:=(-12827)) p57923x0_1 p57923x1_2
private theorem p57923x2_3 : Sum (page 57923) 64 32 (-16284) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57923x3_4 : Sum (page 57923) 96 2 9671 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57923x2_4 : Sum (page 57923) 64 34 (-6613) := join (a:=64) (n:=32) (m:=2) (z:=(-16284)) (w:=9671) p57923x2_3 p57923x3_4
private theorem p57923x0_4 : Sum (page 57923) 0 98 (-3534) := join (a:=0) (n:=64) (m:=34) (z:=3079) (w:=(-6613)) p57923x0_2 p57923x2_4
private theorem r57923 : Mixed 57923 57924 := rect_one (certify (K:=172) (blocks:=98) (s:=95) (t:=(-3534)) (by decide +kernel) s57923x0_1 p57923x0_4 (by decide +kernel))
private theorem g57923 : Mixed 57924 57943 := from_sparse (skip_interval (n:=19) (w:=0x81a04018081610028081204098086a08018083204) (by decide +kernel))
private theorem s57943x0_1 : Sum (candidate 57943) 1 171 164 := checked (by decide +kernel)
private theorem p57943x0_1 : Sum (page 57943) 0 32 15901 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57943x1_2 : Sum (page 57943) 32 32 (-12841) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57943x0_2 : Sum (page 57943) 0 64 3060 := join (a:=0) (n:=32) (m:=32) (z:=15901) (w:=(-12841)) p57943x0_1 p57943x1_2
private theorem p57943x2_3 : Sum (page 57943) 64 32 (-16315) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57943x3_4 : Sum (page 57943) 96 2 9672 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57943x2_4 : Sum (page 57943) 64 34 (-6643) := join (a:=64) (n:=32) (m:=2) (z:=(-16315)) (w:=9672) p57943x2_3 p57943x3_4
private theorem p57943x0_4 : Sum (page 57943) 0 98 (-3583) := join (a:=0) (n:=64) (m:=34) (z:=3060) (w:=(-6643)) p57943x0_2 p57943x2_4
private theorem r57943 : Mixed 57943 57944 := rect_one (certify (K:=171) (blocks:=98) (s:=164) (t:=(-3583)) (by decide +kernel) s57943x0_1 p57943x0_4 (by decide +kernel))
private theorem g57943 : Mixed 57944 57947 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s57947x0_1 : Sum (candidate 57947) 1 171 136 := checked (by decide +kernel)
private theorem p57947x0_1 : Sum (page 57947) 0 32 15914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57947x1_2 : Sum (page 57947) 32 32 (-12846) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57947x0_2 : Sum (page 57947) 0 64 3068 := join (a:=0) (n:=32) (m:=32) (z:=15914) (w:=(-12846)) p57947x0_1 p57947x1_2
private theorem p57947x2_3 : Sum (page 57947) 64 32 (-16299) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57947x3_4 : Sum (page 57947) 96 2 9676 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57947x2_4 : Sum (page 57947) 64 34 (-6623) := join (a:=64) (n:=32) (m:=2) (z:=(-16299)) (w:=9676) p57947x2_3 p57947x3_4
private theorem p57947x0_4 : Sum (page 57947) 0 98 (-3555) := join (a:=0) (n:=64) (m:=34) (z:=3068) (w:=(-6623)) p57947x0_2 p57947x2_4
private theorem r57947 : Mixed 57947 57948 := rect_one (certify (K:=171) (blocks:=98) (s:=136) (t:=(-3555)) (by decide +kernel) s57947x0_1 p57947x0_4 (by decide +kernel))
private theorem g57947 : Mixed 57948 57973 := from_sparse (skip_interval (n:=25) (w:=0x40e8083610548080a04018092a083c8080604028080e20048094e04) (by decide +kernel))
private theorem s57973x0_1 : Sum (candidate 57973) 1 171 118 := checked (by decide +kernel)
private theorem p57973x0_1 : Sum (page 57973) 0 32 15849 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57973x1_2 : Sum (page 57973) 32 32 (-12790) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57973x0_2 : Sum (page 57973) 0 64 3059 := join (a:=0) (n:=32) (m:=32) (z:=15849) (w:=(-12790)) p57973x0_1 p57973x1_2
private theorem p57973x2_3 : Sum (page 57973) 64 32 (-16274) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57973x3_4 : Sum (page 57973) 96 2 9678 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57973x2_4 : Sum (page 57973) 64 34 (-6596) := join (a:=64) (n:=32) (m:=2) (z:=(-16274)) (w:=9678) p57973x2_3 p57973x3_4
private theorem p57973x0_4 : Sum (page 57973) 0 98 (-3537) := join (a:=0) (n:=64) (m:=34) (z:=3059) (w:=(-6596)) p57973x0_2 p57973x2_4
private theorem r57973 : Mixed 57973 57974 := rect_one (certify (K:=171) (blocks:=98) (s:=118) (t:=(-3537)) (by decide +kernel) s57973x0_1 p57973x0_4 (by decide +kernel))
private theorem g57973 : Mixed 57974 57977 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s57977x0_1 : Sum (candidate 57977) 1 171 125 := checked (by decide +kernel)
private theorem p57977x0_1 : Sum (page 57977) 0 32 15864 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57977x1_2 : Sum (page 57977) 32 32 (-12825) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57977x0_2 : Sum (page 57977) 0 64 3039 := join (a:=0) (n:=32) (m:=32) (z:=15864) (w:=(-12825)) p57977x0_1 p57977x1_2
private theorem p57977x2_3 : Sum (page 57977) 64 32 (-16263) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57977x3_4 : Sum (page 57977) 96 2 9680 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57977x2_4 : Sum (page 57977) 64 34 (-6583) := join (a:=64) (n:=32) (m:=2) (z:=(-16263)) (w:=9680) p57977x2_3 p57977x3_4
private theorem p57977x0_4 : Sum (page 57977) 0 98 (-3544) := join (a:=0) (n:=64) (m:=34) (z:=3039) (w:=(-6583)) p57977x0_2 p57977x2_4
private theorem r57977 : Mixed 57977 57978 := rect_one (certify (K:=171) (blocks:=98) (s:=125) (t:=(-3544)) (by decide +kernel) s57977x0_1 p57977x0_4 (by decide +kernel))
private theorem g57977 : Mixed 57978 57991 := from_sparse (skip_interval (n:=13) (w:=0x233810120202a002e02018104a02) (by decide +kernel))
private theorem s57991x0_1 : Sum (candidate 57991) 1 171 65 := checked (by decide +kernel)
private theorem p57991x0_1 : Sum (page 57991) 0 32 15906 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57991x1_2 : Sum (page 57991) 32 32 (-12798) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57991x0_2 : Sum (page 57991) 0 64 3108 := join (a:=0) (n:=32) (m:=32) (z:=15906) (w:=(-12798)) p57991x0_1 p57991x1_2
private theorem p57991x2_3 : Sum (page 57991) 64 32 (-16272) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57991x3_4 : Sum (page 57991) 96 2 9680 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57991x2_4 : Sum (page 57991) 64 34 (-6592) := join (a:=64) (n:=32) (m:=2) (z:=(-16272)) (w:=9680) p57991x2_3 p57991x3_4
private theorem p57991x0_4 : Sum (page 57991) 0 98 (-3484) := join (a:=0) (n:=64) (m:=34) (z:=3108) (w:=(-6592)) p57991x0_2 p57991x2_4
private theorem r57991 : Mixed 57991 57992 := rect_one (certify (K:=171) (blocks:=98) (s:=65) (t:=(-3484)) (by decide +kernel) s57991x0_1 p57991x0_4 (by decide +kernel))
private theorem g57991 : Mixed 57992 58013 := from_sparse (skip_interval (n:=21) (w:=0x4018080e08098081204058083e10018087604028080608) (by decide +kernel))
private theorem s58013x0_1 : Sum (candidate 58013) 1 171 106 := checked (by decide +kernel)
private theorem p58013x0_1 : Sum (page 58013) 0 32 15860 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58013x1_2 : Sum (page 58013) 32 32 (-12734) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58013x0_2 : Sum (page 58013) 0 64 3126 := join (a:=0) (n:=32) (m:=32) (z:=15860) (w:=(-12734)) p58013x0_1 p58013x1_2
private theorem p58013x2_3 : Sum (page 58013) 64 32 (-16314) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58013x3_4 : Sum (page 58013) 96 2 9663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58013x2_4 : Sum (page 58013) 64 34 (-6651) := join (a:=64) (n:=32) (m:=2) (z:=(-16314)) (w:=9663) p58013x2_3 p58013x3_4
private theorem p58013x0_4 : Sum (page 58013) 0 98 (-3525) := join (a:=0) (n:=64) (m:=34) (z:=3126) (w:=(-6651)) p58013x0_2 p58013x2_4
private theorem r58013 : Mixed 58013 58014 := rect_one (certify (K:=171) (blocks:=98) (s:=106) (t:=(-3525)) (by decide +kernel) s58013x0_1 p58013x0_4 (by decide +kernel))
private theorem g58013 : Mixed 58014 58027 := from_sparse (skip_interval (n:=13) (w:=0x20c8203602088101a02018800a02) (by decide +kernel))
private theorem s58027x0_1 : Sum (candidate 58027) 1 171 134 := checked (by decide +kernel)
private theorem p58027x0_1 : Sum (page 58027) 0 32 15858 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58027x1_2 : Sum (page 58027) 32 32 (-12744) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58027x0_2 : Sum (page 58027) 0 64 3114 := join (a:=0) (n:=32) (m:=32) (z:=15858) (w:=(-12744)) p58027x0_1 p58027x1_2
private theorem p58027x2_3 : Sum (page 58027) 64 32 (-16330) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58027x3_4 : Sum (page 58027) 96 2 9663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58027x2_4 : Sum (page 58027) 64 34 (-6667) := join (a:=64) (n:=32) (m:=2) (z:=(-16330)) (w:=9663) p58027x2_3 p58027x3_4
private theorem p58027x0_4 : Sum (page 58027) 0 98 (-3553) := join (a:=0) (n:=64) (m:=34) (z:=3114) (w:=(-6667)) p58027x0_2 p58027x2_4
private theorem r58027 : Mixed 58027 58028 := rect_one (certify (K:=171) (blocks:=98) (s:=134) (t:=(-3553)) (by decide +kernel) s58027x0_1 p58027x0_4 (by decide +kernel))
private theorem g58027 : Mixed 58028 58031 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s58031x0_1 : Sum (candidate 58031) 1 171 133 := checked (by decide +kernel)
private theorem p58031x0_1 : Sum (page 58031) 0 32 15836 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58031x1_2 : Sum (page 58031) 32 32 (-12736) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58031x0_2 : Sum (page 58031) 0 64 3100 := join (a:=0) (n:=32) (m:=32) (z:=15836) (w:=(-12736)) p58031x0_1 p58031x1_2
private theorem p58031x2_3 : Sum (page 58031) 64 32 (-16313) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58031x3_4 : Sum (page 58031) 96 2 9661 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58031x2_4 : Sum (page 58031) 64 34 (-6652) := join (a:=64) (n:=32) (m:=2) (z:=(-16313)) (w:=9661) p58031x2_3 p58031x3_4
private theorem p58031x0_4 : Sum (page 58031) 0 98 (-3552) := join (a:=0) (n:=64) (m:=34) (z:=3100) (w:=(-6652)) p58031x0_2 p58031x2_4
private theorem r58031 : Mixed 58031 58032 := rect_one (certify (K:=171) (blocks:=98) (s:=133) (t:=(-3552)) (by decide +kernel) s58031x0_1 p58031x0_4 (by decide +kernel))
private theorem g58031 : Mixed 58032 58043 := from_sparse (skip_interval (n:=11) (w:=0x812083f8080e04018090610) (by decide +kernel))
private theorem s58043x0_1 : Sum (candidate 58043) 1 171 159 := checked (by decide +kernel)
private theorem p58043x0_1 : Sum (page 58043) 0 32 15820 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58043x1_2 : Sum (page 58043) 32 32 (-12739) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58043x0_2 : Sum (page 58043) 0 64 3081 := join (a:=0) (n:=32) (m:=32) (z:=15820) (w:=(-12739)) p58043x0_1 p58043x1_2
private theorem p58043x2_3 : Sum (page 58043) 64 32 (-16327) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58043x3_4 : Sum (page 58043) 96 2 9668 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58043x2_4 : Sum (page 58043) 64 34 (-6659) := join (a:=64) (n:=32) (m:=2) (z:=(-16327)) (w:=9668) p58043x2_3 p58043x3_4
private theorem p58043x0_4 : Sum (page 58043) 0 98 (-3578) := join (a:=0) (n:=64) (m:=34) (z:=3081) (w:=(-6659)) p58043x0_2 p58043x2_4
private theorem r58043 : Mixed 58043 58044 := rect_one (certify (K:=171) (blocks:=98) (s:=159) (t:=(-3578)) (by decide +kernel) s58043x0_1 p58043x0_4 (by decide +kernel))
private theorem g58043 : Mixed 58044 58049 := from_sparse (skip_interval (n:=5) (w:=0x40018080a04) (by decide +kernel))
private theorem s58049x0_1 : Sum (candidate 58049) 1 171 185 := checked (by decide +kernel)
private theorem p58049x0_1 : Sum (page 58049) 0 32 15836 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58049x1_2 : Sum (page 58049) 32 32 (-12740) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58049x0_2 : Sum (page 58049) 0 64 3096 := join (a:=0) (n:=32) (m:=32) (z:=15836) (w:=(-12740)) p58049x0_1 p58049x1_2
private theorem p58049x2_3 : Sum (page 58049) 64 32 (-16363) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58049x3_4 : Sum (page 58049) 96 2 9663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58049x2_4 : Sum (page 58049) 64 34 (-6700) := join (a:=64) (n:=32) (m:=2) (z:=(-16363)) (w:=9663) p58049x2_3 p58049x3_4
private theorem p58049x0_4 : Sum (page 58049) 0 98 (-3604) := join (a:=0) (n:=64) (m:=34) (z:=3096) (w:=(-6700)) p58049x0_2 p58049x2_4
private theorem r58049 : Mixed 58049 58050 := rect_one (certify (K:=171) (blocks:=98) (s:=185) (t:=(-3604)) (by decide +kernel) s58049x0_1 p58049x0_4 (by decide +kernel))
private theorem g58049 : Mixed 58050 58057 := from_sparse (skip_interval (n:=7) (w:=0x200a02018100e02) (by decide +kernel))
private theorem s58057x0_1 : Sum (candidate 58057) 1 171 170 := checked (by decide +kernel)
private theorem p58057x0_1 : Sum (page 58057) 0 32 15866 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58057x1_2 : Sum (page 58057) 32 32 (-12750) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58057x0_2 : Sum (page 58057) 0 64 3116 := join (a:=0) (n:=32) (m:=32) (z:=15866) (w:=(-12750)) p58057x0_1 p58057x1_2
private theorem p58057x2_3 : Sum (page 58057) 64 32 (-16363) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58057x3_4 : Sum (page 58057) 96 2 9658 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58057x2_4 : Sum (page 58057) 64 34 (-6705) := join (a:=64) (n:=32) (m:=2) (z:=(-16363)) (w:=9658) p58057x2_3 p58057x3_4
private theorem p58057x0_4 : Sum (page 58057) 0 98 (-3589) := join (a:=0) (n:=64) (m:=34) (z:=3116) (w:=(-6705)) p58057x0_2 p58057x2_4
private theorem r58057 : Mixed 58057 58058 := rect_one (certify (K:=171) (blocks:=98) (s:=170) (t:=(-3589)) (by decide +kernel) s58057x0_1 p58057x0_4 (by decide +kernel))
private theorem g58057 : Mixed 58058 58061 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s58061x0_1 : Sum (candidate 58061) 1 171 176 := checked (by decide +kernel)
private theorem p58061x0_1 : Sum (page 58061) 0 32 15858 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58061x1_2 : Sum (page 58061) 32 32 (-12769) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58061x0_2 : Sum (page 58061) 0 64 3089 := join (a:=0) (n:=32) (m:=32) (z:=15858) (w:=(-12769)) p58061x0_1 p58061x1_2
private theorem p58061x2_3 : Sum (page 58061) 64 32 (-16343) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58061x3_4 : Sum (page 58061) 96 2 9659 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58061x2_4 : Sum (page 58061) 64 34 (-6684) := join (a:=64) (n:=32) (m:=2) (z:=(-16343)) (w:=9659) p58061x2_3 p58061x3_4
private theorem p58061x0_4 : Sum (page 58061) 0 98 (-3595) := join (a:=0) (n:=64) (m:=34) (z:=3089) (w:=(-6684)) p58061x0_2 p58061x2_4
private theorem r58061 : Mixed 58061 58062 := rect_one (certify (K:=171) (blocks:=98) (s:=176) (t:=(-3595)) (by decide +kernel) s58061x0_1 p58061x0_4 (by decide +kernel))
private theorem g58061 : Mixed 58062 58067 := from_sparse (skip_interval (n:=5) (w:=0x2018403e02) (by decide +kernel))
private theorem s58067x0_1 : Sum (candidate 58067) 1 171 159 := checked (by decide +kernel)
private theorem p58067x0_1 : Sum (page 58067) 0 32 15885 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58067x1_2 : Sum (page 58067) 32 32 (-12826) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58067x0_2 : Sum (page 58067) 0 64 3059 := join (a:=0) (n:=32) (m:=32) (z:=15885) (w:=(-12826)) p58067x0_1 p58067x1_2
private theorem p58067x2_3 : Sum (page 58067) 64 32 (-16294) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58067x3_4 : Sum (page 58067) 96 2 9657 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58067x2_4 : Sum (page 58067) 64 34 (-6637) := join (a:=64) (n:=32) (m:=2) (z:=(-16294)) (w:=9657) p58067x2_3 p58067x3_4
private theorem p58067x0_4 : Sum (page 58067) 0 98 (-3578) := join (a:=0) (n:=64) (m:=34) (z:=3059) (w:=(-6637)) p58067x0_2 p58067x2_4
private theorem r58067 : Mixed 58067 58068 := rect_one (certify (K:=171) (blocks:=98) (s:=159) (t:=(-3578)) (by decide +kernel) s58067x0_1 p58067x0_4 (by decide +kernel))
private theorem g58067 : Mixed 58068 58073 := from_sparse (skip_interval (n:=5) (w:=0x8018081604) (by decide +kernel))
private theorem s58073x0_1 : Sum (candidate 58073) 1 171 193 := checked (by decide +kernel)
private theorem p58073x0_1 : Sum (page 58073) 0 32 15876 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58073x1_2 : Sum (page 58073) 32 32 (-12829) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58073x0_2 : Sum (page 58073) 0 64 3047 := join (a:=0) (n:=32) (m:=32) (z:=15876) (w:=(-12829)) p58073x0_1 p58073x1_2
private theorem p58073x2_3 : Sum (page 58073) 64 32 (-16309) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58073x3_4 : Sum (page 58073) 96 2 9650 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58073x2_4 : Sum (page 58073) 64 34 (-6659) := join (a:=64) (n:=32) (m:=2) (z:=(-16309)) (w:=9650) p58073x2_3 p58073x3_4
private theorem p58073x0_4 : Sum (page 58073) 0 98 (-3612) := join (a:=0) (n:=64) (m:=34) (z:=3047) (w:=(-6659)) p58073x0_2 p58073x2_4
private theorem r58073 : Mixed 58073 58074 := rect_one (certify (K:=171) (blocks:=98) (s:=193) (t:=(-3612)) (by decide +kernel) s58073x0_1 p58073x0_4 (by decide +kernel))
private theorem g58073 : Mixed 58074 58081 := from_sparse (skip_interval (n:=7) (w:=0x800e02778103202) (by decide +kernel))
private theorem s58081x0_1 : Sum (candidate 58081) 1 171 152 := checked (by decide +kernel)
private theorem p58081x0_1 : Sum (page 58081) 0 32 15842 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58081x1_2 : Sum (page 58081) 32 32 (-12778) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58081x0_2 : Sum (page 58081) 0 64 3064 := join (a:=0) (n:=32) (m:=32) (z:=15842) (w:=(-12778)) p58081x0_1 p58081x1_2
private theorem p58081x2_3 : Sum (page 58081) 64 32 (-16289) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58081x3_4 : Sum (page 58081) 96 2 9654 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58081x2_4 : Sum (page 58081) 64 34 (-6635) := join (a:=64) (n:=32) (m:=2) (z:=(-16289)) (w:=9654) p58081x2_3 p58081x3_4
private theorem p58081x0_4 : Sum (page 58081) 0 98 (-3571) := join (a:=0) (n:=64) (m:=34) (z:=3064) (w:=(-6635)) p58081x0_2 p58081x2_4
private theorem r58081 : Mixed 58081 58082 := rect_one (certify (K:=171) (blocks:=98) (s:=152) (t:=(-3571)) (by decide +kernel) s58081x0_1 p58081x0_4 (by decide +kernel))
private theorem g58081 : Mixed 58082 58099 := from_sparse (skip_interval (n:=17) (w:=0x2068401202038101602018203a02028100602) (by decide +kernel))
private theorem s58099x0_1 : Sum (candidate 58099) 1 171 163 := checked (by decide +kernel)
private theorem p58099x0_1 : Sum (page 58099) 0 32 15822 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58099x1_2 : Sum (page 58099) 32 32 (-12757) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58099x0_2 : Sum (page 58099) 0 64 3065 := join (a:=0) (n:=32) (m:=32) (z:=15822) (w:=(-12757)) p58099x0_1 p58099x1_2
private theorem p58099x2_3 : Sum (page 58099) 64 32 (-16301) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58099x3_4 : Sum (page 58099) 96 2 9654 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58099x2_4 : Sum (page 58099) 64 34 (-6647) := join (a:=64) (n:=32) (m:=2) (z:=(-16301)) (w:=9654) p58099x2_3 p58099x3_4
private theorem p58099x0_4 : Sum (page 58099) 0 98 (-3582) := join (a:=0) (n:=64) (m:=34) (z:=3065) (w:=(-6647)) p58099x0_2 p58099x2_4
private theorem r58099 : Mixed 58099 58100 := rect_one (certify (K:=171) (blocks:=98) (s:=163) (t:=(-3582)) (by decide +kernel) s58099x0_1 p58099x0_4 (by decide +kernel))
private theorem g58099 : Mixed 58100 58109 := from_sparse (skip_interval (n:=9) (w:=0x4018080a08308080604) (by decide +kernel))
private theorem s58109x0_1 : Sum (candidate 58109) 1 171 149 := checked (by decide +kernel)
private theorem p58109x0_1 : Sum (page 58109) 0 32 15829 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58109x1_2 : Sum (page 58109) 32 32 (-12745) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58109x0_2 : Sum (page 58109) 0 64 3084 := join (a:=0) (n:=32) (m:=32) (z:=15829) (w:=(-12745)) p58109x0_1 p58109x1_2
private theorem p58109x2_3 : Sum (page 58109) 64 32 (-16300) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58109x3_4 : Sum (page 58109) 96 2 9648 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58109x2_4 : Sum (page 58109) 64 34 (-6652) := join (a:=64) (n:=32) (m:=2) (z:=(-16300)) (w:=9648) p58109x2_3 p58109x3_4
private theorem p58109x0_4 : Sum (page 58109) 0 98 (-3568) := join (a:=0) (n:=64) (m:=34) (z:=3084) (w:=(-6652)) p58109x0_2 p58109x2_4
private theorem r58109 : Mixed 58109 58110 := rect_one (certify (K:=171) (blocks:=98) (s:=149) (t:=(-3568)) (by decide +kernel) s58109x0_1 p58109x0_4 (by decide +kernel))
private theorem g58109 : Mixed 58110 58111 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s58111x0_1 : Sum (candidate 58111) 1 171 148 := checked (by decide +kernel)
private theorem p58111x0_1 : Sum (page 58111) 0 32 15839 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58111x1_2 : Sum (page 58111) 32 32 (-12764) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58111x0_2 : Sum (page 58111) 0 64 3075 := join (a:=0) (n:=32) (m:=32) (z:=15839) (w:=(-12764)) p58111x0_1 p58111x1_2
private theorem p58111x2_3 : Sum (page 58111) 64 32 (-16287) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58111x3_4 : Sum (page 58111) 96 2 9645 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58111x2_4 : Sum (page 58111) 64 34 (-6642) := join (a:=64) (n:=32) (m:=2) (z:=(-16287)) (w:=9645) p58111x2_3 p58111x3_4
private theorem p58111x0_4 : Sum (page 58111) 0 98 (-3567) := join (a:=0) (n:=64) (m:=34) (z:=3075) (w:=(-6642)) p58111x0_2 p58111x2_4
private theorem r58111 : Mixed 58111 58112 := rect_one (certify (K:=171) (blocks:=98) (s:=148) (t:=(-3567)) (by decide +kernel) s58111x0_1 p58111x0_4 (by decide +kernel))
private theorem g58111 : Mixed 58112 58129 := from_sparse (skip_interval (n:=17) (w:=0x10128080604068080e0801808b2040280812e3) (by decide +kernel))
private theorem s58129x0_1 : Sum (candidate 58129) 1 171 194 := checked (by decide +kernel)
private theorem p58129x0_1 : Sum (page 58129) 0 32 15852 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58129x1_2 : Sum (page 58129) 32 32 (-12813) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58129x0_2 : Sum (page 58129) 0 64 3039 := join (a:=0) (n:=32) (m:=32) (z:=15852) (w:=(-12813)) p58129x0_1 p58129x1_2
private theorem p58129x2_3 : Sum (page 58129) 64 32 (-16291) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58129x3_4 : Sum (page 58129) 96 2 9639 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58129x2_4 : Sum (page 58129) 64 34 (-6652) := join (a:=64) (n:=32) (m:=2) (z:=(-16291)) (w:=9639) p58129x2_3 p58129x3_4
private theorem p58129x0_4 : Sum (page 58129) 0 98 (-3613) := join (a:=0) (n:=64) (m:=34) (z:=3039) (w:=(-6652)) p58129x0_2 p58129x2_4
private theorem r58129 : Mixed 58129 58130 := rect_one (certify (K:=171) (blocks:=98) (s:=194) (t:=(-3613)) (by decide +kernel) s58129x0_1 p58129x0_4 (by decide +kernel))
private theorem g58129 : Mixed 58130 58147 := from_sparse (skip_interval (n:=17) (w:=0x20288006021a8105e02018200a021e8103602) (by decide +kernel))
private theorem s58147x0_1 : Sum (candidate 58147) 1 171 143 := checked (by decide +kernel)
private theorem p58147x0_1 : Sum (page 58147) 0 32 15829 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58147x1_2 : Sum (page 58147) 32 32 (-12783) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58147x0_2 : Sum (page 58147) 0 64 3046 := join (a:=0) (n:=32) (m:=32) (z:=15829) (w:=(-12783)) p58147x0_1 p58147x1_2
private theorem p58147x2_3 : Sum (page 58147) 64 32 (-16247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58147x3_4 : Sum (page 58147) 96 2 9639 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58147x2_4 : Sum (page 58147) 64 34 (-6608) := join (a:=64) (n:=32) (m:=2) (z:=(-16247)) (w:=9639) p58147x2_3 p58147x3_4
private theorem p58147x0_4 : Sum (page 58147) 0 98 (-3562) := join (a:=0) (n:=64) (m:=34) (z:=3046) (w:=(-6608)) p58147x0_2 p58147x2_4
private theorem r58147 : Mixed 58147 58148 := rect_one (certify (K:=171) (blocks:=98) (s:=143) (t:=(-3562)) (by decide +kernel) s58147x0_1 p58147x0_4 (by decide +kernel))
private theorem g58147 : Mixed 58148 58151 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s58151x0_1 : Sum (candidate 58151) 1 171 183 := checked (by decide +kernel)
private theorem p58151x0_1 : Sum (page 58151) 0 32 15811 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58151x1_2 : Sum (page 58151) 32 32 (-12792) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58151x0_2 : Sum (page 58151) 0 64 3019 := join (a:=0) (n:=32) (m:=32) (z:=15811) (w:=(-12792)) p58151x0_1 p58151x1_2
private theorem p58151x2_3 : Sum (page 58151) 64 32 (-16256) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58151x3_4 : Sum (page 58151) 96 2 9635 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58151x2_4 : Sum (page 58151) 64 34 (-6621) := join (a:=64) (n:=32) (m:=2) (z:=(-16256)) (w:=9635) p58151x2_3 p58151x3_4
private theorem p58151x0_4 : Sum (page 58151) 0 98 (-3602) := join (a:=0) (n:=64) (m:=34) (z:=3019) (w:=(-6621)) p58151x0_2 p58151x2_4
private theorem r58151 : Mixed 58151 58152 := rect_one (certify (K:=171) (blocks:=98) (s:=183) (t:=(-3602)) (by decide +kernel) s58151x0_1 p58151x0_4 (by decide +kernel))
private theorem g58151 : Mixed 58152 58153 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s58153x0_1 : Sum (candidate 58153) 1 171 150 := checked (by decide +kernel)
private theorem p58153x0_1 : Sum (page 58153) 0 32 15798 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58153x1_2 : Sum (page 58153) 32 32 (-12757) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58153x0_2 : Sum (page 58153) 0 64 3041 := join (a:=0) (n:=32) (m:=32) (z:=15798) (w:=(-12757)) p58153x0_1 p58153x1_2
private theorem p58153x2_3 : Sum (page 58153) 64 32 (-16247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58153x3_4 : Sum (page 58153) 96 2 9637 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58153x2_4 : Sum (page 58153) 64 34 (-6610) := join (a:=64) (n:=32) (m:=2) (z:=(-16247)) (w:=9637) p58153x2_3 p58153x3_4
private theorem p58153x0_4 : Sum (page 58153) 0 98 (-3569) := join (a:=0) (n:=64) (m:=34) (z:=3041) (w:=(-6610)) p58153x0_2 p58153x2_4
private theorem r58153 : Mixed 58153 58154 := rect_one (certify (K:=171) (blocks:=98) (s:=150) (t:=(-3569)) (by decide +kernel) s58153x0_1 p58153x0_4 (by decide +kernel))
private theorem g58153 : Mixed 58154 58169 := from_sparse (skip_interval (n:=15) (w:=0x201202028106202018402602058100602) (by decide +kernel))
private theorem s58169x0_1 : Sum (candidate 58169) 1 171 178 := checked (by decide +kernel)
private theorem p58169x0_1 : Sum (page 58169) 0 32 15805 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58169x1_2 : Sum (page 58169) 32 32 (-12719) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58169x0_2 : Sum (page 58169) 0 64 3086 := join (a:=0) (n:=32) (m:=32) (z:=15805) (w:=(-12719)) p58169x0_1 p58169x1_2
private theorem p58169x2_3 : Sum (page 58169) 64 32 (-16313) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58169x3_4 : Sum (page 58169) 96 2 9630 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58169x2_4 : Sum (page 58169) 64 34 (-6683) := join (a:=64) (n:=32) (m:=2) (z:=(-16313)) (w:=9630) p58169x2_3 p58169x3_4
private theorem p58169x0_4 : Sum (page 58169) 0 98 (-3597) := join (a:=0) (n:=64) (m:=34) (z:=3086) (w:=(-6683)) p58169x0_2 p58169x2_4
private theorem r58169 : Mixed 58169 58170 := rect_one (certify (K:=171) (blocks:=98) (s:=178) (t:=(-3597)) (by decide +kernel) s58169x0_1 p58169x0_4 (by decide +kernel))
private theorem g58169 : Mixed 58170 58171 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s58171x0_1 : Sum (candidate 58171) 1 171 172 := checked (by decide +kernel)
private theorem p58171x0_1 : Sum (page 58171) 0 32 15837 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58171x1_2 : Sum (page 58171) 32 32 (-12737) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58171x0_2 : Sum (page 58171) 0 64 3100 := join (a:=0) (n:=32) (m:=32) (z:=15837) (w:=(-12737)) p58171x0_1 p58171x1_2
private theorem p58171x2_3 : Sum (page 58171) 64 32 (-16319) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58171x3_4 : Sum (page 58171) 96 2 9628 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58171x2_4 : Sum (page 58171) 64 34 (-6691) := join (a:=64) (n:=32) (m:=2) (z:=(-16319)) (w:=9628) p58171x2_3 p58171x3_4
private theorem p58171x0_4 : Sum (page 58171) 0 98 (-3591) := join (a:=0) (n:=64) (m:=34) (z:=3100) (w:=(-6691)) p58171x0_2 p58171x2_4
private theorem r58171 : Mixed 58171 58172 := rect_one (certify (K:=171) (blocks:=98) (s:=172) (t:=(-3591)) (by decide +kernel) s58171x0_1 p58171x0_4 (by decide +kernel))
private theorem g58171 : Mixed 58172 58189 := from_sparse (skip_interval (n:=17) (w:=0x40f8083608298089204018080e400c8080604) (by decide +kernel))
private theorem s58189x0_1 : Sum (candidate 58189) 1 171 141 := checked (by decide +kernel)
private theorem p58189x0_1 : Sum (page 58189) 0 32 15813 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58189x1_2 : Sum (page 58189) 32 32 (-12730) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58189x0_2 : Sum (page 58189) 0 64 3083 := join (a:=0) (n:=32) (m:=32) (z:=15813) (w:=(-12730)) p58189x0_1 p58189x1_2
private theorem p58189x2_3 : Sum (page 58189) 64 32 (-16265) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58189x3_4 : Sum (page 58189) 96 2 9622 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58189x2_4 : Sum (page 58189) 64 34 (-6643) := join (a:=64) (n:=32) (m:=2) (z:=(-16265)) (w:=9622) p58189x2_3 p58189x3_4
private theorem p58189x0_4 : Sum (page 58189) 0 98 (-3560) := join (a:=0) (n:=64) (m:=34) (z:=3083) (w:=(-6643)) p58189x0_2 p58189x2_4
private theorem r58189 : Mixed 58189 58190 := rect_one (certify (K:=171) (blocks:=98) (s:=141) (t:=(-3560)) (by decide +kernel) s58189x0_1 p58189x0_4 (by decide +kernel))
private theorem g58189 : Mixed 58190 58193 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s58193x0_1 : Sum (candidate 58193) 1 171 155 := checked (by decide +kernel)
private theorem p58193x0_1 : Sum (page 58193) 0 32 15813 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58193x1_2 : Sum (page 58193) 32 32 (-12749) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58193x0_2 : Sum (page 58193) 0 64 3064 := join (a:=0) (n:=32) (m:=32) (z:=15813) (w:=(-12749)) p58193x0_1 p58193x1_2
private theorem p58193x2_3 : Sum (page 58193) 64 32 (-16257) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58193x3_4 : Sum (page 58193) 96 2 9619 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58193x2_4 : Sum (page 58193) 64 34 (-6638) := join (a:=64) (n:=32) (m:=2) (z:=(-16257)) (w:=9619) p58193x2_3 p58193x3_4
private theorem p58193x0_4 : Sum (page 58193) 0 98 (-3574) := join (a:=0) (n:=64) (m:=34) (z:=3064) (w:=(-6638)) p58193x0_2 p58193x2_4
private theorem r58193 : Mixed 58193 58194 := rect_one (certify (K:=171) (blocks:=98) (s:=155) (t:=(-3574)) (by decide +kernel) s58193x0_1 p58193x0_4 (by decide +kernel))
private theorem g58193 : Mixed 58194 58199 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s58199x0_1 : Sum (candidate 58199) 1 171 146 := checked (by decide +kernel)
private theorem p58199x0_1 : Sum (page 58199) 0 32 15861 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58199x1_2 : Sum (page 58199) 32 32 (-12784) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58199x0_2 : Sum (page 58199) 0 64 3077 := join (a:=0) (n:=32) (m:=32) (z:=15861) (w:=(-12784)) p58199x0_1 p58199x1_2
private theorem p58199x2_3 : Sum (page 58199) 64 32 (-16256) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58199x3_4 : Sum (page 58199) 96 2 9614 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58199x2_4 : Sum (page 58199) 64 34 (-6642) := join (a:=64) (n:=32) (m:=2) (z:=(-16256)) (w:=9614) p58199x2_3 p58199x3_4
private theorem p58199x0_4 : Sum (page 58199) 0 98 (-3565) := join (a:=0) (n:=64) (m:=34) (z:=3077) (w:=(-6642)) p58199x0_2 p58199x2_4
private theorem r58199 : Mixed 58199 58200 := rect_one (certify (K:=171) (blocks:=98) (s:=146) (t:=(-3565)) (by decide +kernel) s58199x0_1 p58199x0_4 (by decide +kernel))
private theorem g58199 : Mixed 58200 58207 := from_sparse (skip_interval (n:=7) (w:=0x80a0404808f208) (by decide +kernel))
private theorem s58207x0_1 : Sum (candidate 58207) 1 171 115 := checked (by decide +kernel)
private theorem p58207x0_1 : Sum (page 58207) 0 32 15850 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58207x1_2 : Sum (page 58207) 32 32 (-12765) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58207x0_2 : Sum (page 58207) 0 64 3085 := join (a:=0) (n:=32) (m:=32) (z:=15850) (w:=(-12765)) p58207x0_1 p58207x1_2
private theorem p58207x2_3 : Sum (page 58207) 64 32 (-16226) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58207x3_4 : Sum (page 58207) 96 2 9607 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58207x2_4 : Sum (page 58207) 64 34 (-6619) := join (a:=64) (n:=32) (m:=2) (z:=(-16226)) (w:=9607) p58207x2_3 p58207x3_4
private theorem p58207x0_4 : Sum (page 58207) 0 98 (-3534) := join (a:=0) (n:=64) (m:=34) (z:=3085) (w:=(-6619)) p58207x0_2 p58207x2_4
private theorem r58207 : Mixed 58207 58208 := rect_one (certify (K:=171) (blocks:=98) (s:=115) (t:=(-3534)) (by decide +kernel) s58207x0_1 p58207x0_4 (by decide +kernel))
private theorem g58207 : Mixed 58208 58211 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s58211x0_1 : Sum (candidate 58211) 1 171 160 := checked (by decide +kernel)
private theorem p58211x0_1 : Sum (page 58211) 0 32 15801 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58211x1_2 : Sum (page 58211) 32 32 (-12756) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58211x0_2 : Sum (page 58211) 0 64 3045 := join (a:=0) (n:=32) (m:=32) (z:=15801) (w:=(-12756)) p58211x0_1 p58211x1_2
private theorem p58211x2_3 : Sum (page 58211) 64 32 (-16229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58211x3_4 : Sum (page 58211) 96 2 9605 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58211x2_4 : Sum (page 58211) 64 34 (-6624) := join (a:=64) (n:=32) (m:=2) (z:=(-16229)) (w:=9605) p58211x2_3 p58211x3_4
private theorem p58211x0_4 : Sum (page 58211) 0 98 (-3579) := join (a:=0) (n:=64) (m:=34) (z:=3045) (w:=(-6624)) p58211x0_2 p58211x2_4
private theorem r58211 : Mixed 58211 58212 := rect_one (certify (K:=171) (blocks:=98) (s:=160) (t:=(-3579)) (by decide +kernel) s58211x0_1 p58211x0_4 (by decide +kernel))
private theorem g58211 : Mixed 58212 58217 := from_sparse (skip_interval (n:=5) (w:=0x8018082e04) (by decide +kernel))
private theorem s58217x0_1 : Sum (candidate 58217) 1 171 153 := checked (by decide +kernel)
private theorem p58217x0_1 : Sum (page 58217) 0 32 15794 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58217x1_2 : Sum (page 58217) 32 32 (-12767) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58217x0_2 : Sum (page 58217) 0 64 3027 := join (a:=0) (n:=32) (m:=32) (z:=15794) (w:=(-12767)) p58217x0_1 p58217x1_2
private theorem p58217x2_3 : Sum (page 58217) 64 32 (-16206) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58217x3_4 : Sum (page 58217) 96 2 9607 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58217x2_4 : Sum (page 58217) 64 34 (-6599) := join (a:=64) (n:=32) (m:=2) (z:=(-16206)) (w:=9607) p58217x2_3 p58217x3_4
private theorem p58217x0_4 : Sum (page 58217) 0 98 (-3572) := join (a:=0) (n:=64) (m:=34) (z:=3027) (w:=(-6599)) p58217x0_2 p58217x2_4
private theorem r58217 : Mixed 58217 58218 := rect_one (certify (K:=171) (blocks:=98) (s:=153) (t:=(-3572)) (by decide +kernel) s58217x0_1 p58217x0_4 (by decide +kernel))
private theorem g58217 : Mixed 58218 58229 := from_sparse (skip_interval (n:=11) (w:=0x1006020c8401602048100e02) (by decide +kernel))
private theorem s58229x0_1 : Sum (candidate 58229) 1 171 80 := checked (by decide +kernel)
private theorem p58229x0_1 : Sum (page 58229) 0 32 15791 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58229x1_2 : Sum (page 58229) 32 32 (-12704) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58229x0_2 : Sum (page 58229) 0 64 3087 := join (a:=0) (n:=32) (m:=32) (z:=15791) (w:=(-12704)) p58229x0_1 p58229x1_2
private theorem p58229x2_3 : Sum (page 58229) 64 32 (-16197) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58229x3_4 : Sum (page 58229) 96 2 9611 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58229x2_4 : Sum (page 58229) 64 34 (-6586) := join (a:=64) (n:=32) (m:=2) (z:=(-16197)) (w:=9611) p58229x2_3 p58229x3_4
private theorem p58229x0_4 : Sum (page 58229) 0 98 (-3499) := join (a:=0) (n:=64) (m:=34) (z:=3087) (w:=(-6586)) p58229x0_2 p58229x2_4
private theorem r58229 : Mixed 58229 58230 := rect_one (certify (K:=171) (blocks:=98) (s:=80) (t:=(-3499)) (by decide +kernel) s58229x0_1 p58229x0_4 (by decide +kernel))
private theorem g58229 : Mixed 58230 58231 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s58231x0_1 : Sum (candidate 58231) 1 171 71 := checked (by decide +kernel)
private theorem p58231x0_1 : Sum (page 58231) 0 32 15801 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58231x1_2 : Sum (page 58231) 32 32 (-12708) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58231x0_2 : Sum (page 58231) 0 64 3093 := join (a:=0) (n:=32) (m:=32) (z:=15801) (w:=(-12708)) p58231x0_1 p58231x1_2
private theorem p58231x2_3 : Sum (page 58231) 64 32 (-16195) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58231x3_4 : Sum (page 58231) 96 2 9612 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58231x2_4 : Sum (page 58231) 64 34 (-6583) := join (a:=64) (n:=32) (m:=2) (z:=(-16195)) (w:=9612) p58231x2_3 p58231x3_4
private theorem p58231x0_4 : Sum (page 58231) 0 98 (-3490) := join (a:=0) (n:=64) (m:=34) (z:=3093) (w:=(-6583)) p58231x0_2 p58231x2_4
private theorem r58231 : Mixed 58231 58232 := rect_one (certify (K:=171) (blocks:=98) (s:=71) (t:=(-3490)) (by decide +kernel) s58231x0_1 p58231x0_4 (by decide +kernel))
private theorem g58231 : Mixed 58232 58237 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s58237x0_1 : Sum (candidate 58237) 1 171 58 := checked (by decide +kernel)
private theorem p58237x0_1 : Sum (page 58237) 0 32 15784 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58237x1_2 : Sum (page 58237) 32 32 (-12684) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58237x0_2 : Sum (page 58237) 0 64 3100 := join (a:=0) (n:=32) (m:=32) (z:=15784) (w:=(-12684)) p58237x0_1 p58237x1_2
private theorem p58237x2_3 : Sum (page 58237) 64 32 (-16192) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58237x3_4 : Sum (page 58237) 96 2 9615 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58237x2_4 : Sum (page 58237) 64 34 (-6577) := join (a:=64) (n:=32) (m:=2) (z:=(-16192)) (w:=9615) p58237x2_3 p58237x3_4
private theorem p58237x0_4 : Sum (page 58237) 0 98 (-3477) := join (a:=0) (n:=64) (m:=34) (z:=3100) (w:=(-6577)) p58237x0_2 p58237x2_4
private theorem r58237 : Mixed 58237 58238 := rect_one (certify (K:=171) (blocks:=98) (s:=58) (t:=(-3477)) (by decide +kernel) s58237x0_1 p58237x0_4 (by decide +kernel))
private theorem g58237 : Mixed 58238 58243 := from_sparse (skip_interval (n:=5) (w:=0x245a00a202) (by decide +kernel))
private theorem s58243x0_1 : Sum (candidate 58243) 1 171 68 := checked (by decide +kernel)
private theorem p58243x0_1 : Sum (page 58243) 0 32 15791 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58243x1_2 : Sum (page 58243) 32 32 (-12683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58243x0_2 : Sum (page 58243) 0 64 3108 := join (a:=0) (n:=32) (m:=32) (z:=15791) (w:=(-12683)) p58243x0_1 p58243x1_2
private theorem p58243x2_3 : Sum (page 58243) 64 32 (-16207) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58243x3_4 : Sum (page 58243) 96 2 9612 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58243x2_4 : Sum (page 58243) 64 34 (-6595) := join (a:=64) (n:=32) (m:=2) (z:=(-16207)) (w:=9612) p58243x2_3 p58243x3_4
private theorem p58243x0_4 : Sum (page 58243) 0 98 (-3487) := join (a:=0) (n:=64) (m:=34) (z:=3108) (w:=(-6595)) p58243x0_2 p58243x2_4
private theorem r58243 : Mixed 58243 58244 := rect_one (certify (K:=171) (blocks:=98) (s:=68) (t:=(-3487)) (by decide +kernel) s58243x0_1 p58243x0_4 (by decide +kernel))
private theorem g58243 : Mixed 58244 58271 := from_sparse (skip_interval (n:=27) (w:=0x80604058080a08018086204088081210028081a04018083e08038080604) (by decide +kernel))
private theorem s58271x0_1 : Sum (candidate 58271) 1 171 120 := checked (by decide +kernel)
private theorem p58271x0_1 : Sum (page 58271) 0 32 15821 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58271x1_2 : Sum (page 58271) 32 32 (-12775) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58271x0_2 : Sum (page 58271) 0 64 3046 := join (a:=0) (n:=32) (m:=32) (z:=15821) (w:=(-12775)) p58271x0_1 p58271x1_2
private theorem p58271x2_3 : Sum (page 58271) 64 32 (-16197) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58271x3_4 : Sum (page 58271) 96 2 9612 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58271x2_4 : Sum (page 58271) 64 34 (-6585) := join (a:=64) (n:=32) (m:=2) (z:=(-16197)) (w:=9612) p58271x2_3 p58271x3_4
private theorem p58271x0_4 : Sum (page 58271) 0 98 (-3539) := join (a:=0) (n:=64) (m:=34) (z:=3046) (w:=(-6585)) p58271x0_2 p58271x2_4
private theorem r58271 : Mixed 58271 58272 := rect_one (certify (K:=171) (blocks:=98) (s:=120) (t:=(-3539)) (by decide +kernel) s58271x0_1 p58271x0_4 (by decide +kernel))
private theorem g58271 : Mixed 58272 58309 := from_sparse (skip_interval (n:=37) (w:=0x4638080640038095a0401808c208028083604238080e10018080a0453808060806808ca04048082620) (by decide +kernel))
private theorem s58309x0_1 : Sum (candidate 58309) 1 170 101 := checked (by decide +kernel)
private theorem p58309x0_1 : Sum (page 58309) 0 32 15784 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58309x1_2 : Sum (page 58309) 32 32 (-12694) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58309x0_2 : Sum (page 58309) 0 64 3090 := join (a:=0) (n:=32) (m:=32) (z:=15784) (w:=(-12694)) p58309x0_1 p58309x1_2
private theorem p58309x2_3 : Sum (page 58309) 64 32 (-16210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58309x3_4 : Sum (page 58309) 96 2 9620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58309x2_4 : Sum (page 58309) 64 34 (-6590) := join (a:=64) (n:=32) (m:=2) (z:=(-16210)) (w:=9620) p58309x2_3 p58309x3_4
private theorem p58309x0_4 : Sum (page 58309) 0 98 (-3500) := join (a:=0) (n:=64) (m:=34) (z:=3090) (w:=(-6590)) p58309x0_2 p58309x2_4
private theorem r58309 : Mixed 58309 58310 := rect_one (certify (K:=170) (blocks:=98) (s:=101) (t:=(-3500)) (by decide +kernel) s58309x0_1 p58309x0_4 (by decide +kernel))
private theorem g58309 : Mixed 58310 58313 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s58313x0_1 : Sum (candidate 58313) 1 170 117 := checked (by decide +kernel)
private theorem p58313x0_1 : Sum (page 58313) 0 32 15810 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58313x1_2 : Sum (page 58313) 32 32 (-12711) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58313x0_2 : Sum (page 58313) 0 64 3099 := join (a:=0) (n:=32) (m:=32) (z:=15810) (w:=(-12711)) p58313x0_1 p58313x1_2
private theorem p58313x2_3 : Sum (page 58313) 64 32 (-16238) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58313x3_4 : Sum (page 58313) 96 2 9623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58313x2_4 : Sum (page 58313) 64 34 (-6615) := join (a:=64) (n:=32) (m:=2) (z:=(-16238)) (w:=9623) p58313x2_3 p58313x3_4
private theorem p58313x0_4 : Sum (page 58313) 0 98 (-3516) := join (a:=0) (n:=64) (m:=34) (z:=3099) (w:=(-6615)) p58313x0_2 p58313x2_4
private theorem r58313 : Mixed 58313 58314 := rect_one (certify (K:=170) (blocks:=98) (s:=117) (t:=(-3516)) (by decide +kernel) s58313x0_1 p58313x0_4 (by decide +kernel))
private theorem g58313 : Mixed 58314 58321 := from_sparse (skip_interval (n:=7) (w:=0x403a02018100a02) (by decide +kernel))
private theorem s58321x0_1 : Sum (candidate 58321) 1 170 150 := checked (by decide +kernel)
private theorem p58321x0_1 : Sum (page 58321) 0 32 15794 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58321x1_2 : Sum (page 58321) 32 32 (-12745) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58321x0_2 : Sum (page 58321) 0 64 3049 := join (a:=0) (n:=32) (m:=32) (z:=15794) (w:=(-12745)) p58321x0_1 p58321x1_2
private theorem p58321x2_3 : Sum (page 58321) 64 32 (-16223) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58321x3_4 : Sum (page 58321) 96 2 9625 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58321x2_4 : Sum (page 58321) 64 34 (-6598) := join (a:=64) (n:=32) (m:=2) (z:=(-16223)) (w:=9625) p58321x2_3 p58321x3_4
private theorem p58321x0_4 : Sum (page 58321) 0 98 (-3549) := join (a:=0) (n:=64) (m:=34) (z:=3049) (w:=(-6598)) p58321x0_2 p58321x2_4
private theorem r58321 : Mixed 58321 58322 := rect_one (certify (K:=170) (blocks:=98) (s:=150) (t:=(-3549)) (by decide +kernel) s58321x0_1 p58321x0_4 (by decide +kernel))
private theorem g58321 : Mixed 58322 58337 := from_sparse (skip_interval (n:=15) (w:=0x800602058100e020482022020c8100602) (by decide +kernel))
private theorem s58337x0_1 : Sum (candidate 58337) 1 170 206 := checked (by decide +kernel)
private theorem p58337x0_1 : Sum (page 58337) 0 32 15761 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58337x1_2 : Sum (page 58337) 32 32 (-12721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58337x0_2 : Sum (page 58337) 0 64 3040 := join (a:=0) (n:=32) (m:=32) (z:=15761) (w:=(-12721)) p58337x0_1 p58337x1_2
private theorem p58337x2_3 : Sum (page 58337) 64 32 (-16253) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58337x3_4 : Sum (page 58337) 96 2 9608 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58337x2_4 : Sum (page 58337) 64 34 (-6645) := join (a:=64) (n:=32) (m:=2) (z:=(-16253)) (w:=9608) p58337x2_3 p58337x3_4
private theorem p58337x0_4 : Sum (page 58337) 0 98 (-3605) := join (a:=0) (n:=64) (m:=34) (z:=3040) (w:=(-6645)) p58337x0_2 p58337x2_4
private theorem r58337 : Mixed 58337 58338 := rect_one (certify (K:=170) (blocks:=98) (s:=206) (t:=(-3605)) (by decide +kernel) s58337x0_1 p58337x0_4 (by decide +kernel))
private theorem g58337 : Mixed 58338 58363 := from_sparse (skip_interval (n:=25) (w:=0x2088200602068100a02018402e0209810360202820520201811c602) (by decide +kernel))
private theorem s58363x0_1 : Sum (candidate 58363) 1 170 212 := checked (by decide +kernel)
private theorem p58363x0_1 : Sum (page 58363) 0 32 15709 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58363x1_2 : Sum (page 58363) 32 32 (-12724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58363x0_2 : Sum (page 58363) 0 64 2985 := join (a:=0) (n:=32) (m:=32) (z:=15709) (w:=(-12724)) p58363x0_1 p58363x1_2
private theorem p58363x2_3 : Sum (page 58363) 64 32 (-16205) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58363x3_4 : Sum (page 58363) 96 2 9609 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58363x2_4 : Sum (page 58363) 64 34 (-6596) := join (a:=64) (n:=32) (m:=2) (z:=(-16205)) (w:=9609) p58363x2_3 p58363x3_4
private theorem p58363x0_4 : Sum (page 58363) 0 98 (-3611) := join (a:=0) (n:=64) (m:=34) (z:=2985) (w:=(-6596)) p58363x0_2 p58363x2_4
private theorem r58363 : Mixed 58363 58364 := rect_one (certify (K:=170) (blocks:=98) (s:=212) (t:=(-3611)) (by decide +kernel) s58363x0_1 p58363x0_4 (by decide +kernel))
private theorem g58363 : Mixed 58364 58367 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s58367x0_1 : Sum (candidate 58367) 1 170 199 := checked (by decide +kernel)
private theorem p58367x0_1 : Sum (page 58367) 0 32 15728 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58367x1_2 : Sum (page 58367) 32 32 (-12728) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58367x0_2 : Sum (page 58367) 0 64 3000 := join (a:=0) (n:=32) (m:=32) (z:=15728) (w:=(-12728)) p58367x0_1 p58367x1_2
private theorem p58367x2_3 : Sum (page 58367) 64 32 (-16209) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58367x3_4 : Sum (page 58367) 96 2 9611 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58367x2_4 : Sum (page 58367) 64 34 (-6598) := join (a:=64) (n:=32) (m:=2) (z:=(-16209)) (w:=9611) p58367x2_3 p58367x3_4
private theorem p58367x0_4 : Sum (page 58367) 0 98 (-3598) := join (a:=0) (n:=64) (m:=34) (z:=3000) (w:=(-6598)) p58367x0_2 p58367x2_4
private theorem r58367 : Mixed 58367 58368 := rect_one (certify (K:=170) (blocks:=98) (s:=199) (t:=(-3598)) (by decide +kernel) s58367x0_1 p58367x0_4 (by decide +kernel))
private theorem g58367 : Mixed 58368 58369 := from_sparse (skip_interval (n:=1) (w:=0x39) (by decide +kernel))
private theorem s58369x0_1 : Sum (candidate 58369) 1 170 186 := checked (by decide +kernel)
private theorem p58369x0_1 : Sum (page 58369) 0 32 15748 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58369x1_2 : Sum (page 58369) 32 32 (-12735) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58369x0_2 : Sum (page 58369) 0 64 3013 := join (a:=0) (n:=32) (m:=32) (z:=15748) (w:=(-12735)) p58369x0_1 p58369x1_2
private theorem p58369x2_3 : Sum (page 58369) 64 32 (-16208) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58369x3_4 : Sum (page 58369) 96 2 9610 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58369x2_4 : Sum (page 58369) 64 34 (-6598) := join (a:=64) (n:=32) (m:=2) (z:=(-16208)) (w:=9610) p58369x2_3 p58369x3_4
private theorem p58369x0_4 : Sum (page 58369) 0 98 (-3585) := join (a:=0) (n:=64) (m:=34) (z:=3013) (w:=(-6598)) p58369x0_2 p58369x2_4
private theorem r58369 : Mixed 58369 58370 := rect_one (certify (K:=170) (blocks:=98) (s:=186) (t:=(-3585)) (by decide +kernel) s58369x0_1 p58369x0_4 (by decide +kernel))
private theorem g58369 : Mixed 58370 58379 := from_sparse (skip_interval (n:=9) (w:=0x201820fa02038100602) (by decide +kernel))
private theorem s58379x0_1 : Sum (candidate 58379) 1 172 56 := checked (by decide +kernel)
private theorem p58379x0_1 : Sum (page 58379) 0 32 15769 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58379x1_2 : Sum (page 58379) 32 32 (-12704) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58379x0_2 : Sum (page 58379) 0 64 3065 := join (a:=0) (n:=32) (m:=32) (z:=15769) (w:=(-12704)) p58379x0_1 p58379x1_2
private theorem p58379x2_3 : Sum (page 58379) 64 32 (-16218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58379x3_4 : Sum (page 58379) 96 1 1574 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58379x2_4 : Sum (page 58379) 64 33 (-14644) := join (a:=64) (n:=32) (m:=1) (z:=(-16218)) (w:=1574) p58379x2_3 p58379x3_4
private theorem p58379x0_4 : Sum (page 58379) 0 97 (-11579) := join (a:=0) (n:=64) (m:=33) (z:=3065) (w:=(-14644)) p58379x0_2 p58379x2_4
private theorem r58379 : Mixed 58379 58380 := rect_one (certify (K:=172) (blocks:=97) (s:=56) (t:=(-11579)) (by decide +kernel) s58379x0_1 p58379x0_4 (by decide +kernel))
private theorem g58379 : Mixed 58380 58391 := from_sparse (skip_interval (n:=11) (w:=0x80604038080a10048089e04) (by decide +kernel))
private theorem h0_1 : Mixed 57881 57882 := r57881
private theorem h1_2 : Mixed 57882 57899 := g57881
private theorem h2_3 : Mixed 57899 57900 := r57899
private theorem h1_3 : Mixed 57882 57900 := mixed_join (b:=57899) h1_2 h2_3
private theorem h0_3 : Mixed 57881 57900 := mixed_join (b:=57882) h0_1 h1_3
private theorem h3_4 : Mixed 57900 57901 := g57899
private theorem h4_5 : Mixed 57901 57902 := r57901
private theorem h5_6 : Mixed 57902 57917 := g57901
private theorem h4_6 : Mixed 57901 57917 := mixed_join (b:=57902) h4_5 h5_6
private theorem h3_6 : Mixed 57900 57917 := mixed_join (b:=57901) h3_4 h4_6
private theorem h0_6 : Mixed 57881 57917 := mixed_join (b:=57900) h0_3 h3_6
private theorem h6_7 : Mixed 57917 57918 := r57917
private theorem h7_8 : Mixed 57918 57923 := g57917
private theorem h8_9 : Mixed 57923 57924 := r57923
private theorem h7_9 : Mixed 57918 57924 := mixed_join (b:=57923) h7_8 h8_9
private theorem h6_9 : Mixed 57917 57924 := mixed_join (b:=57918) h6_7 h7_9
private theorem h9_10 : Mixed 57924 57943 := g57923
private theorem h10_11 : Mixed 57943 57944 := r57943
private theorem h11_12 : Mixed 57944 57947 := g57943
private theorem h10_12 : Mixed 57943 57947 := mixed_join (b:=57944) h10_11 h11_12
private theorem h9_12 : Mixed 57924 57947 := mixed_join (b:=57943) h9_10 h10_12
private theorem h6_12 : Mixed 57917 57947 := mixed_join (b:=57924) h6_9 h9_12
private theorem h0_12 : Mixed 57881 57947 := mixed_join (b:=57917) h0_6 h6_12
private theorem h12_13 : Mixed 57947 57948 := r57947
private theorem h13_14 : Mixed 57948 57973 := g57947
private theorem h14_15 : Mixed 57973 57974 := r57973
private theorem h13_15 : Mixed 57948 57974 := mixed_join (b:=57973) h13_14 h14_15
private theorem h12_15 : Mixed 57947 57974 := mixed_join (b:=57948) h12_13 h13_15
private theorem h15_16 : Mixed 57974 57977 := g57973
private theorem h16_17 : Mixed 57977 57978 := r57977
private theorem h17_18 : Mixed 57978 57991 := g57977
private theorem h16_18 : Mixed 57977 57991 := mixed_join (b:=57978) h16_17 h17_18
private theorem h15_18 : Mixed 57974 57991 := mixed_join (b:=57977) h15_16 h16_18
private theorem h12_18 : Mixed 57947 57991 := mixed_join (b:=57974) h12_15 h15_18
private theorem h18_19 : Mixed 57991 57992 := r57991
private theorem h19_20 : Mixed 57992 58013 := g57991
private theorem h20_21 : Mixed 58013 58014 := r58013
private theorem h19_21 : Mixed 57992 58014 := mixed_join (b:=58013) h19_20 h20_21
private theorem h18_21 : Mixed 57991 58014 := mixed_join (b:=57992) h18_19 h19_21
private theorem h21_22 : Mixed 58014 58027 := g58013
private theorem h22_23 : Mixed 58027 58028 := r58027
private theorem h23_24 : Mixed 58028 58031 := g58027
private theorem h22_24 : Mixed 58027 58031 := mixed_join (b:=58028) h22_23 h23_24
private theorem h21_24 : Mixed 58014 58031 := mixed_join (b:=58027) h21_22 h22_24
private theorem h18_24 : Mixed 57991 58031 := mixed_join (b:=58014) h18_21 h21_24
private theorem h12_24 : Mixed 57947 58031 := mixed_join (b:=57991) h12_18 h18_24
private theorem h0_24 : Mixed 57881 58031 := mixed_join (b:=57947) h0_12 h12_24
private theorem h24_25 : Mixed 58031 58032 := r58031
private theorem h25_26 : Mixed 58032 58043 := g58031
private theorem h26_27 : Mixed 58043 58044 := r58043
private theorem h25_27 : Mixed 58032 58044 := mixed_join (b:=58043) h25_26 h26_27
private theorem h24_27 : Mixed 58031 58044 := mixed_join (b:=58032) h24_25 h25_27
private theorem h27_28 : Mixed 58044 58049 := g58043
private theorem h28_29 : Mixed 58049 58050 := r58049
private theorem h29_30 : Mixed 58050 58057 := g58049
private theorem h28_30 : Mixed 58049 58057 := mixed_join (b:=58050) h28_29 h29_30
private theorem h27_30 : Mixed 58044 58057 := mixed_join (b:=58049) h27_28 h28_30
private theorem h24_30 : Mixed 58031 58057 := mixed_join (b:=58044) h24_27 h27_30
private theorem h30_31 : Mixed 58057 58058 := r58057
private theorem h31_32 : Mixed 58058 58061 := g58057
private theorem h32_33 : Mixed 58061 58062 := r58061
private theorem h31_33 : Mixed 58058 58062 := mixed_join (b:=58061) h31_32 h32_33
private theorem h30_33 : Mixed 58057 58062 := mixed_join (b:=58058) h30_31 h31_33
private theorem h33_34 : Mixed 58062 58067 := g58061
private theorem h34_35 : Mixed 58067 58068 := r58067
private theorem h35_36 : Mixed 58068 58073 := g58067
private theorem h34_36 : Mixed 58067 58073 := mixed_join (b:=58068) h34_35 h35_36
private theorem h33_36 : Mixed 58062 58073 := mixed_join (b:=58067) h33_34 h34_36
private theorem h30_36 : Mixed 58057 58073 := mixed_join (b:=58062) h30_33 h33_36
private theorem h24_36 : Mixed 58031 58073 := mixed_join (b:=58057) h24_30 h30_36
private theorem h36_37 : Mixed 58073 58074 := r58073
private theorem h37_38 : Mixed 58074 58081 := g58073
private theorem h38_39 : Mixed 58081 58082 := r58081
private theorem h37_39 : Mixed 58074 58082 := mixed_join (b:=58081) h37_38 h38_39
private theorem h36_39 : Mixed 58073 58082 := mixed_join (b:=58074) h36_37 h37_39
private theorem h39_40 : Mixed 58082 58099 := g58081
private theorem h40_41 : Mixed 58099 58100 := r58099
private theorem h41_42 : Mixed 58100 58109 := g58099
private theorem h40_42 : Mixed 58099 58109 := mixed_join (b:=58100) h40_41 h41_42
private theorem h39_42 : Mixed 58082 58109 := mixed_join (b:=58099) h39_40 h40_42
private theorem h36_42 : Mixed 58073 58109 := mixed_join (b:=58082) h36_39 h39_42
private theorem h42_43 : Mixed 58109 58110 := r58109
private theorem h43_44 : Mixed 58110 58111 := g58109
private theorem h44_45 : Mixed 58111 58112 := r58111
private theorem h43_45 : Mixed 58110 58112 := mixed_join (b:=58111) h43_44 h44_45
private theorem h42_45 : Mixed 58109 58112 := mixed_join (b:=58110) h42_43 h43_45
private theorem h45_46 : Mixed 58112 58129 := g58111
private theorem h46_47 : Mixed 58129 58130 := r58129
private theorem h47_48 : Mixed 58130 58147 := g58129
private theorem h46_48 : Mixed 58129 58147 := mixed_join (b:=58130) h46_47 h47_48
private theorem h45_48 : Mixed 58112 58147 := mixed_join (b:=58129) h45_46 h46_48
private theorem h42_48 : Mixed 58109 58147 := mixed_join (b:=58112) h42_45 h45_48
private theorem h36_48 : Mixed 58073 58147 := mixed_join (b:=58109) h36_42 h42_48
private theorem h24_48 : Mixed 58031 58147 := mixed_join (b:=58073) h24_36 h36_48
private theorem h0_48 : Mixed 57881 58147 := mixed_join (b:=58031) h0_24 h24_48
private theorem h48_49 : Mixed 58147 58148 := r58147
private theorem h49_50 : Mixed 58148 58151 := g58147
private theorem h50_51 : Mixed 58151 58152 := r58151
private theorem h49_51 : Mixed 58148 58152 := mixed_join (b:=58151) h49_50 h50_51
private theorem h48_51 : Mixed 58147 58152 := mixed_join (b:=58148) h48_49 h49_51
private theorem h51_52 : Mixed 58152 58153 := g58151
private theorem h52_53 : Mixed 58153 58154 := r58153
private theorem h53_54 : Mixed 58154 58169 := g58153
private theorem h52_54 : Mixed 58153 58169 := mixed_join (b:=58154) h52_53 h53_54
private theorem h51_54 : Mixed 58152 58169 := mixed_join (b:=58153) h51_52 h52_54
private theorem h48_54 : Mixed 58147 58169 := mixed_join (b:=58152) h48_51 h51_54
private theorem h54_55 : Mixed 58169 58170 := r58169
private theorem h55_56 : Mixed 58170 58171 := g58169
private theorem h56_57 : Mixed 58171 58172 := r58171
private theorem h55_57 : Mixed 58170 58172 := mixed_join (b:=58171) h55_56 h56_57
private theorem h54_57 : Mixed 58169 58172 := mixed_join (b:=58170) h54_55 h55_57
private theorem h57_58 : Mixed 58172 58189 := g58171
private theorem h58_59 : Mixed 58189 58190 := r58189
private theorem h59_60 : Mixed 58190 58193 := g58189
private theorem h58_60 : Mixed 58189 58193 := mixed_join (b:=58190) h58_59 h59_60
private theorem h57_60 : Mixed 58172 58193 := mixed_join (b:=58189) h57_58 h58_60
private theorem h54_60 : Mixed 58169 58193 := mixed_join (b:=58172) h54_57 h57_60
private theorem h48_60 : Mixed 58147 58193 := mixed_join (b:=58169) h48_54 h54_60
private theorem h60_61 : Mixed 58193 58194 := r58193
private theorem h61_62 : Mixed 58194 58199 := g58193
private theorem h62_63 : Mixed 58199 58200 := r58199
private theorem h61_63 : Mixed 58194 58200 := mixed_join (b:=58199) h61_62 h62_63
private theorem h60_63 : Mixed 58193 58200 := mixed_join (b:=58194) h60_61 h61_63
private theorem h63_64 : Mixed 58200 58207 := g58199
private theorem h64_65 : Mixed 58207 58208 := r58207
private theorem h65_66 : Mixed 58208 58211 := g58207
private theorem h64_66 : Mixed 58207 58211 := mixed_join (b:=58208) h64_65 h65_66
private theorem h63_66 : Mixed 58200 58211 := mixed_join (b:=58207) h63_64 h64_66
private theorem h60_66 : Mixed 58193 58211 := mixed_join (b:=58200) h60_63 h63_66
private theorem h66_67 : Mixed 58211 58212 := r58211
private theorem h67_68 : Mixed 58212 58217 := g58211
private theorem h68_69 : Mixed 58217 58218 := r58217
private theorem h67_69 : Mixed 58212 58218 := mixed_join (b:=58217) h67_68 h68_69
private theorem h66_69 : Mixed 58211 58218 := mixed_join (b:=58212) h66_67 h67_69
private theorem h69_70 : Mixed 58218 58229 := g58217
private theorem h70_71 : Mixed 58229 58230 := r58229
private theorem h71_72 : Mixed 58230 58231 := g58229
private theorem h70_72 : Mixed 58229 58231 := mixed_join (b:=58230) h70_71 h71_72
private theorem h69_72 : Mixed 58218 58231 := mixed_join (b:=58229) h69_70 h70_72
private theorem h66_72 : Mixed 58211 58231 := mixed_join (b:=58218) h66_69 h69_72
private theorem h60_72 : Mixed 58193 58231 := mixed_join (b:=58211) h60_66 h66_72
private theorem h48_72 : Mixed 58147 58231 := mixed_join (b:=58193) h48_60 h60_72
private theorem h72_73 : Mixed 58231 58232 := r58231
private theorem h73_74 : Mixed 58232 58237 := g58231
private theorem h74_75 : Mixed 58237 58238 := r58237
private theorem h73_75 : Mixed 58232 58238 := mixed_join (b:=58237) h73_74 h74_75
private theorem h72_75 : Mixed 58231 58238 := mixed_join (b:=58232) h72_73 h73_75
private theorem h75_76 : Mixed 58238 58243 := g58237
private theorem h76_77 : Mixed 58243 58244 := r58243
private theorem h77_78 : Mixed 58244 58271 := g58243
private theorem h76_78 : Mixed 58243 58271 := mixed_join (b:=58244) h76_77 h77_78
private theorem h75_78 : Mixed 58238 58271 := mixed_join (b:=58243) h75_76 h76_78
private theorem h72_78 : Mixed 58231 58271 := mixed_join (b:=58238) h72_75 h75_78
private theorem h78_79 : Mixed 58271 58272 := r58271
private theorem h79_80 : Mixed 58272 58309 := g58271
private theorem h80_81 : Mixed 58309 58310 := r58309
private theorem h79_81 : Mixed 58272 58310 := mixed_join (b:=58309) h79_80 h80_81
private theorem h78_81 : Mixed 58271 58310 := mixed_join (b:=58272) h78_79 h79_81
private theorem h81_82 : Mixed 58310 58313 := g58309
private theorem h82_83 : Mixed 58313 58314 := r58313
private theorem h83_84 : Mixed 58314 58321 := g58313
private theorem h82_84 : Mixed 58313 58321 := mixed_join (b:=58314) h82_83 h83_84
private theorem h81_84 : Mixed 58310 58321 := mixed_join (b:=58313) h81_82 h82_84
private theorem h78_84 : Mixed 58271 58321 := mixed_join (b:=58310) h78_81 h81_84
private theorem h72_84 : Mixed 58231 58321 := mixed_join (b:=58271) h72_78 h78_84
private theorem h84_85 : Mixed 58321 58322 := r58321
private theorem h85_86 : Mixed 58322 58337 := g58321
private theorem h86_87 : Mixed 58337 58338 := r58337
private theorem h85_87 : Mixed 58322 58338 := mixed_join (b:=58337) h85_86 h86_87
private theorem h84_87 : Mixed 58321 58338 := mixed_join (b:=58322) h84_85 h85_87
private theorem h87_88 : Mixed 58338 58363 := g58337
private theorem h88_89 : Mixed 58363 58364 := r58363
private theorem h89_90 : Mixed 58364 58367 := g58363
private theorem h88_90 : Mixed 58363 58367 := mixed_join (b:=58364) h88_89 h89_90
private theorem h87_90 : Mixed 58338 58367 := mixed_join (b:=58363) h87_88 h88_90
private theorem h84_90 : Mixed 58321 58367 := mixed_join (b:=58338) h84_87 h87_90
private theorem h90_91 : Mixed 58367 58368 := r58367
private theorem h91_92 : Mixed 58368 58369 := g58367
private theorem h92_93 : Mixed 58369 58370 := r58369
private theorem h91_93 : Mixed 58368 58370 := mixed_join (b:=58369) h91_92 h92_93
private theorem h90_93 : Mixed 58367 58370 := mixed_join (b:=58368) h90_91 h91_93
private theorem h93_94 : Mixed 58370 58379 := g58369
private theorem h94_95 : Mixed 58379 58380 := r58379
private theorem h95_96 : Mixed 58380 58391 := g58379
private theorem h94_96 : Mixed 58379 58391 := mixed_join (b:=58380) h94_95 h95_96
private theorem h93_96 : Mixed 58370 58391 := mixed_join (b:=58379) h93_94 h94_96
private theorem h90_96 : Mixed 58367 58391 := mixed_join (b:=58370) h90_93 h93_96
private theorem h84_96 : Mixed 58321 58391 := mixed_join (b:=58367) h84_90 h90_96
private theorem h72_96 : Mixed 58231 58391 := mixed_join (b:=58321) h72_84 h84_96
private theorem h48_96 : Mixed 58147 58391 := mixed_join (b:=58231) h48_72 h72_96
private theorem h0_96 : Mixed 57881 58391 := mixed_join (b:=58147) h0_48 h48_96
public theorem rows : Mixed 57881 58391 := h0_96
end ButheNumeric.Rect.RectGroup124
