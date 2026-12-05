module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup204
private theorem s101117x0_1 : Sum (candidate 101117) 1 130 (-484) := checked (by decide +kernel)
private theorem p101117x0_1 : Sum (page 101117) 0 32 9093 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101117x1_2 : Sum (page 101117) 32 32 (-7324) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101117x2_3 : Sum (page 101117) 64 10 (-1024) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101117x1_3 : Sum (page 101117) 32 42 (-8348) := join (a:=32) (n:=32) (m:=10) (z:=(-7324)) (w:=(-1024)) p101117x1_2 p101117x2_3
private theorem p101117x0_3 : Sum (page 101117) 0 74 745 := join (a:=0) (n:=32) (m:=42) (z:=9093) (w:=(-8348)) p101117x0_1 p101117x1_3
private theorem r101117 : Mixed 101117 101118 := rect_one (certify (K:=130) (blocks:=74) (s:=(-484)) (t:=745) (by decide +kernel) s101117x0_1 p101117x0_3 (by decide +kernel))
private theorem g101117 : Mixed 101118 101119 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s101119x0_1 : Sum (candidate 101119) 1 130 (-491) := checked (by decide +kernel)
private theorem p101119x0_1 : Sum (page 101119) 0 32 9091 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101119x1_2 : Sum (page 101119) 32 32 (-7311) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101119x2_3 : Sum (page 101119) 64 10 (-1028) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101119x1_3 : Sum (page 101119) 32 42 (-8339) := join (a:=32) (n:=32) (m:=10) (z:=(-7311)) (w:=(-1028)) p101119x1_2 p101119x2_3
private theorem p101119x0_3 : Sum (page 101119) 0 74 752 := join (a:=0) (n:=32) (m:=42) (z:=9091) (w:=(-8339)) p101119x0_1 p101119x1_3
private theorem r101119 : Mixed 101119 101120 := rect_one (certify (K:=130) (blocks:=74) (s:=(-491)) (t:=752) (by decide +kernel) s101119x0_1 p101119x0_3 (by decide +kernel))
private theorem g101119 : Mixed 101120 101141 := from_sparse (skip_interval (n:=21) (w:=0x40180826100280812040b8080e0801808fa04058080700) (by decide +kernel))
private theorem s101141x0_1 : Sum (candidate 101141) 1 130 (-465) := checked (by decide +kernel)
private theorem p101141x0_1 : Sum (page 101141) 0 32 9045 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101141x1_2 : Sum (page 101141) 32 32 (-7289) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101141x2_3 : Sum (page 101141) 64 10 (-1030) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101141x1_3 : Sum (page 101141) 32 42 (-8319) := join (a:=32) (n:=32) (m:=10) (z:=(-7289)) (w:=(-1030)) p101141x1_2 p101141x2_3
private theorem p101141x0_3 : Sum (page 101141) 0 74 726 := join (a:=0) (n:=32) (m:=42) (z:=9045) (w:=(-8319)) p101141x0_1 p101141x1_3
private theorem r101141 : Mixed 101141 101142 := rect_one (certify (K:=130) (blocks:=74) (s:=(-465)) (t:=726) (by decide +kernel) s101141x0_1 p101141x0_3 (by decide +kernel))
private theorem g101141 : Mixed 101142 101149 := from_sparse (skip_interval (n:=7) (w:=0x105202018200e02) (by decide +kernel))
private theorem s101149x0_1 : Sum (candidate 101149) 1 130 (-453) := checked (by decide +kernel)
private theorem p101149x0_1 : Sum (page 101149) 0 32 9063 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101149x1_2 : Sum (page 101149) 32 32 (-7318) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101149x2_3 : Sum (page 101149) 64 10 (-1031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101149x1_3 : Sum (page 101149) 32 42 (-8349) := join (a:=32) (n:=32) (m:=10) (z:=(-7318)) (w:=(-1031)) p101149x1_2 p101149x2_3
private theorem p101149x0_3 : Sum (page 101149) 0 74 714 := join (a:=0) (n:=32) (m:=42) (z:=9063) (w:=(-8349)) p101149x0_1 p101149x1_3
private theorem r101149 : Mixed 101149 101150 := rect_one (certify (K:=130) (blocks:=74) (s:=(-453)) (t:=714) (by decide +kernel) s101149x0_1 p101149x0_3 (by decide +kernel))
private theorem g101149 : Mixed 101150 101159 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02068801202) (by decide +kernel))
private theorem s101159x0_1 : Sum (candidate 101159) 1 130 (-465) := checked (by decide +kernel)
private theorem p101159x0_1 : Sum (page 101159) 0 32 9088 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101159x1_2 : Sum (page 101159) 32 32 (-7326) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101159x2_3 : Sum (page 101159) 64 10 (-1036) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101159x1_3 : Sum (page 101159) 32 42 (-8362) := join (a:=32) (n:=32) (m:=10) (z:=(-7326)) (w:=(-1036)) p101159x1_2 p101159x2_3
private theorem p101159x0_3 : Sum (page 101159) 0 74 726 := join (a:=0) (n:=32) (m:=42) (z:=9088) (w:=(-8362)) p101159x0_1 p101159x1_3
private theorem r101159 : Mixed 101159 101160 := rect_one (certify (K:=130) (blocks:=74) (s:=(-465)) (t:=726) (by decide +kernel) s101159x0_1 p101159x0_3 (by decide +kernel))
private theorem g101159 : Mixed 101160 101161 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s101161x0_1 : Sum (candidate 101161) 1 130 (-466) := checked (by decide +kernel)
private theorem p101161x0_1 : Sum (page 101161) 0 32 9103 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101161x1_2 : Sum (page 101161) 32 32 (-7340) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101161x2_3 : Sum (page 101161) 64 10 (-1036) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101161x1_3 : Sum (page 101161) 32 42 (-8376) := join (a:=32) (n:=32) (m:=10) (z:=(-7340)) (w:=(-1036)) p101161x1_2 p101161x2_3
private theorem p101161x0_3 : Sum (page 101161) 0 74 727 := join (a:=0) (n:=32) (m:=42) (z:=9103) (w:=(-8376)) p101161x0_1 p101161x1_3
private theorem r101161 : Mixed 101161 101162 := rect_one (certify (K:=130) (blocks:=74) (s:=(-466)) (t:=727) (by decide +kernel) s101161x0_1 p101161x0_3 (by decide +kernel))
private theorem g101161 : Mixed 101162 101173 := from_sparse (skip_interval (n:=11) (w:=0x100e02288401602028100602) (by decide +kernel))
private theorem s101173x0_1 : Sum (candidate 101173) 1 130 (-464) := checked (by decide +kernel)
private theorem p101173x0_1 : Sum (page 101173) 0 32 9116 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101173x1_2 : Sum (page 101173) 32 32 (-7344) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101173x2_3 : Sum (page 101173) 64 10 (-1047) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101173x1_3 : Sum (page 101173) 32 42 (-8391) := join (a:=32) (n:=32) (m:=10) (z:=(-7344)) (w:=(-1047)) p101173x1_2 p101173x2_3
private theorem p101173x0_3 : Sum (page 101173) 0 74 725 := join (a:=0) (n:=32) (m:=42) (z:=9116) (w:=(-8391)) p101173x0_1 p101173x1_3
private theorem r101173 : Mixed 101173 101174 := rect_one (certify (K:=130) (blocks:=74) (s:=(-464)) (t:=725) (by decide +kernel) s101173x0_1 p101173x0_3 (by decide +kernel))
private theorem g101173 : Mixed 101174 101183 := from_sparse (skip_interval (n:=9) (w:=0x2018101a020b8200602) (by decide +kernel))
private theorem s101183x0_1 : Sum (candidate 101183) 1 130 (-468) := checked (by decide +kernel)
private theorem p101183x0_1 : Sum (page 101183) 0 32 9100 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101183x1_2 : Sum (page 101183) 32 32 (-7333) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101183x2_3 : Sum (page 101183) 64 10 (-1038) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101183x1_3 : Sum (page 101183) 32 42 (-8371) := join (a:=32) (n:=32) (m:=10) (z:=(-7333)) (w:=(-1038)) p101183x1_2 p101183x2_3
private theorem p101183x0_3 : Sum (page 101183) 0 74 729 := join (a:=0) (n:=32) (m:=42) (z:=9100) (w:=(-8371)) p101183x0_1 p101183x1_3
private theorem r101183 : Mixed 101183 101184 := rect_one (certify (K:=130) (blocks:=74) (s:=(-468)) (t:=729) (by decide +kernel) s101183x0_1 p101183x0_3 (by decide +kernel))
private theorem g101183 : Mixed 101184 101197 := from_sparse (skip_interval (n:=13) (w:=0x4028080608178081604048080a40) (by decide +kernel))
private theorem s101197x0_1 : Sum (candidate 101197) 1 130 (-467) := checked (by decide +kernel)
private theorem p101197x0_1 : Sum (page 101197) 0 32 9098 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101197x1_2 : Sum (page 101197) 32 32 (-7307) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101197x2_3 : Sum (page 101197) 64 10 (-1063) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101197x1_3 : Sum (page 101197) 32 42 (-8370) := join (a:=32) (n:=32) (m:=10) (z:=(-7307)) (w:=(-1063)) p101197x1_2 p101197x2_3
private theorem p101197x0_3 : Sum (page 101197) 0 74 728 := join (a:=0) (n:=32) (m:=42) (z:=9098) (w:=(-8370)) p101197x0_1 p101197x1_3
private theorem r101197 : Mixed 101197 101198 := rect_one (certify (K:=130) (blocks:=74) (s:=(-467)) (t:=728) (by decide +kernel) s101197x0_1 p101197x0_3 (by decide +kernel))
private theorem g101197 : Mixed 101198 101203 := from_sparse (skip_interval (n:=5) (w:=0x2088400602) (by decide +kernel))
private theorem s101203x0_1 : Sum (candidate 101203) 1 130 (-463) := checked (by decide +kernel)
private theorem p101203x0_1 : Sum (page 101203) 0 32 9067 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101203x1_2 : Sum (page 101203) 32 32 (-7286) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101203x2_3 : Sum (page 101203) 64 10 (-1057) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101203x1_3 : Sum (page 101203) 32 42 (-8343) := join (a:=32) (n:=32) (m:=10) (z:=(-7286)) (w:=(-1057)) p101203x1_2 p101203x2_3
private theorem p101203x0_3 : Sum (page 101203) 0 74 724 := join (a:=0) (n:=32) (m:=42) (z:=9067) (w:=(-8343)) p101203x0_1 p101203x1_3
private theorem r101203 : Mixed 101203 101204 := rect_one (certify (K:=130) (blocks:=74) (s:=(-463)) (t:=724) (by decide +kernel) s101203x0_1 p101203x0_3 (by decide +kernel))
private theorem g101203 : Mixed 101204 101207 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s101207x0_1 : Sum (candidate 101207) 1 130 (-463) := checked (by decide +kernel)
private theorem p101207x0_1 : Sum (page 101207) 0 32 9070 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101207x1_2 : Sum (page 101207) 32 32 (-7291) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101207x2_3 : Sum (page 101207) 64 10 (-1055) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101207x1_3 : Sum (page 101207) 32 42 (-8346) := join (a:=32) (n:=32) (m:=10) (z:=(-7291)) (w:=(-1055)) p101207x1_2 p101207x2_3
private theorem p101207x0_3 : Sum (page 101207) 0 74 724 := join (a:=0) (n:=32) (m:=42) (z:=9070) (w:=(-8346)) p101207x0_1 p101207x1_3
private theorem r101207 : Mixed 101207 101208 := rect_one (certify (K:=130) (blocks:=74) (s:=(-463)) (t:=724) (by decide +kernel) s101207x0_1 p101207x0_3 (by decide +kernel))
private theorem g101207 : Mixed 101208 101209 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s101209x0_1 : Sum (candidate 101209) 1 130 (-471) := checked (by decide +kernel)
private theorem p101209x0_1 : Sum (page 101209) 0 32 9067 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101209x1_2 : Sum (page 101209) 32 32 (-7277) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101209x2_3 : Sum (page 101209) 64 10 (-1058) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101209x1_3 : Sum (page 101209) 32 42 (-8335) := join (a:=32) (n:=32) (m:=10) (z:=(-7277)) (w:=(-1058)) p101209x1_2 p101209x2_3
private theorem p101209x0_3 : Sum (page 101209) 0 74 732 := join (a:=0) (n:=32) (m:=42) (z:=9067) (w:=(-8335)) p101209x0_1 p101209x1_3
private theorem r101209 : Mixed 101209 101210 := rect_one (certify (K:=130) (blocks:=74) (s:=(-471)) (t:=732) (by decide +kernel) s101209x0_1 p101209x0_3 (by decide +kernel))
private theorem g101209 : Mixed 101210 101221 := from_sparse (skip_interval (n:=11) (w:=0x10fe02018800a02038100602) (by decide +kernel))
private theorem s101221x0_1 : Sum (candidate 101221) 1 130 (-460) := checked (by decide +kernel)
private theorem p101221x0_1 : Sum (page 101221) 0 32 9062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101221x1_2 : Sum (page 101221) 32 32 (-7289) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101221x2_3 : Sum (page 101221) 64 10 (-1052) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101221x1_3 : Sum (page 101221) 32 42 (-8341) := join (a:=32) (n:=32) (m:=10) (z:=(-7289)) (w:=(-1052)) p101221x1_2 p101221x2_3
private theorem p101221x0_3 : Sum (page 101221) 0 74 721 := join (a:=0) (n:=32) (m:=42) (z:=9062) (w:=(-8341)) p101221x0_1 p101221x1_3
private theorem r101221 : Mixed 101221 101222 := rect_one (certify (K:=130) (blocks:=74) (s:=(-460)) (t:=721) (by decide +kernel) s101221x0_1 p101221x0_3 (by decide +kernel))
private theorem g101221 : Mixed 101222 101267 := from_sparse (skip_interval (n:=45) (w:=0x2018410602368101202068200a0201810260233a000602028111202048203a02218100602058415202018100e020c8203602) (by decide +kernel))
private theorem s101267x0_1 : Sum (candidate 101267) 1 130 (-464) := checked (by decide +kernel)
private theorem p101267x0_1 : Sum (page 101267) 0 32 9058 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101267x1_2 : Sum (page 101267) 32 32 (-7282) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101267x2_3 : Sum (page 101267) 64 10 (-1051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101267x1_3 : Sum (page 101267) 32 42 (-8333) := join (a:=32) (n:=32) (m:=10) (z:=(-7282)) (w:=(-1051)) p101267x1_2 p101267x2_3
private theorem p101267x0_3 : Sum (page 101267) 0 74 725 := join (a:=0) (n:=32) (m:=42) (z:=9058) (w:=(-8333)) p101267x0_1 p101267x1_3
private theorem r101267 : Mixed 101267 101268 := rect_one (certify (K:=130) (blocks:=74) (s:=(-464)) (t:=725) (by decide +kernel) s101267x0_1 p101267x0_3 (by decide +kernel))
private theorem g101267 : Mixed 101268 101273 := from_sparse (skip_interval (n:=5) (w:=0x8018080e04) (by decide +kernel))
private theorem s101273x0_1 : Sum (candidate 101273) 1 130 (-437) := checked (by decide +kernel)
private theorem p101273x0_1 : Sum (page 101273) 0 32 9072 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101273x1_2 : Sum (page 101273) 32 32 (-7309) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101273x2_3 : Sum (page 101273) 64 10 (-1065) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101273x1_3 : Sum (page 101273) 32 42 (-8374) := join (a:=32) (n:=32) (m:=10) (z:=(-7309)) (w:=(-1065)) p101273x1_2 p101273x2_3
private theorem p101273x0_3 : Sum (page 101273) 0 74 698 := join (a:=0) (n:=32) (m:=42) (z:=9072) (w:=(-8374)) p101273x0_1 p101273x1_3
private theorem r101273 : Mixed 101273 101274 := rect_one (certify (K:=130) (blocks:=74) (s:=(-437)) (t:=698) (by decide +kernel) s101273x0_1 p101273x0_3 (by decide +kernel))
private theorem g101273 : Mixed 101274 101279 := from_sparse (skip_interval (n:=5) (w:=0x20d8103202) (by decide +kernel))
private theorem s101279x0_1 : Sum (candidate 101279) 1 130 (-452) := checked (by decide +kernel)
private theorem p101279x0_1 : Sum (page 101279) 0 32 9096 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101279x1_2 : Sum (page 101279) 32 32 (-7317) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101279x2_3 : Sum (page 101279) 64 10 (-1066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101279x1_3 : Sum (page 101279) 32 42 (-8383) := join (a:=32) (n:=32) (m:=10) (z:=(-7317)) (w:=(-1066)) p101279x1_2 p101279x2_3
private theorem p101279x0_3 : Sum (page 101279) 0 74 713 := join (a:=0) (n:=32) (m:=42) (z:=9096) (w:=(-8383)) p101279x0_1 p101279x1_3
private theorem r101279 : Mixed 101279 101280 := rect_one (certify (K:=130) (blocks:=74) (s:=(-452)) (t:=713) (by decide +kernel) s101279x0_1 p101279x0_3 (by decide +kernel))
private theorem g101279 : Mixed 101280 101281 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s101281x0_1 : Sum (candidate 101281) 1 130 (-446) := checked (by decide +kernel)
private theorem p101281x0_1 : Sum (page 101281) 0 32 9097 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101281x1_2 : Sum (page 101281) 32 32 (-7325) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101281x2_3 : Sum (page 101281) 64 10 (-1065) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101281x1_3 : Sum (page 101281) 32 42 (-8390) := join (a:=32) (n:=32) (m:=10) (z:=(-7325)) (w:=(-1065)) p101281x1_2 p101281x2_3
private theorem p101281x0_3 : Sum (page 101281) 0 74 707 := join (a:=0) (n:=32) (m:=42) (z:=9097) (w:=(-8390)) p101281x0_1 p101281x1_3
private theorem r101281 : Mixed 101281 101282 := rect_one (certify (K:=130) (blocks:=74) (s:=(-446)) (t:=707) (by decide +kernel) s101281x0_1 p101281x0_3 (by decide +kernel))
private theorem g101281 : Mixed 101282 101287 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s101287x0_1 : Sum (candidate 101287) 1 130 (-443) := checked (by decide +kernel)
private theorem p101287x0_1 : Sum (page 101287) 0 32 9105 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101287x1_2 : Sum (page 101287) 32 32 (-7336) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101287x2_3 : Sum (page 101287) 64 10 (-1065) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101287x1_3 : Sum (page 101287) 32 42 (-8401) := join (a:=32) (n:=32) (m:=10) (z:=(-7336)) (w:=(-1065)) p101287x1_2 p101287x2_3
private theorem p101287x0_3 : Sum (page 101287) 0 74 704 := join (a:=0) (n:=32) (m:=42) (z:=9105) (w:=(-8401)) p101287x0_1 p101287x1_3
private theorem r101287 : Mixed 101287 101288 := rect_one (certify (K:=130) (blocks:=74) (s:=(-443)) (t:=704) (by decide +kernel) s101287x0_1 p101287x0_3 (by decide +kernel))
private theorem g101287 : Mixed 101288 101293 := from_sparse (skip_interval (n:=5) (w:=0x4638080608) (by decide +kernel))
private theorem s101293x0_1 : Sum (candidate 101293) 1 130 (-448) := checked (by decide +kernel)
private theorem p101293x0_1 : Sum (page 101293) 0 32 9116 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101293x1_2 : Sum (page 101293) 32 32 (-7329) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101293x2_3 : Sum (page 101293) 64 10 (-1078) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101293x1_3 : Sum (page 101293) 32 42 (-8407) := join (a:=32) (n:=32) (m:=10) (z:=(-7329)) (w:=(-1078)) p101293x1_2 p101293x2_3
private theorem p101293x0_3 : Sum (page 101293) 0 74 709 := join (a:=0) (n:=32) (m:=42) (z:=9116) (w:=(-8407)) p101293x0_1 p101293x1_3
private theorem r101293 : Mixed 101293 101294 := rect_one (certify (K:=130) (blocks:=74) (s:=(-448)) (t:=709) (by decide +kernel) s101293x0_1 p101293x0_3 (by decide +kernel))
private theorem g101293 : Mixed 101294 101323 := from_sparse (skip_interval (n:=29) (w:=0x2058200602238100a02049000e02068100602028202202018101602038401202) (by decide +kernel))
private theorem s101323x0_1 : Sum (candidate 101323) 1 130 (-392) := checked (by decide +kernel)
private theorem p101323x0_1 : Sum (page 101323) 0 32 9143 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101323x1_2 : Sum (page 101323) 32 32 (-7404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101323x2_3 : Sum (page 101323) 64 10 (-1086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101323x1_3 : Sum (page 101323) 32 42 (-8490) := join (a:=32) (n:=32) (m:=10) (z:=(-7404)) (w:=(-1086)) p101323x1_2 p101323x2_3
private theorem p101323x0_3 : Sum (page 101323) 0 74 653 := join (a:=0) (n:=32) (m:=42) (z:=9143) (w:=(-8490)) p101323x0_1 p101323x1_3
private theorem r101323 : Mixed 101323 101324 := rect_one (certify (K:=130) (blocks:=74) (s:=(-392)) (t:=653) (by decide +kernel) s101323x0_1 p101323x0_3 (by decide +kernel))
private theorem g101323 : Mixed 101324 101333 := from_sparse (skip_interval (n:=9) (w:=0x445808d610098080604) (by decide +kernel))
private theorem s101333x0_1 : Sum (candidate 101333) 1 130 (-389) := checked (by decide +kernel)
private theorem p101333x0_1 : Sum (page 101333) 0 32 9129 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101333x1_2 : Sum (page 101333) 32 32 (-7390) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101333x2_3 : Sum (page 101333) 64 10 (-1089) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101333x1_3 : Sum (page 101333) 32 42 (-8479) := join (a:=32) (n:=32) (m:=10) (z:=(-7390)) (w:=(-1089)) p101333x1_2 p101333x2_3
private theorem p101333x0_3 : Sum (page 101333) 0 74 650 := join (a:=0) (n:=32) (m:=42) (z:=9129) (w:=(-8479)) p101333x0_1 p101333x1_3
private theorem r101333 : Mixed 101333 101334 := rect_one (certify (K:=130) (blocks:=74) (s:=(-389)) (t:=650) (by decide +kernel) s101333x0_1 p101333x0_3 (by decide +kernel))
private theorem g101333 : Mixed 101334 101341 := from_sparse (skip_interval (n:=7) (w:=0x100e02018200a02) (by decide +kernel))
private theorem s101341x0_1 : Sum (candidate 101341) 1 130 (-420) := checked (by decide +kernel)
private theorem p101341x0_1 : Sum (page 101341) 0 32 9149 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101341x1_2 : Sum (page 101341) 32 32 (-7380) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101341x2_3 : Sum (page 101341) 64 10 (-1088) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101341x1_3 : Sum (page 101341) 32 42 (-8468) := join (a:=32) (n:=32) (m:=10) (z:=(-7380)) (w:=(-1088)) p101341x1_2 p101341x2_3
private theorem p101341x0_3 : Sum (page 101341) 0 74 681 := join (a:=0) (n:=32) (m:=42) (z:=9149) (w:=(-8468)) p101341x0_1 p101341x1_3
private theorem r101341 : Mixed 101341 101342 := rect_one (certify (K:=130) (blocks:=74) (s:=(-420)) (t:=681) (by decide +kernel) s101341x0_1 p101341x0_3 (by decide +kernel))
private theorem g101341 : Mixed 101342 101347 := from_sparse (skip_interval (n:=5) (w:=0x2028800602) (by decide +kernel))
private theorem s101347x0_1 : Sum (candidate 101347) 1 130 (-411) := checked (by decide +kernel)
private theorem p101347x0_1 : Sum (page 101347) 0 32 9126 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101347x1_2 : Sum (page 101347) 32 32 (-7350) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101347x2_3 : Sum (page 101347) 64 10 (-1104) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101347x1_3 : Sum (page 101347) 32 42 (-8454) := join (a:=32) (n:=32) (m:=10) (z:=(-7350)) (w:=(-1104)) p101347x1_2 p101347x2_3
private theorem p101347x0_3 : Sum (page 101347) 0 74 672 := join (a:=0) (n:=32) (m:=42) (z:=9126) (w:=(-8454)) p101347x0_1 p101347x1_3
private theorem r101347 : Mixed 101347 101348 := rect_one (certify (K:=130) (blocks:=74) (s:=(-411)) (t:=672) (by decide +kernel) s101347x0_1 p101347x0_3 (by decide +kernel))
private theorem g101347 : Mixed 101348 101359 := from_sparse (skip_interval (n:=11) (w:=0x89e04018080e08158081204) (by decide +kernel))
private theorem s101359x0_1 : Sum (candidate 101359) 1 130 (-393) := checked (by decide +kernel)
private theorem p101359x0_1 : Sum (page 101359) 0 32 9079 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101359x1_2 : Sum (page 101359) 32 32 (-7332) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101359x2_3 : Sum (page 101359) 64 10 (-1093) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101359x1_3 : Sum (page 101359) 32 42 (-8425) := join (a:=32) (n:=32) (m:=10) (z:=(-7332)) (w:=(-1093)) p101359x1_2 p101359x2_3
private theorem p101359x0_3 : Sum (page 101359) 0 74 654 := join (a:=0) (n:=32) (m:=42) (z:=9079) (w:=(-8425)) p101359x0_1 p101359x1_3
private theorem r101359 : Mixed 101359 101360 := rect_one (certify (K:=130) (blocks:=74) (s:=(-393)) (t:=654) (by decide +kernel) s101359x0_1 p101359x0_3 (by decide +kernel))
private theorem g101359 : Mixed 101360 101363 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s101363x0_1 : Sum (candidate 101363) 1 130 (-384) := checked (by decide +kernel)
private theorem p101363x0_1 : Sum (page 101363) 0 32 9067 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101363x1_2 : Sum (page 101363) 32 32 (-7322) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101363x2_3 : Sum (page 101363) 64 10 (-1100) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101363x1_3 : Sum (page 101363) 32 42 (-8422) := join (a:=32) (n:=32) (m:=10) (z:=(-7322)) (w:=(-1100)) p101363x1_2 p101363x2_3
private theorem p101363x0_3 : Sum (page 101363) 0 74 645 := join (a:=0) (n:=32) (m:=42) (z:=9067) (w:=(-8422)) p101363x0_1 p101363x1_3
private theorem r101363 : Mixed 101363 101364 := rect_one (certify (K:=130) (blocks:=74) (s:=(-384)) (t:=645) (by decide +kernel) s101363x0_1 p101363x0_3 (by decide +kernel))
private theorem g101363 : Mixed 101364 101377 := from_sparse (skip_interval (n:=13) (w:=0x633e8080604088094e08048080a04) (by decide +kernel))
private theorem s101377x0_1 : Sum (candidate 101377) 1 130 (-342) := checked (by decide +kernel)
private theorem p101377x0_1 : Sum (page 101377) 0 32 9048 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101377x1_2 : Sum (page 101377) 32 32 (-7344) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101377x2_3 : Sum (page 101377) 64 10 (-1101) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101377x1_3 : Sum (page 101377) 32 42 (-8445) := join (a:=32) (n:=32) (m:=10) (z:=(-7344)) (w:=(-1101)) p101377x1_2 p101377x2_3
private theorem p101377x0_3 : Sum (page 101377) 0 74 603 := join (a:=0) (n:=32) (m:=42) (z:=9048) (w:=(-8445)) p101377x0_1 p101377x1_3
private theorem r101377 : Mixed 101377 101378 := rect_one (certify (K:=130) (blocks:=74) (s:=(-342)) (t:=603) (by decide +kernel) s101377x0_1 p101377x0_3 (by decide +kernel))
private theorem g101377 : Mixed 101378 101383 := from_sparse (skip_interval (n:=5) (w:=0x2188100602) (by decide +kernel))
private theorem s101383x0_1 : Sum (candidate 101383) 1 130 (-372) := checked (by decide +kernel)
private theorem p101383x0_1 : Sum (page 101383) 0 32 9054 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101383x1_2 : Sum (page 101383) 32 32 (-7323) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101383x2_3 : Sum (page 101383) 64 10 (-1098) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101383x1_3 : Sum (page 101383) 32 42 (-8421) := join (a:=32) (n:=32) (m:=10) (z:=(-7323)) (w:=(-1098)) p101383x1_2 p101383x2_3
private theorem p101383x0_3 : Sum (page 101383) 0 74 633 := join (a:=0) (n:=32) (m:=42) (z:=9054) (w:=(-8421)) p101383x0_1 p101383x1_3
private theorem r101383 : Mixed 101383 101384 := rect_one (certify (K:=130) (blocks:=74) (s:=(-372)) (t:=633) (by decide +kernel) s101383x0_1 p101383x0_3 (by decide +kernel))
private theorem g101383 : Mixed 101384 101399 := from_sparse (skip_interval (n:=15) (w:=0x80604028085210018086a04058083608) (by decide +kernel))
private theorem s101399x0_1 : Sum (candidate 101399) 1 130 (-370) := checked (by decide +kernel)
private theorem p101399x0_1 : Sum (page 101399) 0 32 9083 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101399x1_2 : Sum (page 101399) 32 32 (-7344) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101399x2_3 : Sum (page 101399) 64 10 (-1108) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101399x1_3 : Sum (page 101399) 32 42 (-8452) := join (a:=32) (n:=32) (m:=10) (z:=(-7344)) (w:=(-1108)) p101399x1_2 p101399x2_3
private theorem p101399x0_3 : Sum (page 101399) 0 74 631 := join (a:=0) (n:=32) (m:=42) (z:=9083) (w:=(-8452)) p101399x0_1 p101399x1_3
private theorem r101399 : Mixed 101399 101400 := rect_one (certify (K:=130) (blocks:=74) (s:=(-370)) (t:=631) (by decide +kernel) s101399x0_1 p101399x0_3 (by decide +kernel))
private theorem g101399 : Mixed 101400 101411 := from_sparse (skip_interval (n:=11) (w:=0x806200b8080a04048083e08) (by decide +kernel))
private theorem s101411x0_1 : Sum (candidate 101411) 1 130 (-394) := checked (by decide +kernel)
private theorem p101411x0_1 : Sum (page 101411) 0 32 9080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101411x1_2 : Sum (page 101411) 32 32 (-7329) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101411x2_3 : Sum (page 101411) 64 10 (-1096) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101411x1_3 : Sum (page 101411) 32 42 (-8425) := join (a:=32) (n:=32) (m:=10) (z:=(-7329)) (w:=(-1096)) p101411x1_2 p101411x2_3
private theorem p101411x0_3 : Sum (page 101411) 0 74 655 := join (a:=0) (n:=32) (m:=42) (z:=9080) (w:=(-8425)) p101411x0_1 p101411x1_3
private theorem r101411 : Mixed 101411 101412 := rect_one (certify (K:=130) (blocks:=74) (s:=(-394)) (t:=655) (by decide +kernel) s101411x0_1 p101411x0_3 (by decide +kernel))
private theorem g101411 : Mixed 101412 101419 := from_sparse (skip_interval (n:=7) (w:=0x84a08018081a04) (by decide +kernel))
private theorem s101419x0_1 : Sum (candidate 101419) 1 130 (-424) := checked (by decide +kernel)
private theorem p101419x0_1 : Sum (page 101419) 0 32 9070 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101419x1_2 : Sum (page 101419) 32 32 (-7308) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101419x2_3 : Sum (page 101419) 64 10 (-1077) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101419x1_3 : Sum (page 101419) 32 42 (-8385) := join (a:=32) (n:=32) (m:=10) (z:=(-7308)) (w:=(-1077)) p101419x1_2 p101419x2_3
private theorem p101419x0_3 : Sum (page 101419) 0 74 685 := join (a:=0) (n:=32) (m:=42) (z:=9070) (w:=(-8385)) p101419x0_1 p101419x1_3
private theorem r101419 : Mixed 101419 101420 := rect_one (certify (K:=130) (blocks:=74) (s:=(-424)) (t:=685) (by decide +kernel) s101419x0_1 p101419x0_3 (by decide +kernel))
private theorem g101419 : Mixed 101420 101429 := from_sparse (skip_interval (n:=9) (w:=0x4018083210038081204) (by decide +kernel))
private theorem s101429x0_1 : Sum (candidate 101429) 1 130 (-378) := checked (by decide +kernel)
private theorem p101429x0_1 : Sum (page 101429) 0 32 9047 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101429x1_2 : Sum (page 101429) 32 32 (-7324) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101429x2_3 : Sum (page 101429) 64 10 (-1084) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101429x1_3 : Sum (page 101429) 32 42 (-8408) := join (a:=32) (n:=32) (m:=10) (z:=(-7324)) (w:=(-1084)) p101429x1_2 p101429x2_3
private theorem p101429x0_3 : Sum (page 101429) 0 74 639 := join (a:=0) (n:=32) (m:=42) (z:=9047) (w:=(-8408)) p101429x0_1 p101429x1_3
private theorem r101429 : Mixed 101429 101430 := rect_one (certify (K:=130) (blocks:=74) (s:=(-378)) (t:=639) (by decide +kernel) s101429x0_1 p101429x0_3 (by decide +kernel))
private theorem g101429 : Mixed 101430 101449 := from_sparse (skip_interval (n:=19) (w:=0x21ca02018107a028c9003602038100a02018201602) (by decide +kernel))
private theorem s101449x0_1 : Sum (candidate 101449) 1 130 (-359) := checked (by decide +kernel)
private theorem p101449x0_1 : Sum (page 101449) 0 32 9053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101449x1_2 : Sum (page 101449) 32 32 (-7342) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101449x2_3 : Sum (page 101449) 64 10 (-1091) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101449x1_3 : Sum (page 101449) 32 42 (-8433) := join (a:=32) (n:=32) (m:=10) (z:=(-7342)) (w:=(-1091)) p101449x1_2 p101449x2_3
private theorem p101449x0_3 : Sum (page 101449) 0 74 620 := join (a:=0) (n:=32) (m:=42) (z:=9053) (w:=(-8433)) p101449x0_1 p101449x1_3
private theorem r101449 : Mixed 101449 101450 := rect_one (certify (K:=130) (blocks:=74) (s:=(-359)) (t:=620) (by decide +kernel) s101449x0_1 p101449x0_3 (by decide +kernel))
private theorem g101449 : Mixed 101450 101467 := from_sparse (skip_interval (n:=17) (w:=0x2028200602788108e02048400a02058100602) (by decide +kernel))
private theorem s101467x0_1 : Sum (candidate 101467) 1 130 (-359) := checked (by decide +kernel)
private theorem p101467x0_1 : Sum (page 101467) 0 32 9035 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101467x1_2 : Sum (page 101467) 32 32 (-7323) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101467x2_3 : Sum (page 101467) 64 10 (-1092) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101467x1_3 : Sum (page 101467) 32 42 (-8415) := join (a:=32) (n:=32) (m:=10) (z:=(-7323)) (w:=(-1092)) p101467x1_2 p101467x2_3
private theorem p101467x0_3 : Sum (page 101467) 0 74 620 := join (a:=0) (n:=32) (m:=42) (z:=9035) (w:=(-8415)) p101467x0_1 p101467x1_3
private theorem r101467 : Mixed 101467 101468 := rect_one (certify (K:=130) (blocks:=74) (s:=(-359)) (t:=620) (by decide +kernel) s101467x0_1 p101467x0_3 (by decide +kernel))
private theorem g101467 : Mixed 101468 101477 := from_sparse (skip_interval (n:=9) (w:=0x40480822200e8080604) (by decide +kernel))
private theorem s101477x0_1 : Sum (candidate 101477) 1 130 (-351) := checked (by decide +kernel)
private theorem p101477x0_1 : Sum (page 101477) 0 32 9000 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101477x1_2 : Sum (page 101477) 32 32 (-7303) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101477x2_3 : Sum (page 101477) 64 10 (-1085) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101477x1_3 : Sum (page 101477) 32 42 (-8388) := join (a:=32) (n:=32) (m:=10) (z:=(-7303)) (w:=(-1085)) p101477x1_2 p101477x2_3
private theorem p101477x0_3 : Sum (page 101477) 0 74 612 := join (a:=0) (n:=32) (m:=42) (z:=9000) (w:=(-8388)) p101477x0_1 p101477x1_3
private theorem r101477 : Mixed 101477 101478 := rect_one (certify (K:=130) (blocks:=74) (s:=(-351)) (t:=612) (by decide +kernel) s101477x0_1 p101477x0_3 (by decide +kernel))
private theorem g101477 : Mixed 101478 101483 := from_sparse (skip_interval (n:=5) (w:=0x2018206202) (by decide +kernel))
private theorem s101483x0_1 : Sum (candidate 101483) 1 130 (-351) := checked (by decide +kernel)
private theorem p101483x0_1 : Sum (page 101483) 0 32 9000 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101483x1_2 : Sum (page 101483) 32 32 (-7302) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101483x2_3 : Sum (page 101483) 64 10 (-1086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101483x1_3 : Sum (page 101483) 32 42 (-8388) := join (a:=32) (n:=32) (m:=10) (z:=(-7302)) (w:=(-1086)) p101483x1_2 p101483x2_3
private theorem p101483x0_3 : Sum (page 101483) 0 74 612 := join (a:=0) (n:=32) (m:=42) (z:=9000) (w:=(-8388)) p101483x0_1 p101483x1_3
private theorem r101483 : Mixed 101483 101484 := rect_one (certify (K:=130) (blocks:=74) (s:=(-351)) (t:=612) (by decide +kernel) s101483x0_1 p101483x0_3 (by decide +kernel))
private theorem g101483 : Mixed 101484 101489 := from_sparse (skip_interval (n:=5) (w:=0x10018080a04) (by decide +kernel))
private theorem s101489x0_1 : Sum (candidate 101489) 1 130 (-340) := checked (by decide +kernel)
private theorem p101489x0_1 : Sum (page 101489) 0 32 9015 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101489x1_2 : Sum (page 101489) 32 32 (-7319) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101489x2_3 : Sum (page 101489) 64 10 (-1095) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101489x1_3 : Sum (page 101489) 32 42 (-8414) := join (a:=32) (n:=32) (m:=10) (z:=(-7319)) (w:=(-1095)) p101489x1_2 p101489x2_3
private theorem p101489x0_3 : Sum (page 101489) 0 74 601 := join (a:=0) (n:=32) (m:=42) (z:=9015) (w:=(-8414)) p101489x0_1 p101489x1_3
private theorem r101489 : Mixed 101489 101490 := rect_one (certify (K:=130) (blocks:=74) (s:=(-340)) (t:=601) (by decide +kernel) s101489x0_1 p101489x0_3 (by decide +kernel))
private theorem g101489 : Mixed 101490 101501 := from_sparse (skip_interval (n:=11) (w:=0x100602058200a02288101a02) (by decide +kernel))
private theorem s101501x0_1 : Sum (candidate 101501) 1 130 (-382) := checked (by decide +kernel)
private theorem p101501x0_1 : Sum (page 101501) 0 32 9069 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101501x1_2 : Sum (page 101501) 32 32 (-7332) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101501x2_3 : Sum (page 101501) 64 10 (-1094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101501x1_3 : Sum (page 101501) 32 42 (-8426) := join (a:=32) (n:=32) (m:=10) (z:=(-7332)) (w:=(-1094)) p101501x1_2 p101501x2_3
private theorem p101501x0_3 : Sum (page 101501) 0 74 643 := join (a:=0) (n:=32) (m:=42) (z:=9069) (w:=(-8426)) p101501x0_1 p101501x1_3
private theorem r101501 : Mixed 101501 101502 := rect_one (certify (K:=130) (blocks:=74) (s:=(-382)) (t:=643) (by decide +kernel) s101501x0_1 p101501x0_3 (by decide +kernel))
private theorem g101501 : Mixed 101502 101503 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s101503x0_1 : Sum (candidate 101503) 1 130 (-394) := checked (by decide +kernel)
private theorem p101503x0_1 : Sum (page 101503) 0 32 9069 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101503x1_2 : Sum (page 101503) 32 32 (-7323) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101503x2_3 : Sum (page 101503) 64 10 (-1091) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101503x1_3 : Sum (page 101503) 32 42 (-8414) := join (a:=32) (n:=32) (m:=10) (z:=(-7323)) (w:=(-1091)) p101503x1_2 p101503x2_3
private theorem p101503x0_3 : Sum (page 101503) 0 74 655 := join (a:=0) (n:=32) (m:=42) (z:=9069) (w:=(-8414)) p101503x0_1 p101503x1_3
private theorem r101503 : Mixed 101503 101504 := rect_one (certify (K:=130) (blocks:=74) (s:=(-394)) (t:=655) (by decide +kernel) s101503x0_1 p101503x0_3 (by decide +kernel))
private theorem g101503 : Mixed 101504 101513 := from_sparse (skip_interval (n:=9) (w:=0x804808a604038080680) (by decide +kernel))
private theorem s101513x0_1 : Sum (candidate 101513) 1 130 (-373) := checked (by decide +kernel)
private theorem p101513x0_1 : Sum (page 101513) 0 32 9066 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101513x1_2 : Sum (page 101513) 32 32 (-7346) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101513x2_3 : Sum (page 101513) 64 10 (-1086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101513x1_3 : Sum (page 101513) 32 42 (-8432) := join (a:=32) (n:=32) (m:=10) (z:=(-7346)) (w:=(-1086)) p101513x1_2 p101513x2_3
private theorem p101513x0_3 : Sum (page 101513) 0 74 634 := join (a:=0) (n:=32) (m:=42) (z:=9066) (w:=(-8432)) p101513x0_1 p101513x1_3
private theorem r101513 : Mixed 101513 101514 := rect_one (certify (K:=130) (blocks:=74) (s:=(-373)) (t:=634) (by decide +kernel) s101513x0_1 p101513x0_3 (by decide +kernel))
private theorem g101513 : Mixed 101514 101527 := from_sparse (skip_interval (n:=13) (w:=0x20c810060203840f202018100a02) (by decide +kernel))
private theorem s101527x0_1 : Sum (candidate 101527) 1 129 (-425) := checked (by decide +kernel)
private theorem p101527x0_1 : Sum (page 101527) 0 32 9098 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101527x1_2 : Sum (page 101527) 32 32 (-7328) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101527x2_3 : Sum (page 101527) 64 10 (-1086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101527x1_3 : Sum (page 101527) 32 42 (-8414) := join (a:=32) (n:=32) (m:=10) (z:=(-7328)) (w:=(-1086)) p101527x1_2 p101527x2_3
private theorem p101527x0_3 : Sum (page 101527) 0 74 684 := join (a:=0) (n:=32) (m:=42) (z:=9098) (w:=(-8414)) p101527x0_1 p101527x1_3
private theorem r101527 : Mixed 101527 101528 := rect_one (certify (K:=129) (blocks:=74) (s:=(-425)) (t:=684) (by decide +kernel) s101527x0_1 p101527x0_3 (by decide +kernel))
private theorem g101527 : Mixed 101528 101531 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s101531x0_1 : Sum (candidate 101531) 1 129 (-427) := checked (by decide +kernel)
private theorem p101531x0_1 : Sum (page 101531) 0 32 9073 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101531x1_2 : Sum (page 101531) 32 32 (-7314) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101531x2_3 : Sum (page 101531) 64 10 (-1073) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101531x1_3 : Sum (page 101531) 32 42 (-8387) := join (a:=32) (n:=32) (m:=10) (z:=(-7314)) (w:=(-1073)) p101531x1_2 p101531x2_3
private theorem p101531x0_3 : Sum (page 101531) 0 74 686 := join (a:=0) (n:=32) (m:=42) (z:=9073) (w:=(-8387)) p101531x0_1 p101531x1_3
private theorem r101531 : Mixed 101531 101532 := rect_one (certify (K:=129) (blocks:=74) (s:=(-427)) (t:=686) (by decide +kernel) s101531x0_1 p101531x0_3 (by decide +kernel))
private theorem g101531 : Mixed 101532 101533 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s101533x0_1 : Sum (candidate 101533) 1 129 (-420) := checked (by decide +kernel)
private theorem p101533x0_1 : Sum (page 101533) 0 32 9076 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101533x1_2 : Sum (page 101533) 32 32 (-7324) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101533x2_3 : Sum (page 101533) 64 10 (-1073) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101533x1_3 : Sum (page 101533) 32 42 (-8397) := join (a:=32) (n:=32) (m:=10) (z:=(-7324)) (w:=(-1073)) p101533x1_2 p101533x2_3
private theorem p101533x0_3 : Sum (page 101533) 0 74 679 := join (a:=0) (n:=32) (m:=42) (z:=9076) (w:=(-8397)) p101533x0_1 p101533x1_3
private theorem r101533 : Mixed 101533 101534 := rect_one (certify (K:=129) (blocks:=74) (s:=(-420)) (t:=679) (by decide +kernel) s101533x0_1 p101533x0_3 (by decide +kernel))
private theorem g101533 : Mixed 101534 101537 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s101537x0_1 : Sum (candidate 101537) 1 129 (-422) := checked (by decide +kernel)
private theorem p101537x0_1 : Sum (page 101537) 0 32 9079 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101537x1_2 : Sum (page 101537) 32 32 (-7325) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101537x2_3 : Sum (page 101537) 64 10 (-1073) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101537x1_3 : Sum (page 101537) 32 42 (-8398) := join (a:=32) (n:=32) (m:=10) (z:=(-7325)) (w:=(-1073)) p101537x1_2 p101537x2_3
private theorem p101537x0_3 : Sum (page 101537) 0 74 681 := join (a:=0) (n:=32) (m:=42) (z:=9079) (w:=(-8398)) p101537x0_1 p101537x1_3
private theorem r101537 : Mixed 101537 101538 := rect_one (certify (K:=129) (blocks:=74) (s:=(-422)) (t:=681) (by decide +kernel) s101537x0_1 p101537x0_3 (by decide +kernel))
private theorem g101537 : Mixed 101538 101561 := from_sparse (skip_interval (n:=23) (w:=0x200602148100a02018415a02038103602028201a02018107602) (by decide +kernel))
private theorem s101561x0_1 : Sum (candidate 101561) 1 129 (-421) := checked (by decide +kernel)
private theorem p101561x0_1 : Sum (page 101561) 0 32 9055 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101561x1_2 : Sum (page 101561) 32 32 (-7299) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101561x2_3 : Sum (page 101561) 64 10 (-1076) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101561x1_3 : Sum (page 101561) 32 42 (-8375) := join (a:=32) (n:=32) (m:=10) (z:=(-7299)) (w:=(-1076)) p101561x1_2 p101561x2_3
private theorem p101561x0_3 : Sum (page 101561) 0 74 680 := join (a:=0) (n:=32) (m:=42) (z:=9055) (w:=(-8375)) p101561x0_1 p101561x1_3
private theorem r101561 : Mixed 101561 101562 := rect_one (certify (K:=129) (blocks:=74) (s:=(-421)) (t:=680) (by decide +kernel) s101561x0_1 p101561x0_3 (by decide +kernel))
private theorem g101561 : Mixed 101562 101573 := from_sparse (skip_interval (n:=11) (w:=0x100602549005e02048100e02) (by decide +kernel))
private theorem s101573x0_1 : Sum (candidate 101573) 1 129 (-454) := checked (by decide +kernel)
private theorem p101573x0_1 : Sum (page 101573) 0 32 9066 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101573x1_2 : Sum (page 101573) 32 32 (-7290) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101573x2_3 : Sum (page 101573) 64 10 (-1063) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101573x1_3 : Sum (page 101573) 32 42 (-8353) := join (a:=32) (n:=32) (m:=10) (z:=(-7290)) (w:=(-1063)) p101573x1_2 p101573x2_3
private theorem p101573x0_3 : Sum (page 101573) 0 74 713 := join (a:=0) (n:=32) (m:=42) (z:=9066) (w:=(-8353)) p101573x0_1 p101573x1_3
private theorem r101573 : Mixed 101573 101574 := rect_one (certify (K:=129) (blocks:=74) (s:=(-454)) (t:=713) (by decide +kernel) s101573x0_1 p101573x0_3 (by decide +kernel))
private theorem g101573 : Mixed 101574 101581 := from_sparse (skip_interval (n:=7) (w:=0x113a02018203202) (by decide +kernel))
private theorem s101581x0_1 : Sum (candidate 101581) 1 129 (-451) := checked (by decide +kernel)
private theorem p101581x0_1 : Sum (page 101581) 0 32 9057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101581x1_2 : Sum (page 101581) 32 32 (-7295) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101581x2_3 : Sum (page 101581) 64 10 (-1052) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101581x1_3 : Sum (page 101581) 32 42 (-8347) := join (a:=32) (n:=32) (m:=10) (z:=(-7295)) (w:=(-1052)) p101581x1_2 p101581x2_3
private theorem p101581x0_3 : Sum (page 101581) 0 74 710 := join (a:=0) (n:=32) (m:=42) (z:=9057) (w:=(-8347)) p101581x0_1 p101581x1_3
private theorem r101581 : Mixed 101581 101582 := rect_one (certify (K:=129) (blocks:=74) (s:=(-451)) (t:=710) (by decide +kernel) s101581x0_1 p101581x0_3 (by decide +kernel))
private theorem g101581 : Mixed 101582 101599 := from_sparse (skip_interval (n:=17) (w:=0x28d8100602098200e02018103a02028401202) (by decide +kernel))
private theorem s101599x0_1 : Sum (candidate 101599) 1 129 (-476) := checked (by decide +kernel)
private theorem p101599x0_1 : Sum (page 101599) 0 32 9088 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101599x1_2 : Sum (page 101599) 32 32 (-7308) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101599x2_3 : Sum (page 101599) 64 10 (-1045) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101599x1_3 : Sum (page 101599) 32 42 (-8353) := join (a:=32) (n:=32) (m:=10) (z:=(-7308)) (w:=(-1045)) p101599x1_2 p101599x2_3
private theorem p101599x0_3 : Sum (page 101599) 0 74 735 := join (a:=0) (n:=32) (m:=42) (z:=9088) (w:=(-8353)) p101599x0_1 p101599x1_3
private theorem r101599 : Mixed 101599 101600 := rect_one (certify (K:=129) (blocks:=74) (s:=(-476)) (t:=735) (by decide +kernel) s101599x0_1 p101599x0_3 (by decide +kernel))
private theorem g101599 : Mixed 101600 101603 := from_sparse (skip_interval (n:=3) (w:=0x83620) (by decide +kernel))
private theorem s101603x0_1 : Sum (candidate 101603) 1 129 (-492) := checked (by decide +kernel)
private theorem p101603x0_1 : Sum (page 101603) 0 32 9086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101603x1_2 : Sum (page 101603) 32 32 (-7298) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101603x2_3 : Sum (page 101603) 64 10 (-1037) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p101603x1_3 : Sum (page 101603) 32 42 (-8335) := join (a:=32) (n:=32) (m:=10) (z:=(-7298)) (w:=(-1037)) p101603x1_2 p101603x2_3
private theorem p101603x0_3 : Sum (page 101603) 0 74 751 := join (a:=0) (n:=32) (m:=42) (z:=9086) (w:=(-8335)) p101603x0_1 p101603x1_3
private theorem r101603 : Mixed 101603 101604 := rect_one (certify (K:=129) (blocks:=74) (s:=(-492)) (t:=751) (by decide +kernel) s101603x0_1 p101603x0_3 (by decide +kernel))
private theorem g101603 : Mixed 101604 101611 := from_sparse (skip_interval (n:=7) (w:=0x82208018080a04) (by decide +kernel))
private theorem h0_1 : Mixed 101117 101118 := r101117
private theorem h1_2 : Mixed 101118 101119 := g101117
private theorem h2_3 : Mixed 101119 101120 := r101119
private theorem h1_3 : Mixed 101118 101120 := mixed_join (b:=101119) h1_2 h2_3
private theorem h0_3 : Mixed 101117 101120 := mixed_join (b:=101118) h0_1 h1_3
private theorem h3_4 : Mixed 101120 101141 := g101119
private theorem h4_5 : Mixed 101141 101142 := r101141
private theorem h5_6 : Mixed 101142 101149 := g101141
private theorem h4_6 : Mixed 101141 101149 := mixed_join (b:=101142) h4_5 h5_6
private theorem h3_6 : Mixed 101120 101149 := mixed_join (b:=101141) h3_4 h4_6
private theorem h0_6 : Mixed 101117 101149 := mixed_join (b:=101120) h0_3 h3_6
private theorem h6_7 : Mixed 101149 101150 := r101149
private theorem h7_8 : Mixed 101150 101159 := g101149
private theorem h8_9 : Mixed 101159 101160 := r101159
private theorem h7_9 : Mixed 101150 101160 := mixed_join (b:=101159) h7_8 h8_9
private theorem h6_9 : Mixed 101149 101160 := mixed_join (b:=101150) h6_7 h7_9
private theorem h9_10 : Mixed 101160 101161 := g101159
private theorem h10_11 : Mixed 101161 101162 := r101161
private theorem h11_12 : Mixed 101162 101173 := g101161
private theorem h10_12 : Mixed 101161 101173 := mixed_join (b:=101162) h10_11 h11_12
private theorem h9_12 : Mixed 101160 101173 := mixed_join (b:=101161) h9_10 h10_12
private theorem h6_12 : Mixed 101149 101173 := mixed_join (b:=101160) h6_9 h9_12
private theorem h0_12 : Mixed 101117 101173 := mixed_join (b:=101149) h0_6 h6_12
private theorem h12_13 : Mixed 101173 101174 := r101173
private theorem h13_14 : Mixed 101174 101183 := g101173
private theorem h14_15 : Mixed 101183 101184 := r101183
private theorem h13_15 : Mixed 101174 101184 := mixed_join (b:=101183) h13_14 h14_15
private theorem h12_15 : Mixed 101173 101184 := mixed_join (b:=101174) h12_13 h13_15
private theorem h15_16 : Mixed 101184 101197 := g101183
private theorem h16_17 : Mixed 101197 101198 := r101197
private theorem h17_18 : Mixed 101198 101203 := g101197
private theorem h16_18 : Mixed 101197 101203 := mixed_join (b:=101198) h16_17 h17_18
private theorem h15_18 : Mixed 101184 101203 := mixed_join (b:=101197) h15_16 h16_18
private theorem h12_18 : Mixed 101173 101203 := mixed_join (b:=101184) h12_15 h15_18
private theorem h18_19 : Mixed 101203 101204 := r101203
private theorem h19_20 : Mixed 101204 101207 := g101203
private theorem h20_21 : Mixed 101207 101208 := r101207
private theorem h19_21 : Mixed 101204 101208 := mixed_join (b:=101207) h19_20 h20_21
private theorem h18_21 : Mixed 101203 101208 := mixed_join (b:=101204) h18_19 h19_21
private theorem h21_22 : Mixed 101208 101209 := g101207
private theorem h22_23 : Mixed 101209 101210 := r101209
private theorem h23_24 : Mixed 101210 101221 := g101209
private theorem h22_24 : Mixed 101209 101221 := mixed_join (b:=101210) h22_23 h23_24
private theorem h21_24 : Mixed 101208 101221 := mixed_join (b:=101209) h21_22 h22_24
private theorem h18_24 : Mixed 101203 101221 := mixed_join (b:=101208) h18_21 h21_24
private theorem h12_24 : Mixed 101173 101221 := mixed_join (b:=101203) h12_18 h18_24
private theorem h0_24 : Mixed 101117 101221 := mixed_join (b:=101173) h0_12 h12_24
private theorem h24_25 : Mixed 101221 101222 := r101221
private theorem h25_26 : Mixed 101222 101267 := g101221
private theorem h26_27 : Mixed 101267 101268 := r101267
private theorem h25_27 : Mixed 101222 101268 := mixed_join (b:=101267) h25_26 h26_27
private theorem h24_27 : Mixed 101221 101268 := mixed_join (b:=101222) h24_25 h25_27
private theorem h27_28 : Mixed 101268 101273 := g101267
private theorem h28_29 : Mixed 101273 101274 := r101273
private theorem h29_30 : Mixed 101274 101279 := g101273
private theorem h28_30 : Mixed 101273 101279 := mixed_join (b:=101274) h28_29 h29_30
private theorem h27_30 : Mixed 101268 101279 := mixed_join (b:=101273) h27_28 h28_30
private theorem h24_30 : Mixed 101221 101279 := mixed_join (b:=101268) h24_27 h27_30
private theorem h30_31 : Mixed 101279 101280 := r101279
private theorem h31_32 : Mixed 101280 101281 := g101279
private theorem h32_33 : Mixed 101281 101282 := r101281
private theorem h31_33 : Mixed 101280 101282 := mixed_join (b:=101281) h31_32 h32_33
private theorem h30_33 : Mixed 101279 101282 := mixed_join (b:=101280) h30_31 h31_33
private theorem h33_34 : Mixed 101282 101287 := g101281
private theorem h34_35 : Mixed 101287 101288 := r101287
private theorem h35_36 : Mixed 101288 101293 := g101287
private theorem h34_36 : Mixed 101287 101293 := mixed_join (b:=101288) h34_35 h35_36
private theorem h33_36 : Mixed 101282 101293 := mixed_join (b:=101287) h33_34 h34_36
private theorem h30_36 : Mixed 101279 101293 := mixed_join (b:=101282) h30_33 h33_36
private theorem h24_36 : Mixed 101221 101293 := mixed_join (b:=101279) h24_30 h30_36
private theorem h36_37 : Mixed 101293 101294 := r101293
private theorem h37_38 : Mixed 101294 101323 := g101293
private theorem h38_39 : Mixed 101323 101324 := r101323
private theorem h37_39 : Mixed 101294 101324 := mixed_join (b:=101323) h37_38 h38_39
private theorem h36_39 : Mixed 101293 101324 := mixed_join (b:=101294) h36_37 h37_39
private theorem h39_40 : Mixed 101324 101333 := g101323
private theorem h40_41 : Mixed 101333 101334 := r101333
private theorem h41_42 : Mixed 101334 101341 := g101333
private theorem h40_42 : Mixed 101333 101341 := mixed_join (b:=101334) h40_41 h41_42
private theorem h39_42 : Mixed 101324 101341 := mixed_join (b:=101333) h39_40 h40_42
private theorem h36_42 : Mixed 101293 101341 := mixed_join (b:=101324) h36_39 h39_42
private theorem h42_43 : Mixed 101341 101342 := r101341
private theorem h43_44 : Mixed 101342 101347 := g101341
private theorem h44_45 : Mixed 101347 101348 := r101347
private theorem h43_45 : Mixed 101342 101348 := mixed_join (b:=101347) h43_44 h44_45
private theorem h42_45 : Mixed 101341 101348 := mixed_join (b:=101342) h42_43 h43_45
private theorem h45_46 : Mixed 101348 101359 := g101347
private theorem h46_47 : Mixed 101359 101360 := r101359
private theorem h47_48 : Mixed 101360 101363 := g101359
private theorem h46_48 : Mixed 101359 101363 := mixed_join (b:=101360) h46_47 h47_48
private theorem h45_48 : Mixed 101348 101363 := mixed_join (b:=101359) h45_46 h46_48
private theorem h42_48 : Mixed 101341 101363 := mixed_join (b:=101348) h42_45 h45_48
private theorem h36_48 : Mixed 101293 101363 := mixed_join (b:=101341) h36_42 h42_48
private theorem h24_48 : Mixed 101221 101363 := mixed_join (b:=101293) h24_36 h36_48
private theorem h0_48 : Mixed 101117 101363 := mixed_join (b:=101221) h0_24 h24_48
private theorem h48_49 : Mixed 101363 101364 := r101363
private theorem h49_50 : Mixed 101364 101377 := g101363
private theorem h50_51 : Mixed 101377 101378 := r101377
private theorem h49_51 : Mixed 101364 101378 := mixed_join (b:=101377) h49_50 h50_51
private theorem h48_51 : Mixed 101363 101378 := mixed_join (b:=101364) h48_49 h49_51
private theorem h51_52 : Mixed 101378 101383 := g101377
private theorem h52_53 : Mixed 101383 101384 := r101383
private theorem h53_54 : Mixed 101384 101399 := g101383
private theorem h52_54 : Mixed 101383 101399 := mixed_join (b:=101384) h52_53 h53_54
private theorem h51_54 : Mixed 101378 101399 := mixed_join (b:=101383) h51_52 h52_54
private theorem h48_54 : Mixed 101363 101399 := mixed_join (b:=101378) h48_51 h51_54
private theorem h54_55 : Mixed 101399 101400 := r101399
private theorem h55_56 : Mixed 101400 101411 := g101399
private theorem h56_57 : Mixed 101411 101412 := r101411
private theorem h55_57 : Mixed 101400 101412 := mixed_join (b:=101411) h55_56 h56_57
private theorem h54_57 : Mixed 101399 101412 := mixed_join (b:=101400) h54_55 h55_57
private theorem h57_58 : Mixed 101412 101419 := g101411
private theorem h58_59 : Mixed 101419 101420 := r101419
private theorem h59_60 : Mixed 101420 101429 := g101419
private theorem h58_60 : Mixed 101419 101429 := mixed_join (b:=101420) h58_59 h59_60
private theorem h57_60 : Mixed 101412 101429 := mixed_join (b:=101419) h57_58 h58_60
private theorem h54_60 : Mixed 101399 101429 := mixed_join (b:=101412) h54_57 h57_60
private theorem h48_60 : Mixed 101363 101429 := mixed_join (b:=101399) h48_54 h54_60
private theorem h60_61 : Mixed 101429 101430 := r101429
private theorem h61_62 : Mixed 101430 101449 := g101429
private theorem h62_63 : Mixed 101449 101450 := r101449
private theorem h61_63 : Mixed 101430 101450 := mixed_join (b:=101449) h61_62 h62_63
private theorem h60_63 : Mixed 101429 101450 := mixed_join (b:=101430) h60_61 h61_63
private theorem h63_64 : Mixed 101450 101467 := g101449
private theorem h64_65 : Mixed 101467 101468 := r101467
private theorem h65_66 : Mixed 101468 101477 := g101467
private theorem h64_66 : Mixed 101467 101477 := mixed_join (b:=101468) h64_65 h65_66
private theorem h63_66 : Mixed 101450 101477 := mixed_join (b:=101467) h63_64 h64_66
private theorem h60_66 : Mixed 101429 101477 := mixed_join (b:=101450) h60_63 h63_66
private theorem h66_67 : Mixed 101477 101478 := r101477
private theorem h67_68 : Mixed 101478 101483 := g101477
private theorem h68_69 : Mixed 101483 101484 := r101483
private theorem h67_69 : Mixed 101478 101484 := mixed_join (b:=101483) h67_68 h68_69
private theorem h66_69 : Mixed 101477 101484 := mixed_join (b:=101478) h66_67 h67_69
private theorem h69_70 : Mixed 101484 101489 := g101483
private theorem h70_71 : Mixed 101489 101490 := r101489
private theorem h71_72 : Mixed 101490 101501 := g101489
private theorem h70_72 : Mixed 101489 101501 := mixed_join (b:=101490) h70_71 h71_72
private theorem h69_72 : Mixed 101484 101501 := mixed_join (b:=101489) h69_70 h70_72
private theorem h66_72 : Mixed 101477 101501 := mixed_join (b:=101484) h66_69 h69_72
private theorem h60_72 : Mixed 101429 101501 := mixed_join (b:=101477) h60_66 h66_72
private theorem h48_72 : Mixed 101363 101501 := mixed_join (b:=101429) h48_60 h60_72
private theorem h72_73 : Mixed 101501 101502 := r101501
private theorem h73_74 : Mixed 101502 101503 := g101501
private theorem h74_75 : Mixed 101503 101504 := r101503
private theorem h73_75 : Mixed 101502 101504 := mixed_join (b:=101503) h73_74 h74_75
private theorem h72_75 : Mixed 101501 101504 := mixed_join (b:=101502) h72_73 h73_75
private theorem h75_76 : Mixed 101504 101513 := g101503
private theorem h76_77 : Mixed 101513 101514 := r101513
private theorem h77_78 : Mixed 101514 101527 := g101513
private theorem h76_78 : Mixed 101513 101527 := mixed_join (b:=101514) h76_77 h77_78
private theorem h75_78 : Mixed 101504 101527 := mixed_join (b:=101513) h75_76 h76_78
private theorem h72_78 : Mixed 101501 101527 := mixed_join (b:=101504) h72_75 h75_78
private theorem h78_79 : Mixed 101527 101528 := r101527
private theorem h79_80 : Mixed 101528 101531 := g101527
private theorem h80_81 : Mixed 101531 101532 := r101531
private theorem h79_81 : Mixed 101528 101532 := mixed_join (b:=101531) h79_80 h80_81
private theorem h78_81 : Mixed 101527 101532 := mixed_join (b:=101528) h78_79 h79_81
private theorem h81_82 : Mixed 101532 101533 := g101531
private theorem h82_83 : Mixed 101533 101534 := r101533
private theorem h83_84 : Mixed 101534 101537 := g101533
private theorem h82_84 : Mixed 101533 101537 := mixed_join (b:=101534) h82_83 h83_84
private theorem h81_84 : Mixed 101532 101537 := mixed_join (b:=101533) h81_82 h82_84
private theorem h78_84 : Mixed 101527 101537 := mixed_join (b:=101532) h78_81 h81_84
private theorem h72_84 : Mixed 101501 101537 := mixed_join (b:=101527) h72_78 h78_84
private theorem h84_85 : Mixed 101537 101538 := r101537
private theorem h85_86 : Mixed 101538 101561 := g101537
private theorem h86_87 : Mixed 101561 101562 := r101561
private theorem h85_87 : Mixed 101538 101562 := mixed_join (b:=101561) h85_86 h86_87
private theorem h84_87 : Mixed 101537 101562 := mixed_join (b:=101538) h84_85 h85_87
private theorem h87_88 : Mixed 101562 101573 := g101561
private theorem h88_89 : Mixed 101573 101574 := r101573
private theorem h89_90 : Mixed 101574 101581 := g101573
private theorem h88_90 : Mixed 101573 101581 := mixed_join (b:=101574) h88_89 h89_90
private theorem h87_90 : Mixed 101562 101581 := mixed_join (b:=101573) h87_88 h88_90
private theorem h84_90 : Mixed 101537 101581 := mixed_join (b:=101562) h84_87 h87_90
private theorem h90_91 : Mixed 101581 101582 := r101581
private theorem h91_92 : Mixed 101582 101599 := g101581
private theorem h92_93 : Mixed 101599 101600 := r101599
private theorem h91_93 : Mixed 101582 101600 := mixed_join (b:=101599) h91_92 h92_93
private theorem h90_93 : Mixed 101581 101600 := mixed_join (b:=101582) h90_91 h91_93
private theorem h93_94 : Mixed 101600 101603 := g101599
private theorem h94_95 : Mixed 101603 101604 := r101603
private theorem h95_96 : Mixed 101604 101611 := g101603
private theorem h94_96 : Mixed 101603 101611 := mixed_join (b:=101604) h94_95 h95_96
private theorem h93_96 : Mixed 101600 101611 := mixed_join (b:=101603) h93_94 h94_96
private theorem h90_96 : Mixed 101581 101611 := mixed_join (b:=101600) h90_93 h93_96
private theorem h84_96 : Mixed 101537 101611 := mixed_join (b:=101581) h84_90 h90_96
private theorem h72_96 : Mixed 101501 101611 := mixed_join (b:=101537) h72_84 h84_96
private theorem h48_96 : Mixed 101363 101611 := mixed_join (b:=101501) h48_72 h72_96
private theorem h0_96 : Mixed 101117 101611 := mixed_join (b:=101363) h0_48 h48_96
public theorem rows : Mixed 101117 101611 := h0_96
end ButheNumeric.Rect.RectGroup204
