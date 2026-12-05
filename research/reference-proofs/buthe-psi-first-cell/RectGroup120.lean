module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup120
private theorem s55897x0_1 : Sum (candidate 55897) 1 174 232 := checked (by decide +kernel)
private theorem p55897x0_1 : Sum (page 55897) 0 32 16458 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55897x1_2 : Sum (page 55897) 32 32 (-13279) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55897x0_2 : Sum (page 55897) 0 64 3179 := join (a:=0) (n:=32) (m:=32) (z:=16458) (w:=(-13279)) p55897x0_1 p55897x1_2
private theorem p55897x2_3 : Sum (page 55897) 64 32 (-16847) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55897x3_4 : Sum (page 55897) 96 4 3171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55897x2_4 : Sum (page 55897) 64 36 (-13676) := join (a:=64) (n:=32) (m:=4) (z:=(-16847)) (w:=3171) p55897x2_3 p55897x3_4
private theorem p55897x0_4 : Sum (page 55897) 0 100 (-10497) := join (a:=0) (n:=64) (m:=36) (z:=3179) (w:=(-13676)) p55897x0_2 p55897x2_4
private theorem r55897 : Mixed 55897 55898 := rect_one (certify (K:=174) (blocks:=100) (s:=232) (t:=(-10497)) (by decide +kernel) s55897x0_1 p55897x0_4 (by decide +kernel))
private theorem g55897 : Mixed 55898 55901 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s55901x0_1 : Sum (candidate 55901) 1 174 226 := checked (by decide +kernel)
private theorem p55901x0_1 : Sum (page 55901) 0 32 16497 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55901x1_2 : Sum (page 55901) 32 32 (-13324) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55901x0_2 : Sum (page 55901) 0 64 3173 := join (a:=0) (n:=32) (m:=32) (z:=16497) (w:=(-13324)) p55901x0_1 p55901x1_2
private theorem p55901x2_3 : Sum (page 55901) 64 32 (-16835) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55901x3_4 : Sum (page 55901) 96 4 3171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55901x2_4 : Sum (page 55901) 64 36 (-13664) := join (a:=64) (n:=32) (m:=4) (z:=(-16835)) (w:=3171) p55901x2_3 p55901x3_4
private theorem p55901x0_4 : Sum (page 55901) 0 100 (-10491) := join (a:=0) (n:=64) (m:=36) (z:=3173) (w:=(-13664)) p55901x0_2 p55901x2_4
private theorem r55901 : Mixed 55901 55902 := rect_one (certify (K:=174) (blocks:=100) (s:=226) (t:=(-10491)) (by decide +kernel) s55901x0_1 p55901x0_4 (by decide +kernel))
private theorem g55901 : Mixed 55902 55903 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s55903x0_1 : Sum (candidate 55903) 1 174 232 := checked (by decide +kernel)
private theorem p55903x0_1 : Sum (page 55903) 0 32 16473 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55903x1_2 : Sum (page 55903) 32 32 (-13324) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55903x0_2 : Sum (page 55903) 0 64 3149 := join (a:=0) (n:=32) (m:=32) (z:=16473) (w:=(-13324)) p55903x0_1 p55903x1_2
private theorem p55903x2_3 : Sum (page 55903) 64 32 (-16822) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55903x3_4 : Sum (page 55903) 96 4 3176 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55903x2_4 : Sum (page 55903) 64 36 (-13646) := join (a:=64) (n:=32) (m:=4) (z:=(-16822)) (w:=3176) p55903x2_3 p55903x3_4
private theorem p55903x0_4 : Sum (page 55903) 0 100 (-10497) := join (a:=0) (n:=64) (m:=36) (z:=3149) (w:=(-13646)) p55903x0_2 p55903x2_4
private theorem r55903 : Mixed 55903 55904 := rect_one (certify (K:=174) (blocks:=100) (s:=232) (t:=(-10497)) (by decide +kernel) s55903x0_1 p55903x0_4 (by decide +kernel))
private theorem g55903 : Mixed 55904 55921 := from_sparse (skip_interval (n:=17) (w:=0x10638083604028081608018094604128080620) (by decide +kernel))
private theorem s55921x0_1 : Sum (candidate 55921) 1 174 170 := checked (by decide +kernel)
private theorem p55921x0_1 : Sum (page 55921) 0 32 16478 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55921x1_2 : Sum (page 55921) 32 32 (-13263) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55921x0_2 : Sum (page 55921) 0 64 3215 := join (a:=0) (n:=32) (m:=32) (z:=16478) (w:=(-13263)) p55921x0_1 p55921x1_2
private theorem p55921x2_3 : Sum (page 55921) 64 32 (-16828) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55921x3_4 : Sum (page 55921) 96 4 3178 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55921x2_4 : Sum (page 55921) 64 36 (-13650) := join (a:=64) (n:=32) (m:=4) (z:=(-16828)) (w:=3178) p55921x2_3 p55921x3_4
private theorem p55921x0_4 : Sum (page 55921) 0 100 (-10435) := join (a:=0) (n:=64) (m:=36) (z:=3215) (w:=(-13650)) p55921x0_2 p55921x2_4
private theorem r55921 : Mixed 55921 55922 := rect_one (certify (K:=174) (blocks:=100) (s:=170) (t:=(-10435)) (by decide +kernel) s55921x0_1 p55921x0_4 (by decide +kernel))
private theorem g55921 : Mixed 55922 55927 := from_sparse (skip_interval (n:=5) (w:=0x20c8100602) (by decide +kernel))
private theorem s55927x0_1 : Sum (candidate 55927) 1 174 120 := checked (by decide +kernel)
private theorem p55927x0_1 : Sum (page 55927) 0 32 16515 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55927x1_2 : Sum (page 55927) 32 32 (-13239) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55927x0_2 : Sum (page 55927) 0 64 3276 := join (a:=0) (n:=32) (m:=32) (z:=16515) (w:=(-13239)) p55927x0_1 p55927x1_2
private theorem p55927x2_3 : Sum (page 55927) 64 32 (-16842) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55927x3_4 : Sum (page 55927) 96 4 3181 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55927x2_4 : Sum (page 55927) 64 36 (-13661) := join (a:=64) (n:=32) (m:=4) (z:=(-16842)) (w:=3181) p55927x2_3 p55927x3_4
private theorem p55927x0_4 : Sum (page 55927) 0 100 (-10385) := join (a:=0) (n:=64) (m:=36) (z:=3276) (w:=(-13661)) p55927x0_2 p55927x2_4
private theorem r55927 : Mixed 55927 55928 := rect_one (certify (K:=174) (blocks:=100) (s:=120) (t:=(-10385)) (by decide +kernel) s55927x0_1 p55927x0_4 (by decide +kernel))
private theorem g55927 : Mixed 55928 55931 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s55931x0_1 : Sum (candidate 55931) 1 174 131 := checked (by decide +kernel)
private theorem p55931x0_1 : Sum (page 55931) 0 32 16501 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55931x1_2 : Sum (page 55931) 32 32 (-13228) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55931x0_2 : Sum (page 55931) 0 64 3273 := join (a:=0) (n:=32) (m:=32) (z:=16501) (w:=(-13228)) p55931x0_1 p55931x1_2
private theorem p55931x2_3 : Sum (page 55931) 64 32 (-16845) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55931x3_4 : Sum (page 55931) 96 4 3176 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55931x2_4 : Sum (page 55931) 64 36 (-13669) := join (a:=64) (n:=32) (m:=4) (z:=(-16845)) (w:=3176) p55931x2_3 p55931x3_4
private theorem p55931x0_4 : Sum (page 55931) 0 100 (-10396) := join (a:=0) (n:=64) (m:=36) (z:=3273) (w:=(-13669)) p55931x0_2 p55931x2_4
private theorem r55931 : Mixed 55931 55932 := rect_one (certify (K:=174) (blocks:=100) (s:=131) (t:=(-10396)) (by decide +kernel) s55931x0_1 p55931x0_4 (by decide +kernel))
private theorem g55931 : Mixed 55932 55933 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s55933x0_1 : Sum (candidate 55933) 1 174 118 := checked (by decide +kernel)
private theorem p55933x0_1 : Sum (page 55933) 0 32 16490 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55933x1_2 : Sum (page 55933) 32 32 (-13215) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55933x0_2 : Sum (page 55933) 0 64 3275 := join (a:=0) (n:=32) (m:=32) (z:=16490) (w:=(-13215)) p55933x0_1 p55933x1_2
private theorem p55933x2_3 : Sum (page 55933) 64 32 (-16839) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55933x3_4 : Sum (page 55933) 96 4 3181 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55933x2_4 : Sum (page 55933) 64 36 (-13658) := join (a:=64) (n:=32) (m:=4) (z:=(-16839)) (w:=3181) p55933x2_3 p55933x3_4
private theorem p55933x0_4 : Sum (page 55933) 0 100 (-10383) := join (a:=0) (n:=64) (m:=36) (z:=3275) (w:=(-13658)) p55933x0_2 p55933x2_4
private theorem r55933 : Mixed 55933 55934 := rect_one (certify (K:=174) (blocks:=100) (s:=118) (t:=(-10383)) (by decide +kernel) s55933x0_1 p55933x0_4 (by decide +kernel))
private theorem g55933 : Mixed 55934 55949 := from_sparse (skip_interval (n:=15) (w:=0x10060202820560201811520203a001202) (by decide +kernel))
private theorem s55949x0_1 : Sum (candidate 55949) 1 174 193 := checked (by decide +kernel)
private theorem p55949x0_1 : Sum (page 55949) 0 32 16394 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55949x1_2 : Sum (page 55949) 32 32 (-13187) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55949x0_2 : Sum (page 55949) 0 64 3207 := join (a:=0) (n:=32) (m:=32) (z:=16394) (w:=(-13187)) p55949x0_1 p55949x1_2
private theorem p55949x2_3 : Sum (page 55949) 64 32 (-16838) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55949x3_4 : Sum (page 55949) 96 4 3173 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55949x2_4 : Sum (page 55949) 64 36 (-13665) := join (a:=64) (n:=32) (m:=4) (z:=(-16838)) (w:=3173) p55949x2_3 p55949x3_4
private theorem p55949x0_4 : Sum (page 55949) 0 100 (-10458) := join (a:=0) (n:=64) (m:=36) (z:=3207) (w:=(-13665)) p55949x0_2 p55949x2_4
private theorem r55949 : Mixed 55949 55950 := rect_one (certify (K:=174) (blocks:=100) (s:=193) (t:=(-10458)) (by decide +kernel) s55949x0_1 p55949x0_4 (by decide +kernel))
private theorem g55949 : Mixed 55950 55967 := from_sparse (skip_interval (n:=17) (w:=0x2018117e02358200602058100a02048400e02) (by decide +kernel))
private theorem s55967x0_1 : Sum (candidate 55967) 1 174 197 := checked (by decide +kernel)
private theorem p55967x0_1 : Sum (page 55967) 0 32 16425 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55967x1_2 : Sum (page 55967) 32 32 (-13227) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55967x0_2 : Sum (page 55967) 0 64 3198 := join (a:=0) (n:=32) (m:=32) (z:=16425) (w:=(-13227)) p55967x0_1 p55967x1_2
private theorem p55967x2_3 : Sum (page 55967) 64 32 (-16844) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55967x3_4 : Sum (page 55967) 96 4 3184 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55967x2_4 : Sum (page 55967) 64 36 (-13660) := join (a:=64) (n:=32) (m:=4) (z:=(-16844)) (w:=3184) p55967x2_3 p55967x3_4
private theorem p55967x0_4 : Sum (page 55967) 0 100 (-10462) := join (a:=0) (n:=64) (m:=36) (z:=3198) (w:=(-13660)) p55967x0_2 p55967x2_4
private theorem r55967 : Mixed 55967 55968 := rect_one (certify (K:=174) (blocks:=100) (s:=197) (t:=(-10462)) (by decide +kernel) s55967x0_1 p55967x0_4 (by decide +kernel))
private theorem g55967 : Mixed 55968 55987 := from_sparse (skip_interval (n:=19) (w:=0x80a100180822040380806080c809be0428808c220) (by decide +kernel))
private theorem s55987x0_1 : Sum (candidate 55987) 1 174 244 := checked (by decide +kernel)
private theorem p55987x0_1 : Sum (page 55987) 0 32 16488 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55987x1_2 : Sum (page 55987) 32 32 (-13297) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55987x0_2 : Sum (page 55987) 0 64 3191 := join (a:=0) (n:=32) (m:=32) (z:=16488) (w:=(-13297)) p55987x0_1 p55987x1_2
private theorem p55987x2_3 : Sum (page 55987) 64 32 (-16916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55987x3_4 : Sum (page 55987) 96 4 3216 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55987x2_4 : Sum (page 55987) 64 36 (-13700) := join (a:=64) (n:=32) (m:=4) (z:=(-16916)) (w:=3216) p55987x2_3 p55987x3_4
private theorem p55987x0_4 : Sum (page 55987) 0 100 (-10509) := join (a:=0) (n:=64) (m:=36) (z:=3191) (w:=(-13700)) p55987x0_2 p55987x2_4
private theorem r55987 : Mixed 55987 55988 := rect_one (certify (K:=174) (blocks:=100) (s:=244) (t:=(-10509)) (by decide +kernel) s55987x0_1 p55987x0_4 (by decide +kernel))
private theorem g55987 : Mixed 55988 55997 := from_sparse (skip_interval (n:=9) (w:=0x4018080e08068081204) (by decide +kernel))
private theorem s55997x0_1 : Sum (candidate 55997) 1 174 338 := checked (by decide +kernel)
private theorem p55997x0_1 : Sum (page 55997) 0 32 16474 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55997x1_2 : Sum (page 55997) 32 32 (-13339) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55997x0_2 : Sum (page 55997) 0 64 3135 := join (a:=0) (n:=32) (m:=32) (z:=16474) (w:=(-13339)) p55997x0_1 p55997x1_2
private theorem p55997x2_3 : Sum (page 55997) 64 32 (-16954) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55997x3_4 : Sum (page 55997) 96 4 3216 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55997x2_4 : Sum (page 55997) 64 36 (-13738) := join (a:=64) (n:=32) (m:=4) (z:=(-16954)) (w:=3216) p55997x2_3 p55997x3_4
private theorem p55997x0_4 : Sum (page 55997) 0 100 (-10603) := join (a:=0) (n:=64) (m:=36) (z:=3135) (w:=(-13738)) p55997x0_2 p55997x2_4
private theorem r55997 : Mixed 55997 55998 := rect_one (certify (K:=174) (blocks:=100) (s:=338) (t:=(-10603)) (by decide +kernel) s55997x0_1 p55997x0_4 (by decide +kernel))
private theorem g55997 : Mixed 55998 56003 := from_sparse (skip_interval (n:=5) (w:=0x2019003a02) (by decide +kernel))
private theorem s56003x0_1 : Sum (candidate 56003) 1 174 339 := checked (by decide +kernel)
private theorem p56003x0_1 : Sum (page 56003) 0 32 16454 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56003x1_2 : Sum (page 56003) 32 32 (-13304) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56003x0_2 : Sum (page 56003) 0 64 3150 := join (a:=0) (n:=32) (m:=32) (z:=16454) (w:=(-13304)) p56003x0_1 p56003x1_2
private theorem p56003x2_3 : Sum (page 56003) 64 32 (-16960) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56003x3_4 : Sum (page 56003) 96 4 3206 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56003x2_4 : Sum (page 56003) 64 36 (-13754) := join (a:=64) (n:=32) (m:=4) (z:=(-16960)) (w:=3206) p56003x2_3 p56003x3_4
private theorem p56003x0_4 : Sum (page 56003) 0 100 (-10604) := join (a:=0) (n:=64) (m:=36) (z:=3150) (w:=(-13754)) p56003x0_2 p56003x2_4
private theorem r56003 : Mixed 56003 56004 := rect_one (certify (K:=174) (blocks:=100) (s:=339) (t:=(-10604)) (by decide +kernel) s56003x0_1 p56003x0_4 (by decide +kernel))
private theorem g56003 : Mixed 56004 56009 := from_sparse (skip_interval (n:=5) (w:=0x8048080a04) (by decide +kernel))
private theorem s56009x0_1 : Sum (candidate 56009) 1 174 291 := checked (by decide +kernel)
private theorem p56009x0_1 : Sum (page 56009) 0 32 16459 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56009x1_2 : Sum (page 56009) 32 32 (-13281) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56009x0_2 : Sum (page 56009) 0 64 3178 := join (a:=0) (n:=32) (m:=32) (z:=16459) (w:=(-13281)) p56009x0_1 p56009x1_2
private theorem p56009x2_3 : Sum (page 56009) 64 32 (-16942) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56009x3_4 : Sum (page 56009) 96 4 3208 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56009x2_4 : Sum (page 56009) 64 36 (-13734) := join (a:=64) (n:=32) (m:=4) (z:=(-16942)) (w:=3208) p56009x2_3 p56009x3_4
private theorem p56009x0_4 : Sum (page 56009) 0 100 (-10556) := join (a:=0) (n:=64) (m:=36) (z:=3178) (w:=(-13734)) p56009x0_2 p56009x2_4
private theorem r56009 : Mixed 56009 56010 := rect_one (certify (K:=174) (blocks:=100) (s:=291) (t:=(-10556)) (by decide +kernel) s56009x0_1 p56009x0_4 (by decide +kernel))
private theorem g56009 : Mixed 56010 56039 := from_sparse (skip_interval (n:=29) (w:=0x2018100a024488006021581166020d820f202038100602068400a02018109e02) (by decide +kernel))
private theorem s56039x0_1 : Sum (candidate 56039) 1 176 257 := checked (by decide +kernel)
private theorem p56039x0_1 : Sum (page 56039) 0 32 16403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56039x1_2 : Sum (page 56039) 32 32 (-13277) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56039x0_2 : Sum (page 56039) 0 64 3126 := join (a:=0) (n:=32) (m:=32) (z:=16403) (w:=(-13277)) p56039x0_1 p56039x1_2
private theorem p56039x2_3 : Sum (page 56039) 64 32 (-16929) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56039x3_4 : Sum (page 56039) 96 3 11259 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56039x2_4 : Sum (page 56039) 64 35 (-5670) := join (a:=64) (n:=32) (m:=3) (z:=(-16929)) (w:=11259) p56039x2_3 p56039x3_4
private theorem p56039x0_4 : Sum (page 56039) 0 99 (-2544) := join (a:=0) (n:=64) (m:=35) (z:=3126) (w:=(-5670)) p56039x0_2 p56039x2_4
private theorem r56039 : Mixed 56039 56040 := rect_one (certify (K:=176) (blocks:=99) (s:=257) (t:=(-2544)) (by decide +kernel) s56039x0_1 p56039x0_4 (by decide +kernel))
private theorem g56039 : Mixed 56040 56041 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s56041x0_1 : Sum (candidate 56041) 1 176 242 := checked (by decide +kernel)
private theorem p56041x0_1 : Sum (page 56041) 0 32 16386 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56041x1_2 : Sum (page 56041) 32 32 (-13229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56041x0_2 : Sum (page 56041) 0 64 3157 := join (a:=0) (n:=32) (m:=32) (z:=16386) (w:=(-13229)) p56041x0_1 p56041x1_2
private theorem p56041x2_3 : Sum (page 56041) 64 32 (-16943) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56041x3_4 : Sum (page 56041) 96 3 11257 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56041x2_4 : Sum (page 56041) 64 35 (-5686) := join (a:=64) (n:=32) (m:=3) (z:=(-16943)) (w:=11257) p56041x2_3 p56041x3_4
private theorem p56041x0_4 : Sum (page 56041) 0 99 (-2529) := join (a:=0) (n:=64) (m:=35) (z:=3157) (w:=(-5686)) p56041x0_2 p56041x2_4
private theorem r56041 : Mixed 56041 56042 := rect_one (certify (K:=176) (blocks:=99) (s:=242) (t:=(-2529)) (by decide +kernel) s56041x0_1 p56041x0_4 (by decide +kernel))
private theorem g56041 : Mixed 56042 56053 := from_sparse (skip_interval (n:=11) (w:=0x102e02018405202028101202) (by decide +kernel))
private theorem s56053x0_1 : Sum (candidate 56053) 1 175 217 := checked (by decide +kernel)
private theorem p56053x0_1 : Sum (page 56053) 0 32 16410 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56053x1_2 : Sum (page 56053) 32 32 (-13212) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56053x0_2 : Sum (page 56053) 0 64 3198 := join (a:=0) (n:=32) (m:=32) (z:=16410) (w:=(-13212)) p56053x0_1 p56053x1_2
private theorem p56053x2_3 : Sum (page 56053) 64 32 (-16930) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56053x3_4 : Sum (page 56053) 96 3 11241 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56053x2_4 : Sum (page 56053) 64 35 (-5689) := join (a:=64) (n:=32) (m:=3) (z:=(-16930)) (w:=11241) p56053x2_3 p56053x3_4
private theorem p56053x0_4 : Sum (page 56053) 0 99 (-2491) := join (a:=0) (n:=64) (m:=35) (z:=3198) (w:=(-5689)) p56053x0_2 p56053x2_4
private theorem r56053 : Mixed 56053 56054 := rect_one (certify (K:=175) (blocks:=99) (s:=217) (t:=(-2491)) (by decide +kernel) s56053x0_1 p56053x0_4 (by decide +kernel))
private theorem g56053 : Mixed 56054 56081 := from_sparse (skip_interval (n:=27) (w:=0x403602038103202018205e0206810060202b6c0e02048107a020e8200602) (by decide +kernel))
private theorem s56081x0_1 : Sum (candidate 56081) 1 175 245 := checked (by decide +kernel)
private theorem p56081x0_1 : Sum (page 56081) 0 32 16432 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56081x1_2 : Sum (page 56081) 32 32 (-13184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56081x0_2 : Sum (page 56081) 0 64 3248 := join (a:=0) (n:=32) (m:=32) (z:=16432) (w:=(-13184)) p56081x0_1 p56081x1_2
private theorem p56081x2_3 : Sum (page 56081) 64 32 (-17005) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56081x3_4 : Sum (page 56081) 96 3 11238 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56081x2_4 : Sum (page 56081) 64 35 (-5767) := join (a:=64) (n:=32) (m:=3) (z:=(-17005)) (w:=11238) p56081x2_3 p56081x3_4
private theorem p56081x0_4 : Sum (page 56081) 0 99 (-2519) := join (a:=0) (n:=64) (m:=35) (z:=3248) (w:=(-5767)) p56081x0_2 p56081x2_4
private theorem r56081 : Mixed 56081 56082 := rect_one (certify (K:=175) (blocks:=99) (s:=245) (t:=(-2519)) (by decide +kernel) s56081x0_1 p56081x0_4 (by decide +kernel))
private theorem g56081 : Mixed 56082 56087 := from_sparse (skip_interval (n:=5) (w:=0x2018102202) (by decide +kernel))
private theorem s56087x0_1 : Sum (candidate 56087) 1 175 269 := checked (by decide +kernel)
private theorem p56087x0_1 : Sum (page 56087) 0 32 16430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56087x1_2 : Sum (page 56087) 32 32 (-13217) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56087x0_2 : Sum (page 56087) 0 64 3213 := join (a:=0) (n:=32) (m:=32) (z:=16430) (w:=(-13217)) p56087x0_1 p56087x1_2
private theorem p56087x2_3 : Sum (page 56087) 64 32 (-16989) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56087x3_4 : Sum (page 56087) 96 3 11233 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56087x2_4 : Sum (page 56087) 64 35 (-5756) := join (a:=64) (n:=32) (m:=3) (z:=(-16989)) (w:=11233) p56087x2_3 p56087x3_4
private theorem p56087x0_4 : Sum (page 56087) 0 99 (-2543) := join (a:=0) (n:=64) (m:=35) (z:=3213) (w:=(-5756)) p56087x0_2 p56087x2_4
private theorem r56087 : Mixed 56087 56088 := rect_one (certify (K:=175) (blocks:=99) (s:=269) (t:=(-2543)) (by decide +kernel) s56087x0_1 p56087x0_4 (by decide +kernel))
private theorem g56087 : Mixed 56088 56093 := from_sparse (skip_interval (n:=5) (w:=0x4018081608) (by decide +kernel))
private theorem s56093x0_1 : Sum (candidate 56093) 1 175 302 := checked (by decide +kernel)
private theorem p56093x0_1 : Sum (page 56093) 0 32 16440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56093x1_2 : Sum (page 56093) 32 32 (-13237) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56093x0_2 : Sum (page 56093) 0 64 3203 := join (a:=0) (n:=32) (m:=32) (z:=16440) (w:=(-13237)) p56093x0_1 p56093x1_2
private theorem p56093x2_3 : Sum (page 56093) 64 32 (-16998) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56093x3_4 : Sum (page 56093) 96 3 11219 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56093x2_4 : Sum (page 56093) 64 35 (-5779) := join (a:=64) (n:=32) (m:=3) (z:=(-16998)) (w:=11219) p56093x2_3 p56093x3_4
private theorem p56093x0_4 : Sum (page 56093) 0 99 (-2576) := join (a:=0) (n:=64) (m:=35) (z:=3203) (w:=(-5779)) p56093x0_2 p56093x2_4
private theorem r56093 : Mixed 56093 56094 := rect_one (certify (K:=175) (blocks:=99) (s:=302) (t:=(-2576)) (by decide +kernel) s56093x0_1 p56093x0_4 (by decide +kernel))
private theorem g56093 : Mixed 56094 56099 := from_sparse (skip_interval (n:=5) (w:=0x2048800a02) (by decide +kernel))
private theorem s56099x0_1 : Sum (candidate 56099) 1 175 241 := checked (by decide +kernel)
private theorem p56099x0_1 : Sum (page 56099) 0 32 16453 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56099x1_2 : Sum (page 56099) 32 32 (-13252) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56099x0_2 : Sum (page 56099) 0 64 3201 := join (a:=0) (n:=32) (m:=32) (z:=16453) (w:=(-13252)) p56099x0_1 p56099x1_2
private theorem p56099x2_3 : Sum (page 56099) 64 32 (-16940) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56099x3_4 : Sum (page 56099) 96 3 11224 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56099x2_4 : Sum (page 56099) 64 35 (-5716) := join (a:=64) (n:=32) (m:=3) (z:=(-16940)) (w:=11224) p56099x2_3 p56099x3_4
private theorem p56099x0_4 : Sum (page 56099) 0 99 (-2515) := join (a:=0) (n:=64) (m:=35) (z:=3201) (w:=(-5716)) p56099x0_2 p56099x2_4
private theorem r56099 : Mixed 56099 56100 := rect_one (certify (K:=175) (blocks:=99) (s:=241) (t:=(-2515)) (by decide +kernel) s56099x0_1 p56099x0_4 (by decide +kernel))
private theorem g56099 : Mixed 56100 56101 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s56101x0_1 : Sum (candidate 56101) 1 175 231 := checked (by decide +kernel)
private theorem p56101x0_1 : Sum (page 56101) 0 32 16430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56101x1_2 : Sum (page 56101) 32 32 (-13213) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56101x0_2 : Sum (page 56101) 0 64 3217 := join (a:=0) (n:=32) (m:=32) (z:=16430) (w:=(-13213)) p56101x0_1 p56101x1_2
private theorem p56101x2_3 : Sum (page 56101) 64 32 (-16945) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56101x3_4 : Sum (page 56101) 96 3 11223 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56101x2_4 : Sum (page 56101) 64 35 (-5722) := join (a:=64) (n:=32) (m:=3) (z:=(-16945)) (w:=11223) p56101x2_3 p56101x3_4
private theorem p56101x0_4 : Sum (page 56101) 0 99 (-2505) := join (a:=0) (n:=64) (m:=35) (z:=3217) (w:=(-5722)) p56101x0_2 p56101x2_4
private theorem r56101 : Mixed 56101 56102 := rect_one (certify (K:=175) (blocks:=99) (s:=231) (t:=(-2505)) (by decide +kernel) s56101x0_1 p56101x0_4 (by decide +kernel))
private theorem g56101 : Mixed 56102 56113 := from_sparse (skip_interval (n:=11) (w:=0x401602018102602028200602) (by decide +kernel))
private theorem s56113x0_1 : Sum (candidate 56113) 1 175 237 := checked (by decide +kernel)
private theorem p56113x0_1 : Sum (page 56113) 0 32 16376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56113x1_2 : Sum (page 56113) 32 32 (-13225) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56113x0_2 : Sum (page 56113) 0 64 3151 := join (a:=0) (n:=32) (m:=32) (z:=16376) (w:=(-13225)) p56113x0_1 p56113x1_2
private theorem p56113x2_3 : Sum (page 56113) 64 32 (-16890) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56113x3_4 : Sum (page 56113) 96 3 11228 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56113x2_4 : Sum (page 56113) 64 35 (-5662) := join (a:=64) (n:=32) (m:=3) (z:=(-16890)) (w:=11228) p56113x2_3 p56113x3_4
private theorem p56113x0_4 : Sum (page 56113) 0 99 (-2511) := join (a:=0) (n:=64) (m:=35) (z:=3151) (w:=(-5662)) p56113x0_2 p56113x2_4
private theorem r56113 : Mixed 56113 56114 := rect_one (certify (K:=175) (blocks:=99) (s:=237) (t:=(-2511)) (by decide +kernel) s56113x0_1 p56113x0_4 (by decide +kernel))
private theorem g56113 : Mixed 56114 56123 := from_sparse (skip_interval (n:=9) (w:=0x2018200e02088101202) (by decide +kernel))
private theorem s56123x0_1 : Sum (candidate 56123) 1 175 193 := checked (by decide +kernel)
private theorem p56123x0_1 : Sum (page 56123) 0 32 16364 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56123x1_2 : Sum (page 56123) 32 32 (-13232) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56123x0_2 : Sum (page 56123) 0 64 3132 := join (a:=0) (n:=32) (m:=32) (z:=16364) (w:=(-13232)) p56123x0_1 p56123x1_2
private theorem p56123x2_3 : Sum (page 56123) 64 32 (-16823) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56123x3_4 : Sum (page 56123) 96 3 11224 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56123x2_4 : Sum (page 56123) 64 35 (-5599) := join (a:=64) (n:=32) (m:=3) (z:=(-16823)) (w:=11224) p56123x2_3 p56123x3_4
private theorem p56123x0_4 : Sum (page 56123) 0 99 (-2467) := join (a:=0) (n:=64) (m:=35) (z:=3132) (w:=(-5599)) p56123x0_2 p56123x2_4
private theorem r56123 : Mixed 56123 56124 := rect_one (certify (K:=175) (blocks:=99) (s:=193) (t:=(-2467)) (by decide +kernel) s56123x0_1 p56123x0_4 (by decide +kernel))
private theorem g56123 : Mixed 56124 56131 := from_sparse (skip_interval (n:=7) (w:=0x8524001808fa04) (by decide +kernel))
private theorem s56131x0_1 : Sum (candidate 56131) 1 175 176 := checked (by decide +kernel)
private theorem p56131x0_1 : Sum (page 56131) 0 32 16406 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56131x1_2 : Sum (page 56131) 32 32 (-13273) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56131x0_2 : Sum (page 56131) 0 64 3133 := join (a:=0) (n:=32) (m:=32) (z:=16406) (w:=(-13273)) p56131x0_1 p56131x1_2
private theorem p56131x2_3 : Sum (page 56131) 64 32 (-16800) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56131x3_4 : Sum (page 56131) 96 3 11217 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56131x2_4 : Sum (page 56131) 64 35 (-5583) := join (a:=64) (n:=32) (m:=3) (z:=(-16800)) (w:=11217) p56131x2_3 p56131x3_4
private theorem p56131x0_4 : Sum (page 56131) 0 99 (-2450) := join (a:=0) (n:=64) (m:=35) (z:=3133) (w:=(-5583)) p56131x0_2 p56131x2_4
private theorem r56131 : Mixed 56131 56132 := rect_one (certify (K:=175) (blocks:=99) (s:=176) (t:=(-2450)) (by decide +kernel) s56131x0_1 p56131x0_4 (by decide +kernel))
private theorem g56131 : Mixed 56132 56149 := from_sparse (skip_interval (n:=17) (w:=0x40380806100b8083e04018089208028089a04) (by decide +kernel))
private theorem s56149x0_1 : Sum (candidate 56149) 1 175 124 := checked (by decide +kernel)
private theorem p56149x0_1 : Sum (page 56149) 0 32 16393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56149x1_2 : Sum (page 56149) 32 32 (-13256) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56149x0_2 : Sum (page 56149) 0 64 3137 := join (a:=0) (n:=32) (m:=32) (z:=16393) (w:=(-13256)) p56149x0_1 p56149x1_2
private theorem p56149x2_3 : Sum (page 56149) 64 32 (-16750) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56149x3_4 : Sum (page 56149) 96 3 11215 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56149x2_4 : Sum (page 56149) 64 35 (-5535) := join (a:=64) (n:=32) (m:=3) (z:=(-16750)) (w:=11215) p56149x2_3 p56149x3_4
private theorem p56149x0_4 : Sum (page 56149) 0 99 (-2398) := join (a:=0) (n:=64) (m:=35) (z:=3137) (w:=(-5535)) p56149x0_2 p56149x2_4
private theorem r56149 : Mixed 56149 56150 := rect_one (certify (K:=175) (blocks:=99) (s:=124) (t:=(-2398)) (by decide +kernel) s56149x0_1 p56149x0_4 (by decide +kernel))
private theorem g56149 : Mixed 56150 56167 := from_sparse (skip_interval (n:=17) (w:=0x202810060203880b202018100a02748201202) (by decide +kernel))
private theorem s56167x0_1 : Sum (candidate 56167) 1 175 82 := checked (by decide +kernel)
private theorem p56167x0_1 : Sum (page 56167) 0 32 16335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56167x1_2 : Sum (page 56167) 32 32 (-13180) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56167x0_2 : Sum (page 56167) 0 64 3155 := join (a:=0) (n:=32) (m:=32) (z:=16335) (w:=(-13180)) p56167x0_1 p56167x1_2
private theorem p56167x2_3 : Sum (page 56167) 64 32 (-16714) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56167x3_4 : Sum (page 56167) 96 3 11203 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56167x2_4 : Sum (page 56167) 64 35 (-5511) := join (a:=64) (n:=32) (m:=3) (z:=(-16714)) (w:=11203) p56167x2_3 p56167x3_4
private theorem p56167x0_4 : Sum (page 56167) 0 99 (-2356) := join (a:=0) (n:=64) (m:=35) (z:=3155) (w:=(-5511)) p56167x0_2 p56167x2_4
private theorem r56167 : Mixed 56167 56168 := rect_one (certify (K:=175) (blocks:=99) (s:=82) (t:=(-2356)) (by decide +kernel) s56167x0_1 p56167x0_4 (by decide +kernel))
private theorem g56167 : Mixed 56168 56171 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s56171x0_1 : Sum (candidate 56171) 1 175 51 := checked (by decide +kernel)
private theorem p56171x0_1 : Sum (page 56171) 0 32 16357 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56171x1_2 : Sum (page 56171) 32 32 (-13184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56171x0_2 : Sum (page 56171) 0 64 3173 := join (a:=0) (n:=32) (m:=32) (z:=16357) (w:=(-13184)) p56171x0_1 p56171x1_2
private theorem p56171x2_3 : Sum (page 56171) 64 32 (-16704) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56171x3_4 : Sum (page 56171) 96 3 11206 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56171x2_4 : Sum (page 56171) 64 35 (-5498) := join (a:=64) (n:=32) (m:=3) (z:=(-16704)) (w:=11206) p56171x2_3 p56171x3_4
private theorem p56171x0_4 : Sum (page 56171) 0 99 (-2325) := join (a:=0) (n:=64) (m:=35) (z:=3173) (w:=(-5498)) p56171x0_2 p56171x2_4
private theorem r56171 : Mixed 56171 56172 := rect_one (certify (K:=175) (blocks:=99) (s:=51) (t:=(-2325)) (by decide +kernel) s56171x0_1 p56171x0_4 (by decide +kernel))
private theorem g56171 : Mixed 56172 56179 := from_sparse (skip_interval (n:=7) (w:=0x81610018081a04) (by decide +kernel))
private theorem s56179x0_1 : Sum (candidate 56179) 1 175 48 := checked (by decide +kernel)
private theorem p56179x0_1 : Sum (page 56179) 0 32 16363 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56179x1_2 : Sum (page 56179) 32 32 (-13156) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56179x0_2 : Sum (page 56179) 0 64 3207 := join (a:=0) (n:=32) (m:=32) (z:=16363) (w:=(-13156)) p56179x0_1 p56179x1_2
private theorem p56179x2_3 : Sum (page 56179) 64 32 (-16717) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56179x3_4 : Sum (page 56179) 96 3 11188 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56179x2_4 : Sum (page 56179) 64 35 (-5529) := join (a:=64) (n:=32) (m:=3) (z:=(-16717)) (w:=11188) p56179x2_3 p56179x3_4
private theorem p56179x0_4 : Sum (page 56179) 0 99 (-2322) := join (a:=0) (n:=64) (m:=35) (z:=3207) (w:=(-5529)) p56179x0_2 p56179x2_4
private theorem r56179 : Mixed 56179 56180 := rect_one (certify (K:=175) (blocks:=99) (s:=48) (t:=(-2322)) (by decide +kernel) s56179x0_1 p56179x0_4 (by decide +kernel))
private theorem g56179 : Mixed 56180 56197 := from_sparse (skip_interval (n:=17) (w:=0x4028080680298080e040d8080a08098080604) (by decide +kernel))
private theorem s56197x0_1 : Sum (candidate 56197) 1 175 56 := checked (by decide +kernel)
private theorem p56197x0_1 : Sum (page 56197) 0 32 16424 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56197x1_2 : Sum (page 56197) 32 32 (-13217) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56197x0_2 : Sum (page 56197) 0 64 3207 := join (a:=0) (n:=32) (m:=32) (z:=16424) (w:=(-13217)) p56197x0_1 p56197x1_2
private theorem p56197x2_3 : Sum (page 56197) 64 32 (-16729) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56197x3_4 : Sum (page 56197) 96 3 11192 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56197x2_4 : Sum (page 56197) 64 35 (-5537) := join (a:=64) (n:=32) (m:=3) (z:=(-16729)) (w:=11192) p56197x2_3 p56197x3_4
private theorem p56197x0_4 : Sum (page 56197) 0 99 (-2330) := join (a:=0) (n:=64) (m:=35) (z:=3207) (w:=(-5537)) p56197x0_2 p56197x2_4
private theorem r56197 : Mixed 56197 56198 := rect_one (certify (K:=175) (blocks:=99) (s:=56) (t:=(-2330)) (by decide +kernel) s56197x0_1 p56197x0_4 (by decide +kernel))
private theorem g56197 : Mixed 56198 56207 := from_sparse (skip_interval (n:=9) (w:=0x2048106202158200602) (by decide +kernel))
private theorem s56207x0_1 : Sum (candidate 56207) 1 175 79 := checked (by decide +kernel)
private theorem p56207x0_1 : Sum (page 56207) 0 32 16444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56207x1_2 : Sum (page 56207) 32 32 (-13255) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56207x0_2 : Sum (page 56207) 0 64 3189 := join (a:=0) (n:=32) (m:=32) (z:=16444) (w:=(-13255)) p56207x0_1 p56207x1_2
private theorem p56207x2_3 : Sum (page 56207) 64 32 (-16738) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56207x3_4 : Sum (page 56207) 96 3 11196 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56207x2_4 : Sum (page 56207) 64 35 (-5542) := join (a:=64) (n:=32) (m:=3) (z:=(-16738)) (w:=11196) p56207x2_3 p56207x3_4
private theorem p56207x0_4 : Sum (page 56207) 0 99 (-2353) := join (a:=0) (n:=64) (m:=35) (z:=3189) (w:=(-5542)) p56207x0_2 p56207x2_4
private theorem r56207 : Mixed 56207 56208 := rect_one (certify (K:=175) (blocks:=99) (s:=79) (t:=(-2353)) (by decide +kernel) s56207x0_1 p56207x0_4 (by decide +kernel))
private theorem g56207 : Mixed 56208 56209 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s56209x0_1 : Sum (candidate 56209) 1 175 82 := checked (by decide +kernel)
private theorem p56209x0_1 : Sum (page 56209) 0 32 16430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56209x1_2 : Sum (page 56209) 32 32 (-13252) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56209x0_2 : Sum (page 56209) 0 64 3178 := join (a:=0) (n:=32) (m:=32) (z:=16430) (w:=(-13252)) p56209x0_1 p56209x1_2
private theorem p56209x2_3 : Sum (page 56209) 64 32 (-16729) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56209x3_4 : Sum (page 56209) 96 3 11195 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56209x2_4 : Sum (page 56209) 64 35 (-5534) := join (a:=64) (n:=32) (m:=3) (z:=(-16729)) (w:=11195) p56209x2_3 p56209x3_4
private theorem p56209x0_4 : Sum (page 56209) 0 99 (-2356) := join (a:=0) (n:=64) (m:=35) (z:=3178) (w:=(-5534)) p56209x0_2 p56209x2_4
private theorem r56209 : Mixed 56209 56210 := rect_one (certify (K:=175) (blocks:=99) (s:=82) (t:=(-2356)) (by decide +kernel) s56209x0_1 p56209x0_4 (by decide +kernel))
private theorem g56209 : Mixed 56210 56237 := from_sparse (skip_interval (n:=27) (w:=0x1006021a8200e020181076020c8801202058102202018200a02218100602) (by decide +kernel))
private theorem s56237x0_1 : Sum (candidate 56237) 1 175 209 := checked (by decide +kernel)
private theorem p56237x0_1 : Sum (page 56237) 0 32 16364 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56237x1_2 : Sum (page 56237) 32 32 (-13242) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56237x0_2 : Sum (page 56237) 0 64 3122 := join (a:=0) (n:=32) (m:=32) (z:=16364) (w:=(-13242)) p56237x0_1 p56237x1_2
private theorem p56237x2_3 : Sum (page 56237) 64 32 (-16797) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56237x3_4 : Sum (page 56237) 96 3 11192 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56237x2_4 : Sum (page 56237) 64 35 (-5605) := join (a:=64) (n:=32) (m:=3) (z:=(-16797)) (w:=11192) p56237x2_3 p56237x3_4
private theorem p56237x0_4 : Sum (page 56237) 0 99 (-2483) := join (a:=0) (n:=64) (m:=35) (z:=3122) (w:=(-5605)) p56237x0_2 p56237x2_4
private theorem r56237 : Mixed 56237 56238 := rect_one (certify (K:=175) (blocks:=99) (s:=209) (t:=(-2483)) (by decide +kernel) s56237x0_1 p56237x0_4 (by decide +kernel))
private theorem g56237 : Mixed 56238 56239 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s56239x0_1 : Sum (candidate 56239) 1 175 225 := checked (by decide +kernel)
private theorem p56239x0_1 : Sum (page 56239) 0 32 16355 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56239x1_2 : Sum (page 56239) 32 32 (-13232) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56239x0_2 : Sum (page 56239) 0 64 3123 := join (a:=0) (n:=32) (m:=32) (z:=16355) (w:=(-13232)) p56239x0_1 p56239x1_2
private theorem p56239x2_3 : Sum (page 56239) 64 32 (-16808) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56239x3_4 : Sum (page 56239) 96 3 11186 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56239x2_4 : Sum (page 56239) 64 35 (-5622) := join (a:=64) (n:=32) (m:=3) (z:=(-16808)) (w:=11186) p56239x2_3 p56239x3_4
private theorem p56239x0_4 : Sum (page 56239) 0 99 (-2499) := join (a:=0) (n:=64) (m:=35) (z:=3123) (w:=(-5622)) p56239x0_2 p56239x2_4
private theorem r56239 : Mixed 56239 56240 := rect_one (certify (K:=175) (blocks:=99) (s:=225) (t:=(-2499)) (by decide +kernel) s56239x0_1 p56239x0_4 (by decide +kernel))
private theorem g56239 : Mixed 56240 56249 := from_sparse (skip_interval (n:=9) (w:=0x8018080a04058083610) (by decide +kernel))
private theorem s56249x0_1 : Sum (candidate 56249) 1 175 235 := checked (by decide +kernel)
private theorem p56249x0_1 : Sum (page 56249) 0 32 16373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56249x1_2 : Sum (page 56249) 32 32 (-13202) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56249x0_2 : Sum (page 56249) 0 64 3171 := join (a:=0) (n:=32) (m:=32) (z:=16373) (w:=(-13202)) p56249x0_1 p56249x1_2
private theorem p56249x2_3 : Sum (page 56249) 64 32 (-16865) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56249x3_4 : Sum (page 56249) 96 3 11185 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56249x2_4 : Sum (page 56249) 64 35 (-5680) := join (a:=64) (n:=32) (m:=3) (z:=(-16865)) (w:=11185) p56249x2_3 p56249x3_4
private theorem p56249x0_4 : Sum (page 56249) 0 99 (-2509) := join (a:=0) (n:=64) (m:=35) (z:=3171) (w:=(-5680)) p56249x0_2 p56249x2_4
private theorem r56249 : Mixed 56249 56250 := rect_one (certify (K:=175) (blocks:=99) (s:=235) (t:=(-2509)) (by decide +kernel) s56249x0_1 p56249x0_4 (by decide +kernel))
private theorem g56249 : Mixed 56250 56263 := from_sparse (skip_interval (n:=13) (w:=0x23f8101202329000a02018101a02) (by decide +kernel))
private theorem s56263x0_1 : Sum (candidate 56263) 1 175 285 := checked (by decide +kernel)
private theorem p56263x0_1 : Sum (page 56263) 0 32 16391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56263x1_2 : Sum (page 56263) 32 32 (-13271) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56263x0_2 : Sum (page 56263) 0 64 3120 := join (a:=0) (n:=32) (m:=32) (z:=16391) (w:=(-13271)) p56263x0_1 p56263x1_2
private theorem p56263x2_3 : Sum (page 56263) 64 32 (-16849) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56263x3_4 : Sum (page 56263) 96 3 11170 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56263x2_4 : Sum (page 56263) 64 35 (-5679) := join (a:=64) (n:=32) (m:=3) (z:=(-16849)) (w:=11170) p56263x2_3 p56263x3_4
private theorem p56263x0_4 : Sum (page 56263) 0 99 (-2559) := join (a:=0) (n:=64) (m:=35) (z:=3120) (w:=(-5679)) p56263x0_2 p56263x2_4
private theorem r56263 : Mixed 56263 56264 := rect_one (certify (K:=175) (blocks:=99) (s:=285) (t:=(-2559)) (by decide +kernel) s56263x0_1 p56263x0_4 (by decide +kernel))
private theorem g56263 : Mixed 56264 56267 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s56267x0_1 : Sum (candidate 56267) 1 175 285 := checked (by decide +kernel)
private theorem p56267x0_1 : Sum (page 56267) 0 32 16370 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56267x1_2 : Sum (page 56267) 32 32 (-13271) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56267x0_2 : Sum (page 56267) 0 64 3099 := join (a:=0) (n:=32) (m:=32) (z:=16370) (w:=(-13271)) p56267x0_1 p56267x1_2
private theorem p56267x2_3 : Sum (page 56267) 64 32 (-16834) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56267x3_4 : Sum (page 56267) 96 3 11176 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56267x2_4 : Sum (page 56267) 64 35 (-5658) := join (a:=64) (n:=32) (m:=3) (z:=(-16834)) (w:=11176) p56267x2_3 p56267x3_4
private theorem p56267x0_4 : Sum (page 56267) 0 99 (-2559) := join (a:=0) (n:=64) (m:=35) (z:=3099) (w:=(-5658)) p56267x0_2 p56267x2_4
private theorem r56267 : Mixed 56267 56268 := rect_one (certify (K:=175) (blocks:=99) (s:=285) (t:=(-2559)) (by decide +kernel) s56267x0_1 p56267x0_4 (by decide +kernel))
private theorem g56267 : Mixed 56268 56269 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s56269x0_1 : Sum (candidate 56269) 1 175 266 := checked (by decide +kernel)
private theorem p56269x0_1 : Sum (page 56269) 0 32 16352 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56269x1_2 : Sum (page 56269) 32 32 (-13258) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56269x0_2 : Sum (page 56269) 0 64 3094 := join (a:=0) (n:=32) (m:=32) (z:=16352) (w:=(-13258)) p56269x0_1 p56269x1_2
private theorem p56269x2_3 : Sum (page 56269) 64 32 (-16811) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56269x3_4 : Sum (page 56269) 96 3 11177 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56269x2_4 : Sum (page 56269) 64 35 (-5634) := join (a:=64) (n:=32) (m:=3) (z:=(-16811)) (w:=11177) p56269x2_3 p56269x3_4
private theorem p56269x0_4 : Sum (page 56269) 0 99 (-2540) := join (a:=0) (n:=64) (m:=35) (z:=3094) (w:=(-5634)) p56269x0_2 p56269x2_4
private theorem r56269 : Mixed 56269 56270 := rect_one (certify (K:=175) (blocks:=99) (s:=266) (t:=(-2540)) (by decide +kernel) s56269x0_1 p56269x0_4 (by decide +kernel))
private theorem g56269 : Mixed 56270 56299 := from_sparse (skip_interval (n:=29) (w:=0x209820a202148116a02018800e020281006020b8214e02048103202038400602) (by decide +kernel))
private theorem s56299x0_1 : Sum (candidate 56299) 1 175 253 := checked (by decide +kernel)
private theorem p56299x0_1 : Sum (page 56299) 0 32 16343 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56299x1_2 : Sum (page 56299) 32 32 (-13140) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56299x0_2 : Sum (page 56299) 0 64 3203 := join (a:=0) (n:=32) (m:=32) (z:=16343) (w:=(-13140)) p56299x0_1 p56299x1_2
private theorem p56299x2_3 : Sum (page 56299) 64 32 (-16930) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56299x3_4 : Sum (page 56299) 96 3 11200 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56299x2_4 : Sum (page 56299) 64 35 (-5730) := join (a:=64) (n:=32) (m:=3) (z:=(-16930)) (w:=11200) p56299x2_3 p56299x3_4
private theorem p56299x0_4 : Sum (page 56299) 0 99 (-2527) := join (a:=0) (n:=64) (m:=35) (z:=3203) (w:=(-5730)) p56299x0_2 p56299x2_4
private theorem r56299 : Mixed 56299 56300 := rect_one (certify (K:=175) (blocks:=99) (s:=253) (t:=(-2527)) (by decide +kernel) s56299x0_1 p56299x0_4 (by decide +kernel))
private theorem g56299 : Mixed 56300 56311 := from_sparse (skip_interval (n:=11) (w:=0x81604018080a10068080604) (by decide +kernel))
private theorem s56311x0_1 : Sum (candidate 56311) 1 175 232 := checked (by decide +kernel)
private theorem p56311x0_1 : Sum (page 56311) 0 32 16364 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56311x1_2 : Sum (page 56311) 32 32 (-13130) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56311x0_2 : Sum (page 56311) 0 64 3234 := join (a:=0) (n:=32) (m:=32) (z:=16364) (w:=(-13130)) p56311x0_1 p56311x1_2
private theorem p56311x2_3 : Sum (page 56311) 64 32 (-16932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56311x3_4 : Sum (page 56311) 96 3 11192 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56311x2_4 : Sum (page 56311) 64 35 (-5740) := join (a:=64) (n:=32) (m:=3) (z:=(-16932)) (w:=11192) p56311x2_3 p56311x3_4
private theorem p56311x0_4 : Sum (page 56311) 0 99 (-2506) := join (a:=0) (n:=64) (m:=35) (z:=3234) (w:=(-5740)) p56311x0_2 p56311x2_4
private theorem r56311 : Mixed 56311 56312 := rect_one (certify (K:=175) (blocks:=99) (s:=232) (t:=(-2506)) (by decide +kernel) s56311x0_1 p56311x0_4 (by decide +kernel))
private theorem g56311 : Mixed 56312 56333 := from_sparse (skip_interval (n:=21) (w:=0x4048080e080b80806044b8082237018098e04028081208) (by decide +kernel))
private theorem s56333x0_1 : Sum (candidate 56333) 1 175 220 := checked (by decide +kernel)
private theorem p56333x0_1 : Sum (page 56333) 0 32 16342 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56333x1_2 : Sum (page 56333) 32 32 (-13145) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56333x0_2 : Sum (page 56333) 0 64 3197 := join (a:=0) (n:=32) (m:=32) (z:=16342) (w:=(-13145)) p56333x0_1 p56333x1_2
private theorem p56333x2_3 : Sum (page 56333) 64 32 (-16882) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56333x3_4 : Sum (page 56333) 96 3 11191 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56333x2_4 : Sum (page 56333) 64 35 (-5691) := join (a:=64) (n:=32) (m:=3) (z:=(-16882)) (w:=11191) p56333x2_3 p56333x3_4
private theorem p56333x0_4 : Sum (page 56333) 0 99 (-2494) := join (a:=0) (n:=64) (m:=35) (z:=3197) (w:=(-5691)) p56333x0_2 p56333x2_4
private theorem r56333 : Mixed 56333 56334 := rect_one (certify (K:=175) (blocks:=99) (s:=220) (t:=(-2494)) (by decide +kernel) s56333x0_1 p56333x0_4 (by decide +kernel))
private theorem g56333 : Mixed 56334 56359 := from_sparse (skip_interval (n:=25) (w:=0x2038100602058804a020d8108602028200602338106a02018400a02) (by decide +kernel))
private theorem s56359x0_1 : Sum (candidate 56359) 1 175 221 := checked (by decide +kernel)
private theorem p56359x0_1 : Sum (page 56359) 0 32 16291 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56359x1_2 : Sum (page 56359) 32 32 (-13179) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56359x0_2 : Sum (page 56359) 0 64 3112 := join (a:=0) (n:=32) (m:=32) (z:=16291) (w:=(-13179)) p56359x0_1 p56359x1_2
private theorem p56359x2_3 : Sum (page 56359) 64 32 (-16796) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56359x3_4 : Sum (page 56359) 96 3 11189 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56359x2_4 : Sum (page 56359) 64 35 (-5607) := join (a:=64) (n:=32) (m:=3) (z:=(-16796)) (w:=11189) p56359x2_3 p56359x3_4
private theorem p56359x0_4 : Sum (page 56359) 0 99 (-2495) := join (a:=0) (n:=64) (m:=35) (z:=3112) (w:=(-5607)) p56359x0_2 p56359x2_4
private theorem r56359 : Mixed 56359 56360 := rect_one (certify (K:=175) (blocks:=99) (s:=221) (t:=(-2495)) (by decide +kernel) s56359x0_1 p56359x0_4 (by decide +kernel))
private theorem g56359 : Mixed 56360 56369 := from_sparse (skip_interval (n:=9) (w:=0x10048080a044e8080608) (by decide +kernel))
private theorem s56369x0_1 : Sum (candidate 56369) 1 174 220 := checked (by decide +kernel)
private theorem p56369x0_1 : Sum (page 56369) 0 32 16314 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56369x1_2 : Sum (page 56369) 32 32 (-13191) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56369x0_2 : Sum (page 56369) 0 64 3123 := join (a:=0) (n:=32) (m:=32) (z:=16314) (w:=(-13191)) p56369x0_1 p56369x1_2
private theorem p56369x2_3 : Sum (page 56369) 64 32 (-16786) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56369x3_4 : Sum (page 56369) 96 3 11182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56369x2_4 : Sum (page 56369) 64 35 (-5604) := join (a:=64) (n:=32) (m:=3) (z:=(-16786)) (w:=11182) p56369x2_3 p56369x3_4
private theorem p56369x0_4 : Sum (page 56369) 0 99 (-2481) := join (a:=0) (n:=64) (m:=35) (z:=3123) (w:=(-5604)) p56369x0_2 p56369x2_4
private theorem r56369 : Mixed 56369 56370 := rect_one (certify (K:=174) (blocks:=99) (s:=220) (t:=(-2481)) (by decide +kernel) s56369x0_1 p56369x0_4 (by decide +kernel))
private theorem g56369 : Mixed 56370 56377 := from_sparse (skip_interval (n:=7) (w:=0x20fa02018100e02) (by decide +kernel))
private theorem s56377x0_1 : Sum (candidate 56377) 1 174 173 := checked (by decide +kernel)
private theorem p56377x0_1 : Sum (page 56377) 0 32 16358 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56377x1_2 : Sum (page 56377) 32 32 (-13185) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56377x0_2 : Sum (page 56377) 0 64 3173 := join (a:=0) (n:=32) (m:=32) (z:=16358) (w:=(-13185)) p56377x0_1 p56377x1_2
private theorem p56377x2_3 : Sum (page 56377) 64 32 (-16796) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56377x3_4 : Sum (page 56377) 96 3 11189 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56377x2_4 : Sum (page 56377) 64 35 (-5607) := join (a:=64) (n:=32) (m:=3) (z:=(-16796)) (w:=11189) p56377x2_3 p56377x3_4
private theorem p56377x0_4 : Sum (page 56377) 0 99 (-2434) := join (a:=0) (n:=64) (m:=35) (z:=3173) (w:=(-5607)) p56377x0_2 p56377x2_4
private theorem r56377 : Mixed 56377 56378 := rect_one (certify (K:=174) (blocks:=99) (s:=173) (t:=(-2434)) (by decide +kernel) s56377x0_1 p56377x0_4 (by decide +kernel))
private theorem g56377 : Mixed 56378 56383 := from_sparse (skip_interval (n:=5) (w:=0x2068100602) (by decide +kernel))
private theorem s56383x0_1 : Sum (candidate 56383) 1 174 199 := checked (by decide +kernel)
private theorem p56383x0_1 : Sum (page 56383) 0 32 16370 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56383x1_2 : Sum (page 56383) 32 32 (-13229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56383x0_2 : Sum (page 56383) 0 64 3141 := join (a:=0) (n:=32) (m:=32) (z:=16370) (w:=(-13229)) p56383x0_1 p56383x1_2
private theorem p56383x2_3 : Sum (page 56383) 64 32 (-16782) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56383x3_4 : Sum (page 56383) 96 3 11181 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56383x2_4 : Sum (page 56383) 64 35 (-5601) := join (a:=64) (n:=32) (m:=3) (z:=(-16782)) (w:=11181) p56383x2_3 p56383x3_4
private theorem p56383x0_4 : Sum (page 56383) 0 99 (-2460) := join (a:=0) (n:=64) (m:=35) (z:=3141) (w:=(-5601)) p56383x0_2 p56383x2_4
private theorem r56383 : Mixed 56383 56384 := rect_one (certify (K:=174) (blocks:=99) (s:=199) (t:=(-2460)) (by decide +kernel) s56383x0_1 p56383x0_4 (by decide +kernel))
private theorem g56383 : Mixed 56384 56393 := from_sparse (skip_interval (n:=9) (w:=0x8018082204388081240) (by decide +kernel))
private theorem s56393x0_1 : Sum (candidate 56393) 1 174 177 := checked (by decide +kernel)
private theorem p56393x0_1 : Sum (page 56393) 0 32 16380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56393x1_2 : Sum (page 56393) 32 32 (-13208) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56393x0_2 : Sum (page 56393) 0 64 3172 := join (a:=0) (n:=32) (m:=32) (z:=16380) (w:=(-13208)) p56393x0_1 p56393x1_2
private theorem p56393x2_3 : Sum (page 56393) 64 32 (-16781) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56393x3_4 : Sum (page 56393) 96 3 11171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56393x2_4 : Sum (page 56393) 64 35 (-5610) := join (a:=64) (n:=32) (m:=3) (z:=(-16781)) (w:=11171) p56393x2_3 p56393x3_4
private theorem p56393x0_4 : Sum (page 56393) 0 99 (-2438) := join (a:=0) (n:=64) (m:=35) (z:=3172) (w:=(-5610)) p56393x0_2 p56393x2_4
private theorem r56393 : Mixed 56393 56394 := rect_one (certify (K:=174) (blocks:=99) (s:=177) (t:=(-2438)) (by decide +kernel) s56393x0_1 p56393x0_4 (by decide +kernel))
private theorem g56393 : Mixed 56394 56401 := from_sparse (skip_interval (n:=7) (w:=0x406202018100a02) (by decide +kernel))
private theorem s56401x0_1 : Sum (candidate 56401) 1 174 130 := checked (by decide +kernel)
private theorem p56401x0_1 : Sum (page 56401) 0 32 16311 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56401x1_2 : Sum (page 56401) 32 32 (-13146) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56401x0_2 : Sum (page 56401) 0 64 3165 := join (a:=0) (n:=32) (m:=32) (z:=16311) (w:=(-13146)) p56401x0_1 p56401x1_2
private theorem p56401x2_3 : Sum (page 56401) 64 32 (-16727) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56401x3_4 : Sum (page 56401) 96 3 11171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56401x2_4 : Sum (page 56401) 64 35 (-5556) := join (a:=64) (n:=32) (m:=3) (z:=(-16727)) (w:=11171) p56401x2_3 p56401x3_4
private theorem p56401x0_4 : Sum (page 56401) 0 99 (-2391) := join (a:=0) (n:=64) (m:=35) (z:=3165) (w:=(-5556)) p56401x0_2 p56401x2_4
private theorem r56401 : Mixed 56401 56402 := rect_one (certify (K:=174) (blocks:=99) (s:=130) (t:=(-2391)) (by decide +kernel) s56401x0_1 p56401x0_4 (by decide +kernel))
private theorem g56401 : Mixed 56402 56417 := from_sparse (skip_interval (n:=15) (w:=0x800602038102602018201a02028103602) (by decide +kernel))
private theorem s56417x0_1 : Sum (candidate 56417) 1 174 145 := checked (by decide +kernel)
private theorem p56417x0_1 : Sum (page 56417) 0 32 16300 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56417x1_2 : Sum (page 56417) 32 32 (-13128) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56417x0_2 : Sum (page 56417) 0 64 3172 := join (a:=0) (n:=32) (m:=32) (z:=16300) (w:=(-13128)) p56417x0_1 p56417x1_2
private theorem p56417x2_3 : Sum (page 56417) 64 32 (-16741) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56417x3_4 : Sum (page 56417) 96 3 11163 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56417x2_4 : Sum (page 56417) 64 35 (-5578) := join (a:=64) (n:=32) (m:=3) (z:=(-16741)) (w:=11163) p56417x2_3 p56417x3_4
private theorem p56417x0_4 : Sum (page 56417) 0 99 (-2406) := join (a:=0) (n:=64) (m:=35) (z:=3172) (w:=(-5578)) p56417x0_2 p56417x2_4
private theorem r56417 : Mixed 56417 56418 := rect_one (certify (K:=174) (blocks:=99) (s:=145) (t:=(-2406)) (by decide +kernel) s56417x0_1 p56417x0_4 (by decide +kernel))
private theorem g56417 : Mixed 56418 56431 := from_sparse (skip_interval (n:=13) (w:=0x22481006020c8202202048101602) (by decide +kernel))
private theorem s56431x0_1 : Sum (candidate 56431) 1 174 129 := checked (by decide +kernel)
private theorem p56431x0_1 : Sum (page 56431) 0 32 16319 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56431x1_2 : Sum (page 56431) 32 32 (-13158) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56431x0_2 : Sum (page 56431) 0 64 3161 := join (a:=0) (n:=32) (m:=32) (z:=16319) (w:=(-13158)) p56431x0_1 p56431x1_2
private theorem p56431x2_3 : Sum (page 56431) 64 32 (-16721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56431x3_4 : Sum (page 56431) 96 3 11170 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56431x2_4 : Sum (page 56431) 64 35 (-5551) := join (a:=64) (n:=32) (m:=3) (z:=(-16721)) (w:=11170) p56431x2_3 p56431x3_4
private theorem p56431x0_4 : Sum (page 56431) 0 99 (-2390) := join (a:=0) (n:=64) (m:=35) (z:=3161) (w:=(-5551)) p56431x0_2 p56431x2_4
private theorem r56431 : Mixed 56431 56432 := rect_one (certify (K:=174) (blocks:=99) (s:=129) (t:=(-2390)) (by decide +kernel) s56431x0_1 p56431x0_4 (by decide +kernel))
private theorem g56431 : Mixed 56432 56437 := from_sparse (skip_interval (n:=5) (w:=0x4028080610) (by decide +kernel))
private theorem h0_1 : Mixed 55897 55898 := r55897
private theorem h1_2 : Mixed 55898 55901 := g55897
private theorem h2_3 : Mixed 55901 55902 := r55901
private theorem h1_3 : Mixed 55898 55902 := mixed_join (b:=55901) h1_2 h2_3
private theorem h0_3 : Mixed 55897 55902 := mixed_join (b:=55898) h0_1 h1_3
private theorem h3_4 : Mixed 55902 55903 := g55901
private theorem h4_5 : Mixed 55903 55904 := r55903
private theorem h5_6 : Mixed 55904 55921 := g55903
private theorem h4_6 : Mixed 55903 55921 := mixed_join (b:=55904) h4_5 h5_6
private theorem h3_6 : Mixed 55902 55921 := mixed_join (b:=55903) h3_4 h4_6
private theorem h0_6 : Mixed 55897 55921 := mixed_join (b:=55902) h0_3 h3_6
private theorem h6_7 : Mixed 55921 55922 := r55921
private theorem h7_8 : Mixed 55922 55927 := g55921
private theorem h8_9 : Mixed 55927 55928 := r55927
private theorem h7_9 : Mixed 55922 55928 := mixed_join (b:=55927) h7_8 h8_9
private theorem h6_9 : Mixed 55921 55928 := mixed_join (b:=55922) h6_7 h7_9
private theorem h9_10 : Mixed 55928 55931 := g55927
private theorem h10_11 : Mixed 55931 55932 := r55931
private theorem h11_12 : Mixed 55932 55933 := g55931
private theorem h10_12 : Mixed 55931 55933 := mixed_join (b:=55932) h10_11 h11_12
private theorem h9_12 : Mixed 55928 55933 := mixed_join (b:=55931) h9_10 h10_12
private theorem h6_12 : Mixed 55921 55933 := mixed_join (b:=55928) h6_9 h9_12
private theorem h0_12 : Mixed 55897 55933 := mixed_join (b:=55921) h0_6 h6_12
private theorem h12_13 : Mixed 55933 55934 := r55933
private theorem h13_14 : Mixed 55934 55949 := g55933
private theorem h14_15 : Mixed 55949 55950 := r55949
private theorem h13_15 : Mixed 55934 55950 := mixed_join (b:=55949) h13_14 h14_15
private theorem h12_15 : Mixed 55933 55950 := mixed_join (b:=55934) h12_13 h13_15
private theorem h15_16 : Mixed 55950 55967 := g55949
private theorem h16_17 : Mixed 55967 55968 := r55967
private theorem h17_18 : Mixed 55968 55987 := g55967
private theorem h16_18 : Mixed 55967 55987 := mixed_join (b:=55968) h16_17 h17_18
private theorem h15_18 : Mixed 55950 55987 := mixed_join (b:=55967) h15_16 h16_18
private theorem h12_18 : Mixed 55933 55987 := mixed_join (b:=55950) h12_15 h15_18
private theorem h18_19 : Mixed 55987 55988 := r55987
private theorem h19_20 : Mixed 55988 55997 := g55987
private theorem h20_21 : Mixed 55997 55998 := r55997
private theorem h19_21 : Mixed 55988 55998 := mixed_join (b:=55997) h19_20 h20_21
private theorem h18_21 : Mixed 55987 55998 := mixed_join (b:=55988) h18_19 h19_21
private theorem h21_22 : Mixed 55998 56003 := g55997
private theorem h22_23 : Mixed 56003 56004 := r56003
private theorem h23_24 : Mixed 56004 56009 := g56003
private theorem h22_24 : Mixed 56003 56009 := mixed_join (b:=56004) h22_23 h23_24
private theorem h21_24 : Mixed 55998 56009 := mixed_join (b:=56003) h21_22 h22_24
private theorem h18_24 : Mixed 55987 56009 := mixed_join (b:=55998) h18_21 h21_24
private theorem h12_24 : Mixed 55933 56009 := mixed_join (b:=55987) h12_18 h18_24
private theorem h0_24 : Mixed 55897 56009 := mixed_join (b:=55933) h0_12 h12_24
private theorem h24_25 : Mixed 56009 56010 := r56009
private theorem h25_26 : Mixed 56010 56039 := g56009
private theorem h26_27 : Mixed 56039 56040 := r56039
private theorem h25_27 : Mixed 56010 56040 := mixed_join (b:=56039) h25_26 h26_27
private theorem h24_27 : Mixed 56009 56040 := mixed_join (b:=56010) h24_25 h25_27
private theorem h27_28 : Mixed 56040 56041 := g56039
private theorem h28_29 : Mixed 56041 56042 := r56041
private theorem h29_30 : Mixed 56042 56053 := g56041
private theorem h28_30 : Mixed 56041 56053 := mixed_join (b:=56042) h28_29 h29_30
private theorem h27_30 : Mixed 56040 56053 := mixed_join (b:=56041) h27_28 h28_30
private theorem h24_30 : Mixed 56009 56053 := mixed_join (b:=56040) h24_27 h27_30
private theorem h30_31 : Mixed 56053 56054 := r56053
private theorem h31_32 : Mixed 56054 56081 := g56053
private theorem h32_33 : Mixed 56081 56082 := r56081
private theorem h31_33 : Mixed 56054 56082 := mixed_join (b:=56081) h31_32 h32_33
private theorem h30_33 : Mixed 56053 56082 := mixed_join (b:=56054) h30_31 h31_33
private theorem h33_34 : Mixed 56082 56087 := g56081
private theorem h34_35 : Mixed 56087 56088 := r56087
private theorem h35_36 : Mixed 56088 56093 := g56087
private theorem h34_36 : Mixed 56087 56093 := mixed_join (b:=56088) h34_35 h35_36
private theorem h33_36 : Mixed 56082 56093 := mixed_join (b:=56087) h33_34 h34_36
private theorem h30_36 : Mixed 56053 56093 := mixed_join (b:=56082) h30_33 h33_36
private theorem h24_36 : Mixed 56009 56093 := mixed_join (b:=56053) h24_30 h30_36
private theorem h36_37 : Mixed 56093 56094 := r56093
private theorem h37_38 : Mixed 56094 56099 := g56093
private theorem h38_39 : Mixed 56099 56100 := r56099
private theorem h37_39 : Mixed 56094 56100 := mixed_join (b:=56099) h37_38 h38_39
private theorem h36_39 : Mixed 56093 56100 := mixed_join (b:=56094) h36_37 h37_39
private theorem h39_40 : Mixed 56100 56101 := g56099
private theorem h40_41 : Mixed 56101 56102 := r56101
private theorem h41_42 : Mixed 56102 56113 := g56101
private theorem h40_42 : Mixed 56101 56113 := mixed_join (b:=56102) h40_41 h41_42
private theorem h39_42 : Mixed 56100 56113 := mixed_join (b:=56101) h39_40 h40_42
private theorem h36_42 : Mixed 56093 56113 := mixed_join (b:=56100) h36_39 h39_42
private theorem h42_43 : Mixed 56113 56114 := r56113
private theorem h43_44 : Mixed 56114 56123 := g56113
private theorem h44_45 : Mixed 56123 56124 := r56123
private theorem h43_45 : Mixed 56114 56124 := mixed_join (b:=56123) h43_44 h44_45
private theorem h42_45 : Mixed 56113 56124 := mixed_join (b:=56114) h42_43 h43_45
private theorem h45_46 : Mixed 56124 56131 := g56123
private theorem h46_47 : Mixed 56131 56132 := r56131
private theorem h47_48 : Mixed 56132 56149 := g56131
private theorem h46_48 : Mixed 56131 56149 := mixed_join (b:=56132) h46_47 h47_48
private theorem h45_48 : Mixed 56124 56149 := mixed_join (b:=56131) h45_46 h46_48
private theorem h42_48 : Mixed 56113 56149 := mixed_join (b:=56124) h42_45 h45_48
private theorem h36_48 : Mixed 56093 56149 := mixed_join (b:=56113) h36_42 h42_48
private theorem h24_48 : Mixed 56009 56149 := mixed_join (b:=56093) h24_36 h36_48
private theorem h0_48 : Mixed 55897 56149 := mixed_join (b:=56009) h0_24 h24_48
private theorem h48_49 : Mixed 56149 56150 := r56149
private theorem h49_50 : Mixed 56150 56167 := g56149
private theorem h50_51 : Mixed 56167 56168 := r56167
private theorem h49_51 : Mixed 56150 56168 := mixed_join (b:=56167) h49_50 h50_51
private theorem h48_51 : Mixed 56149 56168 := mixed_join (b:=56150) h48_49 h49_51
private theorem h51_52 : Mixed 56168 56171 := g56167
private theorem h52_53 : Mixed 56171 56172 := r56171
private theorem h53_54 : Mixed 56172 56179 := g56171
private theorem h52_54 : Mixed 56171 56179 := mixed_join (b:=56172) h52_53 h53_54
private theorem h51_54 : Mixed 56168 56179 := mixed_join (b:=56171) h51_52 h52_54
private theorem h48_54 : Mixed 56149 56179 := mixed_join (b:=56168) h48_51 h51_54
private theorem h54_55 : Mixed 56179 56180 := r56179
private theorem h55_56 : Mixed 56180 56197 := g56179
private theorem h56_57 : Mixed 56197 56198 := r56197
private theorem h55_57 : Mixed 56180 56198 := mixed_join (b:=56197) h55_56 h56_57
private theorem h54_57 : Mixed 56179 56198 := mixed_join (b:=56180) h54_55 h55_57
private theorem h57_58 : Mixed 56198 56207 := g56197
private theorem h58_59 : Mixed 56207 56208 := r56207
private theorem h59_60 : Mixed 56208 56209 := g56207
private theorem h58_60 : Mixed 56207 56209 := mixed_join (b:=56208) h58_59 h59_60
private theorem h57_60 : Mixed 56198 56209 := mixed_join (b:=56207) h57_58 h58_60
private theorem h54_60 : Mixed 56179 56209 := mixed_join (b:=56198) h54_57 h57_60
private theorem h48_60 : Mixed 56149 56209 := mixed_join (b:=56179) h48_54 h54_60
private theorem h60_61 : Mixed 56209 56210 := r56209
private theorem h61_62 : Mixed 56210 56237 := g56209
private theorem h62_63 : Mixed 56237 56238 := r56237
private theorem h61_63 : Mixed 56210 56238 := mixed_join (b:=56237) h61_62 h62_63
private theorem h60_63 : Mixed 56209 56238 := mixed_join (b:=56210) h60_61 h61_63
private theorem h63_64 : Mixed 56238 56239 := g56237
private theorem h64_65 : Mixed 56239 56240 := r56239
private theorem h65_66 : Mixed 56240 56249 := g56239
private theorem h64_66 : Mixed 56239 56249 := mixed_join (b:=56240) h64_65 h65_66
private theorem h63_66 : Mixed 56238 56249 := mixed_join (b:=56239) h63_64 h64_66
private theorem h60_66 : Mixed 56209 56249 := mixed_join (b:=56238) h60_63 h63_66
private theorem h66_67 : Mixed 56249 56250 := r56249
private theorem h67_68 : Mixed 56250 56263 := g56249
private theorem h68_69 : Mixed 56263 56264 := r56263
private theorem h67_69 : Mixed 56250 56264 := mixed_join (b:=56263) h67_68 h68_69
private theorem h66_69 : Mixed 56249 56264 := mixed_join (b:=56250) h66_67 h67_69
private theorem h69_70 : Mixed 56264 56267 := g56263
private theorem h70_71 : Mixed 56267 56268 := r56267
private theorem h71_72 : Mixed 56268 56269 := g56267
private theorem h70_72 : Mixed 56267 56269 := mixed_join (b:=56268) h70_71 h71_72
private theorem h69_72 : Mixed 56264 56269 := mixed_join (b:=56267) h69_70 h70_72
private theorem h66_72 : Mixed 56249 56269 := mixed_join (b:=56264) h66_69 h69_72
private theorem h60_72 : Mixed 56209 56269 := mixed_join (b:=56249) h60_66 h66_72
private theorem h48_72 : Mixed 56149 56269 := mixed_join (b:=56209) h48_60 h60_72
private theorem h72_73 : Mixed 56269 56270 := r56269
private theorem h73_74 : Mixed 56270 56299 := g56269
private theorem h74_75 : Mixed 56299 56300 := r56299
private theorem h73_75 : Mixed 56270 56300 := mixed_join (b:=56299) h73_74 h74_75
private theorem h72_75 : Mixed 56269 56300 := mixed_join (b:=56270) h72_73 h73_75
private theorem h75_76 : Mixed 56300 56311 := g56299
private theorem h76_77 : Mixed 56311 56312 := r56311
private theorem h77_78 : Mixed 56312 56333 := g56311
private theorem h76_78 : Mixed 56311 56333 := mixed_join (b:=56312) h76_77 h77_78
private theorem h75_78 : Mixed 56300 56333 := mixed_join (b:=56311) h75_76 h76_78
private theorem h72_78 : Mixed 56269 56333 := mixed_join (b:=56300) h72_75 h75_78
private theorem h78_79 : Mixed 56333 56334 := r56333
private theorem h79_80 : Mixed 56334 56359 := g56333
private theorem h80_81 : Mixed 56359 56360 := r56359
private theorem h79_81 : Mixed 56334 56360 := mixed_join (b:=56359) h79_80 h80_81
private theorem h78_81 : Mixed 56333 56360 := mixed_join (b:=56334) h78_79 h79_81
private theorem h81_82 : Mixed 56360 56369 := g56359
private theorem h82_83 : Mixed 56369 56370 := r56369
private theorem h83_84 : Mixed 56370 56377 := g56369
private theorem h82_84 : Mixed 56369 56377 := mixed_join (b:=56370) h82_83 h83_84
private theorem h81_84 : Mixed 56360 56377 := mixed_join (b:=56369) h81_82 h82_84
private theorem h78_84 : Mixed 56333 56377 := mixed_join (b:=56360) h78_81 h81_84
private theorem h72_84 : Mixed 56269 56377 := mixed_join (b:=56333) h72_78 h78_84
private theorem h84_85 : Mixed 56377 56378 := r56377
private theorem h85_86 : Mixed 56378 56383 := g56377
private theorem h86_87 : Mixed 56383 56384 := r56383
private theorem h85_87 : Mixed 56378 56384 := mixed_join (b:=56383) h85_86 h86_87
private theorem h84_87 : Mixed 56377 56384 := mixed_join (b:=56378) h84_85 h85_87
private theorem h87_88 : Mixed 56384 56393 := g56383
private theorem h88_89 : Mixed 56393 56394 := r56393
private theorem h89_90 : Mixed 56394 56401 := g56393
private theorem h88_90 : Mixed 56393 56401 := mixed_join (b:=56394) h88_89 h89_90
private theorem h87_90 : Mixed 56384 56401 := mixed_join (b:=56393) h87_88 h88_90
private theorem h84_90 : Mixed 56377 56401 := mixed_join (b:=56384) h84_87 h87_90
private theorem h90_91 : Mixed 56401 56402 := r56401
private theorem h91_92 : Mixed 56402 56417 := g56401
private theorem h92_93 : Mixed 56417 56418 := r56417
private theorem h91_93 : Mixed 56402 56418 := mixed_join (b:=56417) h91_92 h92_93
private theorem h90_93 : Mixed 56401 56418 := mixed_join (b:=56402) h90_91 h91_93
private theorem h93_94 : Mixed 56418 56431 := g56417
private theorem h94_95 : Mixed 56431 56432 := r56431
private theorem h95_96 : Mixed 56432 56437 := g56431
private theorem h94_96 : Mixed 56431 56437 := mixed_join (b:=56432) h94_95 h95_96
private theorem h93_96 : Mixed 56418 56437 := mixed_join (b:=56431) h93_94 h94_96
private theorem h90_96 : Mixed 56401 56437 := mixed_join (b:=56418) h90_93 h93_96
private theorem h84_96 : Mixed 56377 56437 := mixed_join (b:=56401) h84_90 h90_96
private theorem h72_96 : Mixed 56269 56437 := mixed_join (b:=56377) h72_84 h84_96
private theorem h48_96 : Mixed 56149 56437 := mixed_join (b:=56269) h48_72 h72_96
private theorem h0_96 : Mixed 55897 56437 := mixed_join (b:=56149) h0_48 h48_96
public theorem rows : Mixed 55897 56437 := h0_96
end ButheNumeric.Rect.RectGroup120
