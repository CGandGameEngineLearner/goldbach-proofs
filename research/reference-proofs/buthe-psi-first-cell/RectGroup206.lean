module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup206
private theorem s102107x0_1 : Sum (candidate 102107) 1 129 (-410) := checked (by decide +kernel)
private theorem p102107x0_1 : Sum (page 102107) 0 32 9024 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102107x1_2 : Sum (page 102107) 32 32 (-7260) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102107x2_3 : Sum (page 102107) 64 10 (-1095) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102107x1_3 : Sum (page 102107) 32 42 (-8355) := join (a:=32) (n:=32) (m:=10) (z:=(-7260)) (w:=(-1095)) p102107x1_2 p102107x2_3
private theorem p102107x0_3 : Sum (page 102107) 0 74 669 := join (a:=0) (n:=32) (m:=42) (z:=9024) (w:=(-8355)) p102107x0_1 p102107x1_3
private theorem r102107 : Mixed 102107 102108 := rect_one (certify (K:=129) (blocks:=74) (s:=(-410)) (t:=669) (by decide +kernel) s102107x0_1 p102107x0_3 (by decide +kernel))
private theorem g102107 : Mixed 102108 102121 := from_sparse (skip_interval (n:=13) (w:=0x8088080604028081620018080e04) (by decide +kernel))
private theorem s102121x0_1 : Sum (candidate 102121) 1 129 (-409) := checked (by decide +kernel)
private theorem p102121x0_1 : Sum (page 102121) 0 32 8997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102121x1_2 : Sum (page 102121) 32 32 (-7232) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102121x2_3 : Sum (page 102121) 64 10 (-1097) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102121x1_3 : Sum (page 102121) 32 42 (-8329) := join (a:=32) (n:=32) (m:=10) (z:=(-7232)) (w:=(-1097)) p102121x1_2 p102121x2_3
private theorem p102121x0_3 : Sum (page 102121) 0 74 668 := join (a:=0) (n:=32) (m:=42) (z:=8997) (w:=(-8329)) p102121x0_1 p102121x1_3
private theorem r102121 : Mixed 102121 102122 := rect_one (certify (K:=129) (blocks:=74) (s:=(-409)) (t:=668) (by decide +kernel) s102121x0_1 p102121x0_3 (by decide +kernel))
private theorem g102121 : Mixed 102122 102139 := from_sparse (skip_interval (n:=17) (w:=0x20382006023681052020184092023e8101202) (by decide +kernel))
private theorem s102139x0_1 : Sum (candidate 102139) 1 129 (-419) := checked (by decide +kernel)
private theorem p102139x0_1 : Sum (page 102139) 0 32 9026 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102139x1_2 : Sum (page 102139) 32 32 (-7266) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102139x2_3 : Sum (page 102139) 64 10 (-1082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102139x1_3 : Sum (page 102139) 32 42 (-8348) := join (a:=32) (n:=32) (m:=10) (z:=(-7266)) (w:=(-1082)) p102139x1_2 p102139x2_3
private theorem p102139x0_3 : Sum (page 102139) 0 74 678 := join (a:=0) (n:=32) (m:=42) (z:=9026) (w:=(-8348)) p102139x0_1 p102139x1_3
private theorem r102139 : Mixed 102139 102140 := rect_one (certify (K:=129) (blocks:=74) (s:=(-419)) (t:=678) (by decide +kernel) s102139x0_1 p102139x0_3 (by decide +kernel))
private theorem g102139 : Mixed 102140 102149 := from_sparse (skip_interval (n:=9) (w:=0x4018080b000b808a204) (by decide +kernel))
private theorem s102149x0_1 : Sum (candidate 102149) 1 129 (-418) := checked (by decide +kernel)
private theorem p102149x0_1 : Sum (page 102149) 0 32 9012 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102149x1_2 : Sum (page 102149) 32 32 (-7250) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102149x2_3 : Sum (page 102149) 64 10 (-1085) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102149x1_3 : Sum (page 102149) 32 42 (-8335) := join (a:=32) (n:=32) (m:=10) (z:=(-7250)) (w:=(-1085)) p102149x1_2 p102149x2_3
private theorem p102149x0_3 : Sum (page 102149) 0 74 677 := join (a:=0) (n:=32) (m:=42) (z:=9012) (w:=(-8335)) p102149x0_1 p102149x1_3
private theorem r102149 : Mixed 102149 102150 := rect_one (certify (K:=129) (blocks:=74) (s:=(-418)) (t:=677) (by decide +kernel) s102149x0_1 p102149x0_3 (by decide +kernel))
private theorem g102149 : Mixed 102150 102161 := from_sparse (skip_interval (n:=11) (w:=0x401202058100a02018200e02) (by decide +kernel))
private theorem s102161x0_1 : Sum (candidate 102161) 1 129 (-419) := checked (by decide +kernel)
private theorem p102161x0_1 : Sum (page 102161) 0 32 9018 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102161x1_2 : Sum (page 102161) 32 32 (-7253) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102161x2_3 : Sum (page 102161) 64 10 (-1087) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102161x1_3 : Sum (page 102161) 32 42 (-8340) := join (a:=32) (n:=32) (m:=10) (z:=(-7253)) (w:=(-1087)) p102161x1_2 p102161x2_3
private theorem p102161x0_3 : Sum (page 102161) 0 74 678 := join (a:=0) (n:=32) (m:=42) (z:=9018) (w:=(-8340)) p102161x0_1 p102161x1_3
private theorem r102161 : Mixed 102161 102162 := rect_one (certify (K:=129) (blocks:=74) (s:=(-419)) (t:=678) (by decide +kernel) s102161x0_1 p102161x0_3 (by decide +kernel))
private theorem g102161 : Mixed 102162 102181 := from_sparse (skip_interval (n:=19) (w:=0x100e02048803202298100602238201a02018123602) (by decide +kernel))
private theorem s102181x0_1 : Sum (candidate 102181) 1 129 (-384) := checked (by decide +kernel)
private theorem p102181x0_1 : Sum (page 102181) 0 32 8978 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102181x1_2 : Sum (page 102181) 32 32 (-7247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102181x2_3 : Sum (page 102181) 64 10 (-1088) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102181x1_3 : Sum (page 102181) 32 42 (-8335) := join (a:=32) (n:=32) (m:=10) (z:=(-7247)) (w:=(-1088)) p102181x1_2 p102181x2_3
private theorem p102181x0_3 : Sum (page 102181) 0 74 643 := join (a:=0) (n:=32) (m:=42) (z:=8978) (w:=(-8335)) p102181x0_1 p102181x1_3
private theorem r102181 : Mixed 102181 102182 := rect_one (certify (K:=129) (blocks:=74) (s:=(-384)) (t:=643) (by decide +kernel) s102181x0_1 p102181x0_3 (by decide +kernel))
private theorem g102181 : Mixed 102182 102191 := from_sparse (skip_interval (n:=9) (w:=0x2018102202028200602) (by decide +kernel))
private theorem s102191x0_1 : Sum (candidate 102191) 1 129 (-412) := checked (by decide +kernel)
private theorem p102191x0_1 : Sum (page 102191) 0 32 9014 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102191x1_2 : Sum (page 102191) 32 32 (-7250) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102191x2_3 : Sum (page 102191) 64 10 (-1093) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102191x1_3 : Sum (page 102191) 32 42 (-8343) := join (a:=32) (n:=32) (m:=10) (z:=(-7250)) (w:=(-1093)) p102191x1_2 p102191x2_3
private theorem p102191x0_3 : Sum (page 102191) 0 74 671 := join (a:=0) (n:=32) (m:=42) (z:=9014) (w:=(-8343)) p102191x0_1 p102191x1_3
private theorem r102191 : Mixed 102191 102192 := rect_one (certify (K:=129) (blocks:=74) (s:=(-412)) (t:=671) (by decide +kernel) s102191x0_1 p102191x0_3 (by decide +kernel))
private theorem g102191 : Mixed 102192 102197 := from_sparse (skip_interval (n:=5) (w:=0x40d8080e10) (by decide +kernel))
private theorem s102197x0_1 : Sum (candidate 102197) 1 129 (-406) := checked (by decide +kernel)
private theorem p102197x0_1 : Sum (page 102197) 0 32 9012 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102197x1_2 : Sum (page 102197) 32 32 (-7265) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102197x2_3 : Sum (page 102197) 64 10 (-1082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102197x1_3 : Sum (page 102197) 32 42 (-8347) := join (a:=32) (n:=32) (m:=10) (z:=(-7265)) (w:=(-1082)) p102197x1_2 p102197x2_3
private theorem p102197x0_3 : Sum (page 102197) 0 74 665 := join (a:=0) (n:=32) (m:=42) (z:=9012) (w:=(-8347)) p102197x0_1 p102197x1_3
private theorem r102197 : Mixed 102197 102198 := rect_one (certify (K:=129) (blocks:=74) (s:=(-406)) (t:=665) (by decide +kernel) s102197x0_1 p102197x0_3 (by decide +kernel))
private theorem g102197 : Mixed 102198 102199 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s102199x0_1 : Sum (candidate 102199) 1 129 (-407) := checked (by decide +kernel)
private theorem p102199x0_1 : Sum (page 102199) 0 32 9023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102199x1_2 : Sum (page 102199) 32 32 (-7274) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102199x2_3 : Sum (page 102199) 64 10 (-1083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102199x1_3 : Sum (page 102199) 32 42 (-8357) := join (a:=32) (n:=32) (m:=10) (z:=(-7274)) (w:=(-1083)) p102199x1_2 p102199x2_3
private theorem p102199x0_3 : Sum (page 102199) 0 74 666 := join (a:=0) (n:=32) (m:=42) (z:=9023) (w:=(-8357)) p102199x0_1 p102199x1_3
private theorem r102199 : Mixed 102199 102200 := rect_one (certify (K:=129) (blocks:=74) (s:=(-407)) (t:=666) (by decide +kernel) s102199x0_1 p102199x0_3 (by decide +kernel))
private theorem g102199 : Mixed 102200 102203 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s102203x0_1 : Sum (candidate 102203) 1 129 (-403) := checked (by decide +kernel)
private theorem p102203x0_1 : Sum (page 102203) 0 32 9001 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102203x1_2 : Sum (page 102203) 32 32 (-7255) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102203x2_3 : Sum (page 102203) 64 10 (-1084) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102203x1_3 : Sum (page 102203) 32 42 (-8339) := join (a:=32) (n:=32) (m:=10) (z:=(-7255)) (w:=(-1084)) p102203x1_2 p102203x2_3
private theorem p102203x0_3 : Sum (page 102203) 0 74 662 := join (a:=0) (n:=32) (m:=42) (z:=9001) (w:=(-8339)) p102203x0_1 p102203x1_3
private theorem r102203 : Mixed 102203 102204 := rect_one (certify (K:=129) (blocks:=74) (s:=(-403)) (t:=662) (by decide +kernel) s102203x0_1 p102203x0_3 (by decide +kernel))
private theorem g102203 : Mixed 102204 102217 := from_sparse (skip_interval (n:=13) (w:=0x8028081204158096640018080a04) (by decide +kernel))
private theorem s102217x0_1 : Sum (candidate 102217) 1 129 (-425) := checked (by decide +kernel)
private theorem p102217x0_1 : Sum (page 102217) 0 32 9018 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102217x1_2 : Sum (page 102217) 32 32 (-7260) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102217x2_3 : Sum (page 102217) 64 10 (-1074) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102217x1_3 : Sum (page 102217) 32 42 (-8334) := join (a:=32) (n:=32) (m:=10) (z:=(-7260)) (w:=(-1074)) p102217x1_2 p102217x2_3
private theorem p102217x0_3 : Sum (page 102217) 0 74 684 := join (a:=0) (n:=32) (m:=42) (z:=9018) (w:=(-8334)) p102217x0_1 p102217x1_3
private theorem r102217 : Mixed 102217 102218 := rect_one (certify (K:=129) (blocks:=74) (s:=(-425)) (t:=684) (by decide +kernel) s102217x0_1 p102217x0_3 (by decide +kernel))
private theorem g102217 : Mixed 102218 102229 := from_sparse (skip_interval (n:=11) (w:=0x112e02018401602038100602) (by decide +kernel))
private theorem s102229x0_1 : Sum (candidate 102229) 1 129 (-423) := checked (by decide +kernel)
private theorem p102229x0_1 : Sum (page 102229) 0 32 9015 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102229x1_2 : Sum (page 102229) 32 32 (-7248) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102229x2_3 : Sum (page 102229) 64 10 (-1085) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102229x1_3 : Sum (page 102229) 32 42 (-8333) := join (a:=32) (n:=32) (m:=10) (z:=(-7248)) (w:=(-1085)) p102229x1_2 p102229x2_3
private theorem p102229x0_3 : Sum (page 102229) 0 74 682 := join (a:=0) (n:=32) (m:=42) (z:=9015) (w:=(-8333)) p102229x0_1 p102229x1_3
private theorem r102229 : Mixed 102229 102230 := rect_one (certify (K:=129) (blocks:=74) (s:=(-423)) (t:=682) (by decide +kernel) s102229x0_1 p102229x0_3 (by decide +kernel))
private theorem g102229 : Mixed 102230 102233 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s102233x0_1 : Sum (candidate 102233) 1 129 (-427) := checked (by decide +kernel)
private theorem p102233x0_1 : Sum (page 102233) 0 32 9009 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102233x1_2 : Sum (page 102233) 32 32 (-7241) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102233x2_3 : Sum (page 102233) 64 10 (-1082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102233x1_3 : Sum (page 102233) 32 42 (-8323) := join (a:=32) (n:=32) (m:=10) (z:=(-7241)) (w:=(-1082)) p102233x1_2 p102233x2_3
private theorem p102233x0_3 : Sum (page 102233) 0 74 686 := join (a:=0) (n:=32) (m:=42) (z:=9009) (w:=(-8323)) p102233x0_1 p102233x1_3
private theorem r102233 : Mixed 102233 102234 := rect_one (certify (K:=129) (blocks:=74) (s:=(-427)) (t:=686) (by decide +kernel) s102233x0_1 p102233x0_3 (by decide +kernel))
private theorem g102233 : Mixed 102234 102241 := from_sparse (skip_interval (n:=7) (w:=0x802602018100a02) (by decide +kernel))
private theorem s102241x0_1 : Sum (candidate 102241) 1 129 (-425) := checked (by decide +kernel)
private theorem p102241x0_1 : Sum (page 102241) 0 32 8992 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102241x1_2 : Sum (page 102241) 32 32 (-7241) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102241x2_3 : Sum (page 102241) 64 10 (-1067) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102241x1_3 : Sum (page 102241) 32 42 (-8308) := join (a:=32) (n:=32) (m:=10) (z:=(-7241)) (w:=(-1067)) p102241x1_2 p102241x2_3
private theorem p102241x0_3 : Sum (page 102241) 0 74 684 := join (a:=0) (n:=32) (m:=42) (z:=8992) (w:=(-8308)) p102241x0_1 p102241x1_3
private theorem r102241 : Mixed 102241 102242 := rect_one (certify (K:=129) (blocks:=74) (s:=(-425)) (t:=684) (by decide +kernel) s102241x0_1 p102241x0_3 (by decide +kernel))
private theorem g102241 : Mixed 102242 102251 := from_sparse (skip_interval (n:=9) (w:=0x20d8207602028100602) (by decide +kernel))
private theorem s102251x0_1 : Sum (candidate 102251) 1 129 (-393) := checked (by decide +kernel)
private theorem p102251x0_1 : Sum (page 102251) 0 32 8980 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102251x1_2 : Sum (page 102251) 32 32 (-7246) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102251x2_3 : Sum (page 102251) 64 10 (-1082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102251x1_3 : Sum (page 102251) 32 42 (-8328) := join (a:=32) (n:=32) (m:=10) (z:=(-7246)) (w:=(-1082)) p102251x1_2 p102251x2_3
private theorem p102251x0_3 : Sum (page 102251) 0 74 652 := join (a:=0) (n:=32) (m:=42) (z:=8980) (w:=(-8328)) p102251x0_1 p102251x1_3
private theorem r102251 : Mixed 102251 102252 := rect_one (certify (K:=129) (blocks:=74) (s:=(-393)) (t:=652) (by decide +kernel) s102251x0_1 p102251x0_3 (by decide +kernel))
private theorem g102251 : Mixed 102252 102253 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s102253x0_1 : Sum (candidate 102253) 1 129 (-400) := checked (by decide +kernel)
private theorem p102253x0_1 : Sum (page 102253) 0 32 8973 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102253x1_2 : Sum (page 102253) 32 32 (-7238) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102253x2_3 : Sum (page 102253) 64 10 (-1076) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102253x1_3 : Sum (page 102253) 32 42 (-8314) := join (a:=32) (n:=32) (m:=10) (z:=(-7238)) (w:=(-1076)) p102253x1_2 p102253x2_3
private theorem p102253x0_3 : Sum (page 102253) 0 74 659 := join (a:=0) (n:=32) (m:=42) (z:=8973) (w:=(-8314)) p102253x0_1 p102253x1_3
private theorem r102253 : Mixed 102253 102254 := rect_one (certify (K:=129) (blocks:=74) (s:=(-400)) (t:=659) (by decide +kernel) s102253x0_1 p102253x0_3 (by decide +kernel))
private theorem g102253 : Mixed 102254 102259 := from_sparse (skip_interval (n:=5) (w:=0x2928400602) (by decide +kernel))
private theorem s102259x0_1 : Sum (candidate 102259) 1 129 (-395) := checked (by decide +kernel)
private theorem p102259x0_1 : Sum (page 102259) 0 32 8967 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102259x1_2 : Sum (page 102259) 32 32 (-7236) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102259x2_3 : Sum (page 102259) 64 10 (-1077) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102259x1_3 : Sum (page 102259) 32 42 (-8313) := join (a:=32) (n:=32) (m:=10) (z:=(-7236)) (w:=(-1077)) p102259x1_2 p102259x2_3
private theorem p102259x0_3 : Sum (page 102259) 0 74 654 := join (a:=0) (n:=32) (m:=42) (z:=8967) (w:=(-8313)) p102259x0_1 p102259x1_3
private theorem r102259 : Mixed 102259 102260 := rect_one (certify (K:=129) (blocks:=74) (s:=(-395)) (t:=654) (by decide +kernel) s102259x0_1 p102259x0_3 (by decide +kernel))
private theorem g102259 : Mixed 102260 102293 := from_sparse (skip_interval (n:=33) (w:=0x40180816107480812040e8082e08018080e040c8080680068083e04048080a08188080604) (by decide +kernel))
private theorem s102293x0_1 : Sum (candidate 102293) 1 129 (-408) := checked (by decide +kernel)
private theorem p102293x0_1 : Sum (page 102293) 0 32 9013 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102293x1_2 : Sum (page 102293) 32 32 (-7300) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102293x2_3 : Sum (page 102293) 64 10 (-1046) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102293x1_3 : Sum (page 102293) 32 42 (-8346) := join (a:=32) (n:=32) (m:=10) (z:=(-7300)) (w:=(-1046)) p102293x1_2 p102293x2_3
private theorem p102293x0_3 : Sum (page 102293) 0 74 667 := join (a:=0) (n:=32) (m:=42) (z:=9013) (w:=(-8346)) p102293x0_1 p102293x1_3
private theorem r102293 : Mixed 102293 102294 := rect_one (certify (K:=129) (blocks:=74) (s:=(-408)) (t:=667) (by decide +kernel) s102293x0_1 p102293x0_3 (by decide +kernel))
private theorem g102293 : Mixed 102294 102299 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s102299x0_1 : Sum (candidate 102299) 1 129 (-417) := checked (by decide +kernel)
private theorem p102299x0_1 : Sum (page 102299) 0 32 9006 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102299x1_2 : Sum (page 102299) 32 32 (-7275) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102299x2_3 : Sum (page 102299) 64 10 (-1055) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102299x1_3 : Sum (page 102299) 32 42 (-8330) := join (a:=32) (n:=32) (m:=10) (z:=(-7275)) (w:=(-1055)) p102299x1_2 p102299x2_3
private theorem p102299x0_3 : Sum (page 102299) 0 74 676 := join (a:=0) (n:=32) (m:=42) (z:=9006) (w:=(-8330)) p102299x0_1 p102299x1_3
private theorem r102299 : Mixed 102299 102300 := rect_one (certify (K:=129) (blocks:=74) (s:=(-417)) (t:=676) (by decide +kernel) s102299x0_1 p102299x0_3 (by decide +kernel))
private theorem g102299 : Mixed 102300 102301 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s102301x0_1 : Sum (candidate 102301) 1 128 (-422) := checked (by decide +kernel)
private theorem p102301x0_1 : Sum (page 102301) 0 32 9010 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102301x1_2 : Sum (page 102301) 32 32 (-7285) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102301x2_3 : Sum (page 102301) 64 10 (-1046) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102301x1_3 : Sum (page 102301) 32 42 (-8331) := join (a:=32) (n:=32) (m:=10) (z:=(-7285)) (w:=(-1046)) p102301x1_2 p102301x2_3
private theorem p102301x0_3 : Sum (page 102301) 0 74 679 := join (a:=0) (n:=32) (m:=42) (z:=9010) (w:=(-8331)) p102301x0_1 p102301x1_3
private theorem r102301 : Mixed 102301 102302 := rect_one (certify (K:=128) (blocks:=74) (s:=(-422)) (t:=679) (by decide +kernel) s102301x0_1 p102301x0_3 (by decide +kernel))
private theorem g102301 : Mixed 102302 102317 := from_sparse (skip_interval (n:=15) (w:=0x100602328201602018120e0202881e602) (by decide +kernel))
private theorem s102317x0_1 : Sum (candidate 102317) 1 128 (-413) := checked (by decide +kernel)
private theorem p102317x0_1 : Sum (page 102317) 0 32 8984 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102317x1_2 : Sum (page 102317) 32 32 (-7273) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102317x2_3 : Sum (page 102317) 64 10 (-1041) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102317x1_3 : Sum (page 102317) 32 42 (-8314) := join (a:=32) (n:=32) (m:=10) (z:=(-7273)) (w:=(-1041)) p102317x1_2 p102317x2_3
private theorem p102317x0_3 : Sum (page 102317) 0 74 670 := join (a:=0) (n:=32) (m:=42) (z:=8984) (w:=(-8314)) p102317x0_1 p102317x1_3
private theorem r102317 : Mixed 102317 102318 := rect_one (certify (K:=128) (blocks:=74) (s:=(-413)) (t:=670) (by decide +kernel) s102317x0_1 p102317x0_3 (by decide +kernel))
private theorem g102317 : Mixed 102318 102329 := from_sparse (skip_interval (n:=11) (w:=0x2006020c8101a02048400e02) (by decide +kernel))
private theorem s102329x0_1 : Sum (candidate 102329) 1 128 (-414) := checked (by decide +kernel)
private theorem p102329x0_1 : Sum (page 102329) 0 32 8986 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102329x1_2 : Sum (page 102329) 32 32 (-7277) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102329x2_3 : Sum (page 102329) 64 10 (-1038) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102329x1_3 : Sum (page 102329) 32 42 (-8315) := join (a:=32) (n:=32) (m:=10) (z:=(-7277)) (w:=(-1038)) p102329x1_2 p102329x2_3
private theorem p102329x0_3 : Sum (page 102329) 0 74 671 := join (a:=0) (n:=32) (m:=42) (z:=8986) (w:=(-8315)) p102329x0_1 p102329x1_3
private theorem r102329 : Mixed 102329 102330 := rect_one (certify (K:=128) (blocks:=74) (s:=(-414)) (t:=671) (by decide +kernel) s102329x0_1 p102329x0_3 (by decide +kernel))
private theorem g102329 : Mixed 102330 102337 := from_sparse (skip_interval (n:=7) (w:=0x1000a02018103e02) (by decide +kernel))
private theorem s102337x0_1 : Sum (candidate 102337) 1 128 (-389) := checked (by decide +kernel)
private theorem p102337x0_1 : Sum (page 102337) 0 32 8989 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102337x1_2 : Sum (page 102337) 32 32 (-7318) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102337x2_3 : Sum (page 102337) 64 10 (-1025) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102337x1_3 : Sum (page 102337) 32 42 (-8343) := join (a:=32) (n:=32) (m:=10) (z:=(-7318)) (w:=(-1025)) p102337x1_2 p102337x2_3
private theorem p102337x0_3 : Sum (page 102337) 0 74 646 := join (a:=0) (n:=32) (m:=42) (z:=8989) (w:=(-8343)) p102337x0_1 p102337x1_3
private theorem r102337 : Mixed 102337 102338 := rect_one (certify (K:=128) (blocks:=74) (s:=(-389)) (t:=646) (by decide +kernel) s102337x0_1 p102337x0_3 (by decide +kernel))
private theorem g102337 : Mixed 102338 102359 := from_sparse (skip_interval (n:=21) (w:=0x20d8100a02098400602068100e02018206a020e8101202) (by decide +kernel))
private theorem s102359x0_1 : Sum (candidate 102359) 1 128 (-404) := checked (by decide +kernel)
private theorem p102359x0_1 : Sum (page 102359) 0 32 9007 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102359x1_2 : Sum (page 102359) 32 32 (-7323) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102359x2_3 : Sum (page 102359) 64 10 (-1023) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102359x1_3 : Sum (page 102359) 32 42 (-8346) := join (a:=32) (n:=32) (m:=10) (z:=(-7323)) (w:=(-1023)) p102359x1_2 p102359x2_3
private theorem p102359x0_3 : Sum (page 102359) 0 74 661 := join (a:=0) (n:=32) (m:=42) (z:=9007) (w:=(-8346)) p102359x0_1 p102359x1_3
private theorem r102359 : Mixed 102359 102360 := rect_one (certify (K:=128) (blocks:=74) (s:=(-404)) (t:=661) (by decide +kernel) s102359x0_1 p102359x0_3 (by decide +kernel))
private theorem g102359 : Mixed 102360 102367 := from_sparse (skip_interval (n:=7) (w:=0x80a04018086208) (by decide +kernel))
private theorem s102367x0_1 : Sum (candidate 102367) 1 128 (-397) := checked (by decide +kernel)
private theorem p102367x0_1 : Sum (page 102367) 0 32 9005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102367x1_2 : Sum (page 102367) 32 32 (-7312) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102367x2_3 : Sum (page 102367) 64 10 (-1039) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102367x1_3 : Sum (page 102367) 32 42 (-8351) := join (a:=32) (n:=32) (m:=10) (z:=(-7312)) (w:=(-1039)) p102367x1_2 p102367x2_3
private theorem p102367x0_3 : Sum (page 102367) 0 74 654 := join (a:=0) (n:=32) (m:=42) (z:=9005) (w:=(-8351)) p102367x0_1 p102367x1_3
private theorem r102367 : Mixed 102367 102368 := rect_one (certify (K:=128) (blocks:=74) (s:=(-397)) (t:=654) (by decide +kernel) s102367x0_1 p102367x0_3 (by decide +kernel))
private theorem g102367 : Mixed 102368 102397 := from_sparse (skip_interval (n:=29) (w:=0x4028081208088080e04018080a10158080604128081608048082e04538080620) (by decide +kernel))
private theorem s102397x0_1 : Sum (candidate 102397) 1 128 (-440) := checked (by decide +kernel)
private theorem p102397x0_1 : Sum (page 102397) 0 32 8937 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102397x1_2 : Sum (page 102397) 32 32 (-7215) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102397x2_3 : Sum (page 102397) 64 10 (-1025) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102397x1_3 : Sum (page 102397) 32 42 (-8240) := join (a:=32) (n:=32) (m:=10) (z:=(-7215)) (w:=(-1025)) p102397x1_2 p102397x2_3
private theorem p102397x0_3 : Sum (page 102397) 0 74 697 := join (a:=0) (n:=32) (m:=42) (z:=8937) (w:=(-8240)) p102397x0_1 p102397x1_3
private theorem r102397 : Mixed 102397 102398 := rect_one (certify (K:=128) (blocks:=74) (s:=(-440)) (t:=697) (by decide +kernel) s102397x0_1 p102397x0_3 (by decide +kernel))
private theorem g102397 : Mixed 102398 102407 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02068640602) (by decide +kernel))
private theorem s102407x0_1 : Sum (candidate 102407) 1 128 (-432) := checked (by decide +kernel)
private theorem p102407x0_1 : Sum (page 102407) 0 32 8936 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102407x1_2 : Sum (page 102407) 32 32 (-7230) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102407x2_3 : Sum (page 102407) 64 10 (-1017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102407x1_3 : Sum (page 102407) 32 42 (-8247) := join (a:=32) (n:=32) (m:=10) (z:=(-7230)) (w:=(-1017)) p102407x1_2 p102407x2_3
private theorem p102407x0_3 : Sum (page 102407) 0 74 689 := join (a:=0) (n:=32) (m:=42) (z:=8936) (w:=(-8247)) p102407x0_1 p102407x1_3
private theorem r102407 : Mixed 102407 102408 := rect_one (certify (K:=128) (blocks:=74) (s:=(-432)) (t:=689) (by decide +kernel) s102407x0_1 p102407x0_3 (by decide +kernel))
private theorem g102407 : Mixed 102408 102409 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s102409x0_1 : Sum (candidate 102409) 1 128 (-438) := checked (by decide +kernel)
private theorem p102409x0_1 : Sum (page 102409) 0 32 8934 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102409x1_2 : Sum (page 102409) 32 32 (-7219) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102409x2_3 : Sum (page 102409) 64 10 (-1020) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102409x1_3 : Sum (page 102409) 32 42 (-8239) := join (a:=32) (n:=32) (m:=10) (z:=(-7219)) (w:=(-1020)) p102409x1_2 p102409x2_3
private theorem p102409x0_3 : Sum (page 102409) 0 74 695 := join (a:=0) (n:=32) (m:=42) (z:=8934) (w:=(-8239)) p102409x0_1 p102409x1_3
private theorem r102409 : Mixed 102409 102410 := rect_one (certify (K:=128) (blocks:=74) (s:=(-438)) (t:=695) (by decide +kernel) s102409x0_1 p102409x0_3 (by decide +kernel))
private theorem g102409 : Mixed 102410 102433 := from_sparse (skip_interval (n:=23) (w:=0x800e02048101a020c8200602058102e02018400a02178103602) (by decide +kernel))
private theorem s102433x0_1 : Sum (candidate 102433) 1 128 (-458) := checked (by decide +kernel)
private theorem p102433x0_1 : Sum (page 102433) 0 32 8999 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102433x1_2 : Sum (page 102433) 32 32 (-7256) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102433x2_3 : Sum (page 102433) 64 10 (-1028) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102433x1_3 : Sum (page 102433) 32 42 (-8284) := join (a:=32) (n:=32) (m:=10) (z:=(-7256)) (w:=(-1028)) p102433x1_2 p102433x2_3
private theorem p102433x0_3 : Sum (page 102433) 0 74 715 := join (a:=0) (n:=32) (m:=42) (z:=8999) (w:=(-8284)) p102433x0_1 p102433x1_3
private theorem r102433 : Mixed 102433 102434 := rect_one (certify (K:=128) (blocks:=74) (s:=(-458)) (t:=715) (by decide +kernel) s102433x0_1 p102433x0_3 (by decide +kernel))
private theorem g102433 : Mixed 102434 102437 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s102437x0_1 : Sum (candidate 102437) 1 128 (-496) := checked (by decide +kernel)
private theorem p102437x0_1 : Sum (page 102437) 0 32 9012 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102437x1_2 : Sum (page 102437) 32 32 (-7238) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102437x2_3 : Sum (page 102437) 64 10 (-1021) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102437x1_3 : Sum (page 102437) 32 42 (-8259) := join (a:=32) (n:=32) (m:=10) (z:=(-7238)) (w:=(-1021)) p102437x1_2 p102437x2_3
private theorem p102437x0_3 : Sum (page 102437) 0 74 753 := join (a:=0) (n:=32) (m:=42) (z:=9012) (w:=(-8259)) p102437x0_1 p102437x1_3
private theorem r102437 : Mixed 102437 102438 := rect_one (certify (K:=128) (blocks:=74) (s:=(-496)) (t:=753) (by decide +kernel) s102437x0_1 p102437x0_3 (by decide +kernel))
private theorem g102437 : Mixed 102438 102451 := from_sparse (skip_interval (n:=13) (w:=0x21a840120202810160201820b202) (by decide +kernel))
private theorem s102451x0_1 : Sum (candidate 102451) 1 128 (-476) := checked (by decide +kernel)
private theorem p102451x0_1 : Sum (page 102451) 0 32 9002 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102451x1_2 : Sum (page 102451) 32 32 (-7237) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102451x2_3 : Sum (page 102451) 64 10 (-1032) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102451x1_3 : Sum (page 102451) 32 42 (-8269) := join (a:=32) (n:=32) (m:=10) (z:=(-7237)) (w:=(-1032)) p102451x1_2 p102451x2_3
private theorem p102451x0_3 : Sum (page 102451) 0 74 733 := join (a:=0) (n:=32) (m:=42) (z:=9002) (w:=(-8269)) p102451x0_1 p102451x1_3
private theorem r102451 : Mixed 102451 102452 := rect_one (certify (K:=128) (blocks:=74) (s:=(-476)) (t:=733) (by decide +kernel) s102451x0_1 p102451x0_3 (by decide +kernel))
private theorem g102451 : Mixed 102452 102461 := from_sparse (skip_interval (n:=9) (w:=0x4018083a08028080604) (by decide +kernel))
private theorem s102461x0_1 : Sum (candidate 102461) 1 128 (-491) := checked (by decide +kernel)
private theorem p102461x0_1 : Sum (page 102461) 0 32 9002 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102461x1_2 : Sum (page 102461) 32 32 (-7228) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102461x2_3 : Sum (page 102461) 64 10 (-1026) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102461x1_3 : Sum (page 102461) 32 42 (-8254) := join (a:=32) (n:=32) (m:=10) (z:=(-7228)) (w:=(-1026)) p102461x1_2 p102461x2_3
private theorem p102461x0_3 : Sum (page 102461) 0 74 748 := join (a:=0) (n:=32) (m:=42) (z:=9002) (w:=(-8254)) p102461x0_1 p102461x1_3
private theorem r102461 : Mixed 102461 102462 := rect_one (certify (K:=128) (blocks:=74) (s:=(-491)) (t:=748) (by decide +kernel) s102461x0_1 p102461x0_3 (by decide +kernel))
private theorem g102461 : Mixed 102462 102481 := from_sparse (skip_interval (n:=19) (w:=0x401a02018103202038200602158102602289009e02) (by decide +kernel))
private theorem s102481x0_1 : Sum (candidate 102481) 1 128 (-504) := checked (by decide +kernel)
private theorem p102481x0_1 : Sum (page 102481) 0 32 9000 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102481x1_2 : Sum (page 102481) 32 32 (-7215) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102481x2_3 : Sum (page 102481) 64 10 (-1024) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102481x1_3 : Sum (page 102481) 32 42 (-8239) := join (a:=32) (n:=32) (m:=10) (z:=(-7215)) (w:=(-1024)) p102481x1_2 p102481x2_3
private theorem p102481x0_3 : Sum (page 102481) 0 74 761 := join (a:=0) (n:=32) (m:=42) (z:=9000) (w:=(-8239)) p102481x0_1 p102481x1_3
private theorem r102481 : Mixed 102481 102482 := rect_one (certify (K:=128) (blocks:=74) (s:=(-504)) (t:=761) (by decide +kernel) s102481x0_1 p102481x0_3 (by decide +kernel))
private theorem g102481 : Mixed 102482 102497 := from_sparse (skip_interval (n:=15) (w:=0x80060208810e202018200e02028101202) (by decide +kernel))
private theorem s102497x0_1 : Sum (candidate 102497) 1 128 (-482) := checked (by decide +kernel)
private theorem p102497x0_1 : Sum (page 102497) 0 32 8979 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102497x1_2 : Sum (page 102497) 32 32 (-7225) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102497x2_3 : Sum (page 102497) 64 10 (-1015) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102497x1_3 : Sum (page 102497) 32 42 (-8240) := join (a:=32) (n:=32) (m:=10) (z:=(-7225)) (w:=(-1015)) p102497x1_2 p102497x2_3
private theorem p102497x0_3 : Sum (page 102497) 0 74 739 := join (a:=0) (n:=32) (m:=42) (z:=8979) (w:=(-8240)) p102497x0_1 p102497x1_3
private theorem r102497 : Mixed 102497 102498 := rect_one (certify (K:=128) (blocks:=74) (s:=(-482)) (t:=739) (by decide +kernel) s102497x0_1 p102497x0_3 (by decide +kernel))
private theorem g102497 : Mixed 102498 102499 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s102499x0_1 : Sum (candidate 102499) 1 128 (-489) := checked (by decide +kernel)
private theorem p102499x0_1 : Sum (page 102499) 0 32 8979 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102499x1_2 : Sum (page 102499) 32 32 (-7222) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102499x2_3 : Sum (page 102499) 64 10 (-1011) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102499x1_3 : Sum (page 102499) 32 42 (-8233) := join (a:=32) (n:=32) (m:=10) (z:=(-7222)) (w:=(-1011)) p102499x1_2 p102499x2_3
private theorem p102499x0_3 : Sum (page 102499) 0 74 746 := join (a:=0) (n:=32) (m:=42) (z:=8979) (w:=(-8233)) p102499x0_1 p102499x1_3
private theorem r102499 : Mixed 102499 102500 := rect_one (certify (K:=128) (blocks:=74) (s:=(-489)) (t:=746) (by decide +kernel) s102499x0_1 p102499x0_3 (by decide +kernel))
private theorem g102499 : Mixed 102500 102503 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s102503x0_1 : Sum (candidate 102503) 1 128 (-496) := checked (by decide +kernel)
private theorem p102503x0_1 : Sum (page 102503) 0 32 8974 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102503x1_2 : Sum (page 102503) 32 32 (-7209) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102503x2_3 : Sum (page 102503) 64 10 (-1012) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102503x1_3 : Sum (page 102503) 32 42 (-8221) := join (a:=32) (n:=32) (m:=10) (z:=(-7209)) (w:=(-1012)) p102503x1_2 p102503x2_3
private theorem p102503x0_3 : Sum (page 102503) 0 74 753 := join (a:=0) (n:=32) (m:=42) (z:=8974) (w:=(-8221)) p102503x0_1 p102503x1_3
private theorem r102503 : Mixed 102503 102504 := rect_one (certify (K:=128) (blocks:=74) (s:=(-496)) (t:=753) (by decide +kernel) s102503x0_1 p102503x0_3 (by decide +kernel))
private theorem g102503 : Mixed 102504 102523 := from_sparse (skip_interval (n:=19) (w:=0x93a080d8083e040280806100b8081604018080a08) (by decide +kernel))
private theorem s102523x0_1 : Sum (candidate 102523) 1 128 (-519) := checked (by decide +kernel)
private theorem p102523x0_1 : Sum (page 102523) 0 32 8957 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102523x1_2 : Sum (page 102523) 32 32 (-7156) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102523x2_3 : Sum (page 102523) 64 10 (-1025) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102523x1_3 : Sum (page 102523) 32 42 (-8181) := join (a:=32) (n:=32) (m:=10) (z:=(-7156)) (w:=(-1025)) p102523x1_2 p102523x2_3
private theorem p102523x0_3 : Sum (page 102523) 0 74 776 := join (a:=0) (n:=32) (m:=42) (z:=8957) (w:=(-8181)) p102523x0_1 p102523x1_3
private theorem r102523 : Mixed 102523 102524 := rect_one (certify (K:=128) (blocks:=74) (s:=(-519)) (t:=776) (by decide +kernel) s102523x0_1 p102523x0_3 (by decide +kernel))
private theorem g102523 : Mixed 102524 102533 := from_sparse (skip_interval (n:=9) (w:=0x4018080e80088080604) (by decide +kernel))
private theorem s102533x0_1 : Sum (candidate 102533) 1 128 (-501) := checked (by decide +kernel)
private theorem p102533x0_1 : Sum (page 102533) 0 32 8958 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102533x1_2 : Sum (page 102533) 32 32 (-7188) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102533x2_3 : Sum (page 102533) 64 10 (-1012) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102533x1_3 : Sum (page 102533) 32 42 (-8200) := join (a:=32) (n:=32) (m:=10) (z:=(-7188)) (w:=(-1012)) p102533x1_2 p102533x2_3
private theorem p102533x0_3 : Sum (page 102533) 0 74 758 := join (a:=0) (n:=32) (m:=42) (z:=8958) (w:=(-8200)) p102533x0_1 p102533x1_3
private theorem r102533 : Mixed 102533 102534 := rect_one (certify (K:=128) (blocks:=74) (s:=(-501)) (t:=758) (by decide +kernel) s102533x0_1 p102533x0_3 (by decide +kernel))
private theorem g102533 : Mixed 102534 102539 := from_sparse (skip_interval (n:=5) (w:=0x2048200a02) (by decide +kernel))
private theorem s102539x0_1 : Sum (candidate 102539) 1 128 (-492) := checked (by decide +kernel)
private theorem p102539x0_1 : Sum (page 102539) 0 32 8934 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102539x1_2 : Sum (page 102539) 32 32 (-7172) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102539x2_3 : Sum (page 102539) 64 10 (-1013) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102539x1_3 : Sum (page 102539) 32 42 (-8185) := join (a:=32) (n:=32) (m:=10) (z:=(-7172)) (w:=(-1013)) p102539x1_2 p102539x2_3
private theorem p102539x0_3 : Sum (page 102539) 0 74 749 := join (a:=0) (n:=32) (m:=42) (z:=8934) (w:=(-8185)) p102539x0_1 p102539x1_3
private theorem r102539 : Mixed 102539 102540 := rect_one (certify (K:=128) (blocks:=74) (s:=(-492)) (t:=749) (by decide +kernel) s102539x0_1 p102539x0_3 (by decide +kernel))
private theorem g102539 : Mixed 102540 102547 := from_sparse (skip_interval (n:=7) (w:=0x80a10018087a04) (by decide +kernel))
private theorem s102547x0_1 : Sum (candidate 102547) 1 128 (-465) := checked (by decide +kernel)
private theorem p102547x0_1 : Sum (page 102547) 0 32 8955 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102547x1_2 : Sum (page 102547) 32 32 (-7220) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102547x2_3 : Sum (page 102547) 64 10 (-1013) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102547x1_3 : Sum (page 102547) 32 42 (-8233) := join (a:=32) (n:=32) (m:=10) (z:=(-7220)) (w:=(-1013)) p102547x1_2 p102547x2_3
private theorem p102547x0_3 : Sum (page 102547) 0 74 722 := join (a:=0) (n:=32) (m:=42) (z:=8955) (w:=(-8233)) p102547x0_1 p102547x1_3
private theorem r102547 : Mixed 102547 102548 := rect_one (certify (K:=128) (blocks:=74) (s:=(-465)) (t:=722) (by decide +kernel) s102547x0_1 p102547x0_3 (by decide +kernel))
private theorem g102547 : Mixed 102548 102551 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s102551x0_1 : Sum (candidate 102551) 1 128 (-459) := checked (by decide +kernel)
private theorem p102551x0_1 : Sum (page 102551) 0 32 8944 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102551x1_2 : Sum (page 102551) 32 32 (-7221) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102551x2_3 : Sum (page 102551) 64 10 (-1007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102551x1_3 : Sum (page 102551) 32 42 (-8228) := join (a:=32) (n:=32) (m:=10) (z:=(-7221)) (w:=(-1007)) p102551x1_2 p102551x2_3
private theorem p102551x0_3 : Sum (page 102551) 0 74 716 := join (a:=0) (n:=32) (m:=42) (z:=8944) (w:=(-8228)) p102551x0_1 p102551x1_3
private theorem r102551 : Mixed 102551 102552 := rect_one (certify (K:=128) (blocks:=74) (s:=(-459)) (t:=716) (by decide +kernel) s102551x0_1 p102551x0_3 (by decide +kernel))
private theorem g102551 : Mixed 102552 102559 := from_sparse (skip_interval (n:=7) (w:=0xa5604048081608) (by decide +kernel))
private theorem s102559x0_1 : Sum (candidate 102559) 1 128 (-458) := checked (by decide +kernel)
private theorem p102559x0_1 : Sum (page 102559) 0 32 8983 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102559x1_2 : Sum (page 102559) 32 32 (-7250) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102559x2_3 : Sum (page 102559) 64 10 (-1018) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102559x1_3 : Sum (page 102559) 32 42 (-8268) := join (a:=32) (n:=32) (m:=10) (z:=(-7250)) (w:=(-1018)) p102559x1_2 p102559x2_3
private theorem p102559x0_3 : Sum (page 102559) 0 74 715 := join (a:=0) (n:=32) (m:=42) (z:=8983) (w:=(-8268)) p102559x0_1 p102559x1_3
private theorem r102559 : Mixed 102559 102560 := rect_one (certify (K:=128) (blocks:=74) (s:=(-458)) (t:=715) (by decide +kernel) s102559x0_1 p102559x0_3 (by decide +kernel))
private theorem g102559 : Mixed 102560 102563 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s102563x0_1 : Sum (candidate 102563) 1 128 (-475) := checked (by decide +kernel)
private theorem p102563x0_1 : Sum (page 102563) 0 32 8982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102563x1_2 : Sum (page 102563) 32 32 (-7243) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102563x2_3 : Sum (page 102563) 64 10 (-1007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102563x1_3 : Sum (page 102563) 32 42 (-8250) := join (a:=32) (n:=32) (m:=10) (z:=(-7243)) (w:=(-1007)) p102563x1_2 p102563x2_3
private theorem p102563x0_3 : Sum (page 102563) 0 74 732 := join (a:=0) (n:=32) (m:=42) (z:=8982) (w:=(-8250)) p102563x0_1 p102563x1_3
private theorem r102563 : Mixed 102563 102564 := rect_one (certify (K:=128) (blocks:=74) (s:=(-475)) (t:=732) (by decide +kernel) s102563x0_1 p102563x0_3 (by decide +kernel))
private theorem g102563 : Mixed 102564 102587 := from_sparse (skip_interval (n:=23) (w:=0x806085480826040180886100c808360403808da08018080a04) (by decide +kernel))
private theorem s102587x0_1 : Sum (candidate 102587) 1 128 (-461) := checked (by decide +kernel)
private theorem p102587x0_1 : Sum (page 102587) 0 32 8949 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102587x1_2 : Sum (page 102587) 32 32 (-7208) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102587x2_3 : Sum (page 102587) 64 10 (-1023) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102587x1_3 : Sum (page 102587) 32 42 (-8231) := join (a:=32) (n:=32) (m:=10) (z:=(-7208)) (w:=(-1023)) p102587x1_2 p102587x2_3
private theorem p102587x0_3 : Sum (page 102587) 0 74 718 := join (a:=0) (n:=32) (m:=42) (z:=8949) (w:=(-8231)) p102587x0_1 p102587x1_3
private theorem r102587 : Mixed 102587 102588 := rect_one (certify (K:=128) (blocks:=74) (s:=(-461)) (t:=718) (by decide +kernel) s102587x0_1 p102587x0_3 (by decide +kernel))
private theorem g102587 : Mixed 102588 102593 := from_sparse (skip_interval (n:=5) (w:=0x40048095a04) (by decide +kernel))
private theorem s102593x0_1 : Sum (candidate 102593) 1 128 (-471) := checked (by decide +kernel)
private theorem p102593x0_1 : Sum (page 102593) 0 32 8964 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102593x1_2 : Sum (page 102593) 32 32 (-7206) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102593x2_3 : Sum (page 102593) 64 10 (-1030) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102593x1_3 : Sum (page 102593) 32 42 (-8236) := join (a:=32) (n:=32) (m:=10) (z:=(-7206)) (w:=(-1030)) p102593x1_2 p102593x2_3
private theorem p102593x0_3 : Sum (page 102593) 0 74 728 := join (a:=0) (n:=32) (m:=42) (z:=8964) (w:=(-8236)) p102593x0_1 p102593x1_3
private theorem r102593 : Mixed 102593 102594 := rect_one (certify (K:=128) (blocks:=74) (s:=(-471)) (t:=728) (by decide +kernel) s102593x0_1 p102593x0_3 (by decide +kernel))
private theorem g102593 : Mixed 102594 102607 := from_sparse (skip_interval (n:=13) (w:=0x2028100602128200e02018100a02) (by decide +kernel))
private theorem s102607x0_1 : Sum (candidate 102607) 1 128 (-467) := checked (by decide +kernel)
private theorem p102607x0_1 : Sum (page 102607) 0 32 8951 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102607x1_2 : Sum (page 102607) 32 32 (-7193) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102607x2_3 : Sum (page 102607) 64 10 (-1034) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102607x1_3 : Sum (page 102607) 32 42 (-8227) := join (a:=32) (n:=32) (m:=10) (z:=(-7193)) (w:=(-1034)) p102607x1_2 p102607x2_3
private theorem p102607x0_3 : Sum (page 102607) 0 74 724 := join (a:=0) (n:=32) (m:=42) (z:=8951) (w:=(-8227)) p102607x0_1 p102607x1_3
private theorem r102607 : Mixed 102607 102608 := rect_one (certify (K:=128) (blocks:=74) (s:=(-467)) (t:=724) (by decide +kernel) s102607x0_1 p102607x0_3 (by decide +kernel))
private theorem g102607 : Mixed 102608 102611 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s102611x0_1 : Sum (candidate 102611) 1 128 (-472) := checked (by decide +kernel)
private theorem p102611x0_1 : Sum (page 102611) 0 32 8935 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102611x1_2 : Sum (page 102611) 32 32 (-7173) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102611x2_3 : Sum (page 102611) 64 10 (-1033) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102611x1_3 : Sum (page 102611) 32 42 (-8206) := join (a:=32) (n:=32) (m:=10) (z:=(-7173)) (w:=(-1033)) p102611x1_2 p102611x2_3
private theorem p102611x0_3 : Sum (page 102611) 0 74 729 := join (a:=0) (n:=32) (m:=42) (z:=8935) (w:=(-8206)) p102611x0_1 p102611x1_3
private theorem r102611 : Mixed 102611 102612 := rect_one (certify (K:=128) (blocks:=74) (s:=(-472)) (t:=729) (by decide +kernel) s102611x0_1 p102611x0_3 (by decide +kernel))
private theorem g102611 : Mixed 102612 102643 := from_sparse (skip_interval (n:=31) (w:=0x80e10018098a040280806080e808220428808fa2014808060405808b208018080e04) (by decide +kernel))
private theorem s102643x0_1 : Sum (candidate 102643) 1 128 (-433) := checked (by decide +kernel)
private theorem p102643x0_1 : Sum (page 102643) 0 32 8962 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102643x1_2 : Sum (page 102643) 32 32 (-7226) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102643x2_3 : Sum (page 102643) 64 10 (-1046) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p102643x1_3 : Sum (page 102643) 32 42 (-8272) := join (a:=32) (n:=32) (m:=10) (z:=(-7226)) (w:=(-1046)) p102643x1_2 p102643x2_3
private theorem p102643x0_3 : Sum (page 102643) 0 74 690 := join (a:=0) (n:=32) (m:=42) (z:=8962) (w:=(-8272)) p102643x0_1 p102643x1_3
private theorem r102643 : Mixed 102643 102644 := rect_one (certify (K:=128) (blocks:=74) (s:=(-433)) (t:=690) (by decide +kernel) s102643x0_1 p102643x0_3 (by decide +kernel))
private theorem g102643 : Mixed 102644 102647 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem h0_1 : Mixed 102107 102108 := r102107
private theorem h1_2 : Mixed 102108 102121 := g102107
private theorem h2_3 : Mixed 102121 102122 := r102121
private theorem h1_3 : Mixed 102108 102122 := mixed_join (b:=102121) h1_2 h2_3
private theorem h0_3 : Mixed 102107 102122 := mixed_join (b:=102108) h0_1 h1_3
private theorem h3_4 : Mixed 102122 102139 := g102121
private theorem h4_5 : Mixed 102139 102140 := r102139
private theorem h5_6 : Mixed 102140 102149 := g102139
private theorem h4_6 : Mixed 102139 102149 := mixed_join (b:=102140) h4_5 h5_6
private theorem h3_6 : Mixed 102122 102149 := mixed_join (b:=102139) h3_4 h4_6
private theorem h0_6 : Mixed 102107 102149 := mixed_join (b:=102122) h0_3 h3_6
private theorem h6_7 : Mixed 102149 102150 := r102149
private theorem h7_8 : Mixed 102150 102161 := g102149
private theorem h8_9 : Mixed 102161 102162 := r102161
private theorem h7_9 : Mixed 102150 102162 := mixed_join (b:=102161) h7_8 h8_9
private theorem h6_9 : Mixed 102149 102162 := mixed_join (b:=102150) h6_7 h7_9
private theorem h9_10 : Mixed 102162 102181 := g102161
private theorem h10_11 : Mixed 102181 102182 := r102181
private theorem h11_12 : Mixed 102182 102191 := g102181
private theorem h10_12 : Mixed 102181 102191 := mixed_join (b:=102182) h10_11 h11_12
private theorem h9_12 : Mixed 102162 102191 := mixed_join (b:=102181) h9_10 h10_12
private theorem h6_12 : Mixed 102149 102191 := mixed_join (b:=102162) h6_9 h9_12
private theorem h0_12 : Mixed 102107 102191 := mixed_join (b:=102149) h0_6 h6_12
private theorem h12_13 : Mixed 102191 102192 := r102191
private theorem h13_14 : Mixed 102192 102197 := g102191
private theorem h14_15 : Mixed 102197 102198 := r102197
private theorem h13_15 : Mixed 102192 102198 := mixed_join (b:=102197) h13_14 h14_15
private theorem h12_15 : Mixed 102191 102198 := mixed_join (b:=102192) h12_13 h13_15
private theorem h15_16 : Mixed 102198 102199 := g102197
private theorem h16_17 : Mixed 102199 102200 := r102199
private theorem h17_18 : Mixed 102200 102203 := g102199
private theorem h16_18 : Mixed 102199 102203 := mixed_join (b:=102200) h16_17 h17_18
private theorem h15_18 : Mixed 102198 102203 := mixed_join (b:=102199) h15_16 h16_18
private theorem h12_18 : Mixed 102191 102203 := mixed_join (b:=102198) h12_15 h15_18
private theorem h18_19 : Mixed 102203 102204 := r102203
private theorem h19_20 : Mixed 102204 102217 := g102203
private theorem h20_21 : Mixed 102217 102218 := r102217
private theorem h19_21 : Mixed 102204 102218 := mixed_join (b:=102217) h19_20 h20_21
private theorem h18_21 : Mixed 102203 102218 := mixed_join (b:=102204) h18_19 h19_21
private theorem h21_22 : Mixed 102218 102229 := g102217
private theorem h22_23 : Mixed 102229 102230 := r102229
private theorem h23_24 : Mixed 102230 102233 := g102229
private theorem h22_24 : Mixed 102229 102233 := mixed_join (b:=102230) h22_23 h23_24
private theorem h21_24 : Mixed 102218 102233 := mixed_join (b:=102229) h21_22 h22_24
private theorem h18_24 : Mixed 102203 102233 := mixed_join (b:=102218) h18_21 h21_24
private theorem h12_24 : Mixed 102191 102233 := mixed_join (b:=102203) h12_18 h18_24
private theorem h0_24 : Mixed 102107 102233 := mixed_join (b:=102191) h0_12 h12_24
private theorem h24_25 : Mixed 102233 102234 := r102233
private theorem h25_26 : Mixed 102234 102241 := g102233
private theorem h26_27 : Mixed 102241 102242 := r102241
private theorem h25_27 : Mixed 102234 102242 := mixed_join (b:=102241) h25_26 h26_27
private theorem h24_27 : Mixed 102233 102242 := mixed_join (b:=102234) h24_25 h25_27
private theorem h27_28 : Mixed 102242 102251 := g102241
private theorem h28_29 : Mixed 102251 102252 := r102251
private theorem h29_30 : Mixed 102252 102253 := g102251
private theorem h28_30 : Mixed 102251 102253 := mixed_join (b:=102252) h28_29 h29_30
private theorem h27_30 : Mixed 102242 102253 := mixed_join (b:=102251) h27_28 h28_30
private theorem h24_30 : Mixed 102233 102253 := mixed_join (b:=102242) h24_27 h27_30
private theorem h30_31 : Mixed 102253 102254 := r102253
private theorem h31_32 : Mixed 102254 102259 := g102253
private theorem h32_33 : Mixed 102259 102260 := r102259
private theorem h31_33 : Mixed 102254 102260 := mixed_join (b:=102259) h31_32 h32_33
private theorem h30_33 : Mixed 102253 102260 := mixed_join (b:=102254) h30_31 h31_33
private theorem h33_34 : Mixed 102260 102293 := g102259
private theorem h34_35 : Mixed 102293 102294 := r102293
private theorem h35_36 : Mixed 102294 102299 := g102293
private theorem h34_36 : Mixed 102293 102299 := mixed_join (b:=102294) h34_35 h35_36
private theorem h33_36 : Mixed 102260 102299 := mixed_join (b:=102293) h33_34 h34_36
private theorem h30_36 : Mixed 102253 102299 := mixed_join (b:=102260) h30_33 h33_36
private theorem h24_36 : Mixed 102233 102299 := mixed_join (b:=102253) h24_30 h30_36
private theorem h36_37 : Mixed 102299 102300 := r102299
private theorem h37_38 : Mixed 102300 102301 := g102299
private theorem h38_39 : Mixed 102301 102302 := r102301
private theorem h37_39 : Mixed 102300 102302 := mixed_join (b:=102301) h37_38 h38_39
private theorem h36_39 : Mixed 102299 102302 := mixed_join (b:=102300) h36_37 h37_39
private theorem h39_40 : Mixed 102302 102317 := g102301
private theorem h40_41 : Mixed 102317 102318 := r102317
private theorem h41_42 : Mixed 102318 102329 := g102317
private theorem h40_42 : Mixed 102317 102329 := mixed_join (b:=102318) h40_41 h41_42
private theorem h39_42 : Mixed 102302 102329 := mixed_join (b:=102317) h39_40 h40_42
private theorem h36_42 : Mixed 102299 102329 := mixed_join (b:=102302) h36_39 h39_42
private theorem h42_43 : Mixed 102329 102330 := r102329
private theorem h43_44 : Mixed 102330 102337 := g102329
private theorem h44_45 : Mixed 102337 102338 := r102337
private theorem h43_45 : Mixed 102330 102338 := mixed_join (b:=102337) h43_44 h44_45
private theorem h42_45 : Mixed 102329 102338 := mixed_join (b:=102330) h42_43 h43_45
private theorem h45_46 : Mixed 102338 102359 := g102337
private theorem h46_47 : Mixed 102359 102360 := r102359
private theorem h47_48 : Mixed 102360 102367 := g102359
private theorem h46_48 : Mixed 102359 102367 := mixed_join (b:=102360) h46_47 h47_48
private theorem h45_48 : Mixed 102338 102367 := mixed_join (b:=102359) h45_46 h46_48
private theorem h42_48 : Mixed 102329 102367 := mixed_join (b:=102338) h42_45 h45_48
private theorem h36_48 : Mixed 102299 102367 := mixed_join (b:=102329) h36_42 h42_48
private theorem h24_48 : Mixed 102233 102367 := mixed_join (b:=102299) h24_36 h36_48
private theorem h0_48 : Mixed 102107 102367 := mixed_join (b:=102233) h0_24 h24_48
private theorem h48_49 : Mixed 102367 102368 := r102367
private theorem h49_50 : Mixed 102368 102397 := g102367
private theorem h50_51 : Mixed 102397 102398 := r102397
private theorem h49_51 : Mixed 102368 102398 := mixed_join (b:=102397) h49_50 h50_51
private theorem h48_51 : Mixed 102367 102398 := mixed_join (b:=102368) h48_49 h49_51
private theorem h51_52 : Mixed 102398 102407 := g102397
private theorem h52_53 : Mixed 102407 102408 := r102407
private theorem h53_54 : Mixed 102408 102409 := g102407
private theorem h52_54 : Mixed 102407 102409 := mixed_join (b:=102408) h52_53 h53_54
private theorem h51_54 : Mixed 102398 102409 := mixed_join (b:=102407) h51_52 h52_54
private theorem h48_54 : Mixed 102367 102409 := mixed_join (b:=102398) h48_51 h51_54
private theorem h54_55 : Mixed 102409 102410 := r102409
private theorem h55_56 : Mixed 102410 102433 := g102409
private theorem h56_57 : Mixed 102433 102434 := r102433
private theorem h55_57 : Mixed 102410 102434 := mixed_join (b:=102433) h55_56 h56_57
private theorem h54_57 : Mixed 102409 102434 := mixed_join (b:=102410) h54_55 h55_57
private theorem h57_58 : Mixed 102434 102437 := g102433
private theorem h58_59 : Mixed 102437 102438 := r102437
private theorem h59_60 : Mixed 102438 102451 := g102437
private theorem h58_60 : Mixed 102437 102451 := mixed_join (b:=102438) h58_59 h59_60
private theorem h57_60 : Mixed 102434 102451 := mixed_join (b:=102437) h57_58 h58_60
private theorem h54_60 : Mixed 102409 102451 := mixed_join (b:=102434) h54_57 h57_60
private theorem h48_60 : Mixed 102367 102451 := mixed_join (b:=102409) h48_54 h54_60
private theorem h60_61 : Mixed 102451 102452 := r102451
private theorem h61_62 : Mixed 102452 102461 := g102451
private theorem h62_63 : Mixed 102461 102462 := r102461
private theorem h61_63 : Mixed 102452 102462 := mixed_join (b:=102461) h61_62 h62_63
private theorem h60_63 : Mixed 102451 102462 := mixed_join (b:=102452) h60_61 h61_63
private theorem h63_64 : Mixed 102462 102481 := g102461
private theorem h64_65 : Mixed 102481 102482 := r102481
private theorem h65_66 : Mixed 102482 102497 := g102481
private theorem h64_66 : Mixed 102481 102497 := mixed_join (b:=102482) h64_65 h65_66
private theorem h63_66 : Mixed 102462 102497 := mixed_join (b:=102481) h63_64 h64_66
private theorem h60_66 : Mixed 102451 102497 := mixed_join (b:=102462) h60_63 h63_66
private theorem h66_67 : Mixed 102497 102498 := r102497
private theorem h67_68 : Mixed 102498 102499 := g102497
private theorem h68_69 : Mixed 102499 102500 := r102499
private theorem h67_69 : Mixed 102498 102500 := mixed_join (b:=102499) h67_68 h68_69
private theorem h66_69 : Mixed 102497 102500 := mixed_join (b:=102498) h66_67 h67_69
private theorem h69_70 : Mixed 102500 102503 := g102499
private theorem h70_71 : Mixed 102503 102504 := r102503
private theorem h71_72 : Mixed 102504 102523 := g102503
private theorem h70_72 : Mixed 102503 102523 := mixed_join (b:=102504) h70_71 h71_72
private theorem h69_72 : Mixed 102500 102523 := mixed_join (b:=102503) h69_70 h70_72
private theorem h66_72 : Mixed 102497 102523 := mixed_join (b:=102500) h66_69 h69_72
private theorem h60_72 : Mixed 102451 102523 := mixed_join (b:=102497) h60_66 h66_72
private theorem h48_72 : Mixed 102367 102523 := mixed_join (b:=102451) h48_60 h60_72
private theorem h72_73 : Mixed 102523 102524 := r102523
private theorem h73_74 : Mixed 102524 102533 := g102523
private theorem h74_75 : Mixed 102533 102534 := r102533
private theorem h73_75 : Mixed 102524 102534 := mixed_join (b:=102533) h73_74 h74_75
private theorem h72_75 : Mixed 102523 102534 := mixed_join (b:=102524) h72_73 h73_75
private theorem h75_76 : Mixed 102534 102539 := g102533
private theorem h76_77 : Mixed 102539 102540 := r102539
private theorem h77_78 : Mixed 102540 102547 := g102539
private theorem h76_78 : Mixed 102539 102547 := mixed_join (b:=102540) h76_77 h77_78
private theorem h75_78 : Mixed 102534 102547 := mixed_join (b:=102539) h75_76 h76_78
private theorem h72_78 : Mixed 102523 102547 := mixed_join (b:=102534) h72_75 h75_78
private theorem h78_79 : Mixed 102547 102548 := r102547
private theorem h79_80 : Mixed 102548 102551 := g102547
private theorem h80_81 : Mixed 102551 102552 := r102551
private theorem h79_81 : Mixed 102548 102552 := mixed_join (b:=102551) h79_80 h80_81
private theorem h78_81 : Mixed 102547 102552 := mixed_join (b:=102548) h78_79 h79_81
private theorem h81_82 : Mixed 102552 102559 := g102551
private theorem h82_83 : Mixed 102559 102560 := r102559
private theorem h83_84 : Mixed 102560 102563 := g102559
private theorem h82_84 : Mixed 102559 102563 := mixed_join (b:=102560) h82_83 h83_84
private theorem h81_84 : Mixed 102552 102563 := mixed_join (b:=102559) h81_82 h82_84
private theorem h78_84 : Mixed 102547 102563 := mixed_join (b:=102552) h78_81 h81_84
private theorem h72_84 : Mixed 102523 102563 := mixed_join (b:=102547) h72_78 h78_84
private theorem h84_85 : Mixed 102563 102564 := r102563
private theorem h85_86 : Mixed 102564 102587 := g102563
private theorem h86_87 : Mixed 102587 102588 := r102587
private theorem h85_87 : Mixed 102564 102588 := mixed_join (b:=102587) h85_86 h86_87
private theorem h84_87 : Mixed 102563 102588 := mixed_join (b:=102564) h84_85 h85_87
private theorem h87_88 : Mixed 102588 102593 := g102587
private theorem h88_89 : Mixed 102593 102594 := r102593
private theorem h89_90 : Mixed 102594 102607 := g102593
private theorem h88_90 : Mixed 102593 102607 := mixed_join (b:=102594) h88_89 h89_90
private theorem h87_90 : Mixed 102588 102607 := mixed_join (b:=102593) h87_88 h88_90
private theorem h84_90 : Mixed 102563 102607 := mixed_join (b:=102588) h84_87 h87_90
private theorem h90_91 : Mixed 102607 102608 := r102607
private theorem h91_92 : Mixed 102608 102611 := g102607
private theorem h92_93 : Mixed 102611 102612 := r102611
private theorem h91_93 : Mixed 102608 102612 := mixed_join (b:=102611) h91_92 h92_93
private theorem h90_93 : Mixed 102607 102612 := mixed_join (b:=102608) h90_91 h91_93
private theorem h93_94 : Mixed 102612 102643 := g102611
private theorem h94_95 : Mixed 102643 102644 := r102643
private theorem h95_96 : Mixed 102644 102647 := g102643
private theorem h94_96 : Mixed 102643 102647 := mixed_join (b:=102644) h94_95 h95_96
private theorem h93_96 : Mixed 102612 102647 := mixed_join (b:=102643) h93_94 h94_96
private theorem h90_96 : Mixed 102607 102647 := mixed_join (b:=102612) h90_93 h93_96
private theorem h84_96 : Mixed 102563 102647 := mixed_join (b:=102607) h84_90 h90_96
private theorem h72_96 : Mixed 102523 102647 := mixed_join (b:=102563) h72_84 h84_96
private theorem h48_96 : Mixed 102367 102647 := mixed_join (b:=102523) h48_72 h72_96
private theorem h0_96 : Mixed 102107 102647 := mixed_join (b:=102367) h0_48 h48_96
public theorem rows : Mixed 102107 102647 := h0_96
end ButheNumeric.Rect.RectGroup206
