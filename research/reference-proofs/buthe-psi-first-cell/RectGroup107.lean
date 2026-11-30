module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup107
private theorem s49171x0_1 : Sum (candidate 49171) 1 187 555 := checked (by decide +kernel)
private theorem p49171x0_1 : Sum (page 49171) 0 32 18712 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49171x1_2 : Sum (page 49171) 32 32 (-15116) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49171x0_2 : Sum (page 49171) 0 64 3596 := join (a:=0) (n:=32) (m:=32) (z:=18712) (w:=(-15116)) p49171x0_1 p49171x1_2
private theorem p49171x2_3 : Sum (page 49171) 64 32 (-19245) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49171x3_4 : Sum (page 49171) 96 10 13973 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49171x2_4 : Sum (page 49171) 64 42 (-5272) := join (a:=64) (n:=32) (m:=10) (z:=(-19245)) (w:=13973) p49171x2_3 p49171x3_4
private theorem p49171x0_4 : Sum (page 49171) 0 106 (-1676) := join (a:=0) (n:=64) (m:=42) (z:=3596) (w:=(-5272)) p49171x0_2 p49171x2_4
private theorem r49171 : Mixed 49171 49172 := rect_one (certify (K:=187) (blocks:=106) (s:=555) (t:=(-1676)) (by decide +kernel) s49171x0_1 p49171x0_4 (by decide +kernel))
private theorem g49171 : Mixed 49172 49177 := from_sparse (skip_interval (n:=5) (w:=0x80c8080604) (by decide +kernel))
private theorem s49177x0_1 : Sum (candidate 49177) 1 187 533 := checked (by decide +kernel)
private theorem p49177x0_1 : Sum (page 49177) 0 32 18689 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49177x1_2 : Sum (page 49177) 32 32 (-15113) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49177x0_2 : Sum (page 49177) 0 64 3576 := join (a:=0) (n:=32) (m:=32) (z:=18689) (w:=(-15113)) p49177x0_1 p49177x1_2
private theorem p49177x2_3 : Sum (page 49177) 64 32 (-19215) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49177x3_4 : Sum (page 49177) 96 10 13985 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49177x2_4 : Sum (page 49177) 64 42 (-5230) := join (a:=64) (n:=32) (m:=10) (z:=(-19215)) (w:=13985) p49177x2_3 p49177x3_4
private theorem p49177x0_4 : Sum (page 49177) 0 106 (-1654) := join (a:=0) (n:=64) (m:=42) (z:=3576) (w:=(-5230)) p49177x0_2 p49177x2_4
private theorem r49177 : Mixed 49177 49178 := rect_one (certify (K:=187) (blocks:=106) (s:=533) (t:=(-1654)) (by decide +kernel) s49177x0_1 p49177x0_4 (by decide +kernel))
private theorem g49177 : Mixed 49178 49193 := from_sparse (skip_interval (n:=15) (w:=0x20060203810ca02048811202058100602) (by decide +kernel))
private theorem s49193x0_1 : Sum (candidate 49193) 1 187 465 := checked (by decide +kernel)
private theorem p49193x0_1 : Sum (page 49193) 0 32 18695 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49193x1_2 : Sum (page 49193) 32 32 (-15083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49193x0_2 : Sum (page 49193) 0 64 3612 := join (a:=0) (n:=32) (m:=32) (z:=18695) (w:=(-15083)) p49193x0_1 p49193x1_2
private theorem p49193x2_3 : Sum (page 49193) 64 32 (-19171) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49193x3_4 : Sum (page 49193) 96 10 13973 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49193x2_4 : Sum (page 49193) 64 42 (-5198) := join (a:=64) (n:=32) (m:=10) (z:=(-19171)) (w:=13973) p49193x2_3 p49193x3_4
private theorem p49193x0_4 : Sum (page 49193) 0 106 (-1586) := join (a:=0) (n:=64) (m:=42) (z:=3612) (w:=(-5198)) p49193x0_2 p49193x2_4
private theorem r49193 : Mixed 49193 49194 := rect_one (certify (K:=187) (blocks:=106) (s:=465) (t:=(-1586)) (by decide +kernel) s49193x0_1 p49193x0_4 (by decide +kernel))
private theorem g49193 : Mixed 49194 49199 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s49199x0_1 : Sum (candidate 49199) 1 187 475 := checked (by decide +kernel)
private theorem p49199x0_1 : Sum (page 49199) 0 32 18703 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49199x1_2 : Sum (page 49199) 32 32 (-15091) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49199x0_2 : Sum (page 49199) 0 64 3612 := join (a:=0) (n:=32) (m:=32) (z:=18703) (w:=(-15091)) p49199x0_1 p49199x1_2
private theorem p49199x2_3 : Sum (page 49199) 64 32 (-19186) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49199x3_4 : Sum (page 49199) 96 10 13978 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49199x2_4 : Sum (page 49199) 64 42 (-5208) := join (a:=64) (n:=32) (m:=10) (z:=(-19186)) (w:=13978) p49199x2_3 p49199x3_4
private theorem p49199x0_4 : Sum (page 49199) 0 106 (-1596) := join (a:=0) (n:=64) (m:=42) (z:=3612) (w:=(-5208)) p49199x0_2 p49199x2_4
private theorem r49199 : Mixed 49199 49200 := rect_one (certify (K:=187) (blocks:=106) (s:=475) (t:=(-1596)) (by decide +kernel) s49199x0_1 p49199x0_4 (by decide +kernel))
private theorem g49199 : Mixed 49200 49201 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s49201x0_1 : Sum (candidate 49201) 1 187 463 := checked (by decide +kernel)
private theorem p49201x0_1 : Sum (page 49201) 0 32 18727 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49201x1_2 : Sum (page 49201) 32 32 (-15103) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49201x0_2 : Sum (page 49201) 0 64 3624 := join (a:=0) (n:=32) (m:=32) (z:=18727) (w:=(-15103)) p49201x0_1 p49201x1_2
private theorem p49201x2_3 : Sum (page 49201) 64 32 (-19187) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49201x3_4 : Sum (page 49201) 96 10 13979 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49201x2_4 : Sum (page 49201) 64 42 (-5208) := join (a:=64) (n:=32) (m:=10) (z:=(-19187)) (w:=13979) p49201x2_3 p49201x3_4
private theorem p49201x0_4 : Sum (page 49201) 0 106 (-1584) := join (a:=0) (n:=64) (m:=42) (z:=3624) (w:=(-5208)) p49201x0_2 p49201x2_4
private theorem r49201 : Mixed 49201 49202 := rect_one (certify (K:=187) (blocks:=106) (s:=463) (t:=(-1584)) (by decide +kernel) s49201x0_1 p49201x0_4 (by decide +kernel))
private theorem g49201 : Mixed 49202 49207 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s49207x0_1 : Sum (candidate 49207) 1 187 425 := checked (by decide +kernel)
private theorem p49207x0_1 : Sum (page 49207) 0 32 18699 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49207x1_2 : Sum (page 49207) 32 32 (-15043) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49207x0_2 : Sum (page 49207) 0 64 3656 := join (a:=0) (n:=32) (m:=32) (z:=18699) (w:=(-15043)) p49207x0_1 p49207x1_2
private theorem p49207x2_3 : Sum (page 49207) 64 32 (-19190) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49207x3_4 : Sum (page 49207) 96 10 13988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49207x2_4 : Sum (page 49207) 64 42 (-5202) := join (a:=64) (n:=32) (m:=10) (z:=(-19190)) (w:=13988) p49207x2_3 p49207x3_4
private theorem p49207x0_4 : Sum (page 49207) 0 106 (-1546) := join (a:=0) (n:=64) (m:=42) (z:=3656) (w:=(-5202)) p49207x0_2 p49207x2_4
private theorem r49207 : Mixed 49207 49208 := rect_one (certify (K:=187) (blocks:=106) (s:=425) (t:=(-1546)) (by decide +kernel) s49207x0_1 p49207x0_4 (by decide +kernel))
private theorem g49207 : Mixed 49208 49211 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s49211x0_1 : Sum (candidate 49211) 1 187 416 := checked (by decide +kernel)
private theorem p49211x0_1 : Sum (page 49211) 0 32 18697 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49211x1_2 : Sum (page 49211) 32 32 (-15017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49211x0_2 : Sum (page 49211) 0 64 3680 := join (a:=0) (n:=32) (m:=32) (z:=18697) (w:=(-15017)) p49211x0_1 p49211x1_2
private theorem p49211x2_3 : Sum (page 49211) 64 32 (-19199) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49211x3_4 : Sum (page 49211) 96 10 13982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49211x2_4 : Sum (page 49211) 64 42 (-5217) := join (a:=64) (n:=32) (m:=10) (z:=(-19199)) (w:=13982) p49211x2_3 p49211x3_4
private theorem p49211x0_4 : Sum (page 49211) 0 106 (-1537) := join (a:=0) (n:=64) (m:=42) (z:=3680) (w:=(-5217)) p49211x0_2 p49211x2_4
private theorem r49211 : Mixed 49211 49212 := rect_one (certify (K:=187) (blocks:=106) (s:=416) (t:=(-1537)) (by decide +kernel) s49211x0_1 p49211x0_4 (by decide +kernel))
private theorem g49211 : Mixed 49212 49223 := from_sparse (skip_interval (n:=11) (w:=0x83604298080e40018083a04) (by decide +kernel))
private theorem s49223x0_1 : Sum (candidate 49223) 1 187 413 := checked (by decide +kernel)
private theorem p49223x0_1 : Sum (page 49223) 0 32 18719 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49223x1_2 : Sum (page 49223) 32 32 (-15074) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49223x0_2 : Sum (page 49223) 0 64 3645 := join (a:=0) (n:=32) (m:=32) (z:=18719) (w:=(-15074)) p49223x0_1 p49223x1_2
private theorem p49223x2_3 : Sum (page 49223) 64 32 (-19178) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49223x3_4 : Sum (page 49223) 96 10 13999 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49223x2_4 : Sum (page 49223) 64 42 (-5179) := join (a:=64) (n:=32) (m:=10) (z:=(-19178)) (w:=13999) p49223x2_3 p49223x3_4
private theorem p49223x0_4 : Sum (page 49223) 0 106 (-1534) := join (a:=0) (n:=64) (m:=42) (z:=3645) (w:=(-5179)) p49223x0_2 p49223x2_4
private theorem r49223 : Mixed 49223 49224 := rect_one (certify (K:=187) (blocks:=106) (s:=413) (t:=(-1534)) (by decide +kernel) s49223x0_1 p49223x0_4 (by decide +kernel))
private theorem g49223 : Mixed 49224 49253 := from_sparse (skip_interval (n:=29) (w:=0x40180822201280806040b8085208048086a04028080610038082604018083208) (by decide +kernel))
private theorem s49253x0_1 : Sum (candidate 49253) 1 187 463 := checked (by decide +kernel)
private theorem p49253x0_1 : Sum (page 49253) 0 32 18678 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49253x1_2 : Sum (page 49253) 32 32 (-15067) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49253x0_2 : Sum (page 49253) 0 64 3611 := join (a:=0) (n:=32) (m:=32) (z:=18678) (w:=(-15067)) p49253x0_1 p49253x1_2
private theorem p49253x2_3 : Sum (page 49253) 64 32 (-19191) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49253x3_4 : Sum (page 49253) 96 10 13996 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49253x2_4 : Sum (page 49253) 64 42 (-5195) := join (a:=64) (n:=32) (m:=10) (z:=(-19191)) (w:=13996) p49253x2_3 p49253x3_4
private theorem p49253x0_4 : Sum (page 49253) 0 106 (-1584) := join (a:=0) (n:=64) (m:=42) (z:=3611) (w:=(-5195)) p49253x0_2 p49253x2_4
private theorem r49253 : Mixed 49253 49254 := rect_one (certify (K:=187) (blocks:=106) (s:=463) (t:=(-1584)) (by decide +kernel) s49253x0_1 p49253x0_4 (by decide +kernel))
private theorem g49253 : Mixed 49254 49261 := from_sparse (skip_interval (n:=7) (w:=0x100e02048200a02) (by decide +kernel))
private theorem s49261x0_1 : Sum (candidate 49261) 1 187 489 := checked (by decide +kernel)
private theorem p49261x0_1 : Sum (page 49261) 0 32 18675 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49261x1_2 : Sum (page 49261) 32 32 (-15034) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49261x0_2 : Sum (page 49261) 0 64 3641 := join (a:=0) (n:=32) (m:=32) (z:=18675) (w:=(-15034)) p49261x0_1 p49261x1_2
private theorem p49261x2_3 : Sum (page 49261) 64 32 (-19234) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49261x3_4 : Sum (page 49261) 96 10 13983 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49261x2_4 : Sum (page 49261) 64 42 (-5251) := join (a:=64) (n:=32) (m:=10) (z:=(-19234)) (w:=13983) p49261x2_3 p49261x3_4
private theorem p49261x0_4 : Sum (page 49261) 0 106 (-1610) := join (a:=0) (n:=64) (m:=42) (z:=3641) (w:=(-5251)) p49261x0_2 p49261x2_4
private theorem r49261 : Mixed 49261 49262 := rect_one (certify (K:=187) (blocks:=106) (s:=489) (t:=(-1610)) (by decide +kernel) s49261x0_1 p49261x0_4 (by decide +kernel))
private theorem g49261 : Mixed 49262 49277 := from_sparse (skip_interval (n:=15) (w:=0x103602038203a02018102602028400602) (by decide +kernel))
private theorem s49277x0_1 : Sum (candidate 49277) 1 186 534 := checked (by decide +kernel)
private theorem p49277x0_1 : Sum (page 49277) 0 32 18650 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49277x1_2 : Sum (page 49277) 32 32 (-15037) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49277x0_2 : Sum (page 49277) 0 64 3613 := join (a:=0) (n:=32) (m:=32) (z:=18650) (w:=(-15037)) p49277x0_1 p49277x1_2
private theorem p49277x2_3 : Sum (page 49277) 64 32 (-19239) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49277x3_4 : Sum (page 49277) 96 10 13977 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49277x2_4 : Sum (page 49277) 64 42 (-5262) := join (a:=64) (n:=32) (m:=10) (z:=(-19239)) (w:=13977) p49277x2_3 p49277x3_4
private theorem p49277x0_4 : Sum (page 49277) 0 106 (-1649) := join (a:=0) (n:=64) (m:=42) (z:=3613) (w:=(-5262)) p49277x0_2 p49277x2_4
private theorem r49277 : Mixed 49277 49278 := rect_one (certify (K:=186) (blocks:=106) (s:=534) (t:=(-1649)) (by decide +kernel) s49277x0_1 p49277x0_4 (by decide +kernel))
private theorem g49277 : Mixed 49278 49279 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s49279x0_1 : Sum (candidate 49279) 1 186 506 := checked (by decide +kernel)
private theorem p49279x0_1 : Sum (page 49279) 0 32 18642 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49279x1_2 : Sum (page 49279) 32 32 (-15041) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49279x0_2 : Sum (page 49279) 0 64 3601 := join (a:=0) (n:=32) (m:=32) (z:=18642) (w:=(-15041)) p49279x0_1 p49279x1_2
private theorem p49279x2_3 : Sum (page 49279) 64 32 (-19203) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49279x3_4 : Sum (page 49279) 96 10 13981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49279x2_4 : Sum (page 49279) 64 42 (-5222) := join (a:=64) (n:=32) (m:=10) (z:=(-19203)) (w:=13981) p49279x2_3 p49279x3_4
private theorem p49279x0_4 : Sum (page 49279) 0 106 (-1621) := join (a:=0) (n:=64) (m:=42) (z:=3601) (w:=(-5222)) p49279x0_2 p49279x2_4
private theorem r49279 : Mixed 49279 49280 := rect_one (certify (K:=186) (blocks:=106) (s:=506) (t:=(-1621)) (by decide +kernel) s49279x0_1 p49279x0_4 (by decide +kernel))
private theorem g49279 : Mixed 49280 49297 := from_sparse (skip_interval (n:=17) (w:=0x10028081204058082e08018080a04068080680) (by decide +kernel))
private theorem s49297x0_1 : Sum (candidate 49297) 1 186 501 := checked (by decide +kernel)
private theorem p49297x0_1 : Sum (page 49297) 0 32 18679 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49297x1_2 : Sum (page 49297) 32 32 (-15094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49297x0_2 : Sum (page 49297) 0 64 3585 := join (a:=0) (n:=32) (m:=32) (z:=18679) (w:=(-15094)) p49297x0_1 p49297x1_2
private theorem p49297x2_3 : Sum (page 49297) 64 32 (-19189) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49297x3_4 : Sum (page 49297) 96 10 13988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49297x2_4 : Sum (page 49297) 64 42 (-5201) := join (a:=64) (n:=32) (m:=10) (z:=(-19189)) (w:=13988) p49297x2_3 p49297x3_4
private theorem p49297x0_4 : Sum (page 49297) 0 106 (-1616) := join (a:=0) (n:=64) (m:=42) (z:=3585) (w:=(-5201)) p49297x0_2 p49297x2_4
private theorem r49297 : Mixed 49297 49298 := rect_one (certify (K:=186) (blocks:=106) (s:=501) (t:=(-1616)) (by decide +kernel) s49297x0_1 p49297x0_4 (by decide +kernel))
private theorem g49297 : Mixed 49298 49307 := from_sparse (skip_interval (n:=9) (w:=0x2018205e02038100602) (by decide +kernel))
private theorem s49307x0_1 : Sum (candidate 49307) 1 186 431 := checked (by decide +kernel)
private theorem p49307x0_1 : Sum (page 49307) 0 32 18721 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49307x1_2 : Sum (page 49307) 32 32 (-15092) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49307x0_2 : Sum (page 49307) 0 64 3629 := join (a:=0) (n:=32) (m:=32) (z:=18721) (w:=(-15092)) p49307x0_1 p49307x1_2
private theorem p49307x2_3 : Sum (page 49307) 64 32 (-19176) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49307x3_4 : Sum (page 49307) 96 10 14001 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49307x2_4 : Sum (page 49307) 64 42 (-5175) := join (a:=64) (n:=32) (m:=10) (z:=(-19176)) (w:=14001) p49307x2_3 p49307x3_4
private theorem p49307x0_4 : Sum (page 49307) 0 106 (-1546) := join (a:=0) (n:=64) (m:=42) (z:=3629) (w:=(-5175)) p49307x0_2 p49307x2_4
private theorem r49307 : Mixed 49307 49308 := rect_one (certify (K:=186) (blocks:=106) (s:=431) (t:=(-1546)) (by decide +kernel) s49307x0_1 p49307x0_4 (by decide +kernel))
private theorem g49307 : Mixed 49308 49331 := from_sparse (skip_interval (n:=23) (w:=0x99610358083204018083e084a8080604028081620048081a04) (by decide +kernel))
private theorem s49331x0_1 : Sum (candidate 49331) 1 186 533 := checked (by decide +kernel)
private theorem p49331x0_1 : Sum (page 49331) 0 32 18610 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49331x1_2 : Sum (page 49331) 32 32 (-15032) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49331x0_2 : Sum (page 49331) 0 64 3578 := join (a:=0) (n:=32) (m:=32) (z:=18610) (w:=(-15032)) p49331x0_1 p49331x1_2
private theorem p49331x2_3 : Sum (page 49331) 64 32 (-19220) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49331x3_4 : Sum (page 49331) 96 10 13994 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49331x2_4 : Sum (page 49331) 64 42 (-5226) := join (a:=64) (n:=32) (m:=10) (z:=(-19220)) (w:=13994) p49331x2_3 p49331x3_4
private theorem p49331x0_4 : Sum (page 49331) 0 106 (-1648) := join (a:=0) (n:=64) (m:=42) (z:=3578) (w:=(-5226)) p49331x0_2 p49331x2_4
private theorem r49331 : Mixed 49331 49332 := rect_one (certify (K:=186) (blocks:=106) (s:=533) (t:=(-1648)) (by decide +kernel) s49331x0_1 p49331x0_4 (by decide +kernel))
private theorem g49331 : Mixed 49332 49333 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s49333x0_1 : Sum (candidate 49333) 1 186 491 := checked (by decide +kernel)
private theorem p49333x0_1 : Sum (page 49333) 0 32 18626 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49333x1_2 : Sum (page 49333) 32 32 (-15007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49333x0_2 : Sum (page 49333) 0 64 3619 := join (a:=0) (n:=32) (m:=32) (z:=18626) (w:=(-15007)) p49333x0_1 p49333x1_2
private theorem p49333x2_3 : Sum (page 49333) 64 32 (-19215) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49333x3_4 : Sum (page 49333) 96 10 13990 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49333x2_4 : Sum (page 49333) 64 42 (-5225) := join (a:=64) (n:=32) (m:=10) (z:=(-19215)) (w:=13990) p49333x2_3 p49333x3_4
private theorem p49333x0_4 : Sum (page 49333) 0 106 (-1606) := join (a:=0) (n:=64) (m:=42) (z:=3619) (w:=(-5225)) p49333x0_2 p49333x2_4
private theorem r49333 : Mixed 49333 49334 := rect_one (certify (K:=186) (blocks:=106) (s:=491) (t:=(-1606)) (by decide +kernel) s49333x0_1 p49333x0_4 (by decide +kernel))
private theorem g49333 : Mixed 49334 49339 := from_sparse (skip_interval (n:=5) (w:=0x2338200602) (by decide +kernel))
private theorem s49339x0_1 : Sum (candidate 49339) 1 186 491 := checked (by decide +kernel)
private theorem p49339x0_1 : Sum (page 49339) 0 32 18675 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49339x1_2 : Sum (page 49339) 32 32 (-15077) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49339x0_2 : Sum (page 49339) 0 64 3598 := join (a:=0) (n:=32) (m:=32) (z:=18675) (w:=(-15077)) p49339x0_1 p49339x1_2
private theorem p49339x2_3 : Sum (page 49339) 64 32 (-19172) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49339x3_4 : Sum (page 49339) 96 10 13968 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49339x2_4 : Sum (page 49339) 64 42 (-5204) := join (a:=64) (n:=32) (m:=10) (z:=(-19172)) (w:=13968) p49339x2_3 p49339x3_4
private theorem p49339x0_4 : Sum (page 49339) 0 106 (-1606) := join (a:=0) (n:=64) (m:=42) (z:=3598) (w:=(-5204)) p49339x0_2 p49339x2_4
private theorem r49339 : Mixed 49339 49340 := rect_one (certify (K:=186) (blocks:=106) (s:=491) (t:=(-1606)) (by decide +kernel) s49339x0_1 p49339x0_4 (by decide +kernel))
private theorem g49339 : Mixed 49340 49363 := from_sparse (skip_interval (n:=23) (w:=0x81a10018080e04028080608088087a04048080a40188080604) (by decide +kernel))
private theorem s49363x0_1 : Sum (candidate 49363) 1 186 519 := checked (by decide +kernel)
private theorem p49363x0_1 : Sum (page 49363) 0 32 18593 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49363x1_2 : Sum (page 49363) 32 32 (-14985) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49363x0_2 : Sum (page 49363) 0 64 3608 := join (a:=0) (n:=32) (m:=32) (z:=18593) (w:=(-14985)) p49363x0_1 p49363x1_2
private theorem p49363x2_3 : Sum (page 49363) 64 32 (-19202) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49363x3_4 : Sum (page 49363) 96 10 13960 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49363x2_4 : Sum (page 49363) 64 42 (-5242) := join (a:=64) (n:=32) (m:=10) (z:=(-19202)) (w:=13960) p49363x2_3 p49363x3_4
private theorem p49363x0_4 : Sum (page 49363) 0 106 (-1634) := join (a:=0) (n:=64) (m:=42) (z:=3608) (w:=(-5242)) p49363x0_2 p49363x2_4
private theorem r49363 : Mixed 49363 49364 := rect_one (certify (K:=186) (blocks:=106) (s:=519) (t:=(-1634)) (by decide +kernel) s49363x0_1 p49363x0_4 (by decide +kernel))
private theorem g49363 : Mixed 49364 49367 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s49367x0_1 : Sum (candidate 49367) 1 186 490 := checked (by decide +kernel)
private theorem p49367x0_1 : Sum (page 49367) 0 32 18579 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49367x1_2 : Sum (page 49367) 32 32 (-14978) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49367x0_2 : Sum (page 49367) 0 64 3601 := join (a:=0) (n:=32) (m:=32) (z:=18579) (w:=(-14978)) p49367x0_1 p49367x1_2
private theorem p49367x2_3 : Sum (page 49367) 64 32 (-19171) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49367x3_4 : Sum (page 49367) 96 10 13965 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49367x2_4 : Sum (page 49367) 64 42 (-5206) := join (a:=64) (n:=32) (m:=10) (z:=(-19171)) (w:=13965) p49367x2_3 p49367x3_4
private theorem p49367x0_4 : Sum (page 49367) 0 106 (-1605) := join (a:=0) (n:=64) (m:=42) (z:=3601) (w:=(-5206)) p49367x0_2 p49367x2_4
private theorem r49367 : Mixed 49367 49368 := rect_one (certify (K:=186) (blocks:=106) (s:=490) (t:=(-1605)) (by decide +kernel) s49367x0_1 p49367x0_4 (by decide +kernel))
private theorem g49367 : Mixed 49368 49369 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s49369x0_1 : Sum (candidate 49369) 1 186 490 := checked (by decide +kernel)
private theorem p49369x0_1 : Sum (page 49369) 0 32 18601 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49369x1_2 : Sum (page 49369) 32 32 (-14995) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49369x0_2 : Sum (page 49369) 0 64 3606 := join (a:=0) (n:=32) (m:=32) (z:=18601) (w:=(-14995)) p49369x0_1 p49369x1_2
private theorem p49369x2_3 : Sum (page 49369) 64 32 (-19177) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49369x3_4 : Sum (page 49369) 96 10 13966 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49369x2_4 : Sum (page 49369) 64 42 (-5211) := join (a:=64) (n:=32) (m:=10) (z:=(-19177)) (w:=13966) p49369x2_3 p49369x3_4
private theorem p49369x0_4 : Sum (page 49369) 0 106 (-1605) := join (a:=0) (n:=64) (m:=42) (z:=3606) (w:=(-5211)) p49369x0_2 p49369x2_4
private theorem r49369 : Mixed 49369 49370 := rect_one (certify (K:=186) (blocks:=106) (s:=490) (t:=(-1605)) (by decide +kernel) s49369x0_1 p49369x0_4 (by decide +kernel))
private theorem g49369 : Mixed 49370 49391 := from_sparse (skip_interval (n:=21) (w:=0x2018101a02028203602098101602018809e02308100602) (by decide +kernel))
private theorem s49391x0_1 : Sum (candidate 49391) 1 186 493 := checked (by decide +kernel)
private theorem p49391x0_1 : Sum (page 49391) 0 32 18670 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49391x1_2 : Sum (page 49391) 32 32 (-15017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49391x0_2 : Sum (page 49391) 0 64 3653 := join (a:=0) (n:=32) (m:=32) (z:=18670) (w:=(-15017)) p49391x0_1 p49391x1_2
private theorem p49391x2_3 : Sum (page 49391) 64 32 (-19171) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49391x3_4 : Sum (page 49391) 96 10 13910 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49391x2_4 : Sum (page 49391) 64 42 (-5261) := join (a:=64) (n:=32) (m:=10) (z:=(-19171)) (w:=13910) p49391x2_3 p49391x3_4
private theorem p49391x0_4 : Sum (page 49391) 0 106 (-1608) := join (a:=0) (n:=64) (m:=42) (z:=3653) (w:=(-5261)) p49391x0_2 p49391x2_4
private theorem r49391 : Mixed 49391 49392 := rect_one (certify (K:=186) (blocks:=106) (s:=493) (t:=(-1608)) (by decide +kernel) s49391x0_1 p49391x0_4 (by decide +kernel))
private theorem g49391 : Mixed 49392 49393 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s49393x0_1 : Sum (candidate 49393) 1 186 456 := checked (by decide +kernel)
private theorem p49393x0_1 : Sum (page 49393) 0 32 18702 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49393x1_2 : Sum (page 49393) 32 32 (-15008) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49393x0_2 : Sum (page 49393) 0 64 3694 := join (a:=0) (n:=32) (m:=32) (z:=18702) (w:=(-15008)) p49393x0_1 p49393x1_2
private theorem p49393x2_3 : Sum (page 49393) 64 32 (-19176) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49393x3_4 : Sum (page 49393) 96 10 13911 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49393x2_4 : Sum (page 49393) 64 42 (-5265) := join (a:=64) (n:=32) (m:=10) (z:=(-19176)) (w:=13911) p49393x2_3 p49393x3_4
private theorem p49393x0_4 : Sum (page 49393) 0 106 (-1571) := join (a:=0) (n:=64) (m:=42) (z:=3694) (w:=(-5265)) p49393x0_2 p49393x2_4
private theorem r49393 : Mixed 49393 49394 := rect_one (certify (K:=186) (blocks:=106) (s:=456) (t:=(-1571)) (by decide +kernel) s49393x0_1 p49393x0_4 (by decide +kernel))
private theorem g49393 : Mixed 49394 49409 := from_sparse (skip_interval (n:=15) (w:=0x304060202810fe02048200e02178100602) (by decide +kernel))
private theorem s49409x0_1 : Sum (candidate 49409) 1 186 470 := checked (by decide +kernel)
private theorem p49409x0_1 : Sum (page 49409) 0 32 18650 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49409x1_2 : Sum (page 49409) 32 32 (-15018) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49409x0_2 : Sum (page 49409) 0 64 3632 := join (a:=0) (n:=32) (m:=32) (z:=18650) (w:=(-15018)) p49409x0_1 p49409x1_2
private theorem p49409x2_3 : Sum (page 49409) 64 32 (-19126) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49409x3_4 : Sum (page 49409) 96 10 13909 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49409x2_4 : Sum (page 49409) 64 42 (-5217) := join (a:=64) (n:=32) (m:=10) (z:=(-19126)) (w:=13909) p49409x2_3 p49409x3_4
private theorem p49409x0_4 : Sum (page 49409) 0 106 (-1585) := join (a:=0) (n:=64) (m:=42) (z:=3632) (w:=(-5217)) p49409x0_2 p49409x2_4
private theorem r49409 : Mixed 49409 49410 := rect_one (certify (K:=186) (blocks:=106) (s:=470) (t:=(-1585)) (by decide +kernel) s49409x0_1 p49409x0_4 (by decide +kernel))
private theorem g49409 : Mixed 49410 49411 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s49411x0_1 : Sum (candidate 49411) 1 186 460 := checked (by decide +kernel)
private theorem p49411x0_1 : Sum (page 49411) 0 32 18627 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49411x1_2 : Sum (page 49411) 32 32 (-14991) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49411x0_2 : Sum (page 49411) 0 64 3636 := join (a:=0) (n:=32) (m:=32) (z:=18627) (w:=(-14991)) p49411x0_1 p49411x1_2
private theorem p49411x2_3 : Sum (page 49411) 64 32 (-19115) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49411x3_4 : Sum (page 49411) 96 10 13904 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49411x2_4 : Sum (page 49411) 64 42 (-5211) := join (a:=64) (n:=32) (m:=10) (z:=(-19115)) (w:=13904) p49411x2_3 p49411x3_4
private theorem p49411x0_4 : Sum (page 49411) 0 106 (-1575) := join (a:=0) (n:=64) (m:=42) (z:=3636) (w:=(-5211)) p49411x0_2 p49411x2_4
private theorem r49411 : Mixed 49411 49412 := rect_one (certify (K:=186) (blocks:=106) (s:=460) (t:=(-1575)) (by decide +kernel) s49411x0_1 p49411x0_4 (by decide +kernel))
private theorem g49411 : Mixed 49412 49417 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s49417x0_1 : Sum (candidate 49417) 1 186 504 := checked (by decide +kernel)
private theorem p49417x0_1 : Sum (page 49417) 0 32 18571 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49417x1_2 : Sum (page 49417) 32 32 (-14982) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49417x0_2 : Sum (page 49417) 0 64 3589 := join (a:=0) (n:=32) (m:=32) (z:=18571) (w:=(-14982)) p49417x0_1 p49417x1_2
private theorem p49417x2_3 : Sum (page 49417) 64 32 (-19127) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49417x3_4 : Sum (page 49417) 96 10 13919 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49417x2_4 : Sum (page 49417) 64 42 (-5208) := join (a:=64) (n:=32) (m:=10) (z:=(-19127)) (w:=13919) p49417x2_3 p49417x3_4
private theorem p49417x0_4 : Sum (page 49417) 0 106 (-1619) := join (a:=0) (n:=64) (m:=42) (z:=3589) (w:=(-5208)) p49417x0_2 p49417x2_4
private theorem r49417 : Mixed 49417 49418 := rect_one (certify (K:=186) (blocks:=106) (s:=504) (t:=(-1619)) (by decide +kernel) s49417x0_1 p49417x0_4 (by decide +kernel))
private theorem g49417 : Mixed 49418 49429 := from_sparse (skip_interval (n:=11) (w:=0x100e02018401602248101202) (by decide +kernel))
private theorem s49429x0_1 : Sum (candidate 49429) 1 186 578 := checked (by decide +kernel)
private theorem p49429x0_1 : Sum (page 49429) 0 32 18549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49429x1_2 : Sum (page 49429) 32 32 (-15010) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49429x0_2 : Sum (page 49429) 0 64 3539 := join (a:=0) (n:=32) (m:=32) (z:=18549) (w:=(-15010)) p49429x0_1 p49429x1_2
private theorem p49429x2_3 : Sum (page 49429) 64 32 (-19161) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49429x3_4 : Sum (page 49429) 96 10 13929 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49429x2_4 : Sum (page 49429) 64 42 (-5232) := join (a:=64) (n:=32) (m:=10) (z:=(-19161)) (w:=13929) p49429x2_3 p49429x3_4
private theorem p49429x0_4 : Sum (page 49429) 0 106 (-1693) := join (a:=0) (n:=64) (m:=42) (z:=3539) (w:=(-5232)) p49429x0_2 p49429x2_4
private theorem r49429 : Mixed 49429 49430 := rect_one (certify (K:=186) (blocks:=106) (s:=578) (t:=(-1693)) (by decide +kernel) s49429x0_1 p49429x0_4 (by decide +kernel))
private theorem g49429 : Mixed 49430 49433 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s49433x0_1 : Sum (candidate 49433) 1 186 622 := checked (by decide +kernel)
private theorem p49433x0_1 : Sum (page 49433) 0 32 18575 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49433x1_2 : Sum (page 49433) 32 32 (-15034) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49433x0_2 : Sum (page 49433) 0 64 3541 := join (a:=0) (n:=32) (m:=32) (z:=18575) (w:=(-15034)) p49433x0_1 p49433x1_2
private theorem p49433x2_3 : Sum (page 49433) 64 32 (-19192) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49433x3_4 : Sum (page 49433) 96 10 13914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49433x2_4 : Sum (page 49433) 64 42 (-5278) := join (a:=64) (n:=32) (m:=10) (z:=(-19192)) (w:=13914) p49433x2_3 p49433x3_4
private theorem p49433x0_4 : Sum (page 49433) 0 106 (-1737) := join (a:=0) (n:=64) (m:=42) (z:=3541) (w:=(-5278)) p49433x0_2 p49433x2_4
private theorem r49433 : Mixed 49433 49434 := rect_one (certify (K:=186) (blocks:=106) (s:=622) (t:=(-1737)) (by decide +kernel) s49433x0_1 p49433x0_4 (by decide +kernel))
private theorem g49433 : Mixed 49434 49451 := from_sparse (skip_interval (n:=17) (w:=0x2018218a02028100602188801a020d8100a02) (by decide +kernel))
private theorem s49451x0_1 : Sum (candidate 49451) 1 186 550 := checked (by decide +kernel)
private theorem p49451x0_1 : Sum (page 49451) 0 32 18650 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49451x1_2 : Sum (page 49451) 32 32 (-15042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49451x0_2 : Sum (page 49451) 0 64 3608 := join (a:=0) (n:=32) (m:=32) (z:=18650) (w:=(-15042)) p49451x0_1 p49451x1_2
private theorem p49451x2_3 : Sum (page 49451) 64 32 (-19191) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49451x3_4 : Sum (page 49451) 96 10 13918 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49451x2_4 : Sum (page 49451) 64 42 (-5273) := join (a:=64) (n:=32) (m:=10) (z:=(-19191)) (w:=13918) p49451x2_3 p49451x3_4
private theorem p49451x0_4 : Sum (page 49451) 0 106 (-1665) := join (a:=0) (n:=64) (m:=42) (z:=3608) (w:=(-5273)) p49451x0_2 p49451x2_4
private theorem r49451 : Mixed 49451 49452 := rect_one (certify (K:=186) (blocks:=106) (s:=550) (t:=(-1665)) (by decide +kernel) s49451x0_1 p49451x0_4 (by decide +kernel))
private theorem g49451 : Mixed 49452 49459 := from_sparse (skip_interval (n:=7) (w:=0x91210048082204) (by decide +kernel))
private theorem s49459x0_1 : Sum (candidate 49459) 1 186 539 := checked (by decide +kernel)
private theorem p49459x0_1 : Sum (page 49459) 0 32 18638 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49459x1_2 : Sum (page 49459) 32 32 (-15009) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49459x0_2 : Sum (page 49459) 0 64 3629 := join (a:=0) (n:=32) (m:=32) (z:=18638) (w:=(-15009)) p49459x0_1 p49459x1_2
private theorem p49459x2_3 : Sum (page 49459) 64 32 (-19208) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49459x3_4 : Sum (page 49459) 96 10 13925 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49459x2_4 : Sum (page 49459) 64 42 (-5283) := join (a:=64) (n:=32) (m:=10) (z:=(-19208)) (w:=13925) p49459x2_3 p49459x3_4
private theorem p49459x0_4 : Sum (page 49459) 0 106 (-1654) := join (a:=0) (n:=64) (m:=42) (z:=3629) (w:=(-5283)) p49459x0_2 p49459x2_4
private theorem r49459 : Mixed 49459 49460 := rect_one (certify (K:=186) (blocks:=106) (s:=539) (t:=(-1654)) (by decide +kernel) s49459x0_1 p49459x0_4 (by decide +kernel))
private theorem g49459 : Mixed 49460 49463 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s49463x0_1 : Sum (candidate 49463) 1 186 514 := checked (by decide +kernel)
private theorem p49463x0_1 : Sum (page 49463) 0 32 18627 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49463x1_2 : Sum (page 49463) 32 32 (-15002) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49463x0_2 : Sum (page 49463) 0 64 3625 := join (a:=0) (n:=32) (m:=32) (z:=18627) (w:=(-15002)) p49463x0_1 p49463x1_2
private theorem p49463x2_3 : Sum (page 49463) 64 32 (-19180) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49463x3_4 : Sum (page 49463) 96 10 13926 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49463x2_4 : Sum (page 49463) 64 42 (-5254) := join (a:=64) (n:=32) (m:=10) (z:=(-19180)) (w:=13926) p49463x2_3 p49463x3_4
private theorem p49463x0_4 : Sum (page 49463) 0 106 (-1629) := join (a:=0) (n:=64) (m:=42) (z:=3625) (w:=(-5254)) p49463x0_2 p49463x2_4
private theorem r49463 : Mixed 49463 49464 := rect_one (certify (K:=186) (blocks:=106) (s:=514) (t:=(-1629)) (by decide +kernel) s49463x0_1 p49463x0_4 (by decide +kernel))
private theorem g49463 : Mixed 49464 49477 := from_sparse (skip_interval (n:=13) (w:=0x40c80812401e8080e04018080a08) (by decide +kernel))
private theorem s49477x0_1 : Sum (candidate 49477) 1 186 481 := checked (by decide +kernel)
private theorem p49477x0_1 : Sum (page 49477) 0 32 18570 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49477x1_2 : Sum (page 49477) 32 32 (-14960) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49477x0_2 : Sum (page 49477) 0 64 3610 := join (a:=0) (n:=32) (m:=32) (z:=18570) (w:=(-14960)) p49477x0_1 p49477x1_2
private theorem p49477x2_3 : Sum (page 49477) 64 32 (-19125) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49477x3_4 : Sum (page 49477) 96 10 13919 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49477x2_4 : Sum (page 49477) 64 42 (-5206) := join (a:=64) (n:=32) (m:=10) (z:=(-19125)) (w:=13919) p49477x2_3 p49477x3_4
private theorem p49477x0_4 : Sum (page 49477) 0 106 (-1596) := join (a:=0) (n:=64) (m:=42) (z:=3610) (w:=(-5206)) p49477x0_2 p49477x2_4
private theorem r49477 : Mixed 49477 49478 := rect_one (certify (K:=186) (blocks:=106) (s:=481) (t:=(-1596)) (by decide +kernel) s49477x0_1 p49477x0_4 (by decide +kernel))
private theorem g49477 : Mixed 49478 49481 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s49481x0_1 : Sum (candidate 49481) 1 186 470 := checked (by decide +kernel)
private theorem p49481x0_1 : Sum (page 49481) 0 32 18621 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49481x1_2 : Sum (page 49481) 32 32 (-15017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49481x0_2 : Sum (page 49481) 0 64 3604 := join (a:=0) (n:=32) (m:=32) (z:=18621) (w:=(-15017)) p49481x0_1 p49481x1_2
private theorem p49481x2_3 : Sum (page 49481) 64 32 (-19123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49481x3_4 : Sum (page 49481) 96 10 13934 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49481x2_4 : Sum (page 49481) 64 42 (-5189) := join (a:=64) (n:=32) (m:=10) (z:=(-19123)) (w:=13934) p49481x2_3 p49481x3_4
private theorem p49481x0_4 : Sum (page 49481) 0 106 (-1585) := join (a:=0) (n:=64) (m:=42) (z:=3604) (w:=(-5189)) p49481x0_2 p49481x2_4
private theorem r49481 : Mixed 49481 49482 := rect_one (certify (K:=186) (blocks:=106) (s:=470) (t:=(-1585)) (by decide +kernel) s49481x0_1 p49481x0_4 (by decide +kernel))
private theorem g49481 : Mixed 49482 49499 := from_sparse (skip_interval (n:=17) (w:=0x2018200a0215810a2023c8402202018100e02) (by decide +kernel))
private theorem s49499x0_1 : Sum (candidate 49499) 1 186 456 := checked (by decide +kernel)
private theorem p49499x0_1 : Sum (page 49499) 0 32 18600 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49499x1_2 : Sum (page 49499) 32 32 (-14995) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49499x0_2 : Sum (page 49499) 0 64 3605 := join (a:=0) (n:=32) (m:=32) (z:=18600) (w:=(-14995)) p49499x0_1 p49499x1_2
private theorem p49499x2_3 : Sum (page 49499) 64 32 (-19103) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49499x3_4 : Sum (page 49499) 96 10 13927 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49499x2_4 : Sum (page 49499) 64 42 (-5176) := join (a:=64) (n:=32) (m:=10) (z:=(-19103)) (w:=13927) p49499x2_3 p49499x3_4
private theorem p49499x0_4 : Sum (page 49499) 0 106 (-1571) := join (a:=0) (n:=64) (m:=42) (z:=3605) (w:=(-5176)) p49499x0_2 p49499x2_4
private theorem r49499 : Mixed 49499 49500 := rect_one (certify (K:=186) (blocks:=106) (s:=456) (t:=(-1571)) (by decide +kernel) s49499x0_1 p49499x0_4 (by decide +kernel))
private theorem g49499 : Mixed 49500 49523 := from_sparse (skip_interval (n:=23) (w:=0x806100b80952040180886080380812040f8080a20018087604) (by decide +kernel))
private theorem s49523x0_1 : Sum (candidate 49523) 1 186 396 := checked (by decide +kernel)
private theorem p49523x0_1 : Sum (page 49523) 0 32 18598 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49523x1_2 : Sum (page 49523) 32 32 (-14955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49523x0_2 : Sum (page 49523) 0 64 3643 := join (a:=0) (n:=32) (m:=32) (z:=18598) (w:=(-14955)) p49523x0_1 p49523x1_2
private theorem p49523x2_3 : Sum (page 49523) 64 32 (-19076) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49523x3_4 : Sum (page 49523) 96 10 13922 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49523x2_4 : Sum (page 49523) 64 42 (-5154) := join (a:=64) (n:=32) (m:=10) (z:=(-19076)) (w:=13922) p49523x2_3 p49523x3_4
private theorem p49523x0_4 : Sum (page 49523) 0 106 (-1511) := join (a:=0) (n:=64) (m:=42) (z:=3643) (w:=(-5154)) p49523x0_2 p49523x2_4
private theorem r49523 : Mixed 49523 49524 := rect_one (certify (K:=186) (blocks:=106) (s:=396) (t:=(-1511)) (by decide +kernel) s49523x0_1 p49523x0_4 (by decide +kernel))
private theorem g49523 : Mixed 49524 49529 := from_sparse (skip_interval (n:=5) (w:=0x8048083204) (by decide +kernel))
private theorem s49529x0_1 : Sum (candidate 49529) 1 186 390 := checked (by decide +kernel)
private theorem p49529x0_1 : Sum (page 49529) 0 32 18604 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49529x1_2 : Sum (page 49529) 32 32 (-14997) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49529x0_2 : Sum (page 49529) 0 64 3607 := join (a:=0) (n:=32) (m:=32) (z:=18604) (w:=(-14997)) p49529x0_1 p49529x1_2
private theorem p49529x2_3 : Sum (page 49529) 64 32 (-19024) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49529x3_4 : Sum (page 49529) 96 10 13912 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49529x2_4 : Sum (page 49529) 64 42 (-5112) := join (a:=64) (n:=32) (m:=10) (z:=(-19024)) (w:=13912) p49529x2_3 p49529x3_4
private theorem p49529x0_4 : Sum (page 49529) 0 106 (-1505) := join (a:=0) (n:=64) (m:=42) (z:=3607) (w:=(-5112)) p49529x0_2 p49529x2_4
private theorem r49529 : Mixed 49529 49530 := rect_one (certify (K:=186) (blocks:=106) (s:=390) (t:=(-1505)) (by decide +kernel) s49529x0_1 p49529x0_4 (by decide +kernel))
private theorem g49529 : Mixed 49530 49531 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s49531x0_1 : Sum (candidate 49531) 1 186 401 := checked (by decide +kernel)
private theorem p49531x0_1 : Sum (page 49531) 0 32 18584 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49531x1_2 : Sum (page 49531) 32 32 (-14986) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49531x0_2 : Sum (page 49531) 0 64 3598 := join (a:=0) (n:=32) (m:=32) (z:=18584) (w:=(-14986)) p49531x0_1 p49531x1_2
private theorem p49531x2_3 : Sum (page 49531) 64 32 (-19022) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49531x3_4 : Sum (page 49531) 96 10 13908 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49531x2_4 : Sum (page 49531) 64 42 (-5114) := join (a:=64) (n:=32) (m:=10) (z:=(-19022)) (w:=13908) p49531x2_3 p49531x3_4
private theorem p49531x0_4 : Sum (page 49531) 0 106 (-1516) := join (a:=0) (n:=64) (m:=42) (z:=3598) (w:=(-5114)) p49531x0_2 p49531x2_4
private theorem r49531 : Mixed 49531 49532 := rect_one (certify (K:=186) (blocks:=106) (s:=401) (t:=(-1516)) (by decide +kernel) s49531x0_1 p49531x0_4 (by decide +kernel))
private theorem g49531 : Mixed 49532 49537 := from_sparse (skip_interval (n:=5) (w:=0x80028080604) (by decide +kernel))
private theorem s49537x0_1 : Sum (candidate 49537) 1 185 397 := checked (by decide +kernel)
private theorem p49537x0_1 : Sum (page 49537) 0 32 18591 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49537x1_2 : Sum (page 49537) 32 32 (-14963) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49537x0_2 : Sum (page 49537) 0 64 3628 := join (a:=0) (n:=32) (m:=32) (z:=18591) (w:=(-14963)) p49537x0_1 p49537x1_2
private theorem p49537x2_3 : Sum (page 49537) 64 32 (-19039) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49537x3_4 : Sum (page 49537) 96 10 13905 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49537x2_4 : Sum (page 49537) 64 42 (-5134) := join (a:=64) (n:=32) (m:=10) (z:=(-19039)) (w:=13905) p49537x2_3 p49537x3_4
private theorem p49537x0_4 : Sum (page 49537) 0 106 (-1506) := join (a:=0) (n:=64) (m:=42) (z:=3628) (w:=(-5134)) p49537x0_2 p49537x2_4
private theorem r49537 : Mixed 49537 49538 := rect_one (certify (K:=185) (blocks:=106) (s:=397) (t:=(-1506)) (by decide +kernel) s49537x0_1 p49537x0_4 (by decide +kernel))
private theorem g49537 : Mixed 49538 49547 := from_sparse (skip_interval (n:=9) (w:=0x20d8201a02358100602) (by decide +kernel))
private theorem s49547x0_1 : Sum (candidate 49547) 1 185 380 := checked (by decide +kernel)
private theorem p49547x0_1 : Sum (page 49547) 0 32 18633 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49547x1_2 : Sum (page 49547) 32 32 (-14956) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49547x0_2 : Sum (page 49547) 0 64 3677 := join (a:=0) (n:=32) (m:=32) (z:=18633) (w:=(-14956)) p49547x0_1 p49547x1_2
private theorem p49547x2_3 : Sum (page 49547) 64 32 (-19057) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49547x3_4 : Sum (page 49547) 96 10 13891 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49547x2_4 : Sum (page 49547) 64 42 (-5166) := join (a:=64) (n:=32) (m:=10) (z:=(-19057)) (w:=13891) p49547x2_3 p49547x3_4
private theorem p49547x0_4 : Sum (page 49547) 0 106 (-1489) := join (a:=0) (n:=64) (m:=42) (z:=3677) (w:=(-5166)) p49547x0_2 p49547x2_4
private theorem r49547 : Mixed 49547 49548 := rect_one (certify (K:=185) (blocks:=106) (s:=380) (t:=(-1489)) (by decide +kernel) s49547x0_1 p49547x0_4 (by decide +kernel))
private theorem g49547 : Mixed 49548 49549 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s49549x0_1 : Sum (candidate 49549) 1 185 391 := checked (by decide +kernel)
private theorem p49549x0_1 : Sum (page 49549) 0 32 18619 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49549x1_2 : Sum (page 49549) 32 32 (-14956) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49549x0_2 : Sum (page 49549) 0 64 3663 := join (a:=0) (n:=32) (m:=32) (z:=18619) (w:=(-14956)) p49549x0_1 p49549x1_2
private theorem p49549x2_3 : Sum (page 49549) 64 32 (-19053) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49549x3_4 : Sum (page 49549) 96 10 13890 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49549x2_4 : Sum (page 49549) 64 42 (-5163) := join (a:=64) (n:=32) (m:=10) (z:=(-19053)) (w:=13890) p49549x2_3 p49549x3_4
private theorem p49549x0_4 : Sum (page 49549) 0 106 (-1500) := join (a:=0) (n:=64) (m:=42) (z:=3663) (w:=(-5163)) p49549x0_2 p49549x2_4
private theorem r49549 : Mixed 49549 49550 := rect_one (certify (K:=185) (blocks:=106) (s:=391) (t:=(-1500)) (by decide +kernel) s49549x0_1 p49549x0_4 (by decide +kernel))
private theorem g49549 : Mixed 49550 49559 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02038400602) (by decide +kernel))
private theorem s49559x0_1 : Sum (candidate 49559) 1 185 447 := checked (by decide +kernel)
private theorem p49559x0_1 : Sum (page 49559) 0 32 18542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49559x1_2 : Sum (page 49559) 32 32 (-14940) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49559x0_2 : Sum (page 49559) 0 64 3602 := join (a:=0) (n:=32) (m:=32) (z:=18542) (w:=(-14940)) p49559x0_1 p49559x1_2
private theorem p49559x2_3 : Sum (page 49559) 64 32 (-19084) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49559x3_4 : Sum (page 49559) 96 10 13926 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49559x2_4 : Sum (page 49559) 64 42 (-5158) := join (a:=64) (n:=32) (m:=10) (z:=(-19084)) (w:=13926) p49559x2_3 p49559x3_4
private theorem p49559x0_4 : Sum (page 49559) 0 106 (-1556) := join (a:=0) (n:=64) (m:=42) (z:=3602) (w:=(-5158)) p49559x0_2 p49559x2_4
private theorem r49559 : Mixed 49559 49560 := rect_one (certify (K:=185) (blocks:=106) (s:=447) (t:=(-1556)) (by decide +kernel) s49559x0_1 p49559x0_4 (by decide +kernel))
private theorem g49559 : Mixed 49560 49597 := from_sparse (skip_interval (n:=37) (w:=0x4028080608328082204018080a1059808120415808160801808b204098080620038080a04048083a08) (by decide +kernel))
private theorem s49597x0_1 : Sum (candidate 49597) 1 185 526 := checked (by decide +kernel)
private theorem p49597x0_1 : Sum (page 49597) 0 32 18543 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49597x1_2 : Sum (page 49597) 32 32 (-14985) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49597x0_2 : Sum (page 49597) 0 64 3558 := join (a:=0) (n:=32) (m:=32) (z:=18543) (w:=(-14985)) p49597x0_1 p49597x1_2
private theorem p49597x2_3 : Sum (page 49597) 64 32 (-19100) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49597x3_4 : Sum (page 49597) 96 10 13907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49597x2_4 : Sum (page 49597) 64 42 (-5193) := join (a:=64) (n:=32) (m:=10) (z:=(-19100)) (w:=13907) p49597x2_3 p49597x3_4
private theorem p49597x0_4 : Sum (page 49597) 0 106 (-1635) := join (a:=0) (n:=64) (m:=42) (z:=3558) (w:=(-5193)) p49597x0_2 p49597x2_4
private theorem r49597 : Mixed 49597 49598 := rect_one (certify (K:=185) (blocks:=106) (s:=526) (t:=(-1635)) (by decide +kernel) s49597x0_1 p49597x0_4 (by decide +kernel))
private theorem g49597 : Mixed 49598 49603 := from_sparse (skip_interval (n:=5) (w:=0x2609003602) (by decide +kernel))
private theorem s49603x0_1 : Sum (candidate 49603) 1 185 518 := checked (by decide +kernel)
private theorem p49603x0_1 : Sum (page 49603) 0 32 18630 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49603x1_2 : Sum (page 49603) 32 32 (-15012) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49603x0_2 : Sum (page 49603) 0 64 3618 := join (a:=0) (n:=32) (m:=32) (z:=18630) (w:=(-15012)) p49603x0_1 p49603x1_2
private theorem p49603x2_3 : Sum (page 49603) 64 32 (-19129) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49603x3_4 : Sum (page 49603) 96 10 13884 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49603x2_4 : Sum (page 49603) 64 42 (-5245) := join (a:=64) (n:=32) (m:=10) (z:=(-19129)) (w:=13884) p49603x2_3 p49603x3_4
private theorem p49603x0_4 : Sum (page 49603) 0 106 (-1627) := join (a:=0) (n:=64) (m:=42) (z:=3618) (w:=(-5245)) p49603x0_2 p49603x2_4
private theorem r49603 : Mixed 49603 49604 := rect_one (certify (K:=185) (blocks:=106) (s:=518) (t:=(-1627)) (by decide +kernel) s49603x0_1 p49603x0_4 (by decide +kernel))
private theorem g49603 : Mixed 49604 49613 := from_sparse (skip_interval (n:=9) (w:=0x4018080e08388080604) (by decide +kernel))
private theorem s49613x0_1 : Sum (candidate 49613) 1 185 485 := checked (by decide +kernel)
private theorem p49613x0_1 : Sum (page 49613) 0 32 18572 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49613x1_2 : Sum (page 49613) 32 32 (-14952) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49613x0_2 : Sum (page 49613) 0 64 3620 := join (a:=0) (n:=32) (m:=32) (z:=18572) (w:=(-14952)) p49613x0_1 p49613x1_2
private theorem p49613x2_3 : Sum (page 49613) 64 32 (-19107) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49613x3_4 : Sum (page 49613) 96 10 13893 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49613x2_4 : Sum (page 49613) 64 42 (-5214) := join (a:=64) (n:=32) (m:=10) (z:=(-19107)) (w:=13893) p49613x2_3 p49613x3_4
private theorem p49613x0_4 : Sum (page 49613) 0 106 (-1594) := join (a:=0) (n:=64) (m:=42) (z:=3620) (w:=(-5214)) p49613x0_2 p49613x2_4
private theorem r49613 : Mixed 49613 49614 := rect_one (certify (K:=185) (blocks:=106) (s:=485) (t:=(-1594)) (by decide +kernel) s49613x0_1 p49613x0_4 (by decide +kernel))
private theorem g49613 : Mixed 49614 49627 := from_sparse (skip_interval (n:=13) (w:=0x23e8200602058107602048400a02) (by decide +kernel))
private theorem s49627x0_1 : Sum (candidate 49627) 1 185 513 := checked (by decide +kernel)
private theorem p49627x0_1 : Sum (page 49627) 0 32 18566 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49627x1_2 : Sum (page 49627) 32 32 (-14954) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49627x0_2 : Sum (page 49627) 0 64 3612 := join (a:=0) (n:=32) (m:=32) (z:=18566) (w:=(-14954)) p49627x0_1 p49627x1_2
private theorem p49627x2_3 : Sum (page 49627) 64 32 (-19128) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49627x3_4 : Sum (page 49627) 96 10 13894 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49627x2_4 : Sum (page 49627) 64 42 (-5234) := join (a:=64) (n:=32) (m:=10) (z:=(-19128)) (w:=13894) p49627x2_3 p49627x3_4
private theorem p49627x0_4 : Sum (page 49627) 0 106 (-1622) := join (a:=0) (n:=64) (m:=42) (z:=3612) (w:=(-5234)) p49627x0_2 p49627x2_4
private theorem r49627 : Mixed 49627 49628 := rect_one (certify (K:=185) (blocks:=106) (s:=513) (t:=(-1622)) (by decide +kernel) s49627x0_1 p49627x0_4 (by decide +kernel))
private theorem g49627 : Mixed 49628 49633 := from_sparse (skip_interval (n:=5) (w:=0x200f8080604) (by decide +kernel))
private theorem s49633x0_1 : Sum (candidate 49633) 1 185 573 := checked (by decide +kernel)
private theorem p49633x0_1 : Sum (page 49633) 0 32 18502 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49633x1_2 : Sum (page 49633) 32 32 (-14939) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49633x0_2 : Sum (page 49633) 0 64 3563 := join (a:=0) (n:=32) (m:=32) (z:=18502) (w:=(-14939)) p49633x0_1 p49633x1_2
private theorem p49633x2_3 : Sum (page 49633) 64 32 (-19123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49633x3_4 : Sum (page 49633) 96 10 13878 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49633x2_4 : Sum (page 49633) 64 42 (-5245) := join (a:=64) (n:=32) (m:=10) (z:=(-19123)) (w:=13878) p49633x2_3 p49633x3_4
private theorem p49633x0_4 : Sum (page 49633) 0 106 (-1682) := join (a:=0) (n:=64) (m:=42) (z:=3563) (w:=(-5245)) p49633x0_2 p49633x2_4
private theorem r49633 : Mixed 49633 49634 := rect_one (certify (K:=185) (blocks:=106) (s:=573) (t:=(-1682)) (by decide +kernel) s49633x0_1 p49633x0_4 (by decide +kernel))
private theorem g49633 : Mixed 49634 49639 := from_sparse (skip_interval (n:=5) (w:=0x2188101202) (by decide +kernel))
private theorem s49639x0_1 : Sum (candidate 49639) 1 185 584 := checked (by decide +kernel)
private theorem p49639x0_1 : Sum (page 49639) 0 32 18499 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49639x1_2 : Sum (page 49639) 32 32 (-14942) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49639x0_2 : Sum (page 49639) 0 64 3557 := join (a:=0) (n:=32) (m:=32) (z:=18499) (w:=(-14942)) p49639x0_1 p49639x1_2
private theorem p49639x2_3 : Sum (page 49639) 64 32 (-19112) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49639x3_4 : Sum (page 49639) 96 10 13862 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49639x2_4 : Sum (page 49639) 64 42 (-5250) := join (a:=64) (n:=32) (m:=10) (z:=(-19112)) (w:=13862) p49639x2_3 p49639x3_4
private theorem p49639x0_4 : Sum (page 49639) 0 106 (-1693) := join (a:=0) (n:=64) (m:=42) (z:=3557) (w:=(-5250)) p49639x0_2 p49639x2_4
private theorem r49639 : Mixed 49639 49640 := rect_one (certify (K:=185) (blocks:=106) (s:=584) (t:=(-1693)) (by decide +kernel) s49639x0_1 p49639x0_4 (by decide +kernel))
private theorem g49639 : Mixed 49640 49663 := from_sparse (skip_interval (n:=23) (w:=0x86a0401808220802808a204038090610018080a04058080608) (by decide +kernel))
private theorem s49663x0_1 : Sum (candidate 49663) 1 185 498 := checked (by decide +kernel)
private theorem p49663x0_1 : Sum (page 49663) 0 32 18571 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49663x1_2 : Sum (page 49663) 32 32 (-14914) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49663x0_2 : Sum (page 49663) 0 64 3657 := join (a:=0) (n:=32) (m:=32) (z:=18571) (w:=(-14914)) p49663x0_1 p49663x1_2
private theorem p49663x2_3 : Sum (page 49663) 64 32 (-19095) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49663x3_4 : Sum (page 49663) 96 10 13831 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49663x2_4 : Sum (page 49663) 64 42 (-5264) := join (a:=64) (n:=32) (m:=10) (z:=(-19095)) (w:=13831) p49663x2_3 p49663x3_4
private theorem p49663x0_4 : Sum (page 49663) 0 106 (-1607) := join (a:=0) (n:=64) (m:=42) (z:=3657) (w:=(-5264)) p49663x0_2 p49663x2_4
private theorem r49663 : Mixed 49663 49664 := rect_one (certify (K:=185) (blocks:=106) (s:=498) (t:=(-1607)) (by decide +kernel) s49663x0_1 p49663x0_4 (by decide +kernel))
private theorem g49663 : Mixed 49664 49667 := from_sparse (skip_interval (n:=3) (w:=0x80661) (by decide +kernel))
private theorem s49667x0_1 : Sum (candidate 49667) 1 185 502 := checked (by decide +kernel)
private theorem p49667x0_1 : Sum (page 49667) 0 32 18591 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49667x1_2 : Sum (page 49667) 32 32 (-14929) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49667x0_2 : Sum (page 49667) 0 64 3662 := join (a:=0) (n:=32) (m:=32) (z:=18591) (w:=(-14929)) p49667x0_1 p49667x1_2
private theorem p49667x2_3 : Sum (page 49667) 64 32 (-19121) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49667x3_4 : Sum (page 49667) 96 10 13848 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p49667x2_4 : Sum (page 49667) 64 42 (-5273) := join (a:=64) (n:=32) (m:=10) (z:=(-19121)) (w:=13848) p49667x2_3 p49667x3_4
private theorem p49667x0_4 : Sum (page 49667) 0 106 (-1611) := join (a:=0) (n:=64) (m:=42) (z:=3662) (w:=(-5273)) p49667x0_2 p49667x2_4
private theorem r49667 : Mixed 49667 49668 := rect_one (certify (K:=185) (blocks:=106) (s:=502) (t:=(-1611)) (by decide +kernel) s49667x0_1 p49667x0_4 (by decide +kernel))
private theorem g49667 : Mixed 49668 49669 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem h0_1 : Mixed 49171 49172 := r49171
private theorem h1_2 : Mixed 49172 49177 := g49171
private theorem h2_3 : Mixed 49177 49178 := r49177
private theorem h1_3 : Mixed 49172 49178 := mixed_join (b:=49177) h1_2 h2_3
private theorem h0_3 : Mixed 49171 49178 := mixed_join (b:=49172) h0_1 h1_3
private theorem h3_4 : Mixed 49178 49193 := g49177
private theorem h4_5 : Mixed 49193 49194 := r49193
private theorem h5_6 : Mixed 49194 49199 := g49193
private theorem h4_6 : Mixed 49193 49199 := mixed_join (b:=49194) h4_5 h5_6
private theorem h3_6 : Mixed 49178 49199 := mixed_join (b:=49193) h3_4 h4_6
private theorem h0_6 : Mixed 49171 49199 := mixed_join (b:=49178) h0_3 h3_6
private theorem h6_7 : Mixed 49199 49200 := r49199
private theorem h7_8 : Mixed 49200 49201 := g49199
private theorem h8_9 : Mixed 49201 49202 := r49201
private theorem h7_9 : Mixed 49200 49202 := mixed_join (b:=49201) h7_8 h8_9
private theorem h6_9 : Mixed 49199 49202 := mixed_join (b:=49200) h6_7 h7_9
private theorem h9_10 : Mixed 49202 49207 := g49201
private theorem h10_11 : Mixed 49207 49208 := r49207
private theorem h11_12 : Mixed 49208 49211 := g49207
private theorem h10_12 : Mixed 49207 49211 := mixed_join (b:=49208) h10_11 h11_12
private theorem h9_12 : Mixed 49202 49211 := mixed_join (b:=49207) h9_10 h10_12
private theorem h6_12 : Mixed 49199 49211 := mixed_join (b:=49202) h6_9 h9_12
private theorem h0_12 : Mixed 49171 49211 := mixed_join (b:=49199) h0_6 h6_12
private theorem h12_13 : Mixed 49211 49212 := r49211
private theorem h13_14 : Mixed 49212 49223 := g49211
private theorem h14_15 : Mixed 49223 49224 := r49223
private theorem h13_15 : Mixed 49212 49224 := mixed_join (b:=49223) h13_14 h14_15
private theorem h12_15 : Mixed 49211 49224 := mixed_join (b:=49212) h12_13 h13_15
private theorem h15_16 : Mixed 49224 49253 := g49223
private theorem h16_17 : Mixed 49253 49254 := r49253
private theorem h17_18 : Mixed 49254 49261 := g49253
private theorem h16_18 : Mixed 49253 49261 := mixed_join (b:=49254) h16_17 h17_18
private theorem h15_18 : Mixed 49224 49261 := mixed_join (b:=49253) h15_16 h16_18
private theorem h12_18 : Mixed 49211 49261 := mixed_join (b:=49224) h12_15 h15_18
private theorem h18_19 : Mixed 49261 49262 := r49261
private theorem h19_20 : Mixed 49262 49277 := g49261
private theorem h20_21 : Mixed 49277 49278 := r49277
private theorem h19_21 : Mixed 49262 49278 := mixed_join (b:=49277) h19_20 h20_21
private theorem h18_21 : Mixed 49261 49278 := mixed_join (b:=49262) h18_19 h19_21
private theorem h21_22 : Mixed 49278 49279 := g49277
private theorem h22_23 : Mixed 49279 49280 := r49279
private theorem h23_24 : Mixed 49280 49297 := g49279
private theorem h22_24 : Mixed 49279 49297 := mixed_join (b:=49280) h22_23 h23_24
private theorem h21_24 : Mixed 49278 49297 := mixed_join (b:=49279) h21_22 h22_24
private theorem h18_24 : Mixed 49261 49297 := mixed_join (b:=49278) h18_21 h21_24
private theorem h12_24 : Mixed 49211 49297 := mixed_join (b:=49261) h12_18 h18_24
private theorem h0_24 : Mixed 49171 49297 := mixed_join (b:=49211) h0_12 h12_24
private theorem h24_25 : Mixed 49297 49298 := r49297
private theorem h25_26 : Mixed 49298 49307 := g49297
private theorem h26_27 : Mixed 49307 49308 := r49307
private theorem h25_27 : Mixed 49298 49308 := mixed_join (b:=49307) h25_26 h26_27
private theorem h24_27 : Mixed 49297 49308 := mixed_join (b:=49298) h24_25 h25_27
private theorem h27_28 : Mixed 49308 49331 := g49307
private theorem h28_29 : Mixed 49331 49332 := r49331
private theorem h29_30 : Mixed 49332 49333 := g49331
private theorem h28_30 : Mixed 49331 49333 := mixed_join (b:=49332) h28_29 h29_30
private theorem h27_30 : Mixed 49308 49333 := mixed_join (b:=49331) h27_28 h28_30
private theorem h24_30 : Mixed 49297 49333 := mixed_join (b:=49308) h24_27 h27_30
private theorem h30_31 : Mixed 49333 49334 := r49333
private theorem h31_32 : Mixed 49334 49339 := g49333
private theorem h32_33 : Mixed 49339 49340 := r49339
private theorem h31_33 : Mixed 49334 49340 := mixed_join (b:=49339) h31_32 h32_33
private theorem h30_33 : Mixed 49333 49340 := mixed_join (b:=49334) h30_31 h31_33
private theorem h33_34 : Mixed 49340 49363 := g49339
private theorem h34_35 : Mixed 49363 49364 := r49363
private theorem h35_36 : Mixed 49364 49367 := g49363
private theorem h34_36 : Mixed 49363 49367 := mixed_join (b:=49364) h34_35 h35_36
private theorem h33_36 : Mixed 49340 49367 := mixed_join (b:=49363) h33_34 h34_36
private theorem h30_36 : Mixed 49333 49367 := mixed_join (b:=49340) h30_33 h33_36
private theorem h24_36 : Mixed 49297 49367 := mixed_join (b:=49333) h24_30 h30_36
private theorem h36_37 : Mixed 49367 49368 := r49367
private theorem h37_38 : Mixed 49368 49369 := g49367
private theorem h38_39 : Mixed 49369 49370 := r49369
private theorem h37_39 : Mixed 49368 49370 := mixed_join (b:=49369) h37_38 h38_39
private theorem h36_39 : Mixed 49367 49370 := mixed_join (b:=49368) h36_37 h37_39
private theorem h39_40 : Mixed 49370 49391 := g49369
private theorem h40_41 : Mixed 49391 49392 := r49391
private theorem h41_42 : Mixed 49392 49393 := g49391
private theorem h40_42 : Mixed 49391 49393 := mixed_join (b:=49392) h40_41 h41_42
private theorem h39_42 : Mixed 49370 49393 := mixed_join (b:=49391) h39_40 h40_42
private theorem h36_42 : Mixed 49367 49393 := mixed_join (b:=49370) h36_39 h39_42
private theorem h42_43 : Mixed 49393 49394 := r49393
private theorem h43_44 : Mixed 49394 49409 := g49393
private theorem h44_45 : Mixed 49409 49410 := r49409
private theorem h43_45 : Mixed 49394 49410 := mixed_join (b:=49409) h43_44 h44_45
private theorem h42_45 : Mixed 49393 49410 := mixed_join (b:=49394) h42_43 h43_45
private theorem h45_46 : Mixed 49410 49411 := g49409
private theorem h46_47 : Mixed 49411 49412 := r49411
private theorem h47_48 : Mixed 49412 49417 := g49411
private theorem h46_48 : Mixed 49411 49417 := mixed_join (b:=49412) h46_47 h47_48
private theorem h45_48 : Mixed 49410 49417 := mixed_join (b:=49411) h45_46 h46_48
private theorem h42_48 : Mixed 49393 49417 := mixed_join (b:=49410) h42_45 h45_48
private theorem h36_48 : Mixed 49367 49417 := mixed_join (b:=49393) h36_42 h42_48
private theorem h24_48 : Mixed 49297 49417 := mixed_join (b:=49367) h24_36 h36_48
private theorem h0_48 : Mixed 49171 49417 := mixed_join (b:=49297) h0_24 h24_48
private theorem h48_49 : Mixed 49417 49418 := r49417
private theorem h49_50 : Mixed 49418 49429 := g49417
private theorem h50_51 : Mixed 49429 49430 := r49429
private theorem h49_51 : Mixed 49418 49430 := mixed_join (b:=49429) h49_50 h50_51
private theorem h48_51 : Mixed 49417 49430 := mixed_join (b:=49418) h48_49 h49_51
private theorem h51_52 : Mixed 49430 49433 := g49429
private theorem h52_53 : Mixed 49433 49434 := r49433
private theorem h53_54 : Mixed 49434 49451 := g49433
private theorem h52_54 : Mixed 49433 49451 := mixed_join (b:=49434) h52_53 h53_54
private theorem h51_54 : Mixed 49430 49451 := mixed_join (b:=49433) h51_52 h52_54
private theorem h48_54 : Mixed 49417 49451 := mixed_join (b:=49430) h48_51 h51_54
private theorem h54_55 : Mixed 49451 49452 := r49451
private theorem h55_56 : Mixed 49452 49459 := g49451
private theorem h56_57 : Mixed 49459 49460 := r49459
private theorem h55_57 : Mixed 49452 49460 := mixed_join (b:=49459) h55_56 h56_57
private theorem h54_57 : Mixed 49451 49460 := mixed_join (b:=49452) h54_55 h55_57
private theorem h57_58 : Mixed 49460 49463 := g49459
private theorem h58_59 : Mixed 49463 49464 := r49463
private theorem h59_60 : Mixed 49464 49477 := g49463
private theorem h58_60 : Mixed 49463 49477 := mixed_join (b:=49464) h58_59 h59_60
private theorem h57_60 : Mixed 49460 49477 := mixed_join (b:=49463) h57_58 h58_60
private theorem h54_60 : Mixed 49451 49477 := mixed_join (b:=49460) h54_57 h57_60
private theorem h48_60 : Mixed 49417 49477 := mixed_join (b:=49451) h48_54 h54_60
private theorem h60_61 : Mixed 49477 49478 := r49477
private theorem h61_62 : Mixed 49478 49481 := g49477
private theorem h62_63 : Mixed 49481 49482 := r49481
private theorem h61_63 : Mixed 49478 49482 := mixed_join (b:=49481) h61_62 h62_63
private theorem h60_63 : Mixed 49477 49482 := mixed_join (b:=49478) h60_61 h61_63
private theorem h63_64 : Mixed 49482 49499 := g49481
private theorem h64_65 : Mixed 49499 49500 := r49499
private theorem h65_66 : Mixed 49500 49523 := g49499
private theorem h64_66 : Mixed 49499 49523 := mixed_join (b:=49500) h64_65 h65_66
private theorem h63_66 : Mixed 49482 49523 := mixed_join (b:=49499) h63_64 h64_66
private theorem h60_66 : Mixed 49477 49523 := mixed_join (b:=49482) h60_63 h63_66
private theorem h66_67 : Mixed 49523 49524 := r49523
private theorem h67_68 : Mixed 49524 49529 := g49523
private theorem h68_69 : Mixed 49529 49530 := r49529
private theorem h67_69 : Mixed 49524 49530 := mixed_join (b:=49529) h67_68 h68_69
private theorem h66_69 : Mixed 49523 49530 := mixed_join (b:=49524) h66_67 h67_69
private theorem h69_70 : Mixed 49530 49531 := g49529
private theorem h70_71 : Mixed 49531 49532 := r49531
private theorem h71_72 : Mixed 49532 49537 := g49531
private theorem h70_72 : Mixed 49531 49537 := mixed_join (b:=49532) h70_71 h71_72
private theorem h69_72 : Mixed 49530 49537 := mixed_join (b:=49531) h69_70 h70_72
private theorem h66_72 : Mixed 49523 49537 := mixed_join (b:=49530) h66_69 h69_72
private theorem h60_72 : Mixed 49477 49537 := mixed_join (b:=49523) h60_66 h66_72
private theorem h48_72 : Mixed 49417 49537 := mixed_join (b:=49477) h48_60 h60_72
private theorem h72_73 : Mixed 49537 49538 := r49537
private theorem h73_74 : Mixed 49538 49547 := g49537
private theorem h74_75 : Mixed 49547 49548 := r49547
private theorem h73_75 : Mixed 49538 49548 := mixed_join (b:=49547) h73_74 h74_75
private theorem h72_75 : Mixed 49537 49548 := mixed_join (b:=49538) h72_73 h73_75
private theorem h75_76 : Mixed 49548 49549 := g49547
private theorem h76_77 : Mixed 49549 49550 := r49549
private theorem h77_78 : Mixed 49550 49559 := g49549
private theorem h76_78 : Mixed 49549 49559 := mixed_join (b:=49550) h76_77 h77_78
private theorem h75_78 : Mixed 49548 49559 := mixed_join (b:=49549) h75_76 h76_78
private theorem h72_78 : Mixed 49537 49559 := mixed_join (b:=49548) h72_75 h75_78
private theorem h78_79 : Mixed 49559 49560 := r49559
private theorem h79_80 : Mixed 49560 49597 := g49559
private theorem h80_81 : Mixed 49597 49598 := r49597
private theorem h79_81 : Mixed 49560 49598 := mixed_join (b:=49597) h79_80 h80_81
private theorem h78_81 : Mixed 49559 49598 := mixed_join (b:=49560) h78_79 h79_81
private theorem h81_82 : Mixed 49598 49603 := g49597
private theorem h82_83 : Mixed 49603 49604 := r49603
private theorem h83_84 : Mixed 49604 49613 := g49603
private theorem h82_84 : Mixed 49603 49613 := mixed_join (b:=49604) h82_83 h83_84
private theorem h81_84 : Mixed 49598 49613 := mixed_join (b:=49603) h81_82 h82_84
private theorem h78_84 : Mixed 49559 49613 := mixed_join (b:=49598) h78_81 h81_84
private theorem h72_84 : Mixed 49537 49613 := mixed_join (b:=49559) h72_78 h78_84
private theorem h84_85 : Mixed 49613 49614 := r49613
private theorem h85_86 : Mixed 49614 49627 := g49613
private theorem h86_87 : Mixed 49627 49628 := r49627
private theorem h85_87 : Mixed 49614 49628 := mixed_join (b:=49627) h85_86 h86_87
private theorem h84_87 : Mixed 49613 49628 := mixed_join (b:=49614) h84_85 h85_87
private theorem h87_88 : Mixed 49628 49633 := g49627
private theorem h88_89 : Mixed 49633 49634 := r49633
private theorem h89_90 : Mixed 49634 49639 := g49633
private theorem h88_90 : Mixed 49633 49639 := mixed_join (b:=49634) h88_89 h89_90
private theorem h87_90 : Mixed 49628 49639 := mixed_join (b:=49633) h87_88 h88_90
private theorem h84_90 : Mixed 49613 49639 := mixed_join (b:=49628) h84_87 h87_90
private theorem h90_91 : Mixed 49639 49640 := r49639
private theorem h91_92 : Mixed 49640 49663 := g49639
private theorem h92_93 : Mixed 49663 49664 := r49663
private theorem h91_93 : Mixed 49640 49664 := mixed_join (b:=49663) h91_92 h92_93
private theorem h90_93 : Mixed 49639 49664 := mixed_join (b:=49640) h90_91 h91_93
private theorem h93_94 : Mixed 49664 49667 := g49663
private theorem h94_95 : Mixed 49667 49668 := r49667
private theorem h95_96 : Mixed 49668 49669 := g49667
private theorem h94_96 : Mixed 49667 49669 := mixed_join (b:=49668) h94_95 h95_96
private theorem h93_96 : Mixed 49664 49669 := mixed_join (b:=49667) h93_94 h94_96
private theorem h90_96 : Mixed 49639 49669 := mixed_join (b:=49664) h90_93 h93_96
private theorem h84_96 : Mixed 49613 49669 := mixed_join (b:=49639) h84_90 h90_96
private theorem h72_96 : Mixed 49537 49669 := mixed_join (b:=49613) h72_84 h84_96
private theorem h48_96 : Mixed 49417 49669 := mixed_join (b:=49537) h48_72 h72_96
private theorem h0_96 : Mixed 49171 49669 := mixed_join (b:=49417) h0_48 h48_96
public theorem rows : Mixed 49171 49669 := h0_96
end ButheNumeric.Rect.RectGroup107
