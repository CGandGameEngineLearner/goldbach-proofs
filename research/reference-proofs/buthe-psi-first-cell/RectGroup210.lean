module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup210
private theorem s104417x0_1 : Sum (candidate 104417) 1 128 (-306) := checked (by decide +kernel)
private theorem p104417x0_1 : Sum (page 104417) 0 32 8799 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104417x1_2 : Sum (page 104417) 32 32 (-7143) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104417x2_3 : Sum (page 104417) 64 9 4411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104417x1_3 : Sum (page 104417) 32 41 (-2732) := join (a:=32) (n:=32) (m:=9) (z:=(-7143)) (w:=4411) p104417x1_2 p104417x2_3
private theorem p104417x0_3 : Sum (page 104417) 0 73 6067 := join (a:=0) (n:=32) (m:=41) (z:=8799) (w:=(-2732)) p104417x0_1 p104417x1_3
private theorem r104417 : Mixed 104417 104418 := rect_one (certify (K:=128) (blocks:=73) (s:=(-306)) (t:=6067) (by decide +kernel) s104417x0_1 p104417x0_3 (by decide +kernel))
private theorem g104417 : Mixed 104418 104459 := from_sparse (skip_interval (n:=41) (w:=0x2018200a022181006024a8cc0e020481026022382006025a8100a020184022020681012020c820f202018106202) (by decide +kernel))
private theorem s104459x0_1 : Sum (candidate 104459) 1 128 (-302) := checked (by decide +kernel)
private theorem p104459x0_1 : Sum (page 104459) 0 32 8801 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104459x1_2 : Sum (page 104459) 32 32 (-7141) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104459x2_3 : Sum (page 104459) 64 9 4403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104459x1_3 : Sum (page 104459) 32 41 (-2738) := join (a:=32) (n:=32) (m:=9) (z:=(-7141)) (w:=4403) p104459x1_2 p104459x2_3
private theorem p104459x0_3 : Sum (page 104459) 0 73 6063 := join (a:=0) (n:=32) (m:=41) (z:=8801) (w:=(-2738)) p104459x0_1 p104459x1_3
private theorem r104459 : Mixed 104459 104460 := rect_one (certify (K:=128) (blocks:=73) (s:=(-302)) (t:=6063) (by decide +kernel) s104459x0_1 p104459x0_3 (by decide +kernel))
private theorem g104459 : Mixed 104460 104471 := from_sparse (skip_interval (n:=11) (w:=0x80604058080a100d8080e04) (by decide +kernel))
private theorem s104471x0_1 : Sum (candidate 104471) 1 128 (-282) := checked (by decide +kernel)
private theorem p104471x0_1 : Sum (page 104471) 0 32 8824 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104471x1_2 : Sum (page 104471) 32 32 (-7183) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104471x2_3 : Sum (page 104471) 64 9 4402 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104471x1_3 : Sum (page 104471) 32 41 (-2781) := join (a:=32) (n:=32) (m:=9) (z:=(-7183)) (w:=4402) p104471x1_2 p104471x2_3
private theorem p104471x0_3 : Sum (page 104471) 0 73 6043 := join (a:=0) (n:=32) (m:=41) (z:=8824) (w:=(-2781)) p104471x0_1 p104471x1_3
private theorem r104471 : Mixed 104471 104472 := rect_one (certify (K:=128) (blocks:=73) (s:=(-282)) (t:=6043) (by decide +kernel) s104471x0_1 p104471x0_3 (by decide +kernel))
private theorem g104471 : Mixed 104472 104473 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s104473x0_1 : Sum (candidate 104473) 1 128 (-277) := checked (by decide +kernel)
private theorem p104473x0_1 : Sum (page 104473) 0 32 8812 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104473x1_2 : Sum (page 104473) 32 32 (-7175) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104473x2_3 : Sum (page 104473) 64 9 4401 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104473x1_3 : Sum (page 104473) 32 41 (-2774) := join (a:=32) (n:=32) (m:=9) (z:=(-7175)) (w:=4401) p104473x1_2 p104473x2_3
private theorem p104473x0_3 : Sum (page 104473) 0 73 6038 := join (a:=0) (n:=32) (m:=41) (z:=8812) (w:=(-2774)) p104473x0_1 p104473x1_3
private theorem r104473 : Mixed 104473 104474 := rect_one (certify (K:=128) (blocks:=73) (s:=(-277)) (t:=6038) (by decide +kernel) s104473x0_1 p104473x0_3 (by decide +kernel))
private theorem g104473 : Mixed 104474 104479 := from_sparse (skip_interval (n:=5) (w:=0x25f8100602) (by decide +kernel))
private theorem s104479x0_1 : Sum (candidate 104479) 1 128 (-269) := checked (by decide +kernel)
private theorem p104479x0_1 : Sum (page 104479) 0 32 8814 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104479x1_2 : Sum (page 104479) 32 32 (-7177) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104479x2_3 : Sum (page 104479) 64 9 4393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104479x1_3 : Sum (page 104479) 32 41 (-2784) := join (a:=32) (n:=32) (m:=9) (z:=(-7177)) (w:=4393) p104479x1_2 p104479x2_3
private theorem p104479x0_3 : Sum (page 104479) 0 73 6030 := join (a:=0) (n:=32) (m:=41) (z:=8814) (w:=(-2784)) p104479x0_1 p104479x1_3
private theorem r104479 : Mixed 104479 104480 := rect_one (certify (K:=128) (blocks:=73) (s:=(-269)) (t:=6030) (by decide +kernel) s104479x0_1 p104479x0_3 (by decide +kernel))
private theorem g104479 : Mixed 104480 104491 := from_sparse (skip_interval (n:=11) (w:=0x80e08018080a04518081220) (by decide +kernel))
private theorem s104491x0_1 : Sum (candidate 104491) 1 128 (-301) := checked (by decide +kernel)
private theorem p104491x0_1 : Sum (page 104491) 0 32 8850 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104491x1_2 : Sum (page 104491) 32 32 (-7180) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104491x2_3 : Sum (page 104491) 64 9 4392 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104491x1_3 : Sum (page 104491) 32 41 (-2788) := join (a:=32) (n:=32) (m:=9) (z:=(-7180)) (w:=4392) p104491x1_2 p104491x2_3
private theorem p104491x0_3 : Sum (page 104491) 0 73 6062 := join (a:=0) (n:=32) (m:=41) (z:=8850) (w:=(-2788)) p104491x0_1 p104491x1_3
private theorem r104491 : Mixed 104491 104492 := rect_one (certify (K:=128) (blocks:=73) (s:=(-301)) (t:=6062) (by decide +kernel) s104491x0_1 p104491x0_3 (by decide +kernel))
private theorem g104491 : Mixed 104492 104513 := from_sparse (skip_interval (n:=21) (w:=0x40018085204068080608038083e0404808a610028080604) (by decide +kernel))
private theorem s104513x0_1 : Sum (candidate 104513) 1 127 (-358) := checked (by decide +kernel)
private theorem p104513x0_1 : Sum (page 104513) 0 32 8769 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104513x1_2 : Sum (page 104513) 32 32 (-7091) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104513x2_3 : Sum (page 104513) 64 9 4396 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104513x1_3 : Sum (page 104513) 32 41 (-2695) := join (a:=32) (n:=32) (m:=9) (z:=(-7091)) (w:=4396) p104513x1_2 p104513x2_3
private theorem p104513x0_3 : Sum (page 104513) 0 73 6074 := join (a:=0) (n:=32) (m:=41) (z:=8769) (w:=(-2695)) p104513x0_1 p104513x1_3
private theorem r104513 : Mixed 104513 104514 := rect_one (certify (K:=127) (blocks:=73) (s:=(-358)) (t:=6074) (by decide +kernel) s104513x0_1 p104513x0_3 (by decide +kernel))
private theorem g104513 : Mixed 104514 104527 := from_sparse (skip_interval (n:=13) (w:=0x20c81006023f82026020d8100a02) (by decide +kernel))
private theorem s104527x0_1 : Sum (candidate 104527) 1 127 (-365) := checked (by decide +kernel)
private theorem p104527x0_1 : Sum (page 104527) 0 32 8778 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104527x1_2 : Sum (page 104527) 32 32 (-7090) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104527x2_3 : Sum (page 104527) 64 9 4393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104527x1_3 : Sum (page 104527) 32 41 (-2697) := join (a:=32) (n:=32) (m:=9) (z:=(-7090)) (w:=4393) p104527x1_2 p104527x2_3
private theorem p104527x0_3 : Sum (page 104527) 0 73 6081 := join (a:=0) (n:=32) (m:=41) (z:=8778) (w:=(-2697)) p104527x0_1 p104527x1_3
private theorem r104527 : Mixed 104527 104528 := rect_one (certify (K:=127) (blocks:=73) (s:=(-365)) (t:=6081) (by decide +kernel) s104527x0_1 p104527x0_3 (by decide +kernel))
private theorem g104527 : Mixed 104528 104537 := from_sparse (skip_interval (n:=9) (w:=0x8048081604038080610) (by decide +kernel))
private theorem s104537x0_1 : Sum (candidate 104537) 1 127 (-376) := checked (by decide +kernel)
private theorem p104537x0_1 : Sum (page 104537) 0 32 8768 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104537x1_2 : Sum (page 104537) 32 32 (-7073) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104537x2_3 : Sum (page 104537) 64 9 4397 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104537x1_3 : Sum (page 104537) 32 41 (-2676) := join (a:=32) (n:=32) (m:=9) (z:=(-7073)) (w:=4397) p104537x1_2 p104537x2_3
private theorem p104537x0_3 : Sum (page 104537) 0 73 6092 := join (a:=0) (n:=32) (m:=41) (z:=8768) (w:=(-2676)) p104537x0_1 p104537x1_3
private theorem r104537 : Mixed 104537 104538 := rect_one (certify (K:=127) (blocks:=73) (s:=(-376)) (t:=6092) (by decide +kernel) s104537x0_1 p104537x0_3 (by decide +kernel))
private theorem g104537 : Mixed 104538 104543 := from_sparse (skip_interval (n:=5) (w:=0x201810d602) (by decide +kernel))
private theorem s104543x0_1 : Sum (candidate 104543) 1 127 (-395) := checked (by decide +kernel)
private theorem p104543x0_1 : Sum (page 104543) 0 32 8772 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104543x1_2 : Sum (page 104543) 32 32 (-7072) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104543x2_3 : Sum (page 104543) 64 9 4411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104543x1_3 : Sum (page 104543) 32 41 (-2661) := join (a:=32) (n:=32) (m:=9) (z:=(-7072)) (w:=4411) p104543x1_2 p104543x2_3
private theorem p104543x0_3 : Sum (page 104543) 0 73 6111 := join (a:=0) (n:=32) (m:=41) (z:=8772) (w:=(-2661)) p104543x0_1 p104543x1_3
private theorem r104543 : Mixed 104543 104544 := rect_one (certify (K:=127) (blocks:=73) (s:=(-395)) (t:=6111) (by decide +kernel) s104543x0_1 p104543x0_3 (by decide +kernel))
private theorem g104543 : Mixed 104544 104549 := from_sparse (skip_interval (n:=5) (w:=0x4018080a20) (by decide +kernel))
private theorem s104549x0_1 : Sum (candidate 104549) 1 127 (-391) := checked (by decide +kernel)
private theorem p104549x0_1 : Sum (page 104549) 0 32 8766 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104549x1_2 : Sum (page 104549) 32 32 (-7075) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104549x2_3 : Sum (page 104549) 64 9 4416 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104549x1_3 : Sum (page 104549) 32 41 (-2659) := join (a:=32) (n:=32) (m:=9) (z:=(-7075)) (w:=4416) p104549x1_2 p104549x2_3
private theorem p104549x0_3 : Sum (page 104549) 0 73 6107 := join (a:=0) (n:=32) (m:=41) (z:=8766) (w:=(-2659)) p104549x0_1 p104549x1_3
private theorem r104549 : Mixed 104549 104550 := rect_one (certify (K:=127) (blocks:=73) (s:=(-391)) (t:=6107) (by decide +kernel) s104549x0_1 p104549x0_3 (by decide +kernel))
private theorem g104549 : Mixed 104550 104551 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s104551x0_1 : Sum (candidate 104551) 1 127 (-402) := checked (by decide +kernel)
private theorem p104551x0_1 : Sum (page 104551) 0 32 8777 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104551x1_2 : Sum (page 104551) 32 32 (-7067) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104551x2_3 : Sum (page 104551) 64 9 4408 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104551x1_3 : Sum (page 104551) 32 41 (-2659) := join (a:=32) (n:=32) (m:=9) (z:=(-7067)) (w:=4408) p104551x1_2 p104551x2_3
private theorem p104551x0_3 : Sum (page 104551) 0 73 6118 := join (a:=0) (n:=32) (m:=41) (z:=8777) (w:=(-2659)) p104551x0_1 p104551x1_3
private theorem r104551 : Mixed 104551 104552 := rect_one (certify (K:=127) (blocks:=73) (s:=(-402)) (t:=6118) (by decide +kernel) s104551x0_1 p104551x0_3 (by decide +kernel))
private theorem g104551 : Mixed 104552 104561 := from_sparse (skip_interval (n:=9) (w:=0x10018082604028081208) (by decide +kernel))
private theorem s104561x0_1 : Sum (candidate 104561) 1 127 (-430) := checked (by decide +kernel)
private theorem p104561x0_1 : Sum (page 104561) 0 32 8784 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104561x1_2 : Sum (page 104561) 32 32 (-7053) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104561x2_3 : Sum (page 104561) 64 9 4415 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104561x1_3 : Sum (page 104561) 32 41 (-2638) := join (a:=32) (n:=32) (m:=9) (z:=(-7053)) (w:=4415) p104561x1_2 p104561x2_3
private theorem p104561x0_3 : Sum (page 104561) 0 73 6146 := join (a:=0) (n:=32) (m:=41) (z:=8784) (w:=(-2638)) p104561x0_1 p104561x1_3
private theorem r104561 : Mixed 104561 104562 := rect_one (certify (K:=127) (blocks:=73) (s:=(-430)) (t:=6146) (by decide +kernel) s104561x0_1 p104561x0_3 (by decide +kernel))
private theorem g104561 : Mixed 104562 104579 := from_sparse (skip_interval (n:=17) (w:=0x201a00320203810a2021a8202202018103e02) (by decide +kernel))
private theorem s104579x0_1 : Sum (candidate 104579) 1 127 (-468) := checked (by decide +kernel)
private theorem p104579x0_1 : Sum (page 104579) 0 32 8819 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104579x1_2 : Sum (page 104579) 32 32 (-7046) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104579x2_3 : Sum (page 104579) 64 9 4411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104579x1_3 : Sum (page 104579) 32 41 (-2635) := join (a:=32) (n:=32) (m:=9) (z:=(-7046)) (w:=4411) p104579x1_2 p104579x2_3
private theorem p104579x0_3 : Sum (page 104579) 0 73 6184 := join (a:=0) (n:=32) (m:=41) (z:=8819) (w:=(-2635)) p104579x0_1 p104579x1_3
private theorem r104579 : Mixed 104579 104580 := rect_one (certify (K:=127) (blocks:=73) (s:=(-468)) (t:=6184) (by decide +kernel) s104579x0_1 p104579x0_3 (by decide +kernel))
private theorem g104579 : Mixed 104580 104593 := from_sparse (skip_interval (n:=13) (w:=0x10148081204038080a08018082e04) (by decide +kernel))
private theorem s104593x0_1 : Sum (candidate 104593) 1 127 (-498) := checked (by decide +kernel)
private theorem p104593x0_1 : Sum (page 104593) 0 32 8830 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104593x1_2 : Sum (page 104593) 32 32 (-7025) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104593x2_3 : Sum (page 104593) 64 9 4409 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104593x1_3 : Sum (page 104593) 32 41 (-2616) := join (a:=32) (n:=32) (m:=9) (z:=(-7025)) (w:=4409) p104593x1_2 p104593x2_3
private theorem p104593x0_3 : Sum (page 104593) 0 73 6214 := join (a:=0) (n:=32) (m:=41) (z:=8830) (w:=(-2616)) p104593x0_1 p104593x1_3
private theorem r104593 : Mixed 104593 104594 := rect_one (certify (K:=127) (blocks:=73) (s:=(-498)) (t:=6214) (by decide +kernel) s104593x0_1 p104593x0_3 (by decide +kernel))
private theorem g104593 : Mixed 104594 104597 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s104597x0_1 : Sum (candidate 104597) 1 127 (-509) := checked (by decide +kernel)
private theorem p104597x0_1 : Sum (page 104597) 0 32 8838 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104597x1_2 : Sum (page 104597) 32 32 (-7024) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104597x2_3 : Sum (page 104597) 64 9 4411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104597x1_3 : Sum (page 104597) 32 41 (-2613) := join (a:=32) (n:=32) (m:=9) (z:=(-7024)) (w:=4411) p104597x1_2 p104597x2_3
private theorem p104597x0_3 : Sum (page 104597) 0 73 6225 := join (a:=0) (n:=32) (m:=41) (z:=8838) (w:=(-2613)) p104597x0_1 p104597x1_3
private theorem r104597 : Mixed 104597 104598 := rect_one (certify (K:=127) (blocks:=73) (s:=(-509)) (t:=6225) (by decide +kernel) s104597x0_1 p104597x0_3 (by decide +kernel))
private theorem g104597 : Mixed 104598 104623 := from_sparse (skip_interval (n:=25) (w:=0x2058100602748200a02018115202248801202028103a02018201602) (by decide +kernel))
private theorem s104623x0_1 : Sum (candidate 104623) 1 127 (-503) := checked (by decide +kernel)
private theorem p104623x0_1 : Sum (page 104623) 0 32 8804 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104623x1_2 : Sum (page 104623) 32 32 (-7007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104623x2_3 : Sum (page 104623) 64 9 4422 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104623x1_3 : Sum (page 104623) 32 41 (-2585) := join (a:=32) (n:=32) (m:=9) (z:=(-7007)) (w:=4422) p104623x1_2 p104623x2_3
private theorem p104623x0_3 : Sum (page 104623) 0 73 6219 := join (a:=0) (n:=32) (m:=41) (z:=8804) (w:=(-2585)) p104623x0_1 p104623x1_3
private theorem r104623 : Mixed 104623 104624 := rect_one (certify (K:=127) (blocks:=73) (s:=(-503)) (t:=6219) (by decide +kernel) s104623x0_1 p104623x0_3 (by decide +kernel))
private theorem g104623 : Mixed 104624 104639 := from_sparse (skip_interval (n:=15) (w:=0x80604028082608018080e040b8083610) (by decide +kernel))
private theorem s104639x0_1 : Sum (candidate 104639) 1 127 (-480) := checked (by decide +kernel)
private theorem p104639x0_1 : Sum (page 104639) 0 32 8792 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104639x1_2 : Sum (page 104639) 32 32 (-7014) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104639x2_3 : Sum (page 104639) 64 9 4418 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104639x1_3 : Sum (page 104639) 32 41 (-2596) := join (a:=32) (n:=32) (m:=9) (z:=(-7014)) (w:=4418) p104639x1_2 p104639x2_3
private theorem p104639x0_3 : Sum (page 104639) 0 73 6196 := join (a:=0) (n:=32) (m:=41) (z:=8792) (w:=(-2596)) p104639x0_1 p104639x1_3
private theorem r104639 : Mixed 104639 104640 := rect_one (certify (K:=127) (blocks:=73) (s:=(-480)) (t:=6196) (by decide +kernel) s104639x0_1 p104639x0_3 (by decide +kernel))
private theorem g104639 : Mixed 104640 104651 := from_sparse (skip_interval (n:=11) (w:=0x80608718080a040480a1a40) (by decide +kernel))
private theorem s104651x0_1 : Sum (candidate 104651) 1 127 (-466) := checked (by decide +kernel)
private theorem p104651x0_1 : Sum (page 104651) 0 32 8774 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104651x1_2 : Sum (page 104651) 32 32 (-7025) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104651x2_3 : Sum (page 104651) 64 9 4433 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104651x1_3 : Sum (page 104651) 32 41 (-2592) := join (a:=32) (n:=32) (m:=9) (z:=(-7025)) (w:=4433) p104651x1_2 p104651x2_3
private theorem p104651x0_3 : Sum (page 104651) 0 73 6182 := join (a:=0) (n:=32) (m:=41) (z:=8774) (w:=(-2592)) p104651x0_1 p104651x1_3
private theorem r104651 : Mixed 104651 104652 := rect_one (certify (K:=127) (blocks:=73) (s:=(-466)) (t:=6182) (by decide +kernel) s104651x0_1 p104651x0_3 (by decide +kernel))
private theorem g104651 : Mixed 104652 104659 := from_sparse (skip_interval (n:=7) (w:=0x80e1001809ca04) (by decide +kernel))
private theorem s104659x0_1 : Sum (candidate 104659) 1 127 (-443) := checked (by decide +kernel)
private theorem p104659x0_1 : Sum (page 104659) 0 32 8773 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104659x1_2 : Sum (page 104659) 32 32 (-7045) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104659x2_3 : Sum (page 104659) 64 9 4431 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104659x1_3 : Sum (page 104659) 32 41 (-2614) := join (a:=32) (n:=32) (m:=9) (z:=(-7045)) (w:=4431) p104659x1_2 p104659x2_3
private theorem p104659x0_3 : Sum (page 104659) 0 73 6159 := join (a:=0) (n:=32) (m:=41) (z:=8773) (w:=(-2614)) p104659x0_1 p104659x1_3
private theorem r104659 : Mixed 104659 104660 := rect_one (certify (K:=127) (blocks:=73) (s:=(-443)) (t:=6159) (by decide +kernel) s104659x0_1 p104659x0_3 (by decide +kernel))
private theorem g104659 : Mixed 104660 104677 := from_sparse (skip_interval (n:=17) (w:=0x40c8080620038082204018080a08068081204) (by decide +kernel))
private theorem s104677x0_1 : Sum (candidate 104677) 1 127 (-424) := checked (by decide +kernel)
private theorem p104677x0_1 : Sum (page 104677) 0 32 8785 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104677x1_2 : Sum (page 104677) 32 32 (-7068) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104677x2_3 : Sum (page 104677) 64 9 4423 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104677x1_3 : Sum (page 104677) 32 41 (-2645) := join (a:=32) (n:=32) (m:=9) (z:=(-7068)) (w:=4423) p104677x1_2 p104677x2_3
private theorem p104677x0_3 : Sum (page 104677) 0 73 6140 := join (a:=0) (n:=32) (m:=41) (z:=8785) (w:=(-2645)) p104677x0_1 p104677x1_3
private theorem r104677 : Mixed 104677 104678 := rect_one (certify (K:=127) (blocks:=73) (s:=(-424)) (t:=6140) (by decide +kernel) s104677x0_1 p104677x0_3 (by decide +kernel))
private theorem g104677 : Mixed 104678 104681 := from_sparse (skip_interval (n:=3) (w:=0x203602) (by decide +kernel))
private theorem s104681x0_1 : Sum (candidate 104681) 1 127 (-437) := checked (by decide +kernel)
private theorem p104681x0_1 : Sum (page 104681) 0 32 8803 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104681x1_2 : Sum (page 104681) 32 32 (-7077) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104681x2_3 : Sum (page 104681) 64 9 4427 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104681x1_3 : Sum (page 104681) 32 41 (-2650) := join (a:=32) (n:=32) (m:=9) (z:=(-7077)) (w:=4427) p104681x1_2 p104681x2_3
private theorem p104681x0_3 : Sum (page 104681) 0 73 6153 := join (a:=0) (n:=32) (m:=41) (z:=8803) (w:=(-2650)) p104681x0_1 p104681x1_3
private theorem r104681 : Mixed 104681 104682 := rect_one (certify (K:=127) (blocks:=73) (s:=(-437)) (t:=6153) (by decide +kernel) s104681x0_1 p104681x0_3 (by decide +kernel))
private theorem g104681 : Mixed 104682 104683 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s104683x0_1 : Sum (candidate 104683) 1 127 (-434) := checked (by decide +kernel)
private theorem p104683x0_1 : Sum (page 104683) 0 32 8795 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104683x1_2 : Sum (page 104683) 32 32 (-7077) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104683x2_3 : Sum (page 104683) 64 9 4432 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104683x1_3 : Sum (page 104683) 32 41 (-2645) := join (a:=32) (n:=32) (m:=9) (z:=(-7077)) (w:=4432) p104683x1_2 p104683x2_3
private theorem p104683x0_3 : Sum (page 104683) 0 73 6150 := join (a:=0) (n:=32) (m:=41) (z:=8795) (w:=(-2645)) p104683x0_1 p104683x1_3
private theorem r104683 : Mixed 104683 104684 := rect_one (certify (K:=127) (blocks:=73) (s:=(-434)) (t:=6150) (by decide +kernel) s104683x0_1 p104683x0_3 (by decide +kernel))
private theorem g104683 : Mixed 104684 104693 := from_sparse (skip_interval (n:=9) (w:=0x4018081a10058080604) (by decide +kernel))
private theorem s104693x0_1 : Sum (candidate 104693) 1 127 (-434) := checked (by decide +kernel)
private theorem p104693x0_1 : Sum (page 104693) 0 32 8785 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104693x1_2 : Sum (page 104693) 32 32 (-7074) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104693x2_3 : Sum (page 104693) 64 9 4439 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104693x1_3 : Sum (page 104693) 32 41 (-2635) := join (a:=32) (n:=32) (m:=9) (z:=(-7074)) (w:=4439) p104693x1_2 p104693x2_3
private theorem p104693x0_3 : Sum (page 104693) 0 73 6150 := join (a:=0) (n:=32) (m:=41) (z:=8785) (w:=(-2635)) p104693x0_1 p104693x1_3
private theorem r104693 : Mixed 104693 104694 := rect_one (certify (K:=127) (blocks:=73) (s:=(-434)) (t:=6150) (by decide +kernel) s104693x0_1 p104693x0_3 (by decide +kernel))
private theorem g104693 : Mixed 104694 104701 := from_sparse (skip_interval (n:=7) (w:=0x100e02048200a02) (by decide +kernel))
private theorem s104701x0_1 : Sum (candidate 104701) 1 127 (-418) := checked (by decide +kernel)
private theorem p104701x0_1 : Sum (page 104701) 0 32 8769 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104701x1_2 : Sum (page 104701) 32 32 (-7075) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104701x2_3 : Sum (page 104701) 64 9 4440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104701x1_3 : Sum (page 104701) 32 41 (-2635) := join (a:=32) (n:=32) (m:=9) (z:=(-7075)) (w:=4440) p104701x1_2 p104701x2_3
private theorem p104701x0_3 : Sum (page 104701) 0 73 6134 := join (a:=0) (n:=32) (m:=41) (z:=8769) (w:=(-2635)) p104701x0_1 p104701x1_3
private theorem r104701 : Mixed 104701 104702 := rect_one (certify (K:=127) (blocks:=73) (s:=(-418)) (t:=6134) (by decide +kernel) s104701x0_1 p104701x0_3 (by decide +kernel))
private theorem g104701 : Mixed 104702 104707 := from_sparse (skip_interval (n:=5) (w:=0x202c000602) (by decide +kernel))
private theorem s104707x0_1 : Sum (candidate 104707) 1 127 (-426) := checked (by decide +kernel)
private theorem p104707x0_1 : Sum (page 104707) 0 32 8777 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104707x1_2 : Sum (page 104707) 32 32 (-7070) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104707x2_3 : Sum (page 104707) 64 9 4435 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104707x1_3 : Sum (page 104707) 32 41 (-2635) := join (a:=32) (n:=32) (m:=9) (z:=(-7070)) (w:=4435) p104707x1_2 p104707x2_3
private theorem p104707x0_3 : Sum (page 104707) 0 73 6142 := join (a:=0) (n:=32) (m:=41) (z:=8777) (w:=(-2635)) p104707x0_1 p104707x1_3
private theorem r104707 : Mixed 104707 104708 := rect_one (certify (K:=127) (blocks:=73) (s:=(-426)) (t:=6142) (by decide +kernel) s104707x0_1 p104707x0_3 (by decide +kernel))
private theorem g104707 : Mixed 104708 104711 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s104711x0_1 : Sum (candidate 104711) 1 127 (-432) := checked (by decide +kernel)
private theorem p104711x0_1 : Sum (page 104711) 0 32 8774 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104711x1_2 : Sum (page 104711) 32 32 (-7061) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104711x2_3 : Sum (page 104711) 64 9 4435 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104711x1_3 : Sum (page 104711) 32 41 (-2626) := join (a:=32) (n:=32) (m:=9) (z:=(-7061)) (w:=4435) p104711x1_2 p104711x2_3
private theorem p104711x0_3 : Sum (page 104711) 0 73 6148 := join (a:=0) (n:=32) (m:=41) (z:=8774) (w:=(-2626)) p104711x0_1 p104711x1_3
private theorem r104711 : Mixed 104711 104712 := rect_one (certify (K:=127) (blocks:=73) (s:=(-432)) (t:=6148) (by decide +kernel) s104711x0_1 p104711x0_3 (by decide +kernel))
private theorem g104711 : Mixed 104712 104717 := from_sparse (skip_interval (n:=5) (w:=0x4048086208) (by decide +kernel))
private theorem s104717x0_1 : Sum (candidate 104717) 1 127 (-450) := checked (by decide +kernel)
private theorem p104717x0_1 : Sum (page 104717) 0 32 8786 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104717x1_2 : Sum (page 104717) 32 32 (-7055) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104717x2_3 : Sum (page 104717) 64 9 4435 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104717x1_3 : Sum (page 104717) 32 41 (-2620) := join (a:=32) (n:=32) (m:=9) (z:=(-7055)) (w:=4435) p104717x1_2 p104717x2_3
private theorem p104717x0_3 : Sum (page 104717) 0 73 6166 := join (a:=0) (n:=32) (m:=41) (z:=8786) (w:=(-2620)) p104717x0_1 p104717x1_3
private theorem r104717 : Mixed 104717 104718 := rect_one (certify (K:=127) (blocks:=73) (s:=(-450)) (t:=6166) (by decide +kernel) s104717x0_1 p104717x0_3 (by decide +kernel))
private theorem g104717 : Mixed 104718 104723 := from_sparse (skip_interval (n:=5) (w:=0x2018402e02) (by decide +kernel))
private theorem s104723x0_1 : Sum (candidate 104723) 1 127 (-463) := checked (by decide +kernel)
private theorem p104723x0_1 : Sum (page 104723) 0 32 8785 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104723x1_2 : Sum (page 104723) 32 32 (-7043) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104723x2_3 : Sum (page 104723) 64 9 4437 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104723x1_3 : Sum (page 104723) 32 41 (-2606) := join (a:=32) (n:=32) (m:=9) (z:=(-7043)) (w:=4437) p104723x1_2 p104723x2_3
private theorem p104723x0_3 : Sum (page 104723) 0 73 6179 := join (a:=0) (n:=32) (m:=41) (z:=8785) (w:=(-2606)) p104723x0_1 p104723x1_3
private theorem r104723 : Mixed 104723 104724 := rect_one (certify (K:=127) (blocks:=73) (s:=(-463)) (t:=6179) (by decide +kernel) s104723x0_1 p104723x0_3 (by decide +kernel))
private theorem g104723 : Mixed 104724 104729 := from_sparse (skip_interval (n:=5) (w:=0x8018083204) (by decide +kernel))
private theorem s104729x0_1 : Sum (candidate 104729) 1 127 (-460) := checked (by decide +kernel)
private theorem p104729x0_1 : Sum (page 104729) 0 32 8765 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104729x1_2 : Sum (page 104729) 32 32 (-7029) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104729x2_3 : Sum (page 104729) 64 9 4440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104729x1_3 : Sum (page 104729) 32 41 (-2589) := join (a:=32) (n:=32) (m:=9) (z:=(-7029)) (w:=4440) p104729x1_2 p104729x2_3
private theorem p104729x0_3 : Sum (page 104729) 0 73 6176 := join (a:=0) (n:=32) (m:=41) (z:=8765) (w:=(-2589)) p104729x0_1 p104729x1_3
private theorem r104729 : Mixed 104729 104730 := rect_one (certify (K:=127) (blocks:=73) (s:=(-460)) (t:=6176) (by decide +kernel) s104729x0_1 p104729x0_3 (by decide +kernel))
private theorem g104729 : Mixed 104730 104743 := from_sparse (skip_interval (n:=13) (w:=0x2038100602088800a02798101602) (by decide +kernel))
private theorem s104743x0_1 : Sum (candidate 104743) 1 127 (-489) := checked (by decide +kernel)
private theorem p104743x0_1 : Sum (page 104743) 0 32 8762 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104743x1_2 : Sum (page 104743) 32 32 (-6991) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104743x2_3 : Sum (page 104743) 64 9 4434 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104743x1_3 : Sum (page 104743) 32 41 (-2557) := join (a:=32) (n:=32) (m:=9) (z:=(-6991)) (w:=4434) p104743x1_2 p104743x2_3
private theorem p104743x0_3 : Sum (page 104743) 0 73 6205 := join (a:=0) (n:=32) (m:=41) (z:=8762) (w:=(-2557)) p104743x0_1 p104743x1_3
private theorem r104743 : Mixed 104743 104744 := rect_one (certify (K:=127) (blocks:=73) (s:=(-489)) (t:=6205) (by decide +kernel) s104743x0_1 p104743x0_3 (by decide +kernel))
private theorem g104743 : Mixed 104744 104759 := from_sparse (skip_interval (n:=15) (w:=0x8060402808161004808da04098080608) (by decide +kernel))
private theorem s104759x0_1 : Sum (candidate 104759) 1 127 (-409) := checked (by decide +kernel)
private theorem p104759x0_1 : Sum (page 104759) 0 32 8765 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104759x1_2 : Sum (page 104759) 32 32 (-7072) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104759x2_3 : Sum (page 104759) 64 9 4432 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104759x1_3 : Sum (page 104759) 32 41 (-2640) := join (a:=32) (n:=32) (m:=9) (z:=(-7072)) (w:=4432) p104759x1_2 p104759x2_3
private theorem p104759x0_3 : Sum (page 104759) 0 73 6125 := join (a:=0) (n:=32) (m:=41) (z:=8765) (w:=(-2640)) p104759x0_1 p104759x1_3
private theorem r104759 : Mixed 104759 104760 := rect_one (certify (K:=127) (blocks:=73) (s:=(-409)) (t:=6125) (by decide +kernel) s104759x0_1 p104759x0_3 (by decide +kernel))
private theorem g104759 : Mixed 104760 104761 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s104761x0_1 : Sum (candidate 104761) 1 127 (-397) := checked (by decide +kernel)
private theorem p104761x0_1 : Sum (page 104761) 0 32 8762 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104761x1_2 : Sum (page 104761) 32 32 (-7080) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104761x2_3 : Sum (page 104761) 64 9 4431 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104761x1_3 : Sum (page 104761) 32 41 (-2649) := join (a:=32) (n:=32) (m:=9) (z:=(-7080)) (w:=4431) p104761x1_2 p104761x2_3
private theorem p104761x0_3 : Sum (page 104761) 0 73 6113 := join (a:=0) (n:=32) (m:=41) (z:=8762) (w:=(-2649)) p104761x0_1 p104761x1_3
private theorem r104761 : Mixed 104761 104762 := rect_one (certify (K:=127) (blocks:=73) (s:=(-397)) (t:=6113) (by decide +kernel) s104761x0_1 p104761x0_3 (by decide +kernel))
private theorem g104761 : Mixed 104762 104773 := from_sparse (skip_interval (n:=11) (w:=0x102202049001a02028100602) (by decide +kernel))
private theorem s104773x0_1 : Sum (candidate 104773) 1 127 (-410) := checked (by decide +kernel)
private theorem p104773x0_1 : Sum (page 104773) 0 32 8729 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104773x1_2 : Sum (page 104773) 32 32 (-7041) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104773x2_3 : Sum (page 104773) 64 9 4438 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104773x1_3 : Sum (page 104773) 32 41 (-2603) := join (a:=32) (n:=32) (m:=9) (z:=(-7041)) (w:=4438) p104773x1_2 p104773x2_3
private theorem p104773x0_3 : Sum (page 104773) 0 73 6126 := join (a:=0) (n:=32) (m:=41) (z:=8729) (w:=(-2603)) p104773x0_1 p104773x1_3
private theorem r104773 : Mixed 104773 104774 := rect_one (certify (K:=127) (blocks:=73) (s:=(-410)) (t:=6126) (by decide +kernel) s104773x0_1 p104773x0_3 (by decide +kernel))
private theorem g104773 : Mixed 104774 104779 := from_sparse (skip_interval (n:=5) (w:=0x20e8200602) (by decide +kernel))
private theorem s104779x0_1 : Sum (candidate 104779) 1 127 (-404) := checked (by decide +kernel)
private theorem p104779x0_1 : Sum (page 104779) 0 32 8734 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104779x1_2 : Sum (page 104779) 32 32 (-7051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104779x2_3 : Sum (page 104779) 64 9 4437 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104779x1_3 : Sum (page 104779) 32 41 (-2614) := join (a:=32) (n:=32) (m:=9) (z:=(-7051)) (w:=4437) p104779x1_2 p104779x2_3
private theorem p104779x0_3 : Sum (page 104779) 0 73 6120 := join (a:=0) (n:=32) (m:=41) (z:=8734) (w:=(-2614)) p104779x0_1 p104779x1_3
private theorem r104779 : Mixed 104779 104780 := rect_one (certify (K:=127) (blocks:=73) (s:=(-404)) (t:=6120) (by decide +kernel) s104779x0_1 p104779x0_3 (by decide +kernel))
private theorem g104779 : Mixed 104780 104789 := from_sparse (skip_interval (n:=9) (w:=0x40d8080a10038080604) (by decide +kernel))
private theorem s104789x0_1 : Sum (candidate 104789) 1 127 (-402) := checked (by decide +kernel)
private theorem p104789x0_1 : Sum (page 104789) 0 32 8782 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104789x1_2 : Sum (page 104789) 32 32 (-7086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104789x2_3 : Sum (page 104789) 64 9 4422 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104789x1_3 : Sum (page 104789) 32 41 (-2664) := join (a:=32) (n:=32) (m:=9) (z:=(-7086)) (w:=4422) p104789x1_2 p104789x2_3
private theorem p104789x0_3 : Sum (page 104789) 0 73 6118 := join (a:=0) (n:=32) (m:=41) (z:=8782) (w:=(-2664)) p104789x0_1 p104789x1_3
private theorem r104789 : Mixed 104789 104790 := rect_one (certify (K:=127) (blocks:=73) (s:=(-402)) (t:=6118) (by decide +kernel) s104789x0_1 p104789x0_3 (by decide +kernel))
private theorem g104789 : Mixed 104790 104801 := from_sparse (skip_interval (n:=11) (w:=0x800602038100a02018205602) (by decide +kernel))
private theorem s104801x0_1 : Sum (candidate 104801) 1 127 (-426) := checked (by decide +kernel)
private theorem p104801x0_1 : Sum (page 104801) 0 32 8846 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104801x1_2 : Sum (page 104801) 32 32 (-7133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104801x2_3 : Sum (page 104801) 64 9 4429 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104801x1_3 : Sum (page 104801) 32 41 (-2704) := join (a:=32) (n:=32) (m:=9) (z:=(-7133)) (w:=4429) p104801x1_2 p104801x2_3
private theorem p104801x0_3 : Sum (page 104801) 0 73 6142 := join (a:=0) (n:=32) (m:=41) (z:=8846) (w:=(-2704)) p104801x0_1 p104801x1_3
private theorem r104801 : Mixed 104801 104802 := rect_one (certify (K:=127) (blocks:=73) (s:=(-426)) (t:=6142) (by decide +kernel) s104801x0_1 p104801x0_3 (by decide +kernel))
private theorem g104801 : Mixed 104802 104803 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s104803x0_1 : Sum (candidate 104803) 1 127 (-426) := checked (by decide +kernel)
private theorem p104803x0_1 : Sum (page 104803) 0 32 8840 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104803x1_2 : Sum (page 104803) 32 32 (-7132) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104803x2_3 : Sum (page 104803) 64 9 4434 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104803x1_3 : Sum (page 104803) 32 41 (-2698) := join (a:=32) (n:=32) (m:=9) (z:=(-7132)) (w:=4434) p104803x1_2 p104803x2_3
private theorem p104803x0_3 : Sum (page 104803) 0 73 6142 := join (a:=0) (n:=32) (m:=41) (z:=8840) (w:=(-2698)) p104803x0_1 p104803x1_3
private theorem r104803 : Mixed 104803 104804 := rect_one (certify (K:=127) (blocks:=73) (s:=(-426)) (t:=6142) (by decide +kernel) s104803x0_1 p104803x0_3 (by decide +kernel))
private theorem g104803 : Mixed 104804 104827 := from_sparse (skip_interval (n:=23) (w:=0x83208048084a040580806100280a32040180946089b8081204) (by decide +kernel))
private theorem s104827x0_1 : Sum (candidate 104827) 1 127 (-402) := checked (by decide +kernel)
private theorem p104827x0_1 : Sum (page 104827) 0 32 8799 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104827x1_2 : Sum (page 104827) 32 32 (-7106) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104827x2_3 : Sum (page 104827) 64 9 4425 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104827x1_3 : Sum (page 104827) 32 41 (-2681) := join (a:=32) (n:=32) (m:=9) (z:=(-7106)) (w:=4425) p104827x1_2 p104827x2_3
private theorem p104827x0_3 : Sum (page 104827) 0 73 6118 := join (a:=0) (n:=32) (m:=41) (z:=8799) (w:=(-2681)) p104827x0_1 p104827x1_3
private theorem r104827 : Mixed 104827 104828 := rect_one (certify (K:=127) (blocks:=73) (s:=(-402)) (t:=6118) (by decide +kernel) s104827x0_1 p104827x0_3 (by decide +kernel))
private theorem g104827 : Mixed 104828 104831 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s104831x0_1 : Sum (candidate 104831) 1 127 (-418) := checked (by decide +kernel)
private theorem p104831x0_1 : Sum (page 104831) 0 32 8808 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104831x1_2 : Sum (page 104831) 32 32 (-7100) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104831x2_3 : Sum (page 104831) 64 9 4426 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104831x1_3 : Sum (page 104831) 32 41 (-2674) := join (a:=32) (n:=32) (m:=9) (z:=(-7100)) (w:=4426) p104831x1_2 p104831x2_3
private theorem p104831x0_3 : Sum (page 104831) 0 73 6134 := join (a:=0) (n:=32) (m:=41) (z:=8808) (w:=(-2674)) p104831x0_1 p104831x1_3
private theorem r104831 : Mixed 104831 104832 := rect_one (certify (K:=127) (blocks:=73) (s:=(-418)) (t:=6134) (by decide +kernel) s104831x0_1 p104831x0_3 (by decide +kernel))
private theorem g104831 : Mixed 104832 104849 := from_sparse (skip_interval (n:=17) (w:=0x10018080a041d8083608038085204018089e80) (by decide +kernel))
private theorem s104849x0_1 : Sum (candidate 104849) 1 127 (-414) := checked (by decide +kernel)
private theorem p104849x0_1 : Sum (page 104849) 0 32 8779 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104849x1_2 : Sum (page 104849) 32 32 (-7083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104849x2_3 : Sum (page 104849) 64 9 4434 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104849x1_3 : Sum (page 104849) 32 41 (-2649) := join (a:=32) (n:=32) (m:=9) (z:=(-7083)) (w:=4434) p104849x1_2 p104849x2_3
private theorem p104849x0_3 : Sum (page 104849) 0 73 6130 := join (a:=0) (n:=32) (m:=41) (z:=8779) (w:=(-2649)) p104849x0_1 p104849x1_3
private theorem r104849 : Mixed 104849 104850 := rect_one (certify (K:=127) (blocks:=73) (s:=(-414)) (t:=6130) (by decide +kernel) s104849x0_1 p104849x0_3 (by decide +kernel))
private theorem g104849 : Mixed 104850 104851 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s104851x0_1 : Sum (candidate 104851) 1 127 (-422) := checked (by decide +kernel)
private theorem p104851x0_1 : Sum (page 104851) 0 32 8784 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104851x1_2 : Sum (page 104851) 32 32 (-7076) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104851x2_3 : Sum (page 104851) 64 9 4430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104851x1_3 : Sum (page 104851) 32 41 (-2646) := join (a:=32) (n:=32) (m:=9) (z:=(-7076)) (w:=4430) p104851x1_2 p104851x2_3
private theorem p104851x0_3 : Sum (page 104851) 0 73 6138 := join (a:=0) (n:=32) (m:=41) (z:=8784) (w:=(-2646)) p104851x0_1 p104851x1_3
private theorem r104851 : Mixed 104851 104852 := rect_one (certify (K:=127) (blocks:=73) (s:=(-422)) (t:=6138) (by decide +kernel) s104851x0_1 p104851x0_3 (by decide +kernel))
private theorem g104851 : Mixed 104852 104869 := from_sparse (skip_interval (n:=17) (w:=0x4038080620058082604048082e08028080604) (by decide +kernel))
private theorem s104869x0_1 : Sum (candidate 104869) 1 127 (-449) := checked (by decide +kernel)
private theorem p104869x0_1 : Sum (page 104869) 0 32 8799 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104869x1_2 : Sum (page 104869) 32 32 (-7058) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104869x2_3 : Sum (page 104869) 64 9 4424 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104869x1_3 : Sum (page 104869) 32 41 (-2634) := join (a:=32) (n:=32) (m:=9) (z:=(-7058)) (w:=4424) p104869x1_2 p104869x2_3
private theorem p104869x0_3 : Sum (page 104869) 0 73 6165 := join (a:=0) (n:=32) (m:=41) (z:=8799) (w:=(-2634)) p104869x0_1 p104869x1_3
private theorem r104869 : Mixed 104869 104870 := rect_one (certify (K:=127) (blocks:=73) (s:=(-449)) (t:=6165) (by decide +kernel) s104869x0_1 p104869x0_3 (by decide +kernel))
private theorem g104869 : Mixed 104870 104879 := from_sparse (skip_interval (n:=9) (w:=0x204810fa02088200602) (by decide +kernel))
private theorem s104879x0_1 : Sum (candidate 104879) 1 127 (-442) := checked (by decide +kernel)
private theorem p104879x0_1 : Sum (page 104879) 0 32 8776 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104879x1_2 : Sum (page 104879) 32 32 (-7040) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104879x2_3 : Sum (page 104879) 64 9 4422 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104879x1_3 : Sum (page 104879) 32 41 (-2618) := join (a:=32) (n:=32) (m:=9) (z:=(-7040)) (w:=4422) p104879x1_2 p104879x2_3
private theorem p104879x0_3 : Sum (page 104879) 0 73 6158 := join (a:=0) (n:=32) (m:=41) (z:=8776) (w:=(-2618)) p104879x0_1 p104879x1_3
private theorem r104879 : Mixed 104879 104880 := rect_one (certify (K:=127) (blocks:=73) (s:=(-442)) (t:=6158) (by decide +kernel) s104879x0_1 p104879x0_3 (by decide +kernel))
private theorem g104879 : Mixed 104880 104891 := from_sparse (skip_interval (n:=11) (w:=0x806081a8080a04018080e10) (by decide +kernel))
private theorem s104891x0_1 : Sum (candidate 104891) 1 127 (-385) := checked (by decide +kernel)
private theorem p104891x0_1 : Sum (page 104891) 0 32 8760 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104891x1_2 : Sum (page 104891) 32 32 (-7072) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104891x2_3 : Sum (page 104891) 64 9 4413 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104891x1_3 : Sum (page 104891) 32 41 (-2659) := join (a:=32) (n:=32) (m:=9) (z:=(-7072)) (w:=4413) p104891x1_2 p104891x2_3
private theorem p104891x0_3 : Sum (page 104891) 0 73 6101 := join (a:=0) (n:=32) (m:=41) (z:=8760) (w:=(-2659)) p104891x0_1 p104891x1_3
private theorem r104891 : Mixed 104891 104892 := rect_one (certify (K:=127) (blocks:=73) (s:=(-385)) (t:=6101) (by decide +kernel) s104891x0_1 p104891x0_3 (by decide +kernel))
private theorem g104891 : Mixed 104892 104911 := from_sparse (skip_interval (n:=19) (w:=0x86204018080a080b8080604098081a40288083a04) (by decide +kernel))
private theorem s104911x0_1 : Sum (candidate 104911) 1 127 (-357) := checked (by decide +kernel)
private theorem p104911x0_1 : Sum (page 104911) 0 32 8741 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104911x1_2 : Sum (page 104911) 32 32 (-7071) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104911x2_3 : Sum (page 104911) 64 9 4403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104911x1_3 : Sum (page 104911) 32 41 (-2668) := join (a:=32) (n:=32) (m:=9) (z:=(-7071)) (w:=4403) p104911x1_2 p104911x2_3
private theorem p104911x0_3 : Sum (page 104911) 0 73 6073 := join (a:=0) (n:=32) (m:=41) (z:=8741) (w:=(-2668)) p104911x0_1 p104911x1_3
private theorem r104911 : Mixed 104911 104912 := rect_one (certify (K:=127) (blocks:=73) (s:=(-357)) (t:=6073) (by decide +kernel) s104911x0_1 p104911x0_3 (by decide +kernel))
private theorem g104911 : Mixed 104912 104917 := from_sparse (skip_interval (n:=5) (w:=0x4028081210) (by decide +kernel))
private theorem s104917x0_1 : Sum (candidate 104917) 1 127 (-332) := checked (by decide +kernel)
private theorem p104917x0_1 : Sum (page 104917) 0 32 8701 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104917x1_2 : Sum (page 104917) 32 32 (-7062) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104917x2_3 : Sum (page 104917) 64 9 4409 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104917x1_3 : Sum (page 104917) 32 41 (-2653) := join (a:=32) (n:=32) (m:=9) (z:=(-7062)) (w:=4409) p104917x1_2 p104917x2_3
private theorem p104917x0_3 : Sum (page 104917) 0 73 6048 := join (a:=0) (n:=32) (m:=41) (z:=8701) (w:=(-2653)) p104917x0_1 p104917x1_3
private theorem r104917 : Mixed 104917 104918 := rect_one (certify (K:=127) (blocks:=73) (s:=(-332)) (t:=6048) (by decide +kernel) s104917x0_1 p104917x0_3 (by decide +kernel))
private theorem g104917 : Mixed 104918 104933 := from_sparse (skip_interval (n:=15) (w:=0x101202058827a02018100e02778200602) (by decide +kernel))
private theorem s104933x0_1 : Sum (candidate 104933) 1 127 (-315) := checked (by decide +kernel)
private theorem p104933x0_1 : Sum (page 104933) 0 32 8713 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104933x1_2 : Sum (page 104933) 32 32 (-7103) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104933x2_3 : Sum (page 104933) 64 9 4421 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p104933x1_3 : Sum (page 104933) 32 41 (-2682) := join (a:=32) (n:=32) (m:=9) (z:=(-7103)) (w:=4421) p104933x1_2 p104933x2_3
private theorem p104933x0_3 : Sum (page 104933) 0 73 6031 := join (a:=0) (n:=32) (m:=41) (z:=8713) (w:=(-2682)) p104933x0_1 p104933x1_3
private theorem r104933 : Mixed 104933 104934 := rect_one (certify (K:=127) (blocks:=73) (s:=(-315)) (t:=6031) (by decide +kernel) s104933x0_1 p104933x0_3 (by decide +kernel))
private theorem g104933 : Mixed 104934 104947 := from_sparse (skip_interval (n:=13) (w:=0x202840060208810ca02018200a02) (by decide +kernel))
private theorem h0_1 : Mixed 104417 104418 := r104417
private theorem h1_2 : Mixed 104418 104459 := g104417
private theorem h2_3 : Mixed 104459 104460 := r104459
private theorem h1_3 : Mixed 104418 104460 := mixed_join (b:=104459) h1_2 h2_3
private theorem h0_3 : Mixed 104417 104460 := mixed_join (b:=104418) h0_1 h1_3
private theorem h3_4 : Mixed 104460 104471 := g104459
private theorem h4_5 : Mixed 104471 104472 := r104471
private theorem h5_6 : Mixed 104472 104473 := g104471
private theorem h4_6 : Mixed 104471 104473 := mixed_join (b:=104472) h4_5 h5_6
private theorem h3_6 : Mixed 104460 104473 := mixed_join (b:=104471) h3_4 h4_6
private theorem h0_6 : Mixed 104417 104473 := mixed_join (b:=104460) h0_3 h3_6
private theorem h6_7 : Mixed 104473 104474 := r104473
private theorem h7_8 : Mixed 104474 104479 := g104473
private theorem h8_9 : Mixed 104479 104480 := r104479
private theorem h7_9 : Mixed 104474 104480 := mixed_join (b:=104479) h7_8 h8_9
private theorem h6_9 : Mixed 104473 104480 := mixed_join (b:=104474) h6_7 h7_9
private theorem h9_10 : Mixed 104480 104491 := g104479
private theorem h10_11 : Mixed 104491 104492 := r104491
private theorem h11_12 : Mixed 104492 104513 := g104491
private theorem h10_12 : Mixed 104491 104513 := mixed_join (b:=104492) h10_11 h11_12
private theorem h9_12 : Mixed 104480 104513 := mixed_join (b:=104491) h9_10 h10_12
private theorem h6_12 : Mixed 104473 104513 := mixed_join (b:=104480) h6_9 h9_12
private theorem h0_12 : Mixed 104417 104513 := mixed_join (b:=104473) h0_6 h6_12
private theorem h12_13 : Mixed 104513 104514 := r104513
private theorem h13_14 : Mixed 104514 104527 := g104513
private theorem h14_15 : Mixed 104527 104528 := r104527
private theorem h13_15 : Mixed 104514 104528 := mixed_join (b:=104527) h13_14 h14_15
private theorem h12_15 : Mixed 104513 104528 := mixed_join (b:=104514) h12_13 h13_15
private theorem h15_16 : Mixed 104528 104537 := g104527
private theorem h16_17 : Mixed 104537 104538 := r104537
private theorem h17_18 : Mixed 104538 104543 := g104537
private theorem h16_18 : Mixed 104537 104543 := mixed_join (b:=104538) h16_17 h17_18
private theorem h15_18 : Mixed 104528 104543 := mixed_join (b:=104537) h15_16 h16_18
private theorem h12_18 : Mixed 104513 104543 := mixed_join (b:=104528) h12_15 h15_18
private theorem h18_19 : Mixed 104543 104544 := r104543
private theorem h19_20 : Mixed 104544 104549 := g104543
private theorem h20_21 : Mixed 104549 104550 := r104549
private theorem h19_21 : Mixed 104544 104550 := mixed_join (b:=104549) h19_20 h20_21
private theorem h18_21 : Mixed 104543 104550 := mixed_join (b:=104544) h18_19 h19_21
private theorem h21_22 : Mixed 104550 104551 := g104549
private theorem h22_23 : Mixed 104551 104552 := r104551
private theorem h23_24 : Mixed 104552 104561 := g104551
private theorem h22_24 : Mixed 104551 104561 := mixed_join (b:=104552) h22_23 h23_24
private theorem h21_24 : Mixed 104550 104561 := mixed_join (b:=104551) h21_22 h22_24
private theorem h18_24 : Mixed 104543 104561 := mixed_join (b:=104550) h18_21 h21_24
private theorem h12_24 : Mixed 104513 104561 := mixed_join (b:=104543) h12_18 h18_24
private theorem h0_24 : Mixed 104417 104561 := mixed_join (b:=104513) h0_12 h12_24
private theorem h24_25 : Mixed 104561 104562 := r104561
private theorem h25_26 : Mixed 104562 104579 := g104561
private theorem h26_27 : Mixed 104579 104580 := r104579
private theorem h25_27 : Mixed 104562 104580 := mixed_join (b:=104579) h25_26 h26_27
private theorem h24_27 : Mixed 104561 104580 := mixed_join (b:=104562) h24_25 h25_27
private theorem h27_28 : Mixed 104580 104593 := g104579
private theorem h28_29 : Mixed 104593 104594 := r104593
private theorem h29_30 : Mixed 104594 104597 := g104593
private theorem h28_30 : Mixed 104593 104597 := mixed_join (b:=104594) h28_29 h29_30
private theorem h27_30 : Mixed 104580 104597 := mixed_join (b:=104593) h27_28 h28_30
private theorem h24_30 : Mixed 104561 104597 := mixed_join (b:=104580) h24_27 h27_30
private theorem h30_31 : Mixed 104597 104598 := r104597
private theorem h31_32 : Mixed 104598 104623 := g104597
private theorem h32_33 : Mixed 104623 104624 := r104623
private theorem h31_33 : Mixed 104598 104624 := mixed_join (b:=104623) h31_32 h32_33
private theorem h30_33 : Mixed 104597 104624 := mixed_join (b:=104598) h30_31 h31_33
private theorem h33_34 : Mixed 104624 104639 := g104623
private theorem h34_35 : Mixed 104639 104640 := r104639
private theorem h35_36 : Mixed 104640 104651 := g104639
private theorem h34_36 : Mixed 104639 104651 := mixed_join (b:=104640) h34_35 h35_36
private theorem h33_36 : Mixed 104624 104651 := mixed_join (b:=104639) h33_34 h34_36
private theorem h30_36 : Mixed 104597 104651 := mixed_join (b:=104624) h30_33 h33_36
private theorem h24_36 : Mixed 104561 104651 := mixed_join (b:=104597) h24_30 h30_36
private theorem h36_37 : Mixed 104651 104652 := r104651
private theorem h37_38 : Mixed 104652 104659 := g104651
private theorem h38_39 : Mixed 104659 104660 := r104659
private theorem h37_39 : Mixed 104652 104660 := mixed_join (b:=104659) h37_38 h38_39
private theorem h36_39 : Mixed 104651 104660 := mixed_join (b:=104652) h36_37 h37_39
private theorem h39_40 : Mixed 104660 104677 := g104659
private theorem h40_41 : Mixed 104677 104678 := r104677
private theorem h41_42 : Mixed 104678 104681 := g104677
private theorem h40_42 : Mixed 104677 104681 := mixed_join (b:=104678) h40_41 h41_42
private theorem h39_42 : Mixed 104660 104681 := mixed_join (b:=104677) h39_40 h40_42
private theorem h36_42 : Mixed 104651 104681 := mixed_join (b:=104660) h36_39 h39_42
private theorem h42_43 : Mixed 104681 104682 := r104681
private theorem h43_44 : Mixed 104682 104683 := g104681
private theorem h44_45 : Mixed 104683 104684 := r104683
private theorem h43_45 : Mixed 104682 104684 := mixed_join (b:=104683) h43_44 h44_45
private theorem h42_45 : Mixed 104681 104684 := mixed_join (b:=104682) h42_43 h43_45
private theorem h45_46 : Mixed 104684 104693 := g104683
private theorem h46_47 : Mixed 104693 104694 := r104693
private theorem h47_48 : Mixed 104694 104701 := g104693
private theorem h46_48 : Mixed 104693 104701 := mixed_join (b:=104694) h46_47 h47_48
private theorem h45_48 : Mixed 104684 104701 := mixed_join (b:=104693) h45_46 h46_48
private theorem h42_48 : Mixed 104681 104701 := mixed_join (b:=104684) h42_45 h45_48
private theorem h36_48 : Mixed 104651 104701 := mixed_join (b:=104681) h36_42 h42_48
private theorem h24_48 : Mixed 104561 104701 := mixed_join (b:=104651) h24_36 h36_48
private theorem h0_48 : Mixed 104417 104701 := mixed_join (b:=104561) h0_24 h24_48
private theorem h48_49 : Mixed 104701 104702 := r104701
private theorem h49_50 : Mixed 104702 104707 := g104701
private theorem h50_51 : Mixed 104707 104708 := r104707
private theorem h49_51 : Mixed 104702 104708 := mixed_join (b:=104707) h49_50 h50_51
private theorem h48_51 : Mixed 104701 104708 := mixed_join (b:=104702) h48_49 h49_51
private theorem h51_52 : Mixed 104708 104711 := g104707
private theorem h52_53 : Mixed 104711 104712 := r104711
private theorem h53_54 : Mixed 104712 104717 := g104711
private theorem h52_54 : Mixed 104711 104717 := mixed_join (b:=104712) h52_53 h53_54
private theorem h51_54 : Mixed 104708 104717 := mixed_join (b:=104711) h51_52 h52_54
private theorem h48_54 : Mixed 104701 104717 := mixed_join (b:=104708) h48_51 h51_54
private theorem h54_55 : Mixed 104717 104718 := r104717
private theorem h55_56 : Mixed 104718 104723 := g104717
private theorem h56_57 : Mixed 104723 104724 := r104723
private theorem h55_57 : Mixed 104718 104724 := mixed_join (b:=104723) h55_56 h56_57
private theorem h54_57 : Mixed 104717 104724 := mixed_join (b:=104718) h54_55 h55_57
private theorem h57_58 : Mixed 104724 104729 := g104723
private theorem h58_59 : Mixed 104729 104730 := r104729
private theorem h59_60 : Mixed 104730 104743 := g104729
private theorem h58_60 : Mixed 104729 104743 := mixed_join (b:=104730) h58_59 h59_60
private theorem h57_60 : Mixed 104724 104743 := mixed_join (b:=104729) h57_58 h58_60
private theorem h54_60 : Mixed 104717 104743 := mixed_join (b:=104724) h54_57 h57_60
private theorem h48_60 : Mixed 104701 104743 := mixed_join (b:=104717) h48_54 h54_60
private theorem h60_61 : Mixed 104743 104744 := r104743
private theorem h61_62 : Mixed 104744 104759 := g104743
private theorem h62_63 : Mixed 104759 104760 := r104759
private theorem h61_63 : Mixed 104744 104760 := mixed_join (b:=104759) h61_62 h62_63
private theorem h60_63 : Mixed 104743 104760 := mixed_join (b:=104744) h60_61 h61_63
private theorem h63_64 : Mixed 104760 104761 := g104759
private theorem h64_65 : Mixed 104761 104762 := r104761
private theorem h65_66 : Mixed 104762 104773 := g104761
private theorem h64_66 : Mixed 104761 104773 := mixed_join (b:=104762) h64_65 h65_66
private theorem h63_66 : Mixed 104760 104773 := mixed_join (b:=104761) h63_64 h64_66
private theorem h60_66 : Mixed 104743 104773 := mixed_join (b:=104760) h60_63 h63_66
private theorem h66_67 : Mixed 104773 104774 := r104773
private theorem h67_68 : Mixed 104774 104779 := g104773
private theorem h68_69 : Mixed 104779 104780 := r104779
private theorem h67_69 : Mixed 104774 104780 := mixed_join (b:=104779) h67_68 h68_69
private theorem h66_69 : Mixed 104773 104780 := mixed_join (b:=104774) h66_67 h67_69
private theorem h69_70 : Mixed 104780 104789 := g104779
private theorem h70_71 : Mixed 104789 104790 := r104789
private theorem h71_72 : Mixed 104790 104801 := g104789
private theorem h70_72 : Mixed 104789 104801 := mixed_join (b:=104790) h70_71 h71_72
private theorem h69_72 : Mixed 104780 104801 := mixed_join (b:=104789) h69_70 h70_72
private theorem h66_72 : Mixed 104773 104801 := mixed_join (b:=104780) h66_69 h69_72
private theorem h60_72 : Mixed 104743 104801 := mixed_join (b:=104773) h60_66 h66_72
private theorem h48_72 : Mixed 104701 104801 := mixed_join (b:=104743) h48_60 h60_72
private theorem h72_73 : Mixed 104801 104802 := r104801
private theorem h73_74 : Mixed 104802 104803 := g104801
private theorem h74_75 : Mixed 104803 104804 := r104803
private theorem h73_75 : Mixed 104802 104804 := mixed_join (b:=104803) h73_74 h74_75
private theorem h72_75 : Mixed 104801 104804 := mixed_join (b:=104802) h72_73 h73_75
private theorem h75_76 : Mixed 104804 104827 := g104803
private theorem h76_77 : Mixed 104827 104828 := r104827
private theorem h77_78 : Mixed 104828 104831 := g104827
private theorem h76_78 : Mixed 104827 104831 := mixed_join (b:=104828) h76_77 h77_78
private theorem h75_78 : Mixed 104804 104831 := mixed_join (b:=104827) h75_76 h76_78
private theorem h72_78 : Mixed 104801 104831 := mixed_join (b:=104804) h72_75 h75_78
private theorem h78_79 : Mixed 104831 104832 := r104831
private theorem h79_80 : Mixed 104832 104849 := g104831
private theorem h80_81 : Mixed 104849 104850 := r104849
private theorem h79_81 : Mixed 104832 104850 := mixed_join (b:=104849) h79_80 h80_81
private theorem h78_81 : Mixed 104831 104850 := mixed_join (b:=104832) h78_79 h79_81
private theorem h81_82 : Mixed 104850 104851 := g104849
private theorem h82_83 : Mixed 104851 104852 := r104851
private theorem h83_84 : Mixed 104852 104869 := g104851
private theorem h82_84 : Mixed 104851 104869 := mixed_join (b:=104852) h82_83 h83_84
private theorem h81_84 : Mixed 104850 104869 := mixed_join (b:=104851) h81_82 h82_84
private theorem h78_84 : Mixed 104831 104869 := mixed_join (b:=104850) h78_81 h81_84
private theorem h72_84 : Mixed 104801 104869 := mixed_join (b:=104831) h72_78 h78_84
private theorem h84_85 : Mixed 104869 104870 := r104869
private theorem h85_86 : Mixed 104870 104879 := g104869
private theorem h86_87 : Mixed 104879 104880 := r104879
private theorem h85_87 : Mixed 104870 104880 := mixed_join (b:=104879) h85_86 h86_87
private theorem h84_87 : Mixed 104869 104880 := mixed_join (b:=104870) h84_85 h85_87
private theorem h87_88 : Mixed 104880 104891 := g104879
private theorem h88_89 : Mixed 104891 104892 := r104891
private theorem h89_90 : Mixed 104892 104911 := g104891
private theorem h88_90 : Mixed 104891 104911 := mixed_join (b:=104892) h88_89 h89_90
private theorem h87_90 : Mixed 104880 104911 := mixed_join (b:=104891) h87_88 h88_90
private theorem h84_90 : Mixed 104869 104911 := mixed_join (b:=104880) h84_87 h87_90
private theorem h90_91 : Mixed 104911 104912 := r104911
private theorem h91_92 : Mixed 104912 104917 := g104911
private theorem h92_93 : Mixed 104917 104918 := r104917
private theorem h91_93 : Mixed 104912 104918 := mixed_join (b:=104917) h91_92 h92_93
private theorem h90_93 : Mixed 104911 104918 := mixed_join (b:=104912) h90_91 h91_93
private theorem h93_94 : Mixed 104918 104933 := g104917
private theorem h94_95 : Mixed 104933 104934 := r104933
private theorem h95_96 : Mixed 104934 104947 := g104933
private theorem h94_96 : Mixed 104933 104947 := mixed_join (b:=104934) h94_95 h95_96
private theorem h93_96 : Mixed 104918 104947 := mixed_join (b:=104933) h93_94 h94_96
private theorem h90_96 : Mixed 104911 104947 := mixed_join (b:=104918) h90_93 h93_96
private theorem h84_96 : Mixed 104869 104947 := mixed_join (b:=104911) h84_90 h90_96
private theorem h72_96 : Mixed 104801 104947 := mixed_join (b:=104869) h72_84 h84_96
private theorem h48_96 : Mixed 104701 104947 := mixed_join (b:=104801) h48_72 h72_96
private theorem h0_96 : Mixed 104417 104947 := mixed_join (b:=104701) h0_48 h48_96
public theorem rows : Mixed 104417 104947 := h0_96
end ButheNumeric.Rect.RectGroup210
