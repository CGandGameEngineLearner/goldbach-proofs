module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup023
private theorem s8431x0_1 : Sum (candidate 8431) 1 192 1598 := checked (by decide +kernel)
private theorem s8431x1_2 : Sum (candidate 8431) 193 192 (-4898) := checked (by decide +kernel)
private theorem s8431x2_3 : Sum (candidate 8431) 385 68 4599 := checked (by decide +kernel)
private theorem s8431x1_3 : Sum (candidate 8431) 193 260 (-299) := join (a:=193) (n:=192) (m:=68) (z:=(-4898)) (w:=4599) s8431x1_2 s8431x2_3
private theorem s8431x0_3 : Sum (candidate 8431) 1 452 1299 := join (a:=1) (n:=192) (m:=260) (z:=1598) (w:=(-299)) s8431x0_1 s8431x1_3
private theorem p8431x0_1 : Sum (page 8431) 0 32 109230 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8431x1_2 : Sum (page 8431) 32 32 (-88027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8431x0_2 : Sum (page 8431) 0 64 21203 := join (a:=0) (n:=32) (m:=32) (z:=109230) (w:=(-88027)) p8431x0_1 p8431x1_2
private theorem p8431x2_3 : Sum (page 8431) 64 32 (-112441) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8431x3_4 : Sum (page 8431) 96 32 79762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8431x2_4 : Sum (page 8431) 64 64 (-32679) := join (a:=64) (n:=32) (m:=32) (z:=(-112441)) (w:=79762) p8431x2_3 p8431x3_4
private theorem p8431x0_4 : Sum (page 8431) 0 128 (-11476) := join (a:=0) (n:=64) (m:=64) (z:=21203) (w:=(-32679)) p8431x0_2 p8431x2_4
private theorem p8431x4_5 : Sum (page 8431) 128 32 11871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8431x5_6 : Sum (page 8431) 160 32 3827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8431x4_6 : Sum (page 8431) 128 64 15698 := join (a:=128) (n:=32) (m:=32) (z:=11871) (w:=3827) p8431x4_5 p8431x5_6
private theorem p8431x6_7 : Sum (page 8431) 192 32 (-51933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8431x7_8 : Sum (page 8431) 224 32 57261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8431x6_8 : Sum (page 8431) 192 64 5328 := join (a:=192) (n:=32) (m:=32) (z:=(-51933)) (w:=57261) p8431x6_7 p8431x7_8
private theorem p8431x4_8 : Sum (page 8431) 128 128 21026 := join (a:=128) (n:=64) (m:=64) (z:=15698) (w:=5328) p8431x4_6 p8431x6_8
private theorem p8431x0_8 : Sum (page 8431) 0 256 9550 := join (a:=0) (n:=128) (m:=128) (z:=(-11476)) (w:=21026) p8431x0_4 p8431x4_8
private theorem r8431 : Mixed 8431 8432 := rect_one (certify (K:=452) (blocks:=256) (s:=1299) (t:=9550) (by decide +kernel) s8431x0_3 p8431x0_8 (by decide +kernel))
private theorem g8431 : Mixed 8432 8443 := from_sparse (skip_interval (n:=11) (w:=0x82e08018081604028081210) (by decide +kernel))
private theorem s8443x0_1 : Sum (candidate 8443) 1 192 1407 := checked (by decide +kernel)
private theorem s8443x1_2 : Sum (candidate 8443) 193 192 (-4798) := checked (by decide +kernel)
private theorem s8443x2_3 : Sum (candidate 8443) 385 67 4618 := checked (by decide +kernel)
private theorem s8443x1_3 : Sum (candidate 8443) 193 259 (-180) := join (a:=193) (n:=192) (m:=67) (z:=(-4798)) (w:=4618) s8443x1_2 s8443x2_3
private theorem s8443x0_3 : Sum (candidate 8443) 1 451 1227 := join (a:=1) (n:=192) (m:=259) (z:=1407) (w:=(-180)) s8443x0_1 s8443x1_3
private theorem p8443x0_1 : Sum (page 8443) 0 32 109091 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8443x1_2 : Sum (page 8443) 32 32 (-87980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8443x0_2 : Sum (page 8443) 0 64 21111 := join (a:=0) (n:=32) (m:=32) (z:=109091) (w:=(-87980)) p8443x0_1 p8443x1_2
private theorem p8443x2_3 : Sum (page 8443) 64 32 (-112251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8443x3_4 : Sum (page 8443) 96 32 79667 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8443x2_4 : Sum (page 8443) 64 64 (-32584) := join (a:=64) (n:=32) (m:=32) (z:=(-112251)) (w:=79667) p8443x2_3 p8443x3_4
private theorem p8443x0_4 : Sum (page 8443) 0 128 (-11473) := join (a:=0) (n:=64) (m:=64) (z:=21111) (w:=(-32584)) p8443x0_2 p8443x2_4
private theorem p8443x4_5 : Sum (page 8443) 128 32 11843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8443x5_6 : Sum (page 8443) 160 32 3807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8443x4_6 : Sum (page 8443) 128 64 15650 := join (a:=128) (n:=32) (m:=32) (z:=11843) (w:=3807) p8443x4_5 p8443x5_6
private theorem p8443x6_7 : Sum (page 8443) 192 32 (-51864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8443x7_8 : Sum (page 8443) 224 32 57285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8443x6_8 : Sum (page 8443) 192 64 5421 := join (a:=192) (n:=32) (m:=32) (z:=(-51864)) (w:=57285) p8443x6_7 p8443x7_8
private theorem p8443x4_8 : Sum (page 8443) 128 128 21071 := join (a:=128) (n:=64) (m:=64) (z:=15650) (w:=5421) p8443x4_6 p8443x6_8
private theorem p8443x0_8 : Sum (page 8443) 0 256 9598 := join (a:=0) (n:=128) (m:=128) (z:=(-11473)) (w:=21071) p8443x0_4 p8443x4_8
private theorem r8443 : Mixed 8443 8444 := rect_one (certify (K:=451) (blocks:=256) (s:=1227) (t:=9598) (by decide +kernel) s8443x0_3 p8443x0_8 (by decide +kernel))
private theorem g8443 : Mixed 8444 8447 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s8447x0_1 : Sum (candidate 8447) 1 192 1291 := checked (by decide +kernel)
private theorem s8447x1_2 : Sum (candidate 8447) 193 192 (-4641) := checked (by decide +kernel)
private theorem s8447x2_3 : Sum (candidate 8447) 385 69 4569 := checked (by decide +kernel)
private theorem s8447x1_3 : Sum (candidate 8447) 193 261 (-72) := join (a:=193) (n:=192) (m:=69) (z:=(-4641)) (w:=4569) s8447x1_2 s8447x2_3
private theorem s8447x0_3 : Sum (candidate 8447) 1 453 1219 := join (a:=1) (n:=192) (m:=261) (z:=1291) (w:=(-72)) s8447x0_1 s8447x1_3
private theorem p8447x0_1 : Sum (page 8447) 0 32 109069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8447x1_2 : Sum (page 8447) 32 32 (-87872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8447x0_2 : Sum (page 8447) 0 64 21197 := join (a:=0) (n:=32) (m:=32) (z:=109069) (w:=(-87872)) p8447x0_1 p8447x1_2
private theorem p8447x2_3 : Sum (page 8447) 64 32 (-112270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8447x3_4 : Sum (page 8447) 96 32 79571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8447x2_4 : Sum (page 8447) 64 64 (-32699) := join (a:=64) (n:=32) (m:=32) (z:=(-112270)) (w:=79571) p8447x2_3 p8447x3_4
private theorem p8447x0_4 : Sum (page 8447) 0 128 (-11502) := join (a:=0) (n:=64) (m:=64) (z:=21197) (w:=(-32699)) p8447x0_2 p8447x2_4
private theorem p8447x4_5 : Sum (page 8447) 128 32 11880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8447x5_6 : Sum (page 8447) 160 32 3887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8447x4_6 : Sum (page 8447) 128 64 15767 := join (a:=128) (n:=32) (m:=32) (z:=11880) (w:=3887) p8447x4_5 p8447x5_6
private theorem p8447x6_7 : Sum (page 8447) 192 32 (-51877) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8447x7_8 : Sum (page 8447) 224 31 55454 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8447x6_8 : Sum (page 8447) 192 63 3577 := join (a:=192) (n:=32) (m:=31) (z:=(-51877)) (w:=55454) p8447x6_7 p8447x7_8
private theorem p8447x4_8 : Sum (page 8447) 128 127 19344 := join (a:=128) (n:=64) (m:=63) (z:=15767) (w:=3577) p8447x4_6 p8447x6_8
private theorem p8447x0_8 : Sum (page 8447) 0 255 7842 := join (a:=0) (n:=128) (m:=127) (z:=(-11502)) (w:=19344) p8447x0_4 p8447x4_8
private theorem r8447 : Mixed 8447 8448 := rect_one (certify (K:=453) (blocks:=255) (s:=1219) (t:=7842) (by decide +kernel) s8447x0_3 p8447x0_8 (by decide +kernel))
private theorem g8447 : Mixed 8448 8461 := from_sparse (skip_interval (n:=13) (w:=0x4058080608028089e040d8080e21) (by decide +kernel))
private theorem s8461x0_1 : Sum (candidate 8461) 1 192 1312 := checked (by decide +kernel)
private theorem s8461x1_2 : Sum (candidate 8461) 193 192 (-4566) := checked (by decide +kernel)
private theorem s8461x2_3 : Sum (candidate 8461) 385 68 4500 := checked (by decide +kernel)
private theorem s8461x1_3 : Sum (candidate 8461) 193 260 (-66) := join (a:=193) (n:=192) (m:=68) (z:=(-4566)) (w:=4500) s8461x1_2 s8461x2_3
private theorem s8461x0_3 : Sum (candidate 8461) 1 452 1246 := join (a:=1) (n:=192) (m:=260) (z:=1312) (w:=(-66)) s8461x0_1 s8461x1_3
private theorem p8461x0_1 : Sum (page 8461) 0 32 108844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8461x1_2 : Sum (page 8461) 32 32 (-87725) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8461x0_2 : Sum (page 8461) 0 64 21119 := join (a:=0) (n:=32) (m:=32) (z:=108844) (w:=(-87725)) p8461x0_1 p8461x1_2
private theorem p8461x2_3 : Sum (page 8461) 64 32 (-112102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8461x3_4 : Sum (page 8461) 96 32 79561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8461x2_4 : Sum (page 8461) 64 64 (-32541) := join (a:=64) (n:=32) (m:=32) (z:=(-112102)) (w:=79561) p8461x2_3 p8461x3_4
private theorem p8461x0_4 : Sum (page 8461) 0 128 (-11422) := join (a:=0) (n:=64) (m:=64) (z:=21119) (w:=(-32541)) p8461x0_2 p8461x2_4
private theorem p8461x4_5 : Sum (page 8461) 128 32 11814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8461x5_6 : Sum (page 8461) 160 32 3871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8461x4_6 : Sum (page 8461) 128 64 15685 := join (a:=128) (n:=32) (m:=32) (z:=11814) (w:=3871) p8461x4_5 p8461x5_6
private theorem p8461x6_7 : Sum (page 8461) 192 32 (-51799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8461x7_8 : Sum (page 8461) 224 31 55331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8461x6_8 : Sum (page 8461) 192 63 3532 := join (a:=192) (n:=32) (m:=31) (z:=(-51799)) (w:=55331) p8461x6_7 p8461x7_8
private theorem p8461x4_8 : Sum (page 8461) 128 127 19217 := join (a:=128) (n:=64) (m:=63) (z:=15685) (w:=3532) p8461x4_6 p8461x6_8
private theorem p8461x0_8 : Sum (page 8461) 0 255 7795 := join (a:=0) (n:=128) (m:=127) (z:=(-11422)) (w:=19217) p8461x0_4 p8461x4_8
private theorem r8461 : Mixed 8461 8462 := rect_one (certify (K:=452) (blocks:=255) (s:=1246) (t:=7795) (by decide +kernel) s8461x0_3 p8461x0_8 (by decide +kernel))
private theorem g8461 : Mixed 8462 8467 := from_sparse (skip_interval (n:=5) (w:=0x2028400602) (by decide +kernel))
private theorem s8467x0_1 : Sum (candidate 8467) 1 192 1461 := checked (by decide +kernel)
private theorem s8467x1_2 : Sum (candidate 8467) 193 192 (-4568) := checked (by decide +kernel)
private theorem s8467x2_3 : Sum (candidate 8467) 385 68 4481 := checked (by decide +kernel)
private theorem s8467x1_3 : Sum (candidate 8467) 193 260 (-87) := join (a:=193) (n:=192) (m:=68) (z:=(-4568)) (w:=4481) s8467x1_2 s8467x2_3
private theorem s8467x0_3 : Sum (candidate 8467) 1 452 1374 := join (a:=1) (n:=192) (m:=260) (z:=1461) (w:=(-87)) s8467x0_1 s8467x1_3
private theorem p8467x0_1 : Sum (page 8467) 0 32 108777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8467x1_2 : Sum (page 8467) 32 32 (-87719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8467x0_2 : Sum (page 8467) 0 64 21058 := join (a:=0) (n:=32) (m:=32) (z:=108777) (w:=(-87719)) p8467x0_1 p8467x1_2
private theorem p8467x2_3 : Sum (page 8467) 64 32 (-111992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8467x3_4 : Sum (page 8467) 96 32 79426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8467x2_4 : Sum (page 8467) 64 64 (-32566) := join (a:=64) (n:=32) (m:=32) (z:=(-111992)) (w:=79426) p8467x2_3 p8467x3_4
private theorem p8467x0_4 : Sum (page 8467) 0 128 (-11508) := join (a:=0) (n:=64) (m:=64) (z:=21058) (w:=(-32566)) p8467x0_2 p8467x2_4
private theorem p8467x4_5 : Sum (page 8467) 128 32 11796 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8467x5_6 : Sum (page 8467) 160 32 3832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8467x4_6 : Sum (page 8467) 128 64 15628 := join (a:=128) (n:=32) (m:=32) (z:=11796) (w:=3832) p8467x4_5 p8467x5_6
private theorem p8467x6_7 : Sum (page 8467) 192 32 (-51672) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8467x7_8 : Sum (page 8467) 224 31 55219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8467x6_8 : Sum (page 8467) 192 63 3547 := join (a:=192) (n:=32) (m:=31) (z:=(-51672)) (w:=55219) p8467x6_7 p8467x7_8
private theorem p8467x4_8 : Sum (page 8467) 128 127 19175 := join (a:=128) (n:=64) (m:=63) (z:=15628) (w:=3547) p8467x4_6 p8467x6_8
private theorem p8467x0_8 : Sum (page 8467) 0 255 7667 := join (a:=0) (n:=128) (m:=127) (z:=(-11508)) (w:=19175) p8467x0_4 p8467x4_8
private theorem r8467 : Mixed 8467 8468 := rect_one (certify (K:=452) (blocks:=255) (s:=1374) (t:=7667) (by decide +kernel) s8467x0_3 p8467x0_8 (by decide +kernel))
private theorem g8467 : Mixed 8468 8501 := from_sparse (skip_interval (n:=33) (w:=0x4018083a10028080604038081a08048080a040880806201e8086204018084a08158081204) (by decide +kernel))
private theorem s8501x0_1 : Sum (candidate 8501) 1 192 971 := checked (by decide +kernel)
private theorem s8501x1_2 : Sum (candidate 8501) 193 192 (-3945) := checked (by decide +kernel)
private theorem s8501x2_3 : Sum (candidate 8501) 385 66 4211 := checked (by decide +kernel)
private theorem s8501x1_3 : Sum (candidate 8501) 193 258 266 := join (a:=193) (n:=192) (m:=66) (z:=(-3945)) (w:=4211) s8501x1_2 s8501x2_3
private theorem s8501x0_3 : Sum (candidate 8501) 1 450 1237 := join (a:=1) (n:=192) (m:=258) (z:=971) (w:=266) s8501x0_1 s8501x1_3
private theorem p8501x0_1 : Sum (page 8501) 0 32 108295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8501x1_2 : Sum (page 8501) 32 32 (-87269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8501x0_2 : Sum (page 8501) 0 64 21026 := join (a:=0) (n:=32) (m:=32) (z:=108295) (w:=(-87269)) p8501x0_1 p8501x1_2
private theorem p8501x2_3 : Sum (page 8501) 64 32 (-111599) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8501x3_4 : Sum (page 8501) 96 32 79073 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8501x2_4 : Sum (page 8501) 64 64 (-32526) := join (a:=64) (n:=32) (m:=32) (z:=(-111599)) (w:=79073) p8501x2_3 p8501x3_4
private theorem p8501x0_4 : Sum (page 8501) 0 128 (-11500) := join (a:=0) (n:=64) (m:=64) (z:=21026) (w:=(-32526)) p8501x0_2 p8501x2_4
private theorem p8501x4_5 : Sum (page 8501) 128 32 11817 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8501x5_6 : Sum (page 8501) 160 32 3811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8501x4_6 : Sum (page 8501) 128 64 15628 := join (a:=128) (n:=32) (m:=32) (z:=11817) (w:=3811) p8501x4_5 p8501x5_6
private theorem p8501x6_7 : Sum (page 8501) 192 32 (-51430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8501x7_8 : Sum (page 8501) 224 31 55066 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8501x6_8 : Sum (page 8501) 192 63 3636 := join (a:=192) (n:=32) (m:=31) (z:=(-51430)) (w:=55066) p8501x6_7 p8501x7_8
private theorem p8501x4_8 : Sum (page 8501) 128 127 19264 := join (a:=128) (n:=64) (m:=63) (z:=15628) (w:=3636) p8501x4_6 p8501x6_8
private theorem p8501x0_8 : Sum (page 8501) 0 255 7764 := join (a:=0) (n:=128) (m:=127) (z:=(-11500)) (w:=19264) p8501x0_4 p8501x4_8
private theorem r8501 : Mixed 8501 8502 := rect_one (certify (K:=450) (blocks:=255) (s:=1237) (t:=7764) (by decide +kernel) s8501x0_3 p8501x0_8 (by decide +kernel))
private theorem g8501 : Mixed 8502 8513 := from_sparse (skip_interval (n:=11) (w:=0x1000602218105e02118201602) (by decide +kernel))
private theorem s8513x0_1 : Sum (candidate 8513) 1 192 1118 := checked (by decide +kernel)
private theorem s8513x1_2 : Sum (candidate 8513) 193 192 (-4007) := checked (by decide +kernel)
private theorem s8513x2_3 : Sum (candidate 8513) 385 65 3995 := checked (by decide +kernel)
private theorem s8513x1_3 : Sum (candidate 8513) 193 257 (-12) := join (a:=193) (n:=192) (m:=65) (z:=(-4007)) (w:=3995) s8513x1_2 s8513x2_3
private theorem s8513x0_3 : Sum (candidate 8513) 1 449 1106 := join (a:=1) (n:=192) (m:=257) (z:=1118) (w:=(-12)) s8513x0_1 s8513x1_3
private theorem p8513x0_1 : Sum (page 8513) 0 32 108244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8513x1_2 : Sum (page 8513) 32 32 (-87162) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8513x0_2 : Sum (page 8513) 0 64 21082 := join (a:=0) (n:=32) (m:=32) (z:=108244) (w:=(-87162)) p8513x0_1 p8513x1_2
private theorem p8513x2_3 : Sum (page 8513) 64 32 (-111430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8513x3_4 : Sum (page 8513) 96 32 79009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8513x2_4 : Sum (page 8513) 64 64 (-32421) := join (a:=64) (n:=32) (m:=32) (z:=(-111430)) (w:=79009) p8513x2_3 p8513x3_4
private theorem p8513x0_4 : Sum (page 8513) 0 128 (-11339) := join (a:=0) (n:=64) (m:=64) (z:=21082) (w:=(-32421)) p8513x0_2 p8513x2_4
private theorem p8513x4_5 : Sum (page 8513) 128 32 11794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8513x5_6 : Sum (page 8513) 160 32 3857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8513x4_6 : Sum (page 8513) 128 64 15651 := join (a:=128) (n:=32) (m:=32) (z:=11794) (w:=3857) p8513x4_5 p8513x5_6
private theorem p8513x6_7 : Sum (page 8513) 192 32 (-51415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8513x7_8 : Sum (page 8513) 224 31 54978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8513x6_8 : Sum (page 8513) 192 63 3563 := join (a:=192) (n:=32) (m:=31) (z:=(-51415)) (w:=54978) p8513x6_7 p8513x7_8
private theorem p8513x4_8 : Sum (page 8513) 128 127 19214 := join (a:=128) (n:=64) (m:=63) (z:=15651) (w:=3563) p8513x4_6 p8513x6_8
private theorem p8513x0_8 : Sum (page 8513) 0 255 7875 := join (a:=0) (n:=128) (m:=127) (z:=(-11339)) (w:=19214) p8513x0_4 p8513x4_8
private theorem r8513 : Mixed 8513 8514 := rect_one (certify (K:=449) (blocks:=255) (s:=1106) (t:=7875) (by decide +kernel) s8513x0_3 p8513x0_8 (by decide +kernel))
private theorem g8513 : Mixed 8514 8521 := from_sparse (skip_interval (n:=7) (w:=0x200e02018100a02) (by decide +kernel))
private theorem s8521x0_1 : Sum (candidate 8521) 1 192 1058 := checked (by decide +kernel)
private theorem s8521x1_2 : Sum (candidate 8521) 193 192 (-3650) := checked (by decide +kernel)
private theorem s8521x2_3 : Sum (candidate 8521) 385 67 4064 := checked (by decide +kernel)
private theorem s8521x1_3 : Sum (candidate 8521) 193 259 414 := join (a:=193) (n:=192) (m:=67) (z:=(-3650)) (w:=4064) s8521x1_2 s8521x2_3
private theorem s8521x0_3 : Sum (candidate 8521) 1 451 1472 := join (a:=1) (n:=192) (m:=259) (z:=1058) (w:=414) s8521x0_1 s8521x1_3
private theorem p8521x0_1 : Sum (page 8521) 0 32 108093 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8521x1_2 : Sum (page 8521) 32 32 (-87154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8521x0_2 : Sum (page 8521) 0 64 20939 := join (a:=0) (n:=32) (m:=32) (z:=108093) (w:=(-87154)) p8521x0_1 p8521x1_2
private theorem p8521x2_3 : Sum (page 8521) 64 32 (-111320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8521x3_4 : Sum (page 8521) 96 32 78967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8521x2_4 : Sum (page 8521) 64 64 (-32353) := join (a:=64) (n:=32) (m:=32) (z:=(-111320)) (w:=78967) p8521x2_3 p8521x3_4
private theorem p8521x0_4 : Sum (page 8521) 0 128 (-11414) := join (a:=0) (n:=64) (m:=64) (z:=20939) (w:=(-32353)) p8521x0_2 p8521x2_4
private theorem p8521x4_5 : Sum (page 8521) 128 32 11696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8521x5_6 : Sum (page 8521) 160 32 3778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8521x4_6 : Sum (page 8521) 128 64 15474 := join (a:=128) (n:=32) (m:=32) (z:=11696) (w:=3778) p8521x4_5 p8521x5_6
private theorem p8521x6_7 : Sum (page 8521) 192 32 (-51395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8521x7_8 : Sum (page 8521) 224 30 42707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8521x6_8 : Sum (page 8521) 192 62 (-8688) := join (a:=192) (n:=32) (m:=30) (z:=(-51395)) (w:=42707) p8521x6_7 p8521x7_8
private theorem p8521x4_8 : Sum (page 8521) 128 126 6786 := join (a:=128) (n:=64) (m:=62) (z:=15474) (w:=(-8688)) p8521x4_6 p8521x6_8
private theorem p8521x0_8 : Sum (page 8521) 0 254 (-4628) := join (a:=0) (n:=128) (m:=126) (z:=(-11414)) (w:=6786) p8521x0_4 p8521x4_8
private theorem r8521 : Mixed 8521 8522 := rect_one (certify (K:=451) (blocks:=254) (s:=1472) (t:=(-4628)) (by decide +kernel) s8521x0_3 p8521x0_8 (by decide +kernel))
private theorem g8521 : Mixed 8522 8527 := from_sparse (skip_interval (n:=5) (w:=0x20c8101202) (by decide +kernel))
private theorem s8527x0_1 : Sum (candidate 8527) 1 192 939 := checked (by decide +kernel)
private theorem s8527x1_2 : Sum (candidate 8527) 193 192 (-3510) := checked (by decide +kernel)
private theorem s8527x2_3 : Sum (candidate 8527) 385 66 3996 := checked (by decide +kernel)
private theorem s8527x1_3 : Sum (candidate 8527) 193 258 486 := join (a:=193) (n:=192) (m:=66) (z:=(-3510)) (w:=3996) s8527x1_2 s8527x2_3
private theorem s8527x0_3 : Sum (candidate 8527) 1 450 1425 := join (a:=1) (n:=192) (m:=258) (z:=939) (w:=486) s8527x0_1 s8527x1_3
private theorem p8527x0_1 : Sum (page 8527) 0 32 108028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8527x1_2 : Sum (page 8527) 32 32 (-87081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8527x0_2 : Sum (page 8527) 0 64 20947 := join (a:=0) (n:=32) (m:=32) (z:=108028) (w:=(-87081)) p8527x0_1 p8527x1_2
private theorem p8527x2_3 : Sum (page 8527) 64 32 (-111170) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8527x3_4 : Sum (page 8527) 96 32 78835 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8527x2_4 : Sum (page 8527) 64 64 (-32335) := join (a:=64) (n:=32) (m:=32) (z:=(-111170)) (w:=78835) p8527x2_3 p8527x3_4
private theorem p8527x0_4 : Sum (page 8527) 0 128 (-11388) := join (a:=0) (n:=64) (m:=64) (z:=20947) (w:=(-32335)) p8527x0_2 p8527x2_4
private theorem p8527x4_5 : Sum (page 8527) 128 32 11718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8527x5_6 : Sum (page 8527) 160 32 3799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8527x4_6 : Sum (page 8527) 128 64 15517 := join (a:=128) (n:=32) (m:=32) (z:=11718) (w:=3799) p8527x4_5 p8527x5_6
private theorem p8527x6_7 : Sum (page 8527) 192 32 (-51409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8527x7_8 : Sum (page 8527) 224 30 42706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8527x6_8 : Sum (page 8527) 192 62 (-8703) := join (a:=192) (n:=32) (m:=30) (z:=(-51409)) (w:=42706) p8527x6_7 p8527x7_8
private theorem p8527x4_8 : Sum (page 8527) 128 126 6814 := join (a:=128) (n:=64) (m:=62) (z:=15517) (w:=(-8703)) p8527x4_6 p8527x6_8
private theorem p8527x0_8 : Sum (page 8527) 0 254 (-4574) := join (a:=0) (n:=128) (m:=126) (z:=(-11388)) (w:=6814) p8527x0_4 p8527x4_8
private theorem r8527 : Mixed 8527 8528 := rect_one (certify (K:=450) (blocks:=254) (s:=1425) (t:=(-4574)) (by decide +kernel) s8527x0_3 p8527x0_8 (by decide +kernel))
private theorem g8527 : Mixed 8528 8537 := from_sparse (skip_interval (n:=9) (w:=0x8018080e04098080610) (by decide +kernel))
private theorem s8537x0_1 : Sum (candidate 8537) 1 192 1077 := checked (by decide +kernel)
private theorem s8537x1_2 : Sum (candidate 8537) 193 192 (-3545) := checked (by decide +kernel)
private theorem s8537x2_3 : Sum (candidate 8537) 385 66 3785 := checked (by decide +kernel)
private theorem s8537x1_3 : Sum (candidate 8537) 193 258 240 := join (a:=193) (n:=192) (m:=66) (z:=(-3545)) (w:=3785) s8537x1_2 s8537x2_3
private theorem s8537x0_3 : Sum (candidate 8537) 1 450 1317 := join (a:=1) (n:=192) (m:=258) (z:=1077) (w:=240) s8537x0_1 s8537x1_3
private theorem p8537x0_1 : Sum (page 8537) 0 32 107871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8537x1_2 : Sum (page 8537) 32 32 (-86974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8537x0_2 : Sum (page 8537) 0 64 20897 := join (a:=0) (n:=32) (m:=32) (z:=107871) (w:=(-86974)) p8537x0_1 p8537x1_2
private theorem p8537x2_3 : Sum (page 8537) 64 32 (-111092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8537x3_4 : Sum (page 8537) 96 32 78749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8537x2_4 : Sum (page 8537) 64 64 (-32343) := join (a:=64) (n:=32) (m:=32) (z:=(-111092)) (w:=78749) p8537x2_3 p8537x3_4
private theorem p8537x0_4 : Sum (page 8537) 0 128 (-11446) := join (a:=0) (n:=64) (m:=64) (z:=20897) (w:=(-32343)) p8537x0_2 p8537x2_4
private theorem p8537x4_5 : Sum (page 8537) 128 32 11745 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8537x5_6 : Sum (page 8537) 160 32 3807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8537x4_6 : Sum (page 8537) 128 64 15552 := join (a:=128) (n:=32) (m:=32) (z:=11745) (w:=3807) p8537x4_5 p8537x5_6
private theorem p8537x6_7 : Sum (page 8537) 192 32 (-51272) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8537x7_8 : Sum (page 8537) 224 30 42700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8537x6_8 : Sum (page 8537) 192 62 (-8572) := join (a:=192) (n:=32) (m:=30) (z:=(-51272)) (w:=42700) p8537x6_7 p8537x7_8
private theorem p8537x4_8 : Sum (page 8537) 128 126 6980 := join (a:=128) (n:=64) (m:=62) (z:=15552) (w:=(-8572)) p8537x4_6 p8537x6_8
private theorem p8537x0_8 : Sum (page 8537) 0 254 (-4466) := join (a:=0) (n:=128) (m:=126) (z:=(-11446)) (w:=6980) p8537x0_4 p8537x4_8
private theorem r8537 : Mixed 8537 8538 := rect_one (certify (K:=450) (blocks:=254) (s:=1317) (t:=(-4466)) (by decide +kernel) s8537x0_3 p8537x0_8 (by decide +kernel))
private theorem g8537 : Mixed 8538 8539 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s8539x0_1 : Sum (candidate 8539) 1 192 1004 := checked (by decide +kernel)
private theorem s8539x1_2 : Sum (candidate 8539) 193 192 (-3530) := checked (by decide +kernel)
private theorem s8539x2_3 : Sum (candidate 8539) 385 66 3864 := checked (by decide +kernel)
private theorem s8539x1_3 : Sum (candidate 8539) 193 258 334 := join (a:=193) (n:=192) (m:=66) (z:=(-3530)) (w:=3864) s8539x1_2 s8539x2_3
private theorem s8539x0_3 : Sum (candidate 8539) 1 450 1338 := join (a:=1) (n:=192) (m:=258) (z:=1004) (w:=334) s8539x0_1 s8539x1_3
private theorem p8539x0_1 : Sum (page 8539) 0 32 107839 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8539x1_2 : Sum (page 8539) 32 32 (-86909) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8539x0_2 : Sum (page 8539) 0 64 20930 := join (a:=0) (n:=32) (m:=32) (z:=107839) (w:=(-86909)) p8539x0_1 p8539x1_2
private theorem p8539x2_3 : Sum (page 8539) 64 32 (-110981) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8539x3_4 : Sum (page 8539) 96 32 78777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8539x2_4 : Sum (page 8539) 64 64 (-32204) := join (a:=64) (n:=32) (m:=32) (z:=(-110981)) (w:=78777) p8539x2_3 p8539x3_4
private theorem p8539x0_4 : Sum (page 8539) 0 128 (-11274) := join (a:=0) (n:=64) (m:=64) (z:=20930) (w:=(-32204)) p8539x0_2 p8539x2_4
private theorem p8539x4_5 : Sum (page 8539) 128 32 11669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8539x5_6 : Sum (page 8539) 160 32 3756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8539x4_6 : Sum (page 8539) 128 64 15425 := join (a:=128) (n:=32) (m:=32) (z:=11669) (w:=3756) p8539x4_5 p8539x5_6
private theorem p8539x6_7 : Sum (page 8539) 192 32 (-51320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8539x7_8 : Sum (page 8539) 224 30 42682 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8539x6_8 : Sum (page 8539) 192 62 (-8638) := join (a:=192) (n:=32) (m:=30) (z:=(-51320)) (w:=42682) p8539x6_7 p8539x7_8
private theorem p8539x4_8 : Sum (page 8539) 128 126 6787 := join (a:=128) (n:=64) (m:=62) (z:=15425) (w:=(-8638)) p8539x4_6 p8539x6_8
private theorem p8539x0_8 : Sum (page 8539) 0 254 (-4487) := join (a:=0) (n:=128) (m:=126) (z:=(-11274)) (w:=6787) p8539x0_4 p8539x4_8
private theorem r8539 : Mixed 8539 8540 := rect_one (certify (K:=450) (blocks:=254) (s:=1338) (t:=(-4487)) (by decide +kernel) s8539x0_3 p8539x0_8 (by decide +kernel))
private theorem g8539 : Mixed 8540 8543 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s8543x0_1 : Sum (candidate 8543) 1 192 937 := checked (by decide +kernel)
private theorem s8543x1_2 : Sum (candidate 8543) 193 192 (-3478) := checked (by decide +kernel)
private theorem s8543x2_3 : Sum (candidate 8543) 385 66 3922 := checked (by decide +kernel)
private theorem s8543x1_3 : Sum (candidate 8543) 193 258 444 := join (a:=193) (n:=192) (m:=66) (z:=(-3478)) (w:=3922) s8543x1_2 s8543x2_3
private theorem s8543x0_3 : Sum (candidate 8543) 1 450 1381 := join (a:=1) (n:=192) (m:=258) (z:=937) (w:=444) s8543x0_1 s8543x1_3
private theorem p8543x0_1 : Sum (page 8543) 0 32 107838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8543x1_2 : Sum (page 8543) 32 32 (-86937) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8543x0_2 : Sum (page 8543) 0 64 20901 := join (a:=0) (n:=32) (m:=32) (z:=107838) (w:=(-86937)) p8543x0_1 p8543x1_2
private theorem p8543x2_3 : Sum (page 8543) 64 32 (-111019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8543x3_4 : Sum (page 8543) 96 32 78772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8543x2_4 : Sum (page 8543) 64 64 (-32247) := join (a:=64) (n:=32) (m:=32) (z:=(-111019)) (w:=78772) p8543x2_3 p8543x3_4
private theorem p8543x0_4 : Sum (page 8543) 0 128 (-11346) := join (a:=0) (n:=64) (m:=64) (z:=20901) (w:=(-32247)) p8543x0_2 p8543x2_4
private theorem p8543x4_5 : Sum (page 8543) 128 32 11649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8543x5_6 : Sum (page 8543) 160 32 3839 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8543x4_6 : Sum (page 8543) 128 64 15488 := join (a:=128) (n:=32) (m:=32) (z:=11649) (w:=3839) p8543x4_5 p8543x5_6
private theorem p8543x6_7 : Sum (page 8543) 192 32 (-51314) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8543x7_8 : Sum (page 8543) 224 30 42642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8543x6_8 : Sum (page 8543) 192 62 (-8672) := join (a:=192) (n:=32) (m:=30) (z:=(-51314)) (w:=42642) p8543x6_7 p8543x7_8
private theorem p8543x4_8 : Sum (page 8543) 128 126 6816 := join (a:=128) (n:=64) (m:=62) (z:=15488) (w:=(-8672)) p8543x4_6 p8543x6_8
private theorem p8543x0_8 : Sum (page 8543) 0 254 (-4530) := join (a:=0) (n:=128) (m:=126) (z:=(-11346)) (w:=6816) p8543x0_4 p8543x4_8
private theorem r8543 : Mixed 8543 8544 := rect_one (certify (K:=450) (blocks:=254) (s:=1381) (t:=(-4530)) (by decide +kernel) s8543x0_3 p8543x0_8 (by decide +kernel))
private theorem g8543 : Mixed 8544 8563 := from_sparse (skip_interval (n:=19) (w:=0x80e100d808560402808060808808a604018080a20) (by decide +kernel))
private theorem s8563x0_1 : Sum (candidate 8563) 1 192 792 := checked (by decide +kernel)
private theorem s8563x1_2 : Sum (candidate 8563) 193 192 (-3300) := checked (by decide +kernel)
private theorem s8563x2_3 : Sum (candidate 8563) 385 64 3763 := checked (by decide +kernel)
private theorem s8563x1_3 : Sum (candidate 8563) 193 256 463 := join (a:=193) (n:=192) (m:=64) (z:=(-3300)) (w:=3763) s8563x1_2 s8563x2_3
private theorem s8563x0_3 : Sum (candidate 8563) 1 448 1255 := join (a:=1) (n:=192) (m:=256) (z:=792) (w:=463) s8563x0_1 s8563x1_3
private theorem p8563x0_1 : Sum (page 8563) 0 32 107564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8563x1_2 : Sum (page 8563) 32 32 (-86664) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8563x0_2 : Sum (page 8563) 0 64 20900 := join (a:=0) (n:=32) (m:=32) (z:=107564) (w:=(-86664)) p8563x0_1 p8563x1_2
private theorem p8563x2_3 : Sum (page 8563) 64 32 (-110733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8563x3_4 : Sum (page 8563) 96 32 78580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8563x2_4 : Sum (page 8563) 64 64 (-32153) := join (a:=64) (n:=32) (m:=32) (z:=(-110733)) (w:=78580) p8563x2_3 p8563x3_4
private theorem p8563x0_4 : Sum (page 8563) 0 128 (-11253) := join (a:=0) (n:=64) (m:=64) (z:=20900) (w:=(-32153)) p8563x0_2 p8563x2_4
private theorem p8563x4_5 : Sum (page 8563) 128 32 11656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8563x5_6 : Sum (page 8563) 160 32 3828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8563x4_6 : Sum (page 8563) 128 64 15484 := join (a:=128) (n:=32) (m:=32) (z:=11656) (w:=3828) p8563x4_5 p8563x5_6
private theorem p8563x6_7 : Sum (page 8563) 192 32 (-51127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8563x7_8 : Sum (page 8563) 224 30 42506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8563x6_8 : Sum (page 8563) 192 62 (-8621) := join (a:=192) (n:=32) (m:=30) (z:=(-51127)) (w:=42506) p8563x6_7 p8563x7_8
private theorem p8563x4_8 : Sum (page 8563) 128 126 6863 := join (a:=128) (n:=64) (m:=62) (z:=15484) (w:=(-8621)) p8563x4_6 p8563x6_8
private theorem p8563x0_8 : Sum (page 8563) 0 254 (-4390) := join (a:=0) (n:=128) (m:=126) (z:=(-11253)) (w:=6863) p8563x0_4 p8563x4_8
private theorem r8563 : Mixed 8563 8564 := rect_one (certify (K:=448) (blocks:=254) (s:=1255) (t:=(-4390)) (by decide +kernel) s8563x0_3 p8563x0_8 (by decide +kernel))
private theorem g8563 : Mixed 8564 8573 := from_sparse (skip_interval (n:=9) (w:=0x4018081608068080604) (by decide +kernel))
private theorem s8573x0_1 : Sum (candidate 8573) 1 192 661 := checked (by decide +kernel)
private theorem s8573x1_2 : Sum (candidate 8573) 193 192 (-2955) := checked (by decide +kernel)
private theorem s8573x2_3 : Sum (candidate 8573) 385 64 3594 := checked (by decide +kernel)
private theorem s8573x1_3 : Sum (candidate 8573) 193 256 639 := join (a:=193) (n:=192) (m:=64) (z:=(-2955)) (w:=3594) s8573x1_2 s8573x2_3
private theorem s8573x0_3 : Sum (candidate 8573) 1 448 1300 := join (a:=1) (n:=192) (m:=256) (z:=661) (w:=639) s8573x0_1 s8573x1_3
private theorem p8573x0_1 : Sum (page 8573) 0 32 107510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8573x1_2 : Sum (page 8573) 32 32 (-86608) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8573x0_2 : Sum (page 8573) 0 64 20902 := join (a:=0) (n:=32) (m:=32) (z:=107510) (w:=(-86608)) p8573x0_1 p8573x1_2
private theorem p8573x2_3 : Sum (page 8573) 64 32 (-110595) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8573x3_4 : Sum (page 8573) 96 32 78485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8573x2_4 : Sum (page 8573) 64 64 (-32110) := join (a:=64) (n:=32) (m:=32) (z:=(-110595)) (w:=78485) p8573x2_3 p8573x3_4
private theorem p8573x0_4 : Sum (page 8573) 0 128 (-11208) := join (a:=0) (n:=64) (m:=64) (z:=20902) (w:=(-32110)) p8573x0_2 p8573x2_4
private theorem p8573x4_5 : Sum (page 8573) 128 32 11628 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8573x5_6 : Sum (page 8573) 160 32 3758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8573x4_6 : Sum (page 8573) 128 64 15386 := join (a:=128) (n:=32) (m:=32) (z:=11628) (w:=3758) p8573x4_5 p8573x5_6
private theorem p8573x6_7 : Sum (page 8573) 192 32 (-51165) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8573x7_8 : Sum (page 8573) 224 30 42552 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8573x6_8 : Sum (page 8573) 192 62 (-8613) := join (a:=192) (n:=32) (m:=30) (z:=(-51165)) (w:=42552) p8573x6_7 p8573x7_8
private theorem p8573x4_8 : Sum (page 8573) 128 126 6773 := join (a:=128) (n:=64) (m:=62) (z:=15386) (w:=(-8613)) p8573x4_6 p8573x6_8
private theorem p8573x0_8 : Sum (page 8573) 0 254 (-4435) := join (a:=0) (n:=128) (m:=126) (z:=(-11208)) (w:=6773) p8573x0_4 p8573x4_8
private theorem r8573 : Mixed 8573 8574 := rect_one (certify (K:=448) (blocks:=254) (s:=1300) (t:=(-4435)) (by decide +kernel) s8573x0_3 p8573x0_8 (by decide +kernel))
private theorem g8573 : Mixed 8574 8581 := from_sparse (skip_interval (n:=7) (w:=0x102e020490c3202) (by decide +kernel))
private theorem s8581x0_1 : Sum (candidate 8581) 1 192 887 := checked (by decide +kernel)
private theorem s8581x1_2 : Sum (candidate 8581) 193 192 (-2984) := checked (by decide +kernel)
private theorem s8581x2_3 : Sum (candidate 8581) 385 64 3446 := checked (by decide +kernel)
private theorem s8581x1_3 : Sum (candidate 8581) 193 256 462 := join (a:=193) (n:=192) (m:=64) (z:=(-2984)) (w:=3446) s8581x1_2 s8581x2_3
private theorem s8581x0_3 : Sum (candidate 8581) 1 448 1349 := join (a:=1) (n:=192) (m:=256) (z:=887) (w:=462) s8581x0_1 s8581x1_3
private theorem p8581x0_1 : Sum (page 8581) 0 32 107343 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8581x1_2 : Sum (page 8581) 32 32 (-86486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8581x0_2 : Sum (page 8581) 0 64 20857 := join (a:=0) (n:=32) (m:=32) (z:=107343) (w:=(-86486)) p8581x0_1 p8581x1_2
private theorem p8581x2_3 : Sum (page 8581) 64 32 (-110422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8581x3_4 : Sum (page 8581) 96 32 78415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8581x2_4 : Sum (page 8581) 64 64 (-32007) := join (a:=64) (n:=32) (m:=32) (z:=(-110422)) (w:=78415) p8581x2_3 p8581x3_4
private theorem p8581x0_4 : Sum (page 8581) 0 128 (-11150) := join (a:=0) (n:=64) (m:=64) (z:=20857) (w:=(-32007)) p8581x0_2 p8581x2_4
private theorem p8581x4_5 : Sum (page 8581) 128 32 11597 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8581x5_6 : Sum (page 8581) 160 32 3688 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8581x4_6 : Sum (page 8581) 128 64 15285 := join (a:=128) (n:=32) (m:=32) (z:=11597) (w:=3688) p8581x4_5 p8581x5_6
private theorem p8581x6_7 : Sum (page 8581) 192 32 (-51050) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8581x7_8 : Sum (page 8581) 224 30 42431 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8581x6_8 : Sum (page 8581) 192 62 (-8619) := join (a:=192) (n:=32) (m:=30) (z:=(-51050)) (w:=42431) p8581x6_7 p8581x7_8
private theorem p8581x4_8 : Sum (page 8581) 128 126 6666 := join (a:=128) (n:=64) (m:=62) (z:=15285) (w:=(-8619)) p8581x4_6 p8581x6_8
private theorem p8581x0_8 : Sum (page 8581) 0 254 (-4484) := join (a:=0) (n:=128) (m:=126) (z:=(-11150)) (w:=6666) p8581x0_4 p8581x4_8
private theorem r8581 : Mixed 8581 8582 := rect_one (certify (K:=448) (blocks:=254) (s:=1349) (t:=(-4484)) (by decide +kernel) s8581x0_3 p8581x0_8 (by decide +kernel))
private theorem g8581 : Mixed 8582 8597 := from_sparse (skip_interval (n:=15) (w:=0x101202068408e02018103e02028200602) (by decide +kernel))
private theorem s8597x0_1 : Sum (candidate 8597) 1 192 820 := checked (by decide +kernel)
private theorem s8597x1_2 : Sum (candidate 8597) 193 192 (-2853) := checked (by decide +kernel)
private theorem s8597x2_3 : Sum (candidate 8597) 385 64 3351 := checked (by decide +kernel)
private theorem s8597x1_3 : Sum (candidate 8597) 193 256 498 := join (a:=193) (n:=192) (m:=64) (z:=(-2853)) (w:=3351) s8597x1_2 s8597x2_3
private theorem s8597x0_3 : Sum (candidate 8597) 1 448 1318 := join (a:=1) (n:=192) (m:=256) (z:=820) (w:=498) s8597x0_1 s8597x1_3
private theorem p8597x0_1 : Sum (page 8597) 0 32 107190 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8597x1_2 : Sum (page 8597) 32 32 (-86391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8597x0_2 : Sum (page 8597) 0 64 20799 := join (a:=0) (n:=32) (m:=32) (z:=107190) (w:=(-86391)) p8597x0_1 p8597x1_2
private theorem p8597x2_3 : Sum (page 8597) 64 32 (-110392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8597x3_4 : Sum (page 8597) 96 32 78256 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8597x2_4 : Sum (page 8597) 64 64 (-32136) := join (a:=64) (n:=32) (m:=32) (z:=(-110392)) (w:=78256) p8597x2_3 p8597x3_4
private theorem p8597x0_4 : Sum (page 8597) 0 128 (-11337) := join (a:=0) (n:=64) (m:=64) (z:=20799) (w:=(-32136)) p8597x0_2 p8597x2_4
private theorem p8597x4_5 : Sum (page 8597) 128 32 11655 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8597x5_6 : Sum (page 8597) 160 32 3804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8597x4_6 : Sum (page 8597) 128 64 15459 := join (a:=128) (n:=32) (m:=32) (z:=11655) (w:=3804) p8597x4_5 p8597x5_6
private theorem p8597x6_7 : Sum (page 8597) 192 32 (-50969) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8597x7_8 : Sum (page 8597) 224 29 37018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8597x6_8 : Sum (page 8597) 192 61 (-13951) := join (a:=192) (n:=32) (m:=29) (z:=(-50969)) (w:=37018) p8597x6_7 p8597x7_8
private theorem p8597x4_8 : Sum (page 8597) 128 125 1508 := join (a:=128) (n:=64) (m:=61) (z:=15459) (w:=(-13951)) p8597x4_6 p8597x6_8
private theorem p8597x0_8 : Sum (page 8597) 0 253 (-9829) := join (a:=0) (n:=128) (m:=125) (z:=(-11337)) (w:=1508) p8597x0_4 p8597x4_8
private theorem r8597 : Mixed 8597 8598 := rect_one (certify (K:=448) (blocks:=253) (s:=1318) (t:=(-9829)) (by decide +kernel) s8597x0_3 p8597x0_8 (by decide +kernel))
private theorem g8597 : Mixed 8598 8599 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s8599x0_1 : Sum (candidate 8599) 1 192 647 := checked (by decide +kernel)
private theorem s8599x1_2 : Sum (candidate 8599) 193 192 (-2729) := checked (by decide +kernel)
private theorem s8599x2_3 : Sum (candidate 8599) 385 64 3305 := checked (by decide +kernel)
private theorem s8599x1_3 : Sum (candidate 8599) 193 256 576 := join (a:=193) (n:=192) (m:=64) (z:=(-2729)) (w:=3305) s8599x1_2 s8599x2_3
private theorem s8599x0_3 : Sum (candidate 8599) 1 448 1223 := join (a:=1) (n:=192) (m:=256) (z:=647) (w:=576) s8599x0_1 s8599x1_3
private theorem p8599x0_1 : Sum (page 8599) 0 32 107134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8599x1_2 : Sum (page 8599) 32 32 (-86278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8599x0_2 : Sum (page 8599) 0 64 20856 := join (a:=0) (n:=32) (m:=32) (z:=107134) (w:=(-86278)) p8599x0_1 p8599x1_2
private theorem p8599x2_3 : Sum (page 8599) 64 32 (-110222) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8599x3_4 : Sum (page 8599) 96 32 78183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8599x2_4 : Sum (page 8599) 64 64 (-32039) := join (a:=64) (n:=32) (m:=32) (z:=(-110222)) (w:=78183) p8599x2_3 p8599x3_4
private theorem p8599x0_4 : Sum (page 8599) 0 128 (-11183) := join (a:=0) (n:=64) (m:=64) (z:=20856) (w:=(-32039)) p8599x0_2 p8599x2_4
private theorem p8599x4_5 : Sum (page 8599) 128 32 11633 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8599x5_6 : Sum (page 8599) 160 32 3782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8599x4_6 : Sum (page 8599) 128 64 15415 := join (a:=128) (n:=32) (m:=32) (z:=11633) (w:=3782) p8599x4_5 p8599x5_6
private theorem p8599x6_7 : Sum (page 8599) 192 32 (-50918) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8599x7_8 : Sum (page 8599) 224 29 36952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8599x6_8 : Sum (page 8599) 192 61 (-13966) := join (a:=192) (n:=32) (m:=29) (z:=(-50918)) (w:=36952) p8599x6_7 p8599x7_8
private theorem p8599x4_8 : Sum (page 8599) 128 125 1449 := join (a:=128) (n:=64) (m:=61) (z:=15415) (w:=(-13966)) p8599x4_6 p8599x6_8
private theorem p8599x0_8 : Sum (page 8599) 0 253 (-9734) := join (a:=0) (n:=128) (m:=125) (z:=(-11183)) (w:=1449) p8599x0_4 p8599x4_8
private theorem r8599 : Mixed 8599 8600 := rect_one (certify (K:=448) (blocks:=253) (s:=1223) (t:=(-9734)) (by decide +kernel) s8599x0_3 p8599x0_8 (by decide +kernel))
private theorem g8599 : Mixed 8600 8609 := from_sparse (skip_interval (n:=9) (w:=0x20018080a04038080608) (by decide +kernel))
private theorem s8609x0_1 : Sum (candidate 8609) 1 192 648 := checked (by decide +kernel)
private theorem s8609x1_2 : Sum (candidate 8609) 193 192 (-2677) := checked (by decide +kernel)
private theorem s8609x2_3 : Sum (candidate 8609) 385 64 3238 := checked (by decide +kernel)
private theorem s8609x1_3 : Sum (candidate 8609) 193 256 561 := join (a:=193) (n:=192) (m:=64) (z:=(-2677)) (w:=3238) s8609x1_2 s8609x2_3
private theorem s8609x0_3 : Sum (candidate 8609) 1 448 1209 := join (a:=1) (n:=192) (m:=256) (z:=648) (w:=561) s8609x0_1 s8609x1_3
private theorem p8609x0_1 : Sum (page 8609) 0 32 106996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8609x1_2 : Sum (page 8609) 32 32 (-86267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8609x0_2 : Sum (page 8609) 0 64 20729 := join (a:=0) (n:=32) (m:=32) (z:=106996) (w:=(-86267)) p8609x0_1 p8609x1_2
private theorem p8609x2_3 : Sum (page 8609) 64 32 (-110137) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8609x3_4 : Sum (page 8609) 96 32 78146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8609x2_4 : Sum (page 8609) 64 64 (-31991) := join (a:=64) (n:=32) (m:=32) (z:=(-110137)) (w:=78146) p8609x2_3 p8609x3_4
private theorem p8609x0_4 : Sum (page 8609) 0 128 (-11262) := join (a:=0) (n:=64) (m:=64) (z:=20729) (w:=(-31991)) p8609x0_2 p8609x2_4
private theorem p8609x4_5 : Sum (page 8609) 128 32 11659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8609x5_6 : Sum (page 8609) 160 32 3699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8609x4_6 : Sum (page 8609) 128 64 15358 := join (a:=128) (n:=32) (m:=32) (z:=11659) (w:=3699) p8609x4_5 p8609x5_6
private theorem p8609x6_7 : Sum (page 8609) 192 32 (-50832) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8609x7_8 : Sum (page 8609) 224 29 37016 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8609x6_8 : Sum (page 8609) 192 61 (-13816) := join (a:=192) (n:=32) (m:=29) (z:=(-50832)) (w:=37016) p8609x6_7 p8609x7_8
private theorem p8609x4_8 : Sum (page 8609) 128 125 1542 := join (a:=128) (n:=64) (m:=61) (z:=15358) (w:=(-13816)) p8609x4_6 p8609x6_8
private theorem p8609x0_8 : Sum (page 8609) 0 253 (-9720) := join (a:=0) (n:=128) (m:=125) (z:=(-11262)) (w:=1542) p8609x0_4 p8609x4_8
private theorem r8609 : Mixed 8609 8610 := rect_one (certify (K:=448) (blocks:=253) (s:=1209) (t:=(-9720)) (by decide +kernel) s8609x0_3 p8609x0_8 (by decide +kernel))
private theorem g8609 : Mixed 8610 8623 := from_sparse (skip_interval (n:=13) (w:=0x2128100602038200a020d8109e02) (by decide +kernel))
private theorem s8623x0_1 : Sum (candidate 8623) 1 192 658 := checked (by decide +kernel)
private theorem s8623x1_2 : Sum (candidate 8623) 193 192 (-2400) := checked (by decide +kernel)
private theorem s8623x2_3 : Sum (candidate 8623) 385 63 3127 := checked (by decide +kernel)
private theorem s8623x1_3 : Sum (candidate 8623) 193 255 727 := join (a:=193) (n:=192) (m:=63) (z:=(-2400)) (w:=3127) s8623x1_2 s8623x2_3
private theorem s8623x0_3 : Sum (candidate 8623) 1 447 1385 := join (a:=1) (n:=192) (m:=255) (z:=658) (w:=727) s8623x0_1 s8623x1_3
private theorem p8623x0_1 : Sum (page 8623) 0 32 106755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8623x1_2 : Sum (page 8623) 32 32 (-86117) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8623x0_2 : Sum (page 8623) 0 64 20638 := join (a:=0) (n:=32) (m:=32) (z:=106755) (w:=(-86117)) p8623x0_1 p8623x1_2
private theorem p8623x2_3 : Sum (page 8623) 64 32 (-110012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8623x3_4 : Sum (page 8623) 96 32 78026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8623x2_4 : Sum (page 8623) 64 64 (-31986) := join (a:=64) (n:=32) (m:=32) (z:=(-110012)) (w:=78026) p8623x2_3 p8623x3_4
private theorem p8623x0_4 : Sum (page 8623) 0 128 (-11348) := join (a:=0) (n:=64) (m:=64) (z:=20638) (w:=(-31986)) p8623x0_2 p8623x2_4
private theorem p8623x4_5 : Sum (page 8623) 128 32 11590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8623x5_6 : Sum (page 8623) 160 32 3747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8623x4_6 : Sum (page 8623) 128 64 15337 := join (a:=128) (n:=32) (m:=32) (z:=11590) (w:=3747) p8623x4_5 p8623x5_6
private theorem p8623x6_7 : Sum (page 8623) 192 32 (-50773) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8623x7_8 : Sum (page 8623) 224 29 36907 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8623x6_8 : Sum (page 8623) 192 61 (-13866) := join (a:=192) (n:=32) (m:=29) (z:=(-50773)) (w:=36907) p8623x6_7 p8623x7_8
private theorem p8623x4_8 : Sum (page 8623) 128 125 1471 := join (a:=128) (n:=64) (m:=61) (z:=15337) (w:=(-13866)) p8623x4_6 p8623x6_8
private theorem p8623x0_8 : Sum (page 8623) 0 253 (-9877) := join (a:=0) (n:=128) (m:=125) (z:=(-11348)) (w:=1471) p8623x0_4 p8623x4_8
private theorem r8623 : Mixed 8623 8624 := rect_one (certify (K:=447) (blocks:=253) (s:=1385) (t:=(-9877)) (by decide +kernel) s8623x0_3 p8623x0_8 (by decide +kernel))
private theorem g8623 : Mixed 8624 8627 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s8627x0_1 : Sum (candidate 8627) 1 192 616 := checked (by decide +kernel)
private theorem s8627x1_2 : Sum (candidate 8627) 193 192 (-2459) := checked (by decide +kernel)
private theorem s8627x2_3 : Sum (candidate 8627) 385 63 3129 := checked (by decide +kernel)
private theorem s8627x1_3 : Sum (candidate 8627) 193 255 670 := join (a:=193) (n:=192) (m:=63) (z:=(-2459)) (w:=3129) s8627x1_2 s8627x2_3
private theorem s8627x0_3 : Sum (candidate 8627) 1 447 1286 := join (a:=1) (n:=192) (m:=255) (z:=616) (w:=670) s8627x0_1 s8627x1_3
private theorem p8627x0_1 : Sum (page 8627) 0 32 106789 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8627x1_2 : Sum (page 8627) 32 32 (-86071) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8627x0_2 : Sum (page 8627) 0 64 20718 := join (a:=0) (n:=32) (m:=32) (z:=106789) (w:=(-86071)) p8627x0_1 p8627x1_2
private theorem p8627x2_3 : Sum (page 8627) 64 32 (-109945) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8627x3_4 : Sum (page 8627) 96 32 77960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8627x2_4 : Sum (page 8627) 64 64 (-31985) := join (a:=64) (n:=32) (m:=32) (z:=(-109945)) (w:=77960) p8627x2_3 p8627x3_4
private theorem p8627x0_4 : Sum (page 8627) 0 128 (-11267) := join (a:=0) (n:=64) (m:=64) (z:=20718) (w:=(-31985)) p8627x0_2 p8627x2_4
private theorem p8627x4_5 : Sum (page 8627) 128 32 11567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8627x5_6 : Sum (page 8627) 160 32 3799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8627x4_6 : Sum (page 8627) 128 64 15366 := join (a:=128) (n:=32) (m:=32) (z:=11567) (w:=3799) p8627x4_5 p8627x5_6
private theorem p8627x6_7 : Sum (page 8627) 192 32 (-50811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8627x7_8 : Sum (page 8627) 224 29 36934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8627x6_8 : Sum (page 8627) 192 61 (-13877) := join (a:=192) (n:=32) (m:=29) (z:=(-50811)) (w:=36934) p8627x6_7 p8627x7_8
private theorem p8627x4_8 : Sum (page 8627) 128 125 1489 := join (a:=128) (n:=64) (m:=61) (z:=15366) (w:=(-13877)) p8627x4_6 p8627x6_8
private theorem p8627x0_8 : Sum (page 8627) 0 253 (-9778) := join (a:=0) (n:=128) (m:=125) (z:=(-11267)) (w:=1489) p8627x0_4 p8627x4_8
private theorem r8627 : Mixed 8627 8628 := rect_one (certify (K:=447) (blocks:=253) (s:=1286) (t:=(-9778)) (by decide +kernel) s8627x0_3 p8627x0_8 (by decide +kernel))
private theorem g8627 : Mixed 8628 8629 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s8629x0_1 : Sum (candidate 8629) 1 192 603 := checked (by decide +kernel)
private theorem s8629x1_2 : Sum (candidate 8629) 193 192 (-2427) := checked (by decide +kernel)
private theorem s8629x2_3 : Sum (candidate 8629) 385 63 3110 := checked (by decide +kernel)
private theorem s8629x1_3 : Sum (candidate 8629) 193 255 683 := join (a:=193) (n:=192) (m:=63) (z:=(-2427)) (w:=3110) s8629x1_2 s8629x2_3
private theorem s8629x0_3 : Sum (candidate 8629) 1 447 1286 := join (a:=1) (n:=192) (m:=255) (z:=603) (w:=683) s8629x0_1 s8629x1_3
private theorem p8629x0_1 : Sum (page 8629) 0 32 106715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8629x1_2 : Sum (page 8629) 32 32 (-86001) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8629x0_2 : Sum (page 8629) 0 64 20714 := join (a:=0) (n:=32) (m:=32) (z:=106715) (w:=(-86001)) p8629x0_1 p8629x1_2
private theorem p8629x2_3 : Sum (page 8629) 64 32 (-109971) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8629x3_4 : Sum (page 8629) 96 32 77974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8629x2_4 : Sum (page 8629) 64 64 (-31997) := join (a:=64) (n:=32) (m:=32) (z:=(-109971)) (w:=77974) p8629x2_3 p8629x3_4
private theorem p8629x0_4 : Sum (page 8629) 0 128 (-11283) := join (a:=0) (n:=64) (m:=64) (z:=20714) (w:=(-31997)) p8629x0_2 p8629x2_4
private theorem p8629x4_5 : Sum (page 8629) 128 32 11558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8629x5_6 : Sum (page 8629) 160 32 3825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8629x4_6 : Sum (page 8629) 128 64 15383 := join (a:=128) (n:=32) (m:=32) (z:=11558) (w:=3825) p8629x4_5 p8629x5_6
private theorem p8629x6_7 : Sum (page 8629) 192 32 (-50773) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8629x7_8 : Sum (page 8629) 224 29 36895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8629x6_8 : Sum (page 8629) 192 61 (-13878) := join (a:=192) (n:=32) (m:=29) (z:=(-50773)) (w:=36895) p8629x6_7 p8629x7_8
private theorem p8629x4_8 : Sum (page 8629) 128 125 1505 := join (a:=128) (n:=64) (m:=61) (z:=15383) (w:=(-13878)) p8629x4_6 p8629x6_8
private theorem p8629x0_8 : Sum (page 8629) 0 253 (-9778) := join (a:=0) (n:=128) (m:=125) (z:=(-11283)) (w:=1505) p8629x0_4 p8629x4_8
private theorem r8629 : Mixed 8629 8630 := rect_one (certify (K:=447) (blocks:=253) (s:=1286) (t:=(-9778)) (by decide +kernel) s8629x0_3 p8629x0_8 (by decide +kernel))
private theorem g8629 : Mixed 8630 8641 := from_sparse (skip_interval (n:=11) (w:=0x1006a02018100a022c8201202) (by decide +kernel))
private theorem s8641x0_1 : Sum (candidate 8641) 1 192 481 := checked (by decide +kernel)
private theorem s8641x1_2 : Sum (candidate 8641) 193 192 (-2225) := checked (by decide +kernel)
private theorem s8641x2_3 : Sum (candidate 8641) 385 62 3010 := checked (by decide +kernel)
private theorem s8641x1_3 : Sum (candidate 8641) 193 254 785 := join (a:=193) (n:=192) (m:=62) (z:=(-2225)) (w:=3010) s8641x1_2 s8641x2_3
private theorem s8641x0_3 : Sum (candidate 8641) 1 446 1266 := join (a:=1) (n:=192) (m:=254) (z:=481) (w:=785) s8641x0_1 s8641x1_3
private theorem p8641x0_1 : Sum (page 8641) 0 32 106602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8641x1_2 : Sum (page 8641) 32 32 (-85949) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8641x0_2 : Sum (page 8641) 0 64 20653 := join (a:=0) (n:=32) (m:=32) (z:=106602) (w:=(-85949)) p8641x0_1 p8641x1_2
private theorem p8641x2_3 : Sum (page 8641) 64 32 (-109729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8641x3_4 : Sum (page 8641) 96 32 77849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8641x2_4 : Sum (page 8641) 64 64 (-31880) := join (a:=64) (n:=32) (m:=32) (z:=(-109729)) (w:=77849) p8641x2_3 p8641x3_4
private theorem p8641x0_4 : Sum (page 8641) 0 128 (-11227) := join (a:=0) (n:=64) (m:=64) (z:=20653) (w:=(-31880)) p8641x0_2 p8641x2_4
private theorem p8641x4_5 : Sum (page 8641) 128 32 11509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8641x5_6 : Sum (page 8641) 160 32 3777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8641x4_6 : Sum (page 8641) 128 64 15286 := join (a:=128) (n:=32) (m:=32) (z:=11509) (w:=3777) p8641x4_5 p8641x5_6
private theorem p8641x6_7 : Sum (page 8641) 192 32 (-50649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8641x7_8 : Sum (page 8641) 224 29 36851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8641x6_8 : Sum (page 8641) 192 61 (-13798) := join (a:=192) (n:=32) (m:=29) (z:=(-50649)) (w:=36851) p8641x6_7 p8641x7_8
private theorem p8641x4_8 : Sum (page 8641) 128 125 1488 := join (a:=128) (n:=64) (m:=61) (z:=15286) (w:=(-13798)) p8641x4_6 p8641x6_8
private theorem p8641x0_8 : Sum (page 8641) 0 253 (-9739) := join (a:=0) (n:=128) (m:=125) (z:=(-11227)) (w:=1488) p8641x0_4 p8641x4_8
private theorem r8641 : Mixed 8641 8642 := rect_one (certify (K:=446) (blocks:=253) (s:=1266) (t:=(-9739)) (by decide +kernel) s8641x0_3 p8641x0_8 (by decide +kernel))
private theorem g8641 : Mixed 8642 8647 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s8647x0_1 : Sum (candidate 8647) 1 192 248 := checked (by decide +kernel)
private theorem s8647x1_2 : Sum (candidate 8647) 193 192 (-1914) := checked (by decide +kernel)
private theorem s8647x2_3 : Sum (candidate 8647) 385 62 2889 := checked (by decide +kernel)
private theorem s8647x1_3 : Sum (candidate 8647) 193 254 975 := join (a:=193) (n:=192) (m:=62) (z:=(-1914)) (w:=2889) s8647x1_2 s8647x2_3
private theorem s8647x0_3 : Sum (candidate 8647) 1 446 1223 := join (a:=1) (n:=192) (m:=254) (z:=248) (w:=975) s8647x0_1 s8647x1_3
private theorem p8647x0_1 : Sum (page 8647) 0 32 106512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8647x1_2 : Sum (page 8647) 32 32 (-85868) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8647x0_2 : Sum (page 8647) 0 64 20644 := join (a:=0) (n:=32) (m:=32) (z:=106512) (w:=(-85868)) p8647x0_1 p8647x1_2
private theorem p8647x2_3 : Sum (page 8647) 64 32 (-109691) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8647x3_4 : Sum (page 8647) 96 32 77805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8647x2_4 : Sum (page 8647) 64 64 (-31886) := join (a:=64) (n:=32) (m:=32) (z:=(-109691)) (w:=77805) p8647x2_3 p8647x3_4
private theorem p8647x0_4 : Sum (page 8647) 0 128 (-11242) := join (a:=0) (n:=64) (m:=64) (z:=20644) (w:=(-31886)) p8647x0_2 p8647x2_4
private theorem p8647x4_5 : Sum (page 8647) 128 32 11612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8647x5_6 : Sum (page 8647) 160 32 3752 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8647x4_6 : Sum (page 8647) 128 64 15364 := join (a:=128) (n:=32) (m:=32) (z:=11612) (w:=3752) p8647x4_5 p8647x5_6
private theorem p8647x6_7 : Sum (page 8647) 192 32 (-50651) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8647x7_8 : Sum (page 8647) 224 29 36833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8647x6_8 : Sum (page 8647) 192 61 (-13818) := join (a:=192) (n:=32) (m:=29) (z:=(-50651)) (w:=36833) p8647x6_7 p8647x7_8
private theorem p8647x4_8 : Sum (page 8647) 128 125 1546 := join (a:=128) (n:=64) (m:=61) (z:=15364) (w:=(-13818)) p8647x4_6 p8647x6_8
private theorem p8647x0_8 : Sum (page 8647) 0 253 (-9696) := join (a:=0) (n:=128) (m:=125) (z:=(-11242)) (w:=1546) p8647x0_4 p8647x4_8
private theorem r8647 : Mixed 8647 8648 := rect_one (certify (K:=446) (blocks:=253) (s:=1223) (t:=(-9696)) (by decide +kernel) s8647x0_3 p8647x0_8 (by decide +kernel))
private theorem g8647 : Mixed 8648 8663 := from_sparse (skip_interval (n:=15) (w:=0x80604038081610018082204148081208) (by decide +kernel))
private theorem s8663x0_1 : Sum (candidate 8663) 1 192 564 := checked (by decide +kernel)
private theorem s8663x1_2 : Sum (candidate 8663) 193 192 (-2030) := checked (by decide +kernel)
private theorem s8663x2_3 : Sum (candidate 8663) 385 63 2719 := checked (by decide +kernel)
private theorem s8663x1_3 : Sum (candidate 8663) 193 255 689 := join (a:=193) (n:=192) (m:=63) (z:=(-2030)) (w:=2719) s8663x1_2 s8663x2_3
private theorem s8663x0_3 : Sum (candidate 8663) 1 447 1253 := join (a:=1) (n:=192) (m:=255) (z:=564) (w:=689) s8663x0_1 s8663x1_3
private theorem p8663x0_1 : Sum (page 8663) 0 32 106284 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8663x1_2 : Sum (page 8663) 32 32 (-85687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8663x0_2 : Sum (page 8663) 0 64 20597 := join (a:=0) (n:=32) (m:=32) (z:=106284) (w:=(-85687)) p8663x0_1 p8663x1_2
private theorem p8663x2_3 : Sum (page 8663) 64 32 (-109495) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8663x3_4 : Sum (page 8663) 96 32 77604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8663x2_4 : Sum (page 8663) 64 64 (-31891) := join (a:=64) (n:=32) (m:=32) (z:=(-109495)) (w:=77604) p8663x2_3 p8663x3_4
private theorem p8663x0_4 : Sum (page 8663) 0 128 (-11294) := join (a:=0) (n:=64) (m:=64) (z:=20597) (w:=(-31891)) p8663x0_2 p8663x2_4
private theorem p8663x4_5 : Sum (page 8663) 128 32 11498 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8663x5_6 : Sum (page 8663) 160 32 3782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8663x4_6 : Sum (page 8663) 128 64 15280 := join (a:=128) (n:=32) (m:=32) (z:=11498) (w:=3782) p8663x4_5 p8663x5_6
private theorem p8663x6_7 : Sum (page 8663) 192 32 (-50556) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8663x7_8 : Sum (page 8663) 224 28 20286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8663x6_8 : Sum (page 8663) 192 60 (-30270) := join (a:=192) (n:=32) (m:=28) (z:=(-50556)) (w:=20286) p8663x6_7 p8663x7_8
private theorem p8663x4_8 : Sum (page 8663) 128 124 (-14990) := join (a:=128) (n:=64) (m:=60) (z:=15280) (w:=(-30270)) p8663x4_6 p8663x6_8
private theorem p8663x0_8 : Sum (page 8663) 0 252 (-26284) := join (a:=0) (n:=128) (m:=124) (z:=(-11294)) (w:=(-14990)) p8663x0_4 p8663x4_8
private theorem r8663 : Mixed 8663 8664 := rect_one (certify (K:=447) (blocks:=252) (s:=1253) (t:=(-26284)) (by decide +kernel) s8663x0_3 p8663x0_8 (by decide +kernel))
private theorem g8663 : Mixed 8664 8669 := from_sparse (skip_interval (n:=5) (w:=0x4288080a08) (by decide +kernel))
private theorem s8669x0_1 : Sum (candidate 8669) 1 192 263 := checked (by decide +kernel)
private theorem s8669x1_2 : Sum (candidate 8669) 193 192 (-1753) := checked (by decide +kernel)
private theorem s8669x2_3 : Sum (candidate 8669) 385 63 2602 := checked (by decide +kernel)
private theorem s8669x1_3 : Sum (candidate 8669) 193 255 849 := join (a:=193) (n:=192) (m:=63) (z:=(-1753)) (w:=2602) s8669x1_2 s8669x2_3
private theorem s8669x0_3 : Sum (candidate 8669) 1 447 1112 := join (a:=1) (n:=192) (m:=255) (z:=263) (w:=849) s8669x0_1 s8669x1_3
private theorem p8669x0_1 : Sum (page 8669) 0 32 106251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8669x1_2 : Sum (page 8669) 32 32 (-85643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8669x0_2 : Sum (page 8669) 0 64 20608 := join (a:=0) (n:=32) (m:=32) (z:=106251) (w:=(-85643)) p8669x0_1 p8669x1_2
private theorem p8669x2_3 : Sum (page 8669) 64 32 (-109411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8669x3_4 : Sum (page 8669) 96 32 77516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8669x2_4 : Sum (page 8669) 64 64 (-31895) := join (a:=64) (n:=32) (m:=32) (z:=(-109411)) (w:=77516) p8669x2_3 p8669x3_4
private theorem p8669x0_4 : Sum (page 8669) 0 128 (-11287) := join (a:=0) (n:=64) (m:=64) (z:=20608) (w:=(-31895)) p8669x0_2 p8669x2_4
private theorem p8669x4_5 : Sum (page 8669) 128 32 11542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8669x5_6 : Sum (page 8669) 160 32 3726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8669x4_6 : Sum (page 8669) 128 64 15268 := join (a:=128) (n:=32) (m:=32) (z:=11542) (w:=3726) p8669x4_5 p8669x5_6
private theorem p8669x6_7 : Sum (page 8669) 192 32 (-50406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8669x7_8 : Sum (page 8669) 224 28 20282 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8669x6_8 : Sum (page 8669) 192 60 (-30124) := join (a:=192) (n:=32) (m:=28) (z:=(-50406)) (w:=20282) p8669x6_7 p8669x7_8
private theorem p8669x4_8 : Sum (page 8669) 128 124 (-14856) := join (a:=128) (n:=64) (m:=60) (z:=15268) (w:=(-30124)) p8669x4_6 p8669x6_8
private theorem p8669x0_8 : Sum (page 8669) 0 252 (-26143) := join (a:=0) (n:=128) (m:=124) (z:=(-11287)) (w:=(-14856)) p8669x0_4 p8669x4_8
private theorem r8669 : Mixed 8669 8670 := rect_one (certify (K:=447) (blocks:=252) (s:=1112) (t:=(-26143)) (by decide +kernel) s8669x0_3 p8669x0_8 (by decide +kernel))
private theorem g8669 : Mixed 8670 8677 := from_sparse (skip_interval (n:=7) (w:=0x103202018801a02) (by decide +kernel))
private theorem s8677x0_1 : Sum (candidate 8677) 1 192 112 := checked (by decide +kernel)
private theorem s8677x1_2 : Sum (candidate 8677) 193 192 (-1581) := checked (by decide +kernel)
private theorem s8677x2_3 : Sum (candidate 8677) 385 62 2604 := checked (by decide +kernel)
private theorem s8677x1_3 : Sum (candidate 8677) 193 254 1023 := join (a:=193) (n:=192) (m:=62) (z:=(-1581)) (w:=2604) s8677x1_2 s8677x2_3
private theorem s8677x0_3 : Sum (candidate 8677) 1 446 1135 := join (a:=1) (n:=192) (m:=254) (z:=112) (w:=1023) s8677x0_1 s8677x1_3
private theorem p8677x0_1 : Sum (page 8677) 0 32 106137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8677x1_2 : Sum (page 8677) 32 32 (-85573) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8677x0_2 : Sum (page 8677) 0 64 20564 := join (a:=0) (n:=32) (m:=32) (z:=106137) (w:=(-85573)) p8677x0_1 p8677x1_2
private theorem p8677x2_3 : Sum (page 8677) 64 32 (-109254) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8677x3_4 : Sum (page 8677) 96 32 77476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8677x2_4 : Sum (page 8677) 64 64 (-31778) := join (a:=64) (n:=32) (m:=32) (z:=(-109254)) (w:=77476) p8677x2_3 p8677x3_4
private theorem p8677x0_4 : Sum (page 8677) 0 128 (-11214) := join (a:=0) (n:=64) (m:=64) (z:=20564) (w:=(-31778)) p8677x0_2 p8677x2_4
private theorem p8677x4_5 : Sum (page 8677) 128 32 11549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8677x5_6 : Sum (page 8677) 160 32 3826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8677x4_6 : Sum (page 8677) 128 64 15375 := join (a:=128) (n:=32) (m:=32) (z:=11549) (w:=3826) p8677x4_5 p8677x5_6
private theorem p8677x6_7 : Sum (page 8677) 192 32 (-50458) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8677x7_8 : Sum (page 8677) 224 28 20187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8677x6_8 : Sum (page 8677) 192 60 (-30271) := join (a:=192) (n:=32) (m:=28) (z:=(-50458)) (w:=20187) p8677x6_7 p8677x7_8
private theorem p8677x4_8 : Sum (page 8677) 128 124 (-14896) := join (a:=128) (n:=64) (m:=60) (z:=15375) (w:=(-30271)) p8677x4_6 p8677x6_8
private theorem p8677x0_8 : Sum (page 8677) 0 252 (-26110) := join (a:=0) (n:=128) (m:=124) (z:=(-11214)) (w:=(-14896)) p8677x0_4 p8677x4_8
private theorem r8677 : Mixed 8677 8678 := rect_one (certify (K:=446) (blocks:=252) (s:=1135) (t:=(-26110)) (by decide +kernel) s8677x0_3 p8677x0_8 (by decide +kernel))
private theorem g8677 : Mixed 8678 8681 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s8681x0_1 : Sum (candidate 8681) 1 192 249 := checked (by decide +kernel)
private theorem s8681x1_2 : Sum (candidate 8681) 193 192 (-1514) := checked (by decide +kernel)
private theorem s8681x2_3 : Sum (candidate 8681) 385 62 2533 := checked (by decide +kernel)
private theorem s8681x1_3 : Sum (candidate 8681) 193 254 1019 := join (a:=193) (n:=192) (m:=62) (z:=(-1514)) (w:=2533) s8681x1_2 s8681x2_3
private theorem s8681x0_3 : Sum (candidate 8681) 1 446 1268 := join (a:=1) (n:=192) (m:=254) (z:=249) (w:=1019) s8681x0_1 s8681x1_3
private theorem p8681x0_1 : Sum (page 8681) 0 32 106088 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8681x1_2 : Sum (page 8681) 32 32 (-85472) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8681x0_2 : Sum (page 8681) 0 64 20616 := join (a:=0) (n:=32) (m:=32) (z:=106088) (w:=(-85472)) p8681x0_1 p8681x1_2
private theorem p8681x2_3 : Sum (page 8681) 64 32 (-109284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8681x3_4 : Sum (page 8681) 96 32 77503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8681x2_4 : Sum (page 8681) 64 64 (-31781) := join (a:=64) (n:=32) (m:=32) (z:=(-109284)) (w:=77503) p8681x2_3 p8681x3_4
private theorem p8681x0_4 : Sum (page 8681) 0 128 (-11165) := join (a:=0) (n:=64) (m:=64) (z:=20616) (w:=(-31781)) p8681x0_2 p8681x2_4
private theorem p8681x4_5 : Sum (page 8681) 128 32 11467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8681x5_6 : Sum (page 8681) 160 32 3726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8681x4_6 : Sum (page 8681) 128 64 15193 := join (a:=128) (n:=32) (m:=32) (z:=11467) (w:=3726) p8681x4_5 p8681x5_6
private theorem p8681x6_7 : Sum (page 8681) 192 32 (-50513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8681x7_8 : Sum (page 8681) 224 28 20242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8681x6_8 : Sum (page 8681) 192 60 (-30271) := join (a:=192) (n:=32) (m:=28) (z:=(-50513)) (w:=20242) p8681x6_7 p8681x7_8
private theorem p8681x4_8 : Sum (page 8681) 128 124 (-15078) := join (a:=128) (n:=64) (m:=60) (z:=15193) (w:=(-30271)) p8681x4_6 p8681x6_8
private theorem p8681x0_8 : Sum (page 8681) 0 252 (-26243) := join (a:=0) (n:=128) (m:=124) (z:=(-11165)) (w:=(-15078)) p8681x0_4 p8681x4_8
private theorem r8681 : Mixed 8681 8682 := rect_one (certify (K:=446) (blocks:=252) (s:=1268) (t:=(-26243)) (by decide +kernel) s8681x0_3 p8681x0_8 (by decide +kernel))
private theorem g8681 : Mixed 8682 8689 := from_sparse (skip_interval (n:=7) (w:=0x400e02048102602) (by decide +kernel))
private theorem s8689x0_1 : Sum (candidate 8689) 1 192 150 := checked (by decide +kernel)
private theorem s8689x1_2 : Sum (candidate 8689) 193 192 (-1341) := checked (by decide +kernel)
private theorem s8689x2_3 : Sum (candidate 8689) 385 61 2348 := checked (by decide +kernel)
private theorem s8689x1_3 : Sum (candidate 8689) 193 253 1007 := join (a:=193) (n:=192) (m:=61) (z:=(-1341)) (w:=2348) s8689x1_2 s8689x2_3
private theorem s8689x0_3 : Sum (candidate 8689) 1 445 1157 := join (a:=1) (n:=192) (m:=253) (z:=150) (w:=1007) s8689x0_1 s8689x1_3
private theorem p8689x0_1 : Sum (page 8689) 0 32 106043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8689x1_2 : Sum (page 8689) 32 32 (-85428) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8689x0_2 : Sum (page 8689) 0 64 20615 := join (a:=0) (n:=32) (m:=32) (z:=106043) (w:=(-85428)) p8689x0_1 p8689x1_2
private theorem p8689x2_3 : Sum (page 8689) 64 32 (-109166) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8689x3_4 : Sum (page 8689) 96 32 77385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8689x2_4 : Sum (page 8689) 64 64 (-31781) := join (a:=64) (n:=32) (m:=32) (z:=(-109166)) (w:=77385) p8689x2_3 p8689x3_4
private theorem p8689x0_4 : Sum (page 8689) 0 128 (-11166) := join (a:=0) (n:=64) (m:=64) (z:=20615) (w:=(-31781)) p8689x0_2 p8689x2_4
private theorem p8689x4_5 : Sum (page 8689) 128 32 11552 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8689x5_6 : Sum (page 8689) 160 32 3758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8689x4_6 : Sum (page 8689) 128 64 15310 := join (a:=128) (n:=32) (m:=32) (z:=11552) (w:=3758) p8689x4_5 p8689x5_6
private theorem p8689x6_7 : Sum (page 8689) 192 32 (-50382) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8689x7_8 : Sum (page 8689) 224 28 20162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8689x6_8 : Sum (page 8689) 192 60 (-30220) := join (a:=192) (n:=32) (m:=28) (z:=(-50382)) (w:=20162) p8689x6_7 p8689x7_8
private theorem p8689x4_8 : Sum (page 8689) 128 124 (-14910) := join (a:=128) (n:=64) (m:=60) (z:=15310) (w:=(-30220)) p8689x4_6 p8689x6_8
private theorem p8689x0_8 : Sum (page 8689) 0 252 (-26076) := join (a:=0) (n:=128) (m:=124) (z:=(-11166)) (w:=(-14910)) p8689x0_4 p8689x4_8
private theorem r8689 : Mixed 8689 8690 := rect_one (certify (K:=445) (blocks:=252) (s:=1157) (t:=(-26076)) (by decide +kernel) s8689x0_3 p8689x0_8 (by decide +kernel))
private theorem g8689 : Mixed 8690 8693 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s8693x0_1 : Sum (candidate 8693) 1 192 165 := checked (by decide +kernel)
private theorem s8693x1_2 : Sum (candidate 8693) 193 192 (-1372) := checked (by decide +kernel)
private theorem s8693x2_3 : Sum (candidate 8693) 385 61 2430 := checked (by decide +kernel)
private theorem s8693x1_3 : Sum (candidate 8693) 193 253 1058 := join (a:=193) (n:=192) (m:=61) (z:=(-1372)) (w:=2430) s8693x1_2 s8693x2_3
private theorem s8693x0_3 : Sum (candidate 8693) 1 445 1223 := join (a:=1) (n:=192) (m:=253) (z:=165) (w:=1058) s8693x0_1 s8693x1_3
private theorem p8693x0_1 : Sum (page 8693) 0 32 106028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8693x1_2 : Sum (page 8693) 32 32 (-85340) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8693x0_2 : Sum (page 8693) 0 64 20688 := join (a:=0) (n:=32) (m:=32) (z:=106028) (w:=(-85340)) p8693x0_1 p8693x1_2
private theorem p8693x2_3 : Sum (page 8693) 64 32 (-109128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8693x3_4 : Sum (page 8693) 96 32 77335 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8693x2_4 : Sum (page 8693) 64 64 (-31793) := join (a:=64) (n:=32) (m:=32) (z:=(-109128)) (w:=77335) p8693x2_3 p8693x3_4
private theorem p8693x0_4 : Sum (page 8693) 0 128 (-11105) := join (a:=0) (n:=64) (m:=64) (z:=20688) (w:=(-31793)) p8693x0_2 p8693x2_4
private theorem p8693x4_5 : Sum (page 8693) 128 32 11487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8693x5_6 : Sum (page 8693) 160 32 3716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8693x4_6 : Sum (page 8693) 128 64 15203 := join (a:=128) (n:=32) (m:=32) (z:=11487) (w:=3716) p8693x4_5 p8693x5_6
private theorem p8693x6_7 : Sum (page 8693) 192 32 (-50333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8693x7_8 : Sum (page 8693) 224 28 20093 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8693x6_8 : Sum (page 8693) 192 60 (-30240) := join (a:=192) (n:=32) (m:=28) (z:=(-50333)) (w:=20093) p8693x6_7 p8693x7_8
private theorem p8693x4_8 : Sum (page 8693) 128 124 (-15037) := join (a:=128) (n:=64) (m:=60) (z:=15203) (w:=(-30240)) p8693x4_6 p8693x6_8
private theorem p8693x0_8 : Sum (page 8693) 0 252 (-26142) := join (a:=0) (n:=128) (m:=124) (z:=(-11105)) (w:=(-15037)) p8693x0_4 p8693x4_8
private theorem r8693 : Mixed 8693 8694 := rect_one (certify (K:=445) (blocks:=252) (s:=1223) (t:=(-26142)) (by decide +kernel) s8693x0_3 p8693x0_8 (by decide +kernel))
private theorem g8693 : Mixed 8694 8699 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s8699x0_1 : Sum (candidate 8699) 1 192 149 := checked (by decide +kernel)
private theorem s8699x1_2 : Sum (candidate 8699) 193 192 (-1335) := checked (by decide +kernel)
private theorem s8699x2_3 : Sum (candidate 8699) 385 61 2336 := checked (by decide +kernel)
private theorem s8699x1_3 : Sum (candidate 8699) 193 253 1001 := join (a:=193) (n:=192) (m:=61) (z:=(-1335)) (w:=2336) s8699x1_2 s8699x2_3
private theorem s8699x0_3 : Sum (candidate 8699) 1 445 1150 := join (a:=1) (n:=192) (m:=253) (z:=149) (w:=1001) s8699x0_1 s8699x1_3
private theorem p8699x0_1 : Sum (page 8699) 0 32 105858 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8699x1_2 : Sum (page 8699) 32 32 (-85333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8699x0_2 : Sum (page 8699) 0 64 20525 := join (a:=0) (n:=32) (m:=32) (z:=105858) (w:=(-85333)) p8699x0_1 p8699x1_2
private theorem p8699x2_3 : Sum (page 8699) 64 32 (-109014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8699x3_4 : Sum (page 8699) 96 32 77358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8699x2_4 : Sum (page 8699) 64 64 (-31656) := join (a:=64) (n:=32) (m:=32) (z:=(-109014)) (w:=77358) p8699x2_3 p8699x3_4
private theorem p8699x0_4 : Sum (page 8699) 0 128 (-11131) := join (a:=0) (n:=64) (m:=64) (z:=20525) (w:=(-31656)) p8699x0_2 p8699x2_4
private theorem p8699x4_5 : Sum (page 8699) 128 32 11529 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8699x5_6 : Sum (page 8699) 160 32 3701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8699x4_6 : Sum (page 8699) 128 64 15230 := join (a:=128) (n:=32) (m:=32) (z:=11529) (w:=3701) p8699x4_5 p8699x5_6
private theorem p8699x6_7 : Sum (page 8699) 192 32 (-50358) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8699x7_8 : Sum (page 8699) 224 28 20190 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8699x6_8 : Sum (page 8699) 192 60 (-30168) := join (a:=192) (n:=32) (m:=28) (z:=(-50358)) (w:=20190) p8699x6_7 p8699x7_8
private theorem p8699x4_8 : Sum (page 8699) 128 124 (-14938) := join (a:=128) (n:=64) (m:=60) (z:=15230) (w:=(-30168)) p8699x4_6 p8699x6_8
private theorem p8699x0_8 : Sum (page 8699) 0 252 (-26069) := join (a:=0) (n:=128) (m:=124) (z:=(-11131)) (w:=(-14938)) p8699x0_4 p8699x4_8
private theorem r8699 : Mixed 8699 8700 := rect_one (certify (K:=445) (blocks:=252) (s:=1150) (t:=(-26069)) (by decide +kernel) s8699x0_3 p8699x0_8 (by decide +kernel))
private theorem g8699 : Mixed 8700 8707 := from_sparse (skip_interval (n:=7) (w:=0x80a11048080e04) (by decide +kernel))
private theorem s8707x0_1 : Sum (candidate 8707) 1 192 185 := checked (by decide +kernel)
private theorem s8707x1_2 : Sum (candidate 8707) 193 192 (-1273) := checked (by decide +kernel)
private theorem s8707x2_3 : Sum (candidate 8707) 385 61 2169 := checked (by decide +kernel)
private theorem s8707x1_3 : Sum (candidate 8707) 193 253 896 := join (a:=193) (n:=192) (m:=61) (z:=(-1273)) (w:=2169) s8707x1_2 s8707x2_3
private theorem s8707x0_3 : Sum (candidate 8707) 1 445 1081 := join (a:=1) (n:=192) (m:=253) (z:=185) (w:=896) s8707x0_1 s8707x1_3
private theorem p8707x0_1 : Sum (page 8707) 0 32 105807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8707x1_2 : Sum (page 8707) 32 32 (-85255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8707x0_2 : Sum (page 8707) 0 64 20552 := join (a:=0) (n:=32) (m:=32) (z:=105807) (w:=(-85255)) p8707x0_1 p8707x1_2
private theorem p8707x2_3 : Sum (page 8707) 64 32 (-108901) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8707x3_4 : Sum (page 8707) 96 32 77299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8707x2_4 : Sum (page 8707) 64 64 (-31602) := join (a:=64) (n:=32) (m:=32) (z:=(-108901)) (w:=77299) p8707x2_3 p8707x3_4
private theorem p8707x0_4 : Sum (page 8707) 0 128 (-11050) := join (a:=0) (n:=64) (m:=64) (z:=20552) (w:=(-31602)) p8707x0_2 p8707x2_4
private theorem p8707x4_5 : Sum (page 8707) 128 32 11452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8707x5_6 : Sum (page 8707) 160 32 3735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8707x4_6 : Sum (page 8707) 128 64 15187 := join (a:=128) (n:=32) (m:=32) (z:=11452) (w:=3735) p8707x4_5 p8707x5_6
private theorem p8707x6_7 : Sum (page 8707) 192 32 (-50299) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8707x7_8 : Sum (page 8707) 224 28 20162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8707x6_8 : Sum (page 8707) 192 60 (-30137) := join (a:=192) (n:=32) (m:=28) (z:=(-50299)) (w:=20162) p8707x6_7 p8707x7_8
private theorem p8707x4_8 : Sum (page 8707) 128 124 (-14950) := join (a:=128) (n:=64) (m:=60) (z:=15187) (w:=(-30137)) p8707x4_6 p8707x6_8
private theorem p8707x0_8 : Sum (page 8707) 0 252 (-26000) := join (a:=0) (n:=128) (m:=124) (z:=(-11050)) (w:=(-14950)) p8707x0_4 p8707x4_8
private theorem r8707 : Mixed 8707 8708 := rect_one (certify (K:=445) (blocks:=252) (s:=1081) (t:=(-26000)) (by decide +kernel) s8707x0_3 p8707x0_8 (by decide +kernel))
private theorem g8707 : Mixed 8708 8713 := from_sparse (skip_interval (n:=5) (w:=0x80f8080604) (by decide +kernel))
private theorem s8713x0_1 : Sum (candidate 8713) 1 192 113 := checked (by decide +kernel)
private theorem s8713x1_2 : Sum (candidate 8713) 193 192 (-969) := checked (by decide +kernel)
private theorem s8713x2_3 : Sum (candidate 8713) 385 60 2240 := checked (by decide +kernel)
private theorem s8713x1_3 : Sum (candidate 8713) 193 252 1271 := join (a:=193) (n:=192) (m:=60) (z:=(-969)) (w:=2240) s8713x1_2 s8713x2_3
private theorem s8713x0_3 : Sum (candidate 8713) 1 444 1384 := join (a:=1) (n:=192) (m:=252) (z:=113) (w:=1271) s8713x0_1 s8713x1_3
private theorem p8713x0_1 : Sum (page 8713) 0 32 105730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8713x1_2 : Sum (page 8713) 32 32 (-85137) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8713x0_2 : Sum (page 8713) 0 64 20593 := join (a:=0) (n:=32) (m:=32) (z:=105730) (w:=(-85137)) p8713x0_1 p8713x1_2
private theorem p8713x2_3 : Sum (page 8713) 64 32 (-108907) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8713x3_4 : Sum (page 8713) 96 32 77156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8713x2_4 : Sum (page 8713) 64 64 (-31751) := join (a:=64) (n:=32) (m:=32) (z:=(-108907)) (w:=77156) p8713x2_3 p8713x3_4
private theorem p8713x0_4 : Sum (page 8713) 0 128 (-11158) := join (a:=0) (n:=64) (m:=64) (z:=20593) (w:=(-31751)) p8713x0_2 p8713x2_4
private theorem p8713x4_5 : Sum (page 8713) 128 32 11440 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8713x5_6 : Sum (page 8713) 160 32 3706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8713x4_6 : Sum (page 8713) 128 64 15146 := join (a:=128) (n:=32) (m:=32) (z:=11440) (w:=3706) p8713x4_5 p8713x5_6
private theorem p8713x6_7 : Sum (page 8713) 192 32 (-50318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8713x7_8 : Sum (page 8713) 224 28 20083 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8713x6_8 : Sum (page 8713) 192 60 (-30235) := join (a:=192) (n:=32) (m:=28) (z:=(-50318)) (w:=20083) p8713x6_7 p8713x7_8
private theorem p8713x4_8 : Sum (page 8713) 128 124 (-15089) := join (a:=128) (n:=64) (m:=60) (z:=15146) (w:=(-30235)) p8713x4_6 p8713x6_8
private theorem p8713x0_8 : Sum (page 8713) 0 252 (-26247) := join (a:=0) (n:=128) (m:=124) (z:=(-11158)) (w:=(-15089)) p8713x0_4 p8713x4_8
private theorem r8713 : Mixed 8713 8714 := rect_one (certify (K:=444) (blocks:=252) (s:=1384) (t:=(-26247)) (by decide +kernel) s8713x0_3 p8713x0_8 (by decide +kernel))
private theorem g8713 : Mixed 8714 8719 := from_sparse (skip_interval (n:=5) (w:=0x20b8100602) (by decide +kernel))
private theorem s8719x0_1 : Sum (candidate 8719) 1 192 44 := checked (by decide +kernel)
private theorem s8719x1_2 : Sum (candidate 8719) 193 192 (-972) := checked (by decide +kernel)
private theorem s8719x2_3 : Sum (candidate 8719) 385 62 2028 := checked (by decide +kernel)
private theorem s8719x1_3 : Sum (candidate 8719) 193 254 1056 := join (a:=193) (n:=192) (m:=62) (z:=(-972)) (w:=2028) s8719x1_2 s8719x2_3
private theorem s8719x0_3 : Sum (candidate 8719) 1 446 1100 := join (a:=1) (n:=192) (m:=254) (z:=44) (w:=1056) s8719x0_1 s8719x1_3
private theorem p8719x0_1 : Sum (page 8719) 0 32 105619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8719x1_2 : Sum (page 8719) 32 32 (-85077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8719x0_2 : Sum (page 8719) 0 64 20542 := join (a:=0) (n:=32) (m:=32) (z:=105619) (w:=(-85077)) p8719x0_1 p8719x1_2
private theorem p8719x2_3 : Sum (page 8719) 64 32 (-108856) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8719x3_4 : Sum (page 8719) 96 32 77159 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8719x2_4 : Sum (page 8719) 64 64 (-31697) := join (a:=64) (n:=32) (m:=32) (z:=(-108856)) (w:=77159) p8719x2_3 p8719x3_4
private theorem p8719x0_4 : Sum (page 8719) 0 128 (-11155) := join (a:=0) (n:=64) (m:=64) (z:=20542) (w:=(-31697)) p8719x0_2 p8719x2_4
private theorem p8719x4_5 : Sum (page 8719) 128 32 11433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8719x5_6 : Sum (page 8719) 160 32 3736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8719x4_6 : Sum (page 8719) 128 64 15169 := join (a:=128) (n:=32) (m:=32) (z:=11433) (w:=3736) p8719x4_5 p8719x5_6
private theorem p8719x6_7 : Sum (page 8719) 192 32 (-50204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8719x7_8 : Sum (page 8719) 224 27 22791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8719x6_8 : Sum (page 8719) 192 59 (-27413) := join (a:=192) (n:=32) (m:=27) (z:=(-50204)) (w:=22791) p8719x6_7 p8719x7_8
private theorem p8719x4_8 : Sum (page 8719) 128 123 (-12244) := join (a:=128) (n:=64) (m:=59) (z:=15169) (w:=(-27413)) p8719x4_6 p8719x6_8
private theorem p8719x0_8 : Sum (page 8719) 0 251 (-23399) := join (a:=0) (n:=128) (m:=123) (z:=(-11155)) (w:=(-12244)) p8719x0_4 p8719x4_8
private theorem r8719 : Mixed 8719 8720 := rect_one (certify (K:=446) (blocks:=251) (s:=1100) (t:=(-23399)) (by decide +kernel) s8719x0_3 p8719x0_8 (by decide +kernel))
private theorem g8719 : Mixed 8720 8731 := from_sparse (skip_interval (n:=11) (w:=0x80e08018083204058083610) (by decide +kernel))
private theorem s8731x0_1 : Sum (candidate 8731) 1 192 190 := checked (by decide +kernel)
private theorem s8731x1_2 : Sum (candidate 8731) 193 192 (-822) := checked (by decide +kernel)
private theorem s8731x2_3 : Sum (candidate 8731) 385 61 1885 := checked (by decide +kernel)
private theorem s8731x1_3 : Sum (candidate 8731) 193 253 1063 := join (a:=193) (n:=192) (m:=61) (z:=(-822)) (w:=1885) s8731x1_2 s8731x2_3
private theorem s8731x0_3 : Sum (candidate 8731) 1 445 1253 := join (a:=1) (n:=192) (m:=253) (z:=190) (w:=1063) s8731x0_1 s8731x1_3
private theorem p8731x0_1 : Sum (page 8731) 0 32 105485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8731x1_2 : Sum (page 8731) 32 32 (-84994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8731x0_2 : Sum (page 8731) 0 64 20491 := join (a:=0) (n:=32) (m:=32) (z:=105485) (w:=(-84994)) p8731x0_1 p8731x1_2
private theorem p8731x2_3 : Sum (page 8731) 64 32 (-108649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8731x3_4 : Sum (page 8731) 96 32 77032 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8731x2_4 : Sum (page 8731) 64 64 (-31617) := join (a:=64) (n:=32) (m:=32) (z:=(-108649)) (w:=77032) p8731x2_3 p8731x3_4
private theorem p8731x0_4 : Sum (page 8731) 0 128 (-11126) := join (a:=0) (n:=64) (m:=64) (z:=20491) (w:=(-31617)) p8731x0_2 p8731x2_4
private theorem p8731x4_5 : Sum (page 8731) 128 32 11387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8731x5_6 : Sum (page 8731) 160 32 3743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8731x4_6 : Sum (page 8731) 128 64 15130 := join (a:=128) (n:=32) (m:=32) (z:=11387) (w:=3743) p8731x4_5 p8731x5_6
private theorem p8731x6_7 : Sum (page 8731) 192 32 (-50217) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8731x7_8 : Sum (page 8731) 224 27 22711 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8731x6_8 : Sum (page 8731) 192 59 (-27506) := join (a:=192) (n:=32) (m:=27) (z:=(-50217)) (w:=22711) p8731x6_7 p8731x7_8
private theorem p8731x4_8 : Sum (page 8731) 128 123 (-12376) := join (a:=128) (n:=64) (m:=59) (z:=15130) (w:=(-27506)) p8731x4_6 p8731x6_8
private theorem p8731x0_8 : Sum (page 8731) 0 251 (-23502) := join (a:=0) (n:=128) (m:=123) (z:=(-11126)) (w:=(-12376)) p8731x0_4 p8731x4_8
private theorem r8731 : Mixed 8731 8732 := rect_one (certify (K:=445) (blocks:=251) (s:=1253) (t:=(-23502)) (by decide +kernel) s8731x0_3 p8731x0_8 (by decide +kernel))
private theorem g8731 : Mixed 8732 8737 := from_sparse (skip_interval (n:=5) (w:=0x20028080604) (by decide +kernel))
private theorem s8737x0_1 : Sum (candidate 8737) 1 192 (-30) := checked (by decide +kernel)
private theorem s8737x1_2 : Sum (candidate 8737) 193 192 (-878) := checked (by decide +kernel)
private theorem s8737x2_3 : Sum (candidate 8737) 385 61 1877 := checked (by decide +kernel)
private theorem s8737x1_3 : Sum (candidate 8737) 193 253 999 := join (a:=193) (n:=192) (m:=61) (z:=(-878)) (w:=1877) s8737x1_2 s8737x2_3
private theorem s8737x0_3 : Sum (candidate 8737) 1 445 969 := join (a:=1) (n:=192) (m:=253) (z:=(-30)) (w:=999) s8737x0_1 s8737x1_3
private theorem p8737x0_1 : Sum (page 8737) 0 32 105412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8737x1_2 : Sum (page 8737) 32 32 (-84933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8737x0_2 : Sum (page 8737) 0 64 20479 := join (a:=0) (n:=32) (m:=32) (z:=105412) (w:=(-84933)) p8737x0_1 p8737x1_2
private theorem p8737x2_3 : Sum (page 8737) 64 32 (-108517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8737x3_4 : Sum (page 8737) 96 32 76971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8737x2_4 : Sum (page 8737) 64 64 (-31546) := join (a:=64) (n:=32) (m:=32) (z:=(-108517)) (w:=76971) p8737x2_3 p8737x3_4
private theorem p8737x0_4 : Sum (page 8737) 0 128 (-11067) := join (a:=0) (n:=64) (m:=64) (z:=20479) (w:=(-31546)) p8737x0_2 p8737x2_4
private theorem p8737x4_5 : Sum (page 8737) 128 32 11487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8737x5_6 : Sum (page 8737) 160 32 3687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8737x4_6 : Sum (page 8737) 128 64 15174 := join (a:=128) (n:=32) (m:=32) (z:=11487) (w:=3687) p8737x4_5 p8737x5_6
private theorem p8737x6_7 : Sum (page 8737) 192 32 (-50048) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8737x7_8 : Sum (page 8737) 224 27 22723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8737x6_8 : Sum (page 8737) 192 59 (-27325) := join (a:=192) (n:=32) (m:=27) (z:=(-50048)) (w:=22723) p8737x6_7 p8737x7_8
private theorem p8737x4_8 : Sum (page 8737) 128 123 (-12151) := join (a:=128) (n:=64) (m:=59) (z:=15174) (w:=(-27325)) p8737x4_6 p8737x6_8
private theorem p8737x0_8 : Sum (page 8737) 0 251 (-23218) := join (a:=0) (n:=128) (m:=123) (z:=(-11067)) (w:=(-12151)) p8737x0_4 p8737x4_8
private theorem r8737 : Mixed 8737 8738 := rect_one (certify (K:=445) (blocks:=251) (s:=969) (t:=(-23218)) (by decide +kernel) s8737x0_3 p8737x0_8 (by decide +kernel))
private theorem g8737 : Mixed 8738 8741 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s8741x0_1 : Sum (candidate 8741) 1 192 (-201) := checked (by decide +kernel)
private theorem s8741x1_2 : Sum (candidate 8741) 193 192 (-525) := checked (by decide +kernel)
private theorem s8741x2_3 : Sum (candidate 8741) 385 61 1792 := checked (by decide +kernel)
private theorem s8741x1_3 : Sum (candidate 8741) 193 253 1267 := join (a:=193) (n:=192) (m:=61) (z:=(-525)) (w:=1792) s8741x1_2 s8741x2_3
private theorem s8741x0_3 : Sum (candidate 8741) 1 445 1066 := join (a:=1) (n:=192) (m:=253) (z:=(-201)) (w:=1267) s8741x0_1 s8741x1_3
private theorem p8741x0_1 : Sum (page 8741) 0 32 105334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8741x1_2 : Sum (page 8741) 32 32 (-84871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8741x0_2 : Sum (page 8741) 0 64 20463 := join (a:=0) (n:=32) (m:=32) (z:=105334) (w:=(-84871)) p8741x0_1 p8741x1_2
private theorem p8741x2_3 : Sum (page 8741) 64 32 (-108561) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8741x3_4 : Sum (page 8741) 96 32 76977 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8741x2_4 : Sum (page 8741) 64 64 (-31584) := join (a:=64) (n:=32) (m:=32) (z:=(-108561)) (w:=76977) p8741x2_3 p8741x3_4
private theorem p8741x0_4 : Sum (page 8741) 0 128 (-11121) := join (a:=0) (n:=64) (m:=64) (z:=20463) (w:=(-31584)) p8741x0_2 p8741x2_4
private theorem p8741x4_5 : Sum (page 8741) 128 32 11344 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8741x5_6 : Sum (page 8741) 160 32 3747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8741x4_6 : Sum (page 8741) 128 64 15091 := join (a:=128) (n:=32) (m:=32) (z:=11344) (w:=3747) p8741x4_5 p8741x5_6
private theorem p8741x6_7 : Sum (page 8741) 192 32 (-50066) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8741x7_8 : Sum (page 8741) 224 27 22781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8741x6_8 : Sum (page 8741) 192 59 (-27285) := join (a:=192) (n:=32) (m:=27) (z:=(-50066)) (w:=22781) p8741x6_7 p8741x7_8
private theorem p8741x4_8 : Sum (page 8741) 128 123 (-12194) := join (a:=128) (n:=64) (m:=59) (z:=15091) (w:=(-27285)) p8741x4_6 p8741x6_8
private theorem p8741x0_8 : Sum (page 8741) 0 251 (-23315) := join (a:=0) (n:=128) (m:=123) (z:=(-11121)) (w:=(-12194)) p8741x0_4 p8741x4_8
private theorem r8741 : Mixed 8741 8742 := rect_one (certify (K:=445) (blocks:=251) (s:=1066) (t:=(-23315)) (by decide +kernel) s8741x0_3 p8741x0_8 (by decide +kernel))
private theorem g8741 : Mixed 8742 8747 := from_sparse (skip_interval (n:=5) (w:=0x2018200e02) (by decide +kernel))
private theorem s8747x0_1 : Sum (candidate 8747) 1 192 (-304) := checked (by decide +kernel)
private theorem s8747x1_2 : Sum (candidate 8747) 193 192 (-315) := checked (by decide +kernel)
private theorem s8747x2_3 : Sum (candidate 8747) 385 60 1909 := checked (by decide +kernel)
private theorem s8747x1_3 : Sum (candidate 8747) 193 252 1594 := join (a:=193) (n:=192) (m:=60) (z:=(-315)) (w:=1909) s8747x1_2 s8747x2_3
private theorem s8747x0_3 : Sum (candidate 8747) 1 444 1290 := join (a:=1) (n:=192) (m:=252) (z:=(-304)) (w:=1594) s8747x0_1 s8747x1_3
private theorem p8747x0_1 : Sum (page 8747) 0 32 105314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8747x1_2 : Sum (page 8747) 32 32 (-84845) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8747x0_2 : Sum (page 8747) 0 64 20469 := join (a:=0) (n:=32) (m:=32) (z:=105314) (w:=(-84845)) p8747x0_1 p8747x1_2
private theorem p8747x2_3 : Sum (page 8747) 64 32 (-108531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8747x3_4 : Sum (page 8747) 96 32 76875 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8747x2_4 : Sum (page 8747) 64 64 (-31656) := join (a:=64) (n:=32) (m:=32) (z:=(-108531)) (w:=76875) p8747x2_3 p8747x3_4
private theorem p8747x0_4 : Sum (page 8747) 0 128 (-11187) := join (a:=0) (n:=64) (m:=64) (z:=20469) (w:=(-31656)) p8747x0_2 p8747x2_4
private theorem p8747x4_5 : Sum (page 8747) 128 32 11433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8747x5_6 : Sum (page 8747) 160 32 3702 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8747x4_6 : Sum (page 8747) 128 64 15135 := join (a:=128) (n:=32) (m:=32) (z:=11433) (w:=3702) p8747x4_5 p8747x5_6
private theorem p8747x6_7 : Sum (page 8747) 192 32 (-50135) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8747x7_8 : Sum (page 8747) 224 27 22698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8747x6_8 : Sum (page 8747) 192 59 (-27437) := join (a:=192) (n:=32) (m:=27) (z:=(-50135)) (w:=22698) p8747x6_7 p8747x7_8
private theorem p8747x4_8 : Sum (page 8747) 128 123 (-12302) := join (a:=128) (n:=64) (m:=59) (z:=15135) (w:=(-27437)) p8747x4_6 p8747x6_8
private theorem p8747x0_8 : Sum (page 8747) 0 251 (-23489) := join (a:=0) (n:=128) (m:=123) (z:=(-11187)) (w:=(-12302)) p8747x0_4 p8747x4_8
private theorem r8747 : Mixed 8747 8748 := rect_one (certify (K:=444) (blocks:=251) (s:=1290) (t:=(-23489)) (by decide +kernel) s8747x0_3 p8747x0_8 (by decide +kernel))
private theorem g8747 : Mixed 8748 8753 := from_sparse (skip_interval (n:=5) (w:=0x10018081a04) (by decide +kernel))
private theorem s8753x0_1 : Sum (candidate 8753) 1 192 (-138) := checked (by decide +kernel)
private theorem s8753x1_2 : Sum (candidate 8753) 193 192 (-494) := checked (by decide +kernel)
private theorem s8753x2_3 : Sum (candidate 8753) 385 60 1766 := checked (by decide +kernel)
private theorem s8753x1_3 : Sum (candidate 8753) 193 252 1272 := join (a:=193) (n:=192) (m:=60) (z:=(-494)) (w:=1766) s8753x1_2 s8753x2_3
private theorem s8753x0_3 : Sum (candidate 8753) 1 444 1134 := join (a:=1) (n:=192) (m:=252) (z:=(-138)) (w:=1272) s8753x0_1 s8753x1_3
private theorem p8753x0_1 : Sum (page 8753) 0 32 105303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8753x1_2 : Sum (page 8753) 32 32 (-84787) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8753x0_2 : Sum (page 8753) 0 64 20516 := join (a:=0) (n:=32) (m:=32) (z:=105303) (w:=(-84787)) p8753x0_1 p8753x1_2
private theorem p8753x2_3 : Sum (page 8753) 64 32 (-108438) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8753x3_4 : Sum (page 8753) 96 32 76789 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8753x2_4 : Sum (page 8753) 64 64 (-31649) := join (a:=64) (n:=32) (m:=32) (z:=(-108438)) (w:=76789) p8753x2_3 p8753x3_4
private theorem p8753x0_4 : Sum (page 8753) 0 128 (-11133) := join (a:=0) (n:=64) (m:=64) (z:=20516) (w:=(-31649)) p8753x0_2 p8753x2_4
private theorem p8753x4_5 : Sum (page 8753) 128 32 11319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8753x5_6 : Sum (page 8753) 160 32 3688 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8753x4_6 : Sum (page 8753) 128 64 15007 := join (a:=128) (n:=32) (m:=32) (z:=11319) (w:=3688) p8753x4_5 p8753x5_6
private theorem p8753x6_7 : Sum (page 8753) 192 32 (-49910) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8753x7_8 : Sum (page 8753) 224 27 22703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8753x6_8 : Sum (page 8753) 192 59 (-27207) := join (a:=192) (n:=32) (m:=27) (z:=(-49910)) (w:=22703) p8753x6_7 p8753x7_8
private theorem p8753x4_8 : Sum (page 8753) 128 123 (-12200) := join (a:=128) (n:=64) (m:=59) (z:=15007) (w:=(-27207)) p8753x4_6 p8753x6_8
private theorem p8753x0_8 : Sum (page 8753) 0 251 (-23333) := join (a:=0) (n:=128) (m:=123) (z:=(-11133)) (w:=(-12200)) p8753x0_4 p8753x4_8
private theorem r8753 : Mixed 8753 8754 := rect_one (certify (K:=444) (blocks:=251) (s:=1134) (t:=(-23333)) (by decide +kernel) s8753x0_3 p8753x0_8 (by decide +kernel))
private theorem g8753 : Mixed 8754 8761 := from_sparse (skip_interval (n:=7) (w:=0x202602048100a02) (by decide +kernel))
private theorem s8761x0_1 : Sum (candidate 8761) 1 192 32 := checked (by decide +kernel)
private theorem s8761x1_2 : Sum (candidate 8761) 193 192 (-629) := checked (by decide +kernel)
private theorem s8761x2_3 : Sum (candidate 8761) 385 60 1693 := checked (by decide +kernel)
private theorem s8761x1_3 : Sum (candidate 8761) 193 252 1064 := join (a:=193) (n:=192) (m:=60) (z:=(-629)) (w:=1693) s8761x1_2 s8761x2_3
private theorem s8761x0_3 : Sum (candidate 8761) 1 444 1096 := join (a:=1) (n:=192) (m:=252) (z:=32) (w:=1064) s8761x0_1 s8761x1_3
private theorem p8761x0_1 : Sum (page 8761) 0 32 105146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8761x1_2 : Sum (page 8761) 32 32 (-84648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8761x0_2 : Sum (page 8761) 0 64 20498 := join (a:=0) (n:=32) (m:=32) (z:=105146) (w:=(-84648)) p8761x0_1 p8761x1_2
private theorem p8761x2_3 : Sum (page 8761) 64 32 (-108307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8761x3_4 : Sum (page 8761) 96 32 76717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8761x2_4 : Sum (page 8761) 64 64 (-31590) := join (a:=64) (n:=32) (m:=32) (z:=(-108307)) (w:=76717) p8761x2_3 p8761x3_4
private theorem p8761x0_4 : Sum (page 8761) 0 128 (-11092) := join (a:=0) (n:=64) (m:=64) (z:=20498) (w:=(-31590)) p8761x0_2 p8761x2_4
private theorem p8761x4_5 : Sum (page 8761) 128 32 11480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8761x5_6 : Sum (page 8761) 160 32 3676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8761x4_6 : Sum (page 8761) 128 64 15156 := join (a:=128) (n:=32) (m:=32) (z:=11480) (w:=3676) p8761x4_5 p8761x5_6
private theorem p8761x6_7 : Sum (page 8761) 192 32 (-50039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8761x7_8 : Sum (page 8761) 224 27 22680 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8761x6_8 : Sum (page 8761) 192 59 (-27359) := join (a:=192) (n:=32) (m:=27) (z:=(-50039)) (w:=22680) p8761x6_7 p8761x7_8
private theorem p8761x4_8 : Sum (page 8761) 128 123 (-12203) := join (a:=128) (n:=64) (m:=59) (z:=15156) (w:=(-27359)) p8761x4_6 p8761x6_8
private theorem p8761x0_8 : Sum (page 8761) 0 251 (-23295) := join (a:=0) (n:=128) (m:=123) (z:=(-11092)) (w:=(-12203)) p8761x0_4 p8761x4_8
private theorem r8761 : Mixed 8761 8762 := rect_one (certify (K:=444) (blocks:=251) (s:=1096) (t:=(-23295)) (by decide +kernel) s8761x0_3 p8761x0_8 (by decide +kernel))
private theorem g8761 : Mixed 8762 8779 := from_sparse (skip_interval (n:=17) (w:=0x22182036020f8106202019001602028100602) (by decide +kernel))
private theorem s8779x0_1 : Sum (candidate 8779) 1 192 (-198) := checked (by decide +kernel)
private theorem s8779x1_2 : Sum (candidate 8779) 193 192 (-184) := checked (by decide +kernel)
private theorem s8779x2_3 : Sum (candidate 8779) 385 59 1524 := checked (by decide +kernel)
private theorem s8779x1_3 : Sum (candidate 8779) 193 251 1340 := join (a:=193) (n:=192) (m:=59) (z:=(-184)) (w:=1524) s8779x1_2 s8779x2_3
private theorem s8779x0_3 : Sum (candidate 8779) 1 443 1142 := join (a:=1) (n:=192) (m:=251) (z:=(-198)) (w:=1340) s8779x0_1 s8779x1_3
private theorem p8779x0_1 : Sum (page 8779) 0 32 104885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8779x1_2 : Sum (page 8779) 32 32 (-84542) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8779x0_2 : Sum (page 8779) 0 64 20343 := join (a:=0) (n:=32) (m:=32) (z:=104885) (w:=(-84542)) p8779x0_1 p8779x1_2
private theorem p8779x2_3 : Sum (page 8779) 64 32 (-108047) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8779x3_4 : Sum (page 8779) 96 32 76606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8779x2_4 : Sum (page 8779) 64 64 (-31441) := join (a:=64) (n:=32) (m:=32) (z:=(-108047)) (w:=76606) p8779x2_3 p8779x3_4
private theorem p8779x0_4 : Sum (page 8779) 0 128 (-11098) := join (a:=0) (n:=64) (m:=64) (z:=20343) (w:=(-31441)) p8779x0_2 p8779x2_4
private theorem p8779x4_5 : Sum (page 8779) 128 32 11437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8779x5_6 : Sum (page 8779) 160 32 3709 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8779x4_6 : Sum (page 8779) 128 64 15146 := join (a:=128) (n:=32) (m:=32) (z:=11437) (w:=3709) p8779x4_5 p8779x5_6
private theorem p8779x6_7 : Sum (page 8779) 192 32 (-49975) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8779x7_8 : Sum (page 8779) 224 27 22636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8779x6_8 : Sum (page 8779) 192 59 (-27339) := join (a:=192) (n:=32) (m:=27) (z:=(-49975)) (w:=22636) p8779x6_7 p8779x7_8
private theorem p8779x4_8 : Sum (page 8779) 128 123 (-12193) := join (a:=128) (n:=64) (m:=59) (z:=15146) (w:=(-27339)) p8779x4_6 p8779x6_8
private theorem p8779x0_8 : Sum (page 8779) 0 251 (-23291) := join (a:=0) (n:=128) (m:=123) (z:=(-11098)) (w:=(-12193)) p8779x0_4 p8779x4_8
private theorem r8779 : Mixed 8779 8780 := rect_one (certify (K:=443) (blocks:=251) (s:=1142) (t:=(-23291)) (by decide +kernel) s8779x0_3 p8779x0_8 (by decide +kernel))
private theorem g8779 : Mixed 8780 8783 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s8783x0_1 : Sum (candidate 8783) 1 192 (-287) := checked (by decide +kernel)
private theorem s8783x1_2 : Sum (candidate 8783) 193 192 (-267) := checked (by decide +kernel)
private theorem s8783x2_3 : Sum (candidate 8783) 385 58 1595 := checked (by decide +kernel)
private theorem s8783x1_3 : Sum (candidate 8783) 193 250 1328 := join (a:=193) (n:=192) (m:=58) (z:=(-267)) (w:=1595) s8783x1_2 s8783x2_3
private theorem s8783x0_3 : Sum (candidate 8783) 1 442 1041 := join (a:=1) (n:=192) (m:=250) (z:=(-287)) (w:=1328) s8783x0_1 s8783x1_3
private theorem p8783x0_1 : Sum (page 8783) 0 32 104879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8783x1_2 : Sum (page 8783) 32 32 (-84413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8783x0_2 : Sum (page 8783) 0 64 20466 := join (a:=0) (n:=32) (m:=32) (z:=104879) (w:=(-84413)) p8783x0_1 p8783x1_2
private theorem p8783x2_3 : Sum (page 8783) 64 32 (-108029) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8783x3_4 : Sum (page 8783) 96 32 76564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8783x2_4 : Sum (page 8783) 64 64 (-31465) := join (a:=64) (n:=32) (m:=32) (z:=(-108029)) (w:=76564) p8783x2_3 p8783x3_4
private theorem p8783x0_4 : Sum (page 8783) 0 128 (-10999) := join (a:=0) (n:=64) (m:=64) (z:=20466) (w:=(-31465)) p8783x0_2 p8783x2_4
private theorem p8783x4_5 : Sum (page 8783) 128 32 11435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8783x5_6 : Sum (page 8783) 160 32 3667 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8783x4_6 : Sum (page 8783) 128 64 15102 := join (a:=128) (n:=32) (m:=32) (z:=11435) (w:=3667) p8783x4_5 p8783x5_6
private theorem p8783x6_7 : Sum (page 8783) 192 32 (-49886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8783x7_8 : Sum (page 8783) 224 27 22643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8783x6_8 : Sum (page 8783) 192 59 (-27243) := join (a:=192) (n:=32) (m:=27) (z:=(-49886)) (w:=22643) p8783x6_7 p8783x7_8
private theorem p8783x4_8 : Sum (page 8783) 128 123 (-12141) := join (a:=128) (n:=64) (m:=59) (z:=15102) (w:=(-27243)) p8783x4_6 p8783x6_8
private theorem p8783x0_8 : Sum (page 8783) 0 251 (-23140) := join (a:=0) (n:=128) (m:=123) (z:=(-10999)) (w:=(-12141)) p8783x0_4 p8783x4_8
private theorem r8783 : Mixed 8783 8784 := rect_one (certify (K:=442) (blocks:=251) (s:=1041) (t:=(-23140)) (by decide +kernel) s8783x0_3 p8783x0_8 (by decide +kernel))
private theorem g8783 : Mixed 8784 8803 := from_sparse (skip_interval (n:=19) (w:=0x81a200180826040280812081d8081604018080a10) (by decide +kernel))
private theorem s8803x0_1 : Sum (candidate 8803) 1 192 (-402) := checked (by decide +kernel)
private theorem s8803x1_2 : Sum (candidate 8803) 193 192 72 := checked (by decide +kernel)
private theorem s8803x2_3 : Sum (candidate 8803) 385 59 1245 := checked (by decide +kernel)
private theorem s8803x1_3 : Sum (candidate 8803) 193 251 1317 := join (a:=193) (n:=192) (m:=59) (z:=72) (w:=1245) s8803x1_2 s8803x2_3
private theorem s8803x0_3 : Sum (candidate 8803) 1 443 915 := join (a:=1) (n:=192) (m:=251) (z:=(-402)) (w:=1317) s8803x0_1 s8803x1_3
private theorem p8803x0_1 : Sum (page 8803) 0 32 104672 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8803x1_2 : Sum (page 8803) 32 32 (-84386) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8803x0_2 : Sum (page 8803) 0 64 20286 := join (a:=0) (n:=32) (m:=32) (z:=104672) (w:=(-84386)) p8803x0_1 p8803x1_2
private theorem p8803x2_3 : Sum (page 8803) 64 32 (-107763) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8803x3_4 : Sum (page 8803) 96 32 76360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8803x2_4 : Sum (page 8803) 64 64 (-31403) := join (a:=64) (n:=32) (m:=32) (z:=(-107763)) (w:=76360) p8803x2_3 p8803x3_4
private theorem p8803x0_4 : Sum (page 8803) 0 128 (-11117) := join (a:=0) (n:=64) (m:=64) (z:=20286) (w:=(-31403)) p8803x0_2 p8803x2_4
private theorem p8803x4_5 : Sum (page 8803) 128 32 11379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8803x5_6 : Sum (page 8803) 160 32 3640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8803x4_6 : Sum (page 8803) 128 64 15019 := join (a:=128) (n:=32) (m:=32) (z:=11379) (w:=3640) p8803x4_5 p8803x5_6
private theorem p8803x6_7 : Sum (page 8803) 192 32 (-49577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8803x7_8 : Sum (page 8803) 224 26 11093 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8803x6_8 : Sum (page 8803) 192 58 (-38484) := join (a:=192) (n:=32) (m:=26) (z:=(-49577)) (w:=11093) p8803x6_7 p8803x7_8
private theorem p8803x4_8 : Sum (page 8803) 128 122 (-23465) := join (a:=128) (n:=64) (m:=58) (z:=15019) (w:=(-38484)) p8803x4_6 p8803x6_8
private theorem p8803x0_8 : Sum (page 8803) 0 250 (-34582) := join (a:=0) (n:=128) (m:=122) (z:=(-11117)) (w:=(-23465)) p8803x0_4 p8803x4_8
private theorem r8803 : Mixed 8803 8804 := rect_one (certify (K:=443) (blocks:=250) (s:=915) (t:=(-34582)) (by decide +kernel) s8803x0_3 p8803x0_8 (by decide +kernel))
private theorem g8803 : Mixed 8804 8807 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s8807x0_1 : Sum (candidate 8807) 1 192 (-254) := checked (by decide +kernel)
private theorem s8807x1_2 : Sum (candidate 8807) 193 192 (-66) := checked (by decide +kernel)
private theorem s8807x2_3 : Sum (candidate 8807) 385 59 1271 := checked (by decide +kernel)
private theorem s8807x1_3 : Sum (candidate 8807) 193 251 1205 := join (a:=193) (n:=192) (m:=59) (z:=(-66)) (w:=1271) s8807x1_2 s8807x2_3
private theorem s8807x0_3 : Sum (candidate 8807) 1 443 951 := join (a:=1) (n:=192) (m:=251) (z:=(-254)) (w:=1205) s8807x0_1 s8807x1_3
private theorem p8807x0_1 : Sum (page 8807) 0 32 104558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8807x1_2 : Sum (page 8807) 32 32 (-84265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8807x0_2 : Sum (page 8807) 0 64 20293 := join (a:=0) (n:=32) (m:=32) (z:=104558) (w:=(-84265)) p8807x0_1 p8807x1_2
private theorem p8807x2_3 : Sum (page 8807) 64 32 (-107621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8807x3_4 : Sum (page 8807) 96 32 76361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8807x2_4 : Sum (page 8807) 64 64 (-31260) := join (a:=64) (n:=32) (m:=32) (z:=(-107621)) (w:=76361) p8807x2_3 p8807x3_4
private theorem p8807x0_4 : Sum (page 8807) 0 128 (-10967) := join (a:=0) (n:=64) (m:=64) (z:=20293) (w:=(-31260)) p8807x0_2 p8807x2_4
private theorem p8807x4_5 : Sum (page 8807) 128 32 11357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8807x5_6 : Sum (page 8807) 160 32 3711 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8807x4_6 : Sum (page 8807) 128 64 15068 := join (a:=128) (n:=32) (m:=32) (z:=11357) (w:=3711) p8807x4_5 p8807x5_6
private theorem p8807x6_7 : Sum (page 8807) 192 32 (-49730) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8807x7_8 : Sum (page 8807) 224 26 11011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8807x6_8 : Sum (page 8807) 192 58 (-38719) := join (a:=192) (n:=32) (m:=26) (z:=(-49730)) (w:=11011) p8807x6_7 p8807x7_8
private theorem p8807x4_8 : Sum (page 8807) 128 122 (-23651) := join (a:=128) (n:=64) (m:=58) (z:=15068) (w:=(-38719)) p8807x4_6 p8807x6_8
private theorem p8807x0_8 : Sum (page 8807) 0 250 (-34618) := join (a:=0) (n:=128) (m:=122) (z:=(-10967)) (w:=(-23651)) p8807x0_4 p8807x4_8
private theorem r8807 : Mixed 8807 8808 := rect_one (certify (K:=443) (blocks:=250) (s:=951) (t:=(-34618)) (by decide +kernel) s8807x0_3 p8807x0_8 (by decide +kernel))
private theorem g8807 : Mixed 8808 8819 := from_sparse (skip_interval (n:=11) (w:=0x80610028080e04048082e08) (by decide +kernel))
private theorem s8819x0_1 : Sum (candidate 8819) 1 192 (-363) := checked (by decide +kernel)
private theorem s8819x1_2 : Sum (candidate 8819) 193 192 8 := checked (by decide +kernel)
private theorem s8819x2_3 : Sum (candidate 8819) 385 58 1289 := checked (by decide +kernel)
private theorem s8819x1_3 : Sum (candidate 8819) 193 250 1297 := join (a:=193) (n:=192) (m:=58) (z:=8) (w:=1289) s8819x1_2 s8819x2_3
private theorem s8819x0_3 : Sum (candidate 8819) 1 442 934 := join (a:=1) (n:=192) (m:=250) (z:=(-363)) (w:=1297) s8819x0_1 s8819x1_3
private theorem p8819x0_1 : Sum (page 8819) 0 32 104387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8819x1_2 : Sum (page 8819) 32 32 (-84194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8819x0_2 : Sum (page 8819) 0 64 20193 := join (a:=0) (n:=32) (m:=32) (z:=104387) (w:=(-84194)) p8819x0_1 p8819x1_2
private theorem p8819x2_3 : Sum (page 8819) 64 32 (-107498) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8819x3_4 : Sum (page 8819) 96 32 76230 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8819x2_4 : Sum (page 8819) 64 64 (-31268) := join (a:=64) (n:=32) (m:=32) (z:=(-107498)) (w:=76230) p8819x2_3 p8819x3_4
private theorem p8819x0_4 : Sum (page 8819) 0 128 (-11075) := join (a:=0) (n:=64) (m:=64) (z:=20193) (w:=(-31268)) p8819x0_2 p8819x2_4
private theorem p8819x4_5 : Sum (page 8819) 128 32 11308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8819x5_6 : Sum (page 8819) 160 32 3668 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8819x4_6 : Sum (page 8819) 128 64 14976 := join (a:=128) (n:=32) (m:=32) (z:=11308) (w:=3668) p8819x4_5 p8819x5_6
private theorem p8819x6_7 : Sum (page 8819) 192 32 (-49501) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8819x7_8 : Sum (page 8819) 224 26 11075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8819x6_8 : Sum (page 8819) 192 58 (-38426) := join (a:=192) (n:=32) (m:=26) (z:=(-49501)) (w:=11075) p8819x6_7 p8819x7_8
private theorem p8819x4_8 : Sum (page 8819) 128 122 (-23450) := join (a:=128) (n:=64) (m:=58) (z:=14976) (w:=(-38426)) p8819x4_6 p8819x6_8
private theorem p8819x0_8 : Sum (page 8819) 0 250 (-34525) := join (a:=0) (n:=128) (m:=122) (z:=(-11075)) (w:=(-23450)) p8819x0_4 p8819x4_8
private theorem r8819 : Mixed 8819 8820 := rect_one (certify (K:=442) (blocks:=250) (s:=934) (t:=(-34525)) (by decide +kernel) s8819x0_3 p8819x0_8 (by decide +kernel))
private theorem g8819 : Mixed 8820 8821 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s8821x0_1 : Sum (candidate 8821) 1 192 (-471) := checked (by decide +kernel)
private theorem s8821x1_2 : Sum (candidate 8821) 193 192 49 := checked (by decide +kernel)
private theorem s8821x2_3 : Sum (candidate 8821) 385 58 1179 := checked (by decide +kernel)
private theorem s8821x1_3 : Sum (candidate 8821) 193 250 1228 := join (a:=193) (n:=192) (m:=58) (z:=49) (w:=1179) s8821x1_2 s8821x2_3
private theorem s8821x0_3 : Sum (candidate 8821) 1 442 757 := join (a:=1) (n:=192) (m:=250) (z:=(-471)) (w:=1228) s8821x0_1 s8821x1_3
private theorem p8821x0_1 : Sum (page 8821) 0 32 104365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8821x1_2 : Sum (page 8821) 32 32 (-84080) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8821x0_2 : Sum (page 8821) 0 64 20285 := join (a:=0) (n:=32) (m:=32) (z:=104365) (w:=(-84080)) p8821x0_1 p8821x1_2
private theorem p8821x2_3 : Sum (page 8821) 64 32 (-107564) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8821x3_4 : Sum (page 8821) 96 32 76272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8821x2_4 : Sum (page 8821) 64 64 (-31292) := join (a:=64) (n:=32) (m:=32) (z:=(-107564)) (w:=76272) p8821x2_3 p8821x3_4
private theorem p8821x0_4 : Sum (page 8821) 0 128 (-11007) := join (a:=0) (n:=64) (m:=64) (z:=20285) (w:=(-31292)) p8821x0_2 p8821x2_4
private theorem p8821x4_5 : Sum (page 8821) 128 32 11365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8821x5_6 : Sum (page 8821) 160 32 3716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8821x4_6 : Sum (page 8821) 128 64 15081 := join (a:=128) (n:=32) (m:=32) (z:=11365) (w:=3716) p8821x4_5 p8821x5_6
private theorem p8821x6_7 : Sum (page 8821) 192 32 (-49518) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8821x7_8 : Sum (page 8821) 224 26 11096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8821x6_8 : Sum (page 8821) 192 58 (-38422) := join (a:=192) (n:=32) (m:=26) (z:=(-49518)) (w:=11096) p8821x6_7 p8821x7_8
private theorem p8821x4_8 : Sum (page 8821) 128 122 (-23341) := join (a:=128) (n:=64) (m:=58) (z:=15081) (w:=(-38422)) p8821x4_6 p8821x6_8
private theorem p8821x0_8 : Sum (page 8821) 0 250 (-34348) := join (a:=0) (n:=128) (m:=122) (z:=(-11007)) (w:=(-23341)) p8821x0_4 p8821x4_8
private theorem r8821 : Mixed 8821 8822 := rect_one (certify (K:=442) (blocks:=250) (s:=757) (t:=(-34348)) (by decide +kernel) s8821x0_3 p8821x0_8 (by decide +kernel))
private theorem g8821 : Mixed 8822 8831 := from_sparse (skip_interval (n:=9) (w:=0x2288100e020c8200602) (by decide +kernel))
private theorem s8831x0_1 : Sum (candidate 8831) 1 192 (-342) := checked (by decide +kernel)
private theorem s8831x1_2 : Sum (candidate 8831) 193 192 310 := checked (by decide +kernel)
private theorem s8831x2_3 : Sum (candidate 8831) 385 58 1113 := checked (by decide +kernel)
private theorem s8831x1_3 : Sum (candidate 8831) 193 250 1423 := join (a:=193) (n:=192) (m:=58) (z:=310) (w:=1113) s8831x1_2 s8831x2_3
private theorem s8831x0_3 : Sum (candidate 8831) 1 442 1081 := join (a:=1) (n:=192) (m:=250) (z:=(-342)) (w:=1423) s8831x0_1 s8831x1_3
private theorem p8831x0_1 : Sum (page 8831) 0 32 104297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8831x1_2 : Sum (page 8831) 32 32 (-84051) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8831x0_2 : Sum (page 8831) 0 64 20246 := join (a:=0) (n:=32) (m:=32) (z:=104297) (w:=(-84051)) p8831x0_1 p8831x1_2
private theorem p8831x2_3 : Sum (page 8831) 64 32 (-107384) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8831x3_4 : Sum (page 8831) 96 32 76206 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8831x2_4 : Sum (page 8831) 64 64 (-31178) := join (a:=64) (n:=32) (m:=32) (z:=(-107384)) (w:=76206) p8831x2_3 p8831x3_4
private theorem p8831x0_4 : Sum (page 8831) 0 128 (-10932) := join (a:=0) (n:=64) (m:=64) (z:=20246) (w:=(-31178)) p8831x0_2 p8831x2_4
private theorem p8831x4_5 : Sum (page 8831) 128 32 11290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8831x5_6 : Sum (page 8831) 160 32 3656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8831x4_6 : Sum (page 8831) 128 64 14946 := join (a:=128) (n:=32) (m:=32) (z:=11290) (w:=3656) p8831x4_5 p8831x5_6
private theorem p8831x6_7 : Sum (page 8831) 192 32 (-49689) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8831x7_8 : Sum (page 8831) 224 26 11003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8831x6_8 : Sum (page 8831) 192 58 (-38686) := join (a:=192) (n:=32) (m:=26) (z:=(-49689)) (w:=11003) p8831x6_7 p8831x7_8
private theorem p8831x4_8 : Sum (page 8831) 128 122 (-23740) := join (a:=128) (n:=64) (m:=58) (z:=14946) (w:=(-38686)) p8831x4_6 p8831x6_8
private theorem p8831x0_8 : Sum (page 8831) 0 250 (-34672) := join (a:=0) (n:=128) (m:=122) (z:=(-10932)) (w:=(-23740)) p8831x0_4 p8831x4_8
private theorem r8831 : Mixed 8831 8832 := rect_one (certify (K:=442) (blocks:=250) (s:=1081) (t:=(-34672)) (by decide +kernel) s8831x0_3 p8831x0_8 (by decide +kernel))
private theorem g8831 : Mixed 8832 8837 := from_sparse (skip_interval (n:=5) (w:=0x4018089245) (by decide +kernel))
private theorem s8837x0_1 : Sum (candidate 8837) 1 192 (-717) := checked (by decide +kernel)
private theorem s8837x1_2 : Sum (candidate 8837) 193 192 385 := checked (by decide +kernel)
private theorem s8837x2_3 : Sum (candidate 8837) 385 58 1089 := checked (by decide +kernel)
private theorem s8837x1_3 : Sum (candidate 8837) 193 250 1474 := join (a:=193) (n:=192) (m:=58) (z:=385) (w:=1089) s8837x1_2 s8837x2_3
private theorem s8837x0_3 : Sum (candidate 8837) 1 442 757 := join (a:=1) (n:=192) (m:=250) (z:=(-717)) (w:=1474) s8837x0_1 s8837x1_3
private theorem p8837x0_1 : Sum (page 8837) 0 32 104254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8837x1_2 : Sum (page 8837) 32 32 (-84038) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8837x0_2 : Sum (page 8837) 0 64 20216 := join (a:=0) (n:=32) (m:=32) (z:=104254) (w:=(-84038)) p8837x0_1 p8837x1_2
private theorem p8837x2_3 : Sum (page 8837) 64 32 (-107263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8837x3_4 : Sum (page 8837) 96 32 76044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8837x2_4 : Sum (page 8837) 64 64 (-31219) := join (a:=64) (n:=32) (m:=32) (z:=(-107263)) (w:=76044) p8837x2_3 p8837x3_4
private theorem p8837x0_4 : Sum (page 8837) 0 128 (-11003) := join (a:=0) (n:=64) (m:=64) (z:=20216) (w:=(-31219)) p8837x0_2 p8837x2_4
private theorem p8837x4_5 : Sum (page 8837) 128 32 11338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8837x5_6 : Sum (page 8837) 160 32 3693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8837x4_6 : Sum (page 8837) 128 64 15031 := join (a:=128) (n:=32) (m:=32) (z:=11338) (w:=3693) p8837x4_5 p8837x5_6
private theorem p8837x6_7 : Sum (page 8837) 192 32 (-49442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8837x7_8 : Sum (page 8837) 224 26 11066 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8837x6_8 : Sum (page 8837) 192 58 (-38376) := join (a:=192) (n:=32) (m:=26) (z:=(-49442)) (w:=11066) p8837x6_7 p8837x7_8
private theorem p8837x4_8 : Sum (page 8837) 128 122 (-23345) := join (a:=128) (n:=64) (m:=58) (z:=15031) (w:=(-38376)) p8837x4_6 p8837x6_8
private theorem p8837x0_8 : Sum (page 8837) 0 250 (-34348) := join (a:=0) (n:=128) (m:=122) (z:=(-11003)) (w:=(-23345)) p8837x0_4 p8837x4_8
private theorem r8837 : Mixed 8837 8838 := rect_one (certify (K:=442) (blocks:=250) (s:=757) (t:=(-34348)) (by decide +kernel) s8837x0_3 p8837x0_8 (by decide +kernel))
private theorem g8837 : Mixed 8838 8839 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s8839x0_1 : Sum (candidate 8839) 1 192 (-592) := checked (by decide +kernel)
private theorem s8839x1_2 : Sum (candidate 8839) 193 192 360 := checked (by decide +kernel)
private theorem s8839x2_3 : Sum (candidate 8839) 385 57 1151 := checked (by decide +kernel)
private theorem s8839x1_3 : Sum (candidate 8839) 193 249 1511 := join (a:=193) (n:=192) (m:=57) (z:=360) (w:=1151) s8839x1_2 s8839x2_3
private theorem s8839x0_3 : Sum (candidate 8839) 1 441 919 := join (a:=1) (n:=192) (m:=249) (z:=(-592)) (w:=1511) s8839x0_1 s8839x1_3
private theorem p8839x0_1 : Sum (page 8839) 0 32 104257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8839x1_2 : Sum (page 8839) 32 32 (-83978) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8839x0_2 : Sum (page 8839) 0 64 20279 := join (a:=0) (n:=32) (m:=32) (z:=104257) (w:=(-83978)) p8839x0_1 p8839x1_2
private theorem p8839x2_3 : Sum (page 8839) 64 32 (-107361) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8839x3_4 : Sum (page 8839) 96 32 76151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8839x2_4 : Sum (page 8839) 64 64 (-31210) := join (a:=64) (n:=32) (m:=32) (z:=(-107361)) (w:=76151) p8839x2_3 p8839x3_4
private theorem p8839x0_4 : Sum (page 8839) 0 128 (-10931) := join (a:=0) (n:=64) (m:=64) (z:=20279) (w:=(-31210)) p8839x0_2 p8839x2_4
private theorem p8839x4_5 : Sum (page 8839) 128 32 11242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8839x5_6 : Sum (page 8839) 160 32 3713 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8839x4_6 : Sum (page 8839) 128 64 14955 := join (a:=128) (n:=32) (m:=32) (z:=11242) (w:=3713) p8839x4_5 p8839x5_6
private theorem p8839x6_7 : Sum (page 8839) 192 32 (-49521) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8839x7_8 : Sum (page 8839) 224 26 11063 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8839x6_8 : Sum (page 8839) 192 58 (-38458) := join (a:=192) (n:=32) (m:=26) (z:=(-49521)) (w:=11063) p8839x6_7 p8839x7_8
private theorem p8839x4_8 : Sum (page 8839) 128 122 (-23503) := join (a:=128) (n:=64) (m:=58) (z:=14955) (w:=(-38458)) p8839x4_6 p8839x6_8
private theorem p8839x0_8 : Sum (page 8839) 0 250 (-34434) := join (a:=0) (n:=128) (m:=122) (z:=(-10931)) (w:=(-23503)) p8839x0_4 p8839x4_8
private theorem r8839 : Mixed 8839 8840 := rect_one (certify (K:=441) (blocks:=250) (s:=919) (t:=(-34434)) (by decide +kernel) s8839x0_3 p8839x0_8 (by decide +kernel))
private theorem g8839 : Mixed 8840 8849 := from_sparse (skip_interval (n:=9) (w:=0x10048080a04128080608) (by decide +kernel))
private theorem h0_1 : Mixed 8431 8432 := r8431
private theorem h1_2 : Mixed 8432 8443 := g8431
private theorem h2_3 : Mixed 8443 8444 := r8443
private theorem h1_3 : Mixed 8432 8444 := mixed_join (b:=8443) h1_2 h2_3
private theorem h0_3 : Mixed 8431 8444 := mixed_join (b:=8432) h0_1 h1_3
private theorem h3_4 : Mixed 8444 8447 := g8443
private theorem h4_5 : Mixed 8447 8448 := r8447
private theorem h5_6 : Mixed 8448 8461 := g8447
private theorem h4_6 : Mixed 8447 8461 := mixed_join (b:=8448) h4_5 h5_6
private theorem h3_6 : Mixed 8444 8461 := mixed_join (b:=8447) h3_4 h4_6
private theorem h0_6 : Mixed 8431 8461 := mixed_join (b:=8444) h0_3 h3_6
private theorem h6_7 : Mixed 8461 8462 := r8461
private theorem h7_8 : Mixed 8462 8467 := g8461
private theorem h8_9 : Mixed 8467 8468 := r8467
private theorem h7_9 : Mixed 8462 8468 := mixed_join (b:=8467) h7_8 h8_9
private theorem h6_9 : Mixed 8461 8468 := mixed_join (b:=8462) h6_7 h7_9
private theorem h9_10 : Mixed 8468 8501 := g8467
private theorem h10_11 : Mixed 8501 8502 := r8501
private theorem h11_12 : Mixed 8502 8513 := g8501
private theorem h10_12 : Mixed 8501 8513 := mixed_join (b:=8502) h10_11 h11_12
private theorem h9_12 : Mixed 8468 8513 := mixed_join (b:=8501) h9_10 h10_12
private theorem h6_12 : Mixed 8461 8513 := mixed_join (b:=8468) h6_9 h9_12
private theorem h0_12 : Mixed 8431 8513 := mixed_join (b:=8461) h0_6 h6_12
private theorem h12_13 : Mixed 8513 8514 := r8513
private theorem h13_14 : Mixed 8514 8521 := g8513
private theorem h14_15 : Mixed 8521 8522 := r8521
private theorem h13_15 : Mixed 8514 8522 := mixed_join (b:=8521) h13_14 h14_15
private theorem h12_15 : Mixed 8513 8522 := mixed_join (b:=8514) h12_13 h13_15
private theorem h15_16 : Mixed 8522 8527 := g8521
private theorem h16_17 : Mixed 8527 8528 := r8527
private theorem h17_18 : Mixed 8528 8537 := g8527
private theorem h16_18 : Mixed 8527 8537 := mixed_join (b:=8528) h16_17 h17_18
private theorem h15_18 : Mixed 8522 8537 := mixed_join (b:=8527) h15_16 h16_18
private theorem h12_18 : Mixed 8513 8537 := mixed_join (b:=8522) h12_15 h15_18
private theorem h18_19 : Mixed 8537 8538 := r8537
private theorem h19_20 : Mixed 8538 8539 := g8537
private theorem h20_21 : Mixed 8539 8540 := r8539
private theorem h19_21 : Mixed 8538 8540 := mixed_join (b:=8539) h19_20 h20_21
private theorem h18_21 : Mixed 8537 8540 := mixed_join (b:=8538) h18_19 h19_21
private theorem h21_22 : Mixed 8540 8543 := g8539
private theorem h22_23 : Mixed 8543 8544 := r8543
private theorem h23_24 : Mixed 8544 8563 := g8543
private theorem h22_24 : Mixed 8543 8563 := mixed_join (b:=8544) h22_23 h23_24
private theorem h21_24 : Mixed 8540 8563 := mixed_join (b:=8543) h21_22 h22_24
private theorem h18_24 : Mixed 8537 8563 := mixed_join (b:=8540) h18_21 h21_24
private theorem h12_24 : Mixed 8513 8563 := mixed_join (b:=8537) h12_18 h18_24
private theorem h0_24 : Mixed 8431 8563 := mixed_join (b:=8513) h0_12 h12_24
private theorem h24_25 : Mixed 8563 8564 := r8563
private theorem h25_26 : Mixed 8564 8573 := g8563
private theorem h26_27 : Mixed 8573 8574 := r8573
private theorem h25_27 : Mixed 8564 8574 := mixed_join (b:=8573) h25_26 h26_27
private theorem h24_27 : Mixed 8563 8574 := mixed_join (b:=8564) h24_25 h25_27
private theorem h27_28 : Mixed 8574 8581 := g8573
private theorem h28_29 : Mixed 8581 8582 := r8581
private theorem h29_30 : Mixed 8582 8597 := g8581
private theorem h28_30 : Mixed 8581 8597 := mixed_join (b:=8582) h28_29 h29_30
private theorem h27_30 : Mixed 8574 8597 := mixed_join (b:=8581) h27_28 h28_30
private theorem h24_30 : Mixed 8563 8597 := mixed_join (b:=8574) h24_27 h27_30
private theorem h30_31 : Mixed 8597 8598 := r8597
private theorem h31_32 : Mixed 8598 8599 := g8597
private theorem h32_33 : Mixed 8599 8600 := r8599
private theorem h31_33 : Mixed 8598 8600 := mixed_join (b:=8599) h31_32 h32_33
private theorem h30_33 : Mixed 8597 8600 := mixed_join (b:=8598) h30_31 h31_33
private theorem h33_34 : Mixed 8600 8609 := g8599
private theorem h34_35 : Mixed 8609 8610 := r8609
private theorem h35_36 : Mixed 8610 8623 := g8609
private theorem h34_36 : Mixed 8609 8623 := mixed_join (b:=8610) h34_35 h35_36
private theorem h33_36 : Mixed 8600 8623 := mixed_join (b:=8609) h33_34 h34_36
private theorem h30_36 : Mixed 8597 8623 := mixed_join (b:=8600) h30_33 h33_36
private theorem h24_36 : Mixed 8563 8623 := mixed_join (b:=8597) h24_30 h30_36
private theorem h36_37 : Mixed 8623 8624 := r8623
private theorem h37_38 : Mixed 8624 8627 := g8623
private theorem h38_39 : Mixed 8627 8628 := r8627
private theorem h37_39 : Mixed 8624 8628 := mixed_join (b:=8627) h37_38 h38_39
private theorem h36_39 : Mixed 8623 8628 := mixed_join (b:=8624) h36_37 h37_39
private theorem h39_40 : Mixed 8628 8629 := g8627
private theorem h40_41 : Mixed 8629 8630 := r8629
private theorem h41_42 : Mixed 8630 8641 := g8629
private theorem h40_42 : Mixed 8629 8641 := mixed_join (b:=8630) h40_41 h41_42
private theorem h39_42 : Mixed 8628 8641 := mixed_join (b:=8629) h39_40 h40_42
private theorem h36_42 : Mixed 8623 8641 := mixed_join (b:=8628) h36_39 h39_42
private theorem h42_43 : Mixed 8641 8642 := r8641
private theorem h43_44 : Mixed 8642 8647 := g8641
private theorem h44_45 : Mixed 8647 8648 := r8647
private theorem h43_45 : Mixed 8642 8648 := mixed_join (b:=8647) h43_44 h44_45
private theorem h42_45 : Mixed 8641 8648 := mixed_join (b:=8642) h42_43 h43_45
private theorem h45_46 : Mixed 8648 8663 := g8647
private theorem h46_47 : Mixed 8663 8664 := r8663
private theorem h47_48 : Mixed 8664 8669 := g8663
private theorem h46_48 : Mixed 8663 8669 := mixed_join (b:=8664) h46_47 h47_48
private theorem h45_48 : Mixed 8648 8669 := mixed_join (b:=8663) h45_46 h46_48
private theorem h42_48 : Mixed 8641 8669 := mixed_join (b:=8648) h42_45 h45_48
private theorem h36_48 : Mixed 8623 8669 := mixed_join (b:=8641) h36_42 h42_48
private theorem h24_48 : Mixed 8563 8669 := mixed_join (b:=8623) h24_36 h36_48
private theorem h0_48 : Mixed 8431 8669 := mixed_join (b:=8563) h0_24 h24_48
private theorem h48_49 : Mixed 8669 8670 := r8669
private theorem h49_50 : Mixed 8670 8677 := g8669
private theorem h50_51 : Mixed 8677 8678 := r8677
private theorem h49_51 : Mixed 8670 8678 := mixed_join (b:=8677) h49_50 h50_51
private theorem h48_51 : Mixed 8669 8678 := mixed_join (b:=8670) h48_49 h49_51
private theorem h51_52 : Mixed 8678 8681 := g8677
private theorem h52_53 : Mixed 8681 8682 := r8681
private theorem h53_54 : Mixed 8682 8689 := g8681
private theorem h52_54 : Mixed 8681 8689 := mixed_join (b:=8682) h52_53 h53_54
private theorem h51_54 : Mixed 8678 8689 := mixed_join (b:=8681) h51_52 h52_54
private theorem h48_54 : Mixed 8669 8689 := mixed_join (b:=8678) h48_51 h51_54
private theorem h54_55 : Mixed 8689 8690 := r8689
private theorem h55_56 : Mixed 8690 8693 := g8689
private theorem h56_57 : Mixed 8693 8694 := r8693
private theorem h55_57 : Mixed 8690 8694 := mixed_join (b:=8693) h55_56 h56_57
private theorem h54_57 : Mixed 8689 8694 := mixed_join (b:=8690) h54_55 h55_57
private theorem h57_58 : Mixed 8694 8699 := g8693
private theorem h58_59 : Mixed 8699 8700 := r8699
private theorem h59_60 : Mixed 8700 8707 := g8699
private theorem h58_60 : Mixed 8699 8707 := mixed_join (b:=8700) h58_59 h59_60
private theorem h57_60 : Mixed 8694 8707 := mixed_join (b:=8699) h57_58 h58_60
private theorem h54_60 : Mixed 8689 8707 := mixed_join (b:=8694) h54_57 h57_60
private theorem h48_60 : Mixed 8669 8707 := mixed_join (b:=8689) h48_54 h54_60
private theorem h60_61 : Mixed 8707 8708 := r8707
private theorem h61_62 : Mixed 8708 8713 := g8707
private theorem h62_63 : Mixed 8713 8714 := r8713
private theorem h61_63 : Mixed 8708 8714 := mixed_join (b:=8713) h61_62 h62_63
private theorem h60_63 : Mixed 8707 8714 := mixed_join (b:=8708) h60_61 h61_63
private theorem h63_64 : Mixed 8714 8719 := g8713
private theorem h64_65 : Mixed 8719 8720 := r8719
private theorem h65_66 : Mixed 8720 8731 := g8719
private theorem h64_66 : Mixed 8719 8731 := mixed_join (b:=8720) h64_65 h65_66
private theorem h63_66 : Mixed 8714 8731 := mixed_join (b:=8719) h63_64 h64_66
private theorem h60_66 : Mixed 8707 8731 := mixed_join (b:=8714) h60_63 h63_66
private theorem h66_67 : Mixed 8731 8732 := r8731
private theorem h67_68 : Mixed 8732 8737 := g8731
private theorem h68_69 : Mixed 8737 8738 := r8737
private theorem h67_69 : Mixed 8732 8738 := mixed_join (b:=8737) h67_68 h68_69
private theorem h66_69 : Mixed 8731 8738 := mixed_join (b:=8732) h66_67 h67_69
private theorem h69_70 : Mixed 8738 8741 := g8737
private theorem h70_71 : Mixed 8741 8742 := r8741
private theorem h71_72 : Mixed 8742 8747 := g8741
private theorem h70_72 : Mixed 8741 8747 := mixed_join (b:=8742) h70_71 h71_72
private theorem h69_72 : Mixed 8738 8747 := mixed_join (b:=8741) h69_70 h70_72
private theorem h66_72 : Mixed 8731 8747 := mixed_join (b:=8738) h66_69 h69_72
private theorem h60_72 : Mixed 8707 8747 := mixed_join (b:=8731) h60_66 h66_72
private theorem h48_72 : Mixed 8669 8747 := mixed_join (b:=8707) h48_60 h60_72
private theorem h72_73 : Mixed 8747 8748 := r8747
private theorem h73_74 : Mixed 8748 8753 := g8747
private theorem h74_75 : Mixed 8753 8754 := r8753
private theorem h73_75 : Mixed 8748 8754 := mixed_join (b:=8753) h73_74 h74_75
private theorem h72_75 : Mixed 8747 8754 := mixed_join (b:=8748) h72_73 h73_75
private theorem h75_76 : Mixed 8754 8761 := g8753
private theorem h76_77 : Mixed 8761 8762 := r8761
private theorem h77_78 : Mixed 8762 8779 := g8761
private theorem h76_78 : Mixed 8761 8779 := mixed_join (b:=8762) h76_77 h77_78
private theorem h75_78 : Mixed 8754 8779 := mixed_join (b:=8761) h75_76 h76_78
private theorem h72_78 : Mixed 8747 8779 := mixed_join (b:=8754) h72_75 h75_78
private theorem h78_79 : Mixed 8779 8780 := r8779
private theorem h79_80 : Mixed 8780 8783 := g8779
private theorem h80_81 : Mixed 8783 8784 := r8783
private theorem h79_81 : Mixed 8780 8784 := mixed_join (b:=8783) h79_80 h80_81
private theorem h78_81 : Mixed 8779 8784 := mixed_join (b:=8780) h78_79 h79_81
private theorem h81_82 : Mixed 8784 8803 := g8783
private theorem h82_83 : Mixed 8803 8804 := r8803
private theorem h83_84 : Mixed 8804 8807 := g8803
private theorem h82_84 : Mixed 8803 8807 := mixed_join (b:=8804) h82_83 h83_84
private theorem h81_84 : Mixed 8784 8807 := mixed_join (b:=8803) h81_82 h82_84
private theorem h78_84 : Mixed 8779 8807 := mixed_join (b:=8784) h78_81 h81_84
private theorem h72_84 : Mixed 8747 8807 := mixed_join (b:=8779) h72_78 h78_84
private theorem h84_85 : Mixed 8807 8808 := r8807
private theorem h85_86 : Mixed 8808 8819 := g8807
private theorem h86_87 : Mixed 8819 8820 := r8819
private theorem h85_87 : Mixed 8808 8820 := mixed_join (b:=8819) h85_86 h86_87
private theorem h84_87 : Mixed 8807 8820 := mixed_join (b:=8808) h84_85 h85_87
private theorem h87_88 : Mixed 8820 8821 := g8819
private theorem h88_89 : Mixed 8821 8822 := r8821
private theorem h89_90 : Mixed 8822 8831 := g8821
private theorem h88_90 : Mixed 8821 8831 := mixed_join (b:=8822) h88_89 h89_90
private theorem h87_90 : Mixed 8820 8831 := mixed_join (b:=8821) h87_88 h88_90
private theorem h84_90 : Mixed 8807 8831 := mixed_join (b:=8820) h84_87 h87_90
private theorem h90_91 : Mixed 8831 8832 := r8831
private theorem h91_92 : Mixed 8832 8837 := g8831
private theorem h92_93 : Mixed 8837 8838 := r8837
private theorem h91_93 : Mixed 8832 8838 := mixed_join (b:=8837) h91_92 h92_93
private theorem h90_93 : Mixed 8831 8838 := mixed_join (b:=8832) h90_91 h91_93
private theorem h93_94 : Mixed 8838 8839 := g8837
private theorem h94_95 : Mixed 8839 8840 := r8839
private theorem h95_96 : Mixed 8840 8849 := g8839
private theorem h94_96 : Mixed 8839 8849 := mixed_join (b:=8840) h94_95 h95_96
private theorem h93_96 : Mixed 8838 8849 := mixed_join (b:=8839) h93_94 h94_96
private theorem h90_96 : Mixed 8831 8849 := mixed_join (b:=8838) h90_93 h93_96
private theorem h84_96 : Mixed 8807 8849 := mixed_join (b:=8831) h84_90 h90_96
private theorem h72_96 : Mixed 8747 8849 := mixed_join (b:=8807) h72_84 h84_96
private theorem h48_96 : Mixed 8669 8849 := mixed_join (b:=8747) h48_72 h72_96
private theorem h0_96 : Mixed 8431 8849 := mixed_join (b:=8669) h0_48 h48_96
public theorem rows : Mixed 8431 8849 := h0_96
end ButheNumeric.Rect.RectGroup023
