module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup013
private theorem s4261x0_1 : Sum (candidate 4261) 1 192 (-1939) := checked (by decide +kernel)
private theorem s4261x1_2 : Sum (candidate 4261) 193 192 4173 := checked (by decide +kernel)
private theorem s4261x0_2 : Sum (candidate 4261) 1 384 2234 := join (a:=1) (n:=192) (m:=192) (z:=(-1939)) (w:=4173) s4261x0_1 s4261x1_2
private theorem s4261x2_3 : Sum (candidate 4261) 385 192 902 := checked (by decide +kernel)
private theorem s4261x3_4 : Sum (candidate 4261) 577 60 641 := checked (by decide +kernel)
private theorem s4261x2_4 : Sum (candidate 4261) 385 252 1543 := join (a:=385) (n:=192) (m:=60) (z:=902) (w:=641) s4261x2_3 s4261x3_4
private theorem s4261x0_4 : Sum (candidate 4261) 1 636 3777 := join (a:=1) (n:=384) (m:=252) (z:=2234) (w:=1543) s4261x0_2 s4261x2_4
private theorem p4261x0_1 : Sum (page 4261) 0 32 216209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4261x1_2 : Sum (page 4261) 32 32 (-174209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4261x2_3 : Sum (page 4261) 64 32 (-222633) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4261x1_3 : Sum (page 4261) 32 64 (-396842) := join (a:=32) (n:=32) (m:=32) (z:=(-174209)) (w:=(-222633)) p4261x1_2 p4261x2_3
private theorem p4261x0_3 : Sum (page 4261) 0 96 (-180633) := join (a:=0) (n:=32) (m:=64) (z:=216209) (w:=(-396842)) p4261x0_1 p4261x1_3
private theorem p4261x3_4 : Sum (page 4261) 96 32 157880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4261x4_5 : Sum (page 4261) 128 32 23447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4261x5_6 : Sum (page 4261) 160 32 7565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4261x4_6 : Sum (page 4261) 128 64 31012 := join (a:=128) (n:=32) (m:=32) (z:=23447) (w:=7565) p4261x4_5 p4261x5_6
private theorem p4261x3_6 : Sum (page 4261) 96 96 188892 := join (a:=96) (n:=32) (m:=64) (z:=157880) (w:=31012) p4261x3_4 p4261x4_6
private theorem p4261x0_6 : Sum (page 4261) 0 192 8259 := join (a:=0) (n:=96) (m:=96) (z:=(-180633)) (w:=188892) p4261x0_3 p4261x3_6
private theorem p4261x6_7 : Sum (page 4261) 192 32 (-102805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4261x7_8 : Sum (page 4261) 224 32 113453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4261x8_9 : Sum (page 4261) 256 32 92035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4261x7_9 : Sum (page 4261) 224 64 205488 := join (a:=224) (n:=32) (m:=32) (z:=113453) (w:=92035) p4261x7_8 p4261x8_9
private theorem p4261x6_9 : Sum (page 4261) 192 96 102683 := join (a:=192) (n:=32) (m:=64) (z:=(-102805)) (w:=205488) p4261x6_7 p4261x7_9
private theorem p4261x9_10 : Sum (page 4261) 288 32 (-163478) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4261x10_11 : Sum (page 4261) 320 32 (-52747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4261x11_12 : Sum (page 4261) 352 8 27731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4261x10_12 : Sum (page 4261) 320 40 (-25016) := join (a:=320) (n:=32) (m:=8) (z:=(-52747)) (w:=27731) p4261x10_11 p4261x11_12
private theorem p4261x9_12 : Sum (page 4261) 288 72 (-188494) := join (a:=288) (n:=32) (m:=40) (z:=(-163478)) (w:=(-25016)) p4261x9_10 p4261x10_12
private theorem p4261x6_12 : Sum (page 4261) 192 168 (-85811) := join (a:=192) (n:=96) (m:=72) (z:=102683) (w:=(-188494)) p4261x6_9 p4261x9_12
private theorem p4261x0_12 : Sum (page 4261) 0 360 (-77552) := join (a:=0) (n:=192) (m:=168) (z:=8259) (w:=(-85811)) p4261x0_6 p4261x6_12
private theorem r4261 : Mixed 4261 4262 := rect_one (certify (K:=636) (blocks:=360) (s:=3777) (t:=(-77552)) (by decide +kernel) s4261x0_4 p4261x0_12 (by decide +kernel))
private theorem g4261 : Mixed 4262 4271 := from_sparse (skip_interval (n:=9) (w:=0x2018102202028200602) (by decide +kernel))
private theorem s4271x0_1 : Sum (candidate 4271) 1 192 (-2187) := checked (by decide +kernel)
private theorem s4271x1_2 : Sum (candidate 4271) 193 192 4035 := checked (by decide +kernel)
private theorem s4271x0_2 : Sum (candidate 4271) 1 384 1848 := join (a:=1) (n:=192) (m:=192) (z:=(-2187)) (w:=4035) s4271x0_1 s4271x1_2
private theorem s4271x2_3 : Sum (candidate 4271) 385 192 1161 := checked (by decide +kernel)
private theorem s4271x3_4 : Sum (candidate 4271) 577 60 451 := checked (by decide +kernel)
private theorem s4271x2_4 : Sum (candidate 4271) 385 252 1612 := join (a:=385) (n:=192) (m:=60) (z:=1161) (w:=451) s4271x2_3 s4271x3_4
private theorem s4271x0_4 : Sum (candidate 4271) 1 636 3460 := join (a:=1) (n:=384) (m:=252) (z:=1848) (w:=1612) s4271x0_2 s4271x2_4
private theorem p4271x0_1 : Sum (page 4271) 0 32 215683 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4271x1_2 : Sum (page 4271) 32 32 (-173739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4271x2_3 : Sum (page 4271) 64 32 (-222043) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4271x1_3 : Sum (page 4271) 32 64 (-395782) := join (a:=32) (n:=32) (m:=32) (z:=(-173739)) (w:=(-222043)) p4271x1_2 p4271x2_3
private theorem p4271x0_3 : Sum (page 4271) 0 96 (-180099) := join (a:=0) (n:=32) (m:=64) (z:=215683) (w:=(-395782)) p4271x0_1 p4271x1_3
private theorem p4271x3_4 : Sum (page 4271) 96 32 157445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4271x4_5 : Sum (page 4271) 128 32 23419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4271x5_6 : Sum (page 4271) 160 32 7611 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4271x4_6 : Sum (page 4271) 128 64 31030 := join (a:=128) (n:=32) (m:=32) (z:=23419) (w:=7611) p4271x4_5 p4271x5_6
private theorem p4271x3_6 : Sum (page 4271) 96 96 188475 := join (a:=96) (n:=32) (m:=64) (z:=157445) (w:=31030) p4271x3_4 p4271x4_6
private theorem p4271x0_6 : Sum (page 4271) 0 192 8376 := join (a:=0) (n:=96) (m:=96) (z:=(-180099)) (w:=188475) p4271x0_3 p4271x3_6
private theorem p4271x6_7 : Sum (page 4271) 192 32 (-102649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4271x7_8 : Sum (page 4271) 224 32 113193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4271x8_9 : Sum (page 4271) 256 32 91862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4271x7_9 : Sum (page 4271) 224 64 205055 := join (a:=224) (n:=32) (m:=32) (z:=113193) (w:=91862) p4271x7_8 p4271x8_9
private theorem p4271x6_9 : Sum (page 4271) 192 96 102406 := join (a:=192) (n:=32) (m:=64) (z:=(-102649)) (w:=205055) p4271x6_7 p4271x7_9
private theorem p4271x9_10 : Sum (page 4271) 288 32 (-163018) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4271x10_11 : Sum (page 4271) 320 32 (-52657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4271x11_12 : Sum (page 4271) 352 7 23842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4271x10_12 : Sum (page 4271) 320 39 (-28815) := join (a:=320) (n:=32) (m:=7) (z:=(-52657)) (w:=23842) p4271x10_11 p4271x11_12
private theorem p4271x9_12 : Sum (page 4271) 288 71 (-191833) := join (a:=288) (n:=32) (m:=39) (z:=(-163018)) (w:=(-28815)) p4271x9_10 p4271x10_12
private theorem p4271x6_12 : Sum (page 4271) 192 167 (-89427) := join (a:=192) (n:=96) (m:=71) (z:=102406) (w:=(-191833)) p4271x6_9 p4271x9_12
private theorem p4271x0_12 : Sum (page 4271) 0 359 (-81051) := join (a:=0) (n:=192) (m:=167) (z:=8376) (w:=(-89427)) p4271x0_6 p4271x6_12
private theorem r4271 : Mixed 4271 4272 := rect_one (certify (K:=636) (blocks:=359) (s:=3460) (t:=(-81051)) (by decide +kernel) s4271x0_4 p4271x0_12 (by decide +kernel))
private theorem g4271 : Mixed 4272 4273 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s4273x0_1 : Sum (candidate 4273) 1 192 (-2064) := checked (by decide +kernel)
private theorem s4273x1_2 : Sum (candidate 4273) 193 192 4054 := checked (by decide +kernel)
private theorem s4273x0_2 : Sum (candidate 4273) 1 384 1990 := join (a:=1) (n:=192) (m:=192) (z:=(-2064)) (w:=4054) s4273x0_1 s4273x1_2
private theorem s4273x2_3 : Sum (candidate 4273) 385 192 1110 := checked (by decide +kernel)
private theorem s4273x3_4 : Sum (candidate 4273) 577 60 335 := checked (by decide +kernel)
private theorem s4273x2_4 : Sum (candidate 4273) 385 252 1445 := join (a:=385) (n:=192) (m:=60) (z:=1110) (w:=335) s4273x2_3 s4273x3_4
private theorem s4273x0_4 : Sum (candidate 4273) 1 636 3435 := join (a:=1) (n:=384) (m:=252) (z:=1990) (w:=1445) s4273x0_2 s4273x2_4
private theorem p4273x0_1 : Sum (page 4273) 0 32 215536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4273x1_2 : Sum (page 4273) 32 32 (-173669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4273x2_3 : Sum (page 4273) 64 32 (-221922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4273x1_3 : Sum (page 4273) 32 64 (-395591) := join (a:=32) (n:=32) (m:=32) (z:=(-173669)) (w:=(-221922)) p4273x1_2 p4273x2_3
private theorem p4273x0_3 : Sum (page 4273) 0 96 (-180055) := join (a:=0) (n:=32) (m:=64) (z:=215536) (w:=(-395591)) p4273x0_1 p4273x1_3
private theorem p4273x3_4 : Sum (page 4273) 96 32 157397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4273x4_5 : Sum (page 4273) 128 32 23370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4273x5_6 : Sum (page 4273) 160 32 7518 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4273x4_6 : Sum (page 4273) 128 64 30888 := join (a:=128) (n:=32) (m:=32) (z:=23370) (w:=7518) p4273x4_5 p4273x5_6
private theorem p4273x3_6 : Sum (page 4273) 96 96 188285 := join (a:=96) (n:=32) (m:=64) (z:=157397) (w:=30888) p4273x3_4 p4273x4_6
private theorem p4273x0_6 : Sum (page 4273) 0 192 8230 := join (a:=0) (n:=96) (m:=96) (z:=(-180055)) (w:=188285) p4273x0_3 p4273x3_6
private theorem p4273x6_7 : Sum (page 4273) 192 32 (-102418) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4273x7_8 : Sum (page 4273) 224 32 113104 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4273x8_9 : Sum (page 4273) 256 32 91774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4273x7_9 : Sum (page 4273) 224 64 204878 := join (a:=224) (n:=32) (m:=32) (z:=113104) (w:=91774) p4273x7_8 p4273x8_9
private theorem p4273x6_9 : Sum (page 4273) 192 96 102460 := join (a:=192) (n:=32) (m:=64) (z:=(-102418)) (w:=204878) p4273x6_7 p4273x7_9
private theorem p4273x9_10 : Sum (page 4273) 288 32 (-162968) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4273x10_11 : Sum (page 4273) 320 32 (-52619) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4273x11_12 : Sum (page 4273) 352 7 23871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4273x10_12 : Sum (page 4273) 320 39 (-28748) := join (a:=320) (n:=32) (m:=7) (z:=(-52619)) (w:=23871) p4273x10_11 p4273x11_12
private theorem p4273x9_12 : Sum (page 4273) 288 71 (-191716) := join (a:=288) (n:=32) (m:=39) (z:=(-162968)) (w:=(-28748)) p4273x9_10 p4273x10_12
private theorem p4273x6_12 : Sum (page 4273) 192 167 (-89256) := join (a:=192) (n:=96) (m:=71) (z:=102460) (w:=(-191716)) p4273x6_9 p4273x9_12
private theorem p4273x0_12 : Sum (page 4273) 0 359 (-81026) := join (a:=0) (n:=192) (m:=167) (z:=8230) (w:=(-89256)) p4273x0_6 p4273x6_12
private theorem r4273 : Mixed 4273 4274 := rect_one (certify (K:=636) (blocks:=359) (s:=3435) (t:=(-81026)) (by decide +kernel) s4273x0_4 p4273x0_12 (by decide +kernel))
private theorem g4273 : Mixed 4274 4283 := from_sparse (skip_interval (n:=9) (w:=0x2018201602038101202) (by decide +kernel))
private theorem s4283x0_1 : Sum (candidate 4283) 1 192 (-2135) := checked (by decide +kernel)
private theorem s4283x1_2 : Sum (candidate 4283) 193 192 4135 := checked (by decide +kernel)
private theorem s4283x0_2 : Sum (candidate 4283) 1 384 2000 := join (a:=1) (n:=192) (m:=192) (z:=(-2135)) (w:=4135) s4283x0_1 s4283x1_2
private theorem s4283x2_3 : Sum (candidate 4283) 385 192 1311 := checked (by decide +kernel)
private theorem s4283x3_4 : Sum (candidate 4283) 577 59 128 := checked (by decide +kernel)
private theorem s4283x2_4 : Sum (candidate 4283) 385 251 1439 := join (a:=385) (n:=192) (m:=59) (z:=1311) (w:=128) s4283x2_3 s4283x3_4
private theorem s4283x0_4 : Sum (candidate 4283) 1 635 3439 := join (a:=1) (n:=384) (m:=251) (z:=2000) (w:=1439) s4283x0_2 s4283x2_4
private theorem p4283x0_1 : Sum (page 4283) 0 32 215080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4283x1_2 : Sum (page 4283) 32 32 (-173293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4283x2_3 : Sum (page 4283) 64 32 (-221396) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4283x1_3 : Sum (page 4283) 32 64 (-394689) := join (a:=32) (n:=32) (m:=32) (z:=(-173293)) (w:=(-221396)) p4283x1_2 p4283x2_3
private theorem p4283x0_3 : Sum (page 4283) 0 96 (-179609) := join (a:=0) (n:=32) (m:=64) (z:=215080) (w:=(-394689)) p4283x0_1 p4283x1_3
private theorem p4283x3_4 : Sum (page 4283) 96 32 157031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4283x4_5 : Sum (page 4283) 128 32 23281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4283x5_6 : Sum (page 4283) 160 32 7527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4283x4_6 : Sum (page 4283) 128 64 30808 := join (a:=128) (n:=32) (m:=32) (z:=23281) (w:=7527) p4283x4_5 p4283x5_6
private theorem p4283x3_6 : Sum (page 4283) 96 96 187839 := join (a:=96) (n:=32) (m:=64) (z:=157031) (w:=30808) p4283x3_4 p4283x4_6
private theorem p4283x0_6 : Sum (page 4283) 0 192 8230 := join (a:=0) (n:=96) (m:=96) (z:=(-179609)) (w:=187839) p4283x0_3 p4283x3_6
private theorem p4283x6_7 : Sum (page 4283) 192 32 (-102334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4283x7_8 : Sum (page 4283) 224 32 112911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4283x8_9 : Sum (page 4283) 256 32 91559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4283x7_9 : Sum (page 4283) 224 64 204470 := join (a:=224) (n:=32) (m:=32) (z:=112911) (w:=91559) p4283x7_8 p4283x8_9
private theorem p4283x6_9 : Sum (page 4283) 192 96 102136 := join (a:=192) (n:=32) (m:=64) (z:=(-102334)) (w:=204470) p4283x6_7 p4283x7_9
private theorem p4283x9_10 : Sum (page 4283) 288 32 (-162565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4283x10_11 : Sum (page 4283) 320 32 (-52462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4283x11_12 : Sum (page 4283) 352 7 23753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4283x10_12 : Sum (page 4283) 320 39 (-28709) := join (a:=320) (n:=32) (m:=7) (z:=(-52462)) (w:=23753) p4283x10_11 p4283x11_12
private theorem p4283x9_12 : Sum (page 4283) 288 71 (-191274) := join (a:=288) (n:=32) (m:=39) (z:=(-162565)) (w:=(-28709)) p4283x9_10 p4283x10_12
private theorem p4283x6_12 : Sum (page 4283) 192 167 (-89138) := join (a:=192) (n:=96) (m:=71) (z:=102136) (w:=(-191274)) p4283x6_9 p4283x9_12
private theorem p4283x0_12 : Sum (page 4283) 0 359 (-80908) := join (a:=0) (n:=192) (m:=167) (z:=8230) (w:=(-89138)) p4283x0_6 p4283x6_12
private theorem r4283 : Mixed 4283 4284 := rect_one (certify (K:=635) (blocks:=359) (s:=3439) (t:=(-80908)) (by decide +kernel) s4283x0_4 p4283x0_12 (by decide +kernel))
private theorem g4283 : Mixed 4284 4289 := from_sparse (skip_interval (n:=5) (w:=0x40018080a04) (by decide +kernel))
private theorem s4289x0_1 : Sum (candidate 4289) 1 192 (-2151) := checked (by decide +kernel)
private theorem s4289x1_2 : Sum (candidate 4289) 193 192 3790 := checked (by decide +kernel)
private theorem s4289x0_2 : Sum (candidate 4289) 1 384 1639 := join (a:=1) (n:=192) (m:=192) (z:=(-2151)) (w:=3790) s4289x0_1 s4289x1_2
private theorem s4289x2_3 : Sum (candidate 4289) 385 192 1508 := checked (by decide +kernel)
private theorem s4289x3_4 : Sum (candidate 4289) 577 60 (-127) := checked (by decide +kernel)
private theorem s4289x2_4 : Sum (candidate 4289) 385 252 1381 := join (a:=385) (n:=192) (m:=60) (z:=1508) (w:=(-127)) s4289x2_3 s4289x3_4
private theorem s4289x0_4 : Sum (candidate 4289) 1 636 3020 := join (a:=1) (n:=384) (m:=252) (z:=1639) (w:=1381) s4289x0_2 s4289x2_4
private theorem p4289x0_1 : Sum (page 4289) 0 32 214797 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4289x1_2 : Sum (page 4289) 32 32 (-173147) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4289x2_3 : Sum (page 4289) 64 32 (-221172) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4289x1_3 : Sum (page 4289) 32 64 (-394319) := join (a:=32) (n:=32) (m:=32) (z:=(-173147)) (w:=(-221172)) p4289x1_2 p4289x2_3
private theorem p4289x0_3 : Sum (page 4289) 0 96 (-179522) := join (a:=0) (n:=32) (m:=64) (z:=214797) (w:=(-394319)) p4289x0_1 p4289x1_3
private theorem p4289x3_4 : Sum (page 4289) 96 32 156772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4289x4_5 : Sum (page 4289) 128 32 23320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4289x5_6 : Sum (page 4289) 160 32 7622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4289x4_6 : Sum (page 4289) 128 64 30942 := join (a:=128) (n:=32) (m:=32) (z:=23320) (w:=7622) p4289x4_5 p4289x5_6
private theorem p4289x3_6 : Sum (page 4289) 96 96 187714 := join (a:=96) (n:=32) (m:=64) (z:=156772) (w:=30942) p4289x3_4 p4289x4_6
private theorem p4289x0_6 : Sum (page 4289) 0 192 8192 := join (a:=0) (n:=96) (m:=96) (z:=(-179522)) (w:=187714) p4289x0_3 p4289x3_6
private theorem p4289x6_7 : Sum (page 4289) 192 32 (-102086) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4289x7_8 : Sum (page 4289) 224 32 112757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4289x8_9 : Sum (page 4289) 256 32 91438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4289x7_9 : Sum (page 4289) 224 64 204195 := join (a:=224) (n:=32) (m:=32) (z:=112757) (w:=91438) p4289x7_8 p4289x8_9
private theorem p4289x6_9 : Sum (page 4289) 192 96 102109 := join (a:=192) (n:=32) (m:=64) (z:=(-102086)) (w:=204195) p4289x6_7 p4289x7_9
private theorem p4289x9_10 : Sum (page 4289) 288 32 (-162309) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4289x10_11 : Sum (page 4289) 320 32 (-52345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4289x11_12 : Sum (page 4289) 352 6 9750 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4289x10_12 : Sum (page 4289) 320 38 (-42595) := join (a:=320) (n:=32) (m:=6) (z:=(-52345)) (w:=9750) p4289x10_11 p4289x11_12
private theorem p4289x9_12 : Sum (page 4289) 288 70 (-204904) := join (a:=288) (n:=32) (m:=38) (z:=(-162309)) (w:=(-42595)) p4289x9_10 p4289x10_12
private theorem p4289x6_12 : Sum (page 4289) 192 166 (-102795) := join (a:=192) (n:=96) (m:=70) (z:=102109) (w:=(-204904)) p4289x6_9 p4289x9_12
private theorem p4289x0_12 : Sum (page 4289) 0 358 (-94603) := join (a:=0) (n:=192) (m:=166) (z:=8192) (w:=(-102795)) p4289x0_6 p4289x6_12
private theorem r4289 : Mixed 4289 4290 := rect_one (certify (K:=636) (blocks:=358) (s:=3020) (t:=(-94603)) (by decide +kernel) s4289x0_4 p4289x0_12 (by decide +kernel))
private theorem g4289 : Mixed 4290 4297 := from_sparse (skip_interval (n:=7) (w:=0x200a021a8100e02) (by decide +kernel))
private theorem s4297x0_1 : Sum (candidate 4297) 1 192 (-2230) := checked (by decide +kernel)
private theorem s4297x1_2 : Sum (candidate 4297) 193 192 3760 := checked (by decide +kernel)
private theorem s4297x0_2 : Sum (candidate 4297) 1 384 1530 := join (a:=1) (n:=192) (m:=192) (z:=(-2230)) (w:=3760) s4297x0_1 s4297x1_2
private theorem s4297x2_3 : Sum (candidate 4297) 385 192 1743 := checked (by decide +kernel)
private theorem s4297x3_4 : Sum (candidate 4297) 577 58 (-69) := checked (by decide +kernel)
private theorem s4297x2_4 : Sum (candidate 4297) 385 250 1674 := join (a:=385) (n:=192) (m:=58) (z:=1743) (w:=(-69)) s4297x2_3 s4297x3_4
private theorem s4297x0_4 : Sum (candidate 4297) 1 634 3204 := join (a:=1) (n:=384) (m:=250) (z:=1530) (w:=1674) s4297x0_2 s4297x2_4
private theorem p4297x0_1 : Sum (page 4297) 0 32 214407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4297x1_2 : Sum (page 4297) 32 32 (-172783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4297x2_3 : Sum (page 4297) 64 32 (-220734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4297x1_3 : Sum (page 4297) 32 64 (-393517) := join (a:=32) (n:=32) (m:=32) (z:=(-172783)) (w:=(-220734)) p4297x1_2 p4297x2_3
private theorem p4297x0_3 : Sum (page 4297) 0 96 (-179110) := join (a:=0) (n:=32) (m:=64) (z:=214407) (w:=(-393517)) p4297x0_1 p4297x1_3
private theorem p4297x3_4 : Sum (page 4297) 96 32 156542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4297x4_5 : Sum (page 4297) 128 32 23253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4297x5_6 : Sum (page 4297) 160 32 7487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4297x4_6 : Sum (page 4297) 128 64 30740 := join (a:=128) (n:=32) (m:=32) (z:=23253) (w:=7487) p4297x4_5 p4297x5_6
private theorem p4297x3_6 : Sum (page 4297) 96 96 187282 := join (a:=96) (n:=32) (m:=64) (z:=156542) (w:=30740) p4297x3_4 p4297x4_6
private theorem p4297x0_6 : Sum (page 4297) 0 192 8172 := join (a:=0) (n:=96) (m:=96) (z:=(-179110)) (w:=187282) p4297x0_3 p4297x3_6
private theorem p4297x6_7 : Sum (page 4297) 192 32 (-101938) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4297x7_8 : Sum (page 4297) 224 32 112549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4297x8_9 : Sum (page 4297) 256 32 91363 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4297x7_9 : Sum (page 4297) 224 64 203912 := join (a:=224) (n:=32) (m:=32) (z:=112549) (w:=91363) p4297x7_8 p4297x8_9
private theorem p4297x6_9 : Sum (page 4297) 192 96 101974 := join (a:=192) (n:=32) (m:=64) (z:=(-101938)) (w:=203912) p4297x6_7 p4297x7_9
private theorem p4297x9_10 : Sum (page 4297) 288 32 (-162068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4297x10_11 : Sum (page 4297) 320 32 (-52299) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4297x11_12 : Sum (page 4297) 352 6 9722 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4297x10_12 : Sum (page 4297) 320 38 (-42577) := join (a:=320) (n:=32) (m:=6) (z:=(-52299)) (w:=9722) p4297x10_11 p4297x11_12
private theorem p4297x9_12 : Sum (page 4297) 288 70 (-204645) := join (a:=288) (n:=32) (m:=38) (z:=(-162068)) (w:=(-42577)) p4297x9_10 p4297x10_12
private theorem p4297x6_12 : Sum (page 4297) 192 166 (-102671) := join (a:=192) (n:=96) (m:=70) (z:=101974) (w:=(-204645)) p4297x6_9 p4297x9_12
private theorem p4297x0_12 : Sum (page 4297) 0 358 (-94499) := join (a:=0) (n:=192) (m:=166) (z:=8172) (w:=(-102671)) p4297x0_6 p4297x6_12
private theorem r4297 : Mixed 4297 4298 := rect_one (certify (K:=634) (blocks:=358) (s:=3204) (t:=(-94499)) (by decide +kernel) s4297x0_4 p4297x0_12 (by decide +kernel))
private theorem g4297 : Mixed 4298 4327 := from_sparse (skip_interval (n:=29) (w:=0x20c81006020e8800e02018100a020982012020f8107602018401a02058100602) (by decide +kernel))
private theorem s4327x0_1 : Sum (candidate 4327) 1 192 (-2255) := checked (by decide +kernel)
private theorem s4327x1_2 : Sum (candidate 4327) 193 192 2966 := checked (by decide +kernel)
private theorem s4327x0_2 : Sum (candidate 4327) 1 384 711 := join (a:=1) (n:=192) (m:=192) (z:=(-2255)) (w:=2966) s4327x0_1 s4327x1_2
private theorem s4327x2_3 : Sum (candidate 4327) 385 192 2646 := checked (by decide +kernel)
private theorem s4327x3_4 : Sum (candidate 4327) 577 56 (-476) := checked (by decide +kernel)
private theorem s4327x2_4 : Sum (candidate 4327) 385 248 2170 := join (a:=385) (n:=192) (m:=56) (z:=2646) (w:=(-476)) s4327x2_3 s4327x3_4
private theorem s4327x0_4 : Sum (candidate 4327) 1 632 2881 := join (a:=1) (n:=384) (m:=248) (z:=711) (w:=2170) s4327x0_2 s4327x2_4
private theorem p4327x0_1 : Sum (page 4327) 0 32 212895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4327x1_2 : Sum (page 4327) 32 32 (-171592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4327x2_3 : Sum (page 4327) 64 32 (-219199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4327x1_3 : Sum (page 4327) 32 64 (-390791) := join (a:=32) (n:=32) (m:=32) (z:=(-171592)) (w:=(-219199)) p4327x1_2 p4327x2_3
private theorem p4327x0_3 : Sum (page 4327) 0 96 (-177896) := join (a:=0) (n:=32) (m:=64) (z:=212895) (w:=(-390791)) p4327x0_1 p4327x1_3
private theorem p4327x3_4 : Sum (page 4327) 96 32 155439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4327x4_5 : Sum (page 4327) 128 32 23096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4327x5_6 : Sum (page 4327) 160 32 7505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4327x4_6 : Sum (page 4327) 128 64 30601 := join (a:=128) (n:=32) (m:=32) (z:=23096) (w:=7505) p4327x4_5 p4327x5_6
private theorem p4327x3_6 : Sum (page 4327) 96 96 186040 := join (a:=96) (n:=32) (m:=64) (z:=155439) (w:=30601) p4327x3_4 p4327x4_6
private theorem p4327x0_6 : Sum (page 4327) 0 192 8144 := join (a:=0) (n:=96) (m:=96) (z:=(-177896)) (w:=186040) p4327x0_3 p4327x3_6
private theorem p4327x6_7 : Sum (page 4327) 192 32 (-101216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4327x7_8 : Sum (page 4327) 224 32 111733 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4327x8_9 : Sum (page 4327) 256 32 90717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4327x7_9 : Sum (page 4327) 224 64 202450 := join (a:=224) (n:=32) (m:=32) (z:=111733) (w:=90717) p4327x7_8 p4327x8_9
private theorem p4327x6_9 : Sum (page 4327) 192 96 101234 := join (a:=192) (n:=32) (m:=64) (z:=(-101216)) (w:=202450) p4327x6_7 p4327x7_9
private theorem p4327x9_10 : Sum (page 4327) 288 32 (-161045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4327x10_11 : Sum (page 4327) 320 32 (-51879) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4327x11_12 : Sum (page 4327) 352 5 21034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4327x10_12 : Sum (page 4327) 320 37 (-30845) := join (a:=320) (n:=32) (m:=5) (z:=(-51879)) (w:=21034) p4327x10_11 p4327x11_12
private theorem p4327x9_12 : Sum (page 4327) 288 69 (-191890) := join (a:=288) (n:=32) (m:=37) (z:=(-161045)) (w:=(-30845)) p4327x9_10 p4327x10_12
private theorem p4327x6_12 : Sum (page 4327) 192 165 (-90656) := join (a:=192) (n:=96) (m:=69) (z:=101234) (w:=(-191890)) p4327x6_9 p4327x9_12
private theorem p4327x0_12 : Sum (page 4327) 0 357 (-82512) := join (a:=0) (n:=192) (m:=165) (z:=8144) (w:=(-90656)) p4327x0_6 p4327x6_12
private theorem r4327 : Mixed 4327 4328 := rect_one (certify (K:=632) (blocks:=357) (s:=2881) (t:=(-82512)) (by decide +kernel) s4327x0_4 p4327x0_12 (by decide +kernel))
private theorem g4327 : Mixed 4328 4337 := from_sparse (skip_interval (n:=9) (w:=0x10018080e041e8081208) (by decide +kernel))
private theorem s4337x0_1 : Sum (candidate 4337) 1 192 (-2255) := checked (by decide +kernel)
private theorem s4337x1_2 : Sum (candidate 4337) 193 192 2869 := checked (by decide +kernel)
private theorem s4337x0_2 : Sum (candidate 4337) 1 384 614 := join (a:=1) (n:=192) (m:=192) (z:=(-2255)) (w:=2869) s4337x0_1 s4337x1_2
private theorem s4337x2_3 : Sum (candidate 4337) 385 192 2660 := checked (by decide +kernel)
private theorem s4337x3_4 : Sum (candidate 4337) 577 56 (-609) := checked (by decide +kernel)
private theorem s4337x2_4 : Sum (candidate 4337) 385 248 2051 := join (a:=385) (n:=192) (m:=56) (z:=2660) (w:=(-609)) s4337x2_3 s4337x3_4
private theorem s4337x0_4 : Sum (candidate 4337) 1 632 2665 := join (a:=1) (n:=384) (m:=248) (z:=614) (w:=2051) s4337x0_2 s4337x2_4
private theorem p4337x0_1 : Sum (page 4337) 0 32 212405 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4337x1_2 : Sum (page 4337) 32 32 (-171130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4337x2_3 : Sum (page 4337) 64 32 (-218676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4337x1_3 : Sum (page 4337) 32 64 (-389806) := join (a:=32) (n:=32) (m:=32) (z:=(-171130)) (w:=(-218676)) p4337x1_2 p4337x2_3
private theorem p4337x0_3 : Sum (page 4337) 0 96 (-177401) := join (a:=0) (n:=32) (m:=64) (z:=212405) (w:=(-389806)) p4337x0_1 p4337x1_3
private theorem p4337x3_4 : Sum (page 4337) 96 32 155112 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4337x4_5 : Sum (page 4337) 128 32 23082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4337x5_6 : Sum (page 4337) 160 32 7437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4337x4_6 : Sum (page 4337) 128 64 30519 := join (a:=128) (n:=32) (m:=32) (z:=23082) (w:=7437) p4337x4_5 p4337x5_6
private theorem p4337x3_6 : Sum (page 4337) 96 96 185631 := join (a:=96) (n:=32) (m:=64) (z:=155112) (w:=30519) p4337x3_4 p4337x4_6
private theorem p4337x0_6 : Sum (page 4337) 0 192 8230 := join (a:=0) (n:=96) (m:=96) (z:=(-177401)) (w:=185631) p4337x0_3 p4337x3_6
private theorem p4337x6_7 : Sum (page 4337) 192 32 (-101035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4337x7_8 : Sum (page 4337) 224 32 111415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4337x8_9 : Sum (page 4337) 256 32 90524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4337x7_9 : Sum (page 4337) 224 64 201939 := join (a:=224) (n:=32) (m:=32) (z:=111415) (w:=90524) p4337x7_8 p4337x8_9
private theorem p4337x6_9 : Sum (page 4337) 192 96 100904 := join (a:=192) (n:=32) (m:=64) (z:=(-101035)) (w:=201939) p4337x6_7 p4337x7_9
private theorem p4337x9_10 : Sum (page 4337) 288 32 (-160573) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4337x10_11 : Sum (page 4337) 320 32 (-51794) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4337x11_12 : Sum (page 4337) 352 4 27257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4337x10_12 : Sum (page 4337) 320 36 (-24537) := join (a:=320) (n:=32) (m:=4) (z:=(-51794)) (w:=27257) p4337x10_11 p4337x11_12
private theorem p4337x9_12 : Sum (page 4337) 288 68 (-185110) := join (a:=288) (n:=32) (m:=36) (z:=(-160573)) (w:=(-24537)) p4337x9_10 p4337x10_12
private theorem p4337x6_12 : Sum (page 4337) 192 164 (-84206) := join (a:=192) (n:=96) (m:=68) (z:=100904) (w:=(-185110)) p4337x6_9 p4337x9_12
private theorem p4337x0_12 : Sum (page 4337) 0 356 (-75976) := join (a:=0) (n:=192) (m:=164) (z:=8230) (w:=(-84206)) p4337x0_6 p4337x6_12
private theorem r4337 : Mixed 4337 4338 := rect_one (certify (K:=632) (blocks:=356) (s:=2665) (t:=(-75976)) (by decide +kernel) s4337x0_4 p4337x0_12 (by decide +kernel))
private theorem g4337 : Mixed 4338 4339 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s4339x0_1 : Sum (candidate 4339) 1 192 (-2112) := checked (by decide +kernel)
private theorem s4339x1_2 : Sum (candidate 4339) 193 192 2708 := checked (by decide +kernel)
private theorem s4339x0_2 : Sum (candidate 4339) 1 384 596 := join (a:=1) (n:=192) (m:=192) (z:=(-2112)) (w:=2708) s4339x0_1 s4339x1_2
private theorem s4339x2_3 : Sum (candidate 4339) 385 192 2625 := checked (by decide +kernel)
private theorem s4339x3_4 : Sum (candidate 4339) 577 56 (-676) := checked (by decide +kernel)
private theorem s4339x2_4 : Sum (candidate 4339) 385 248 1949 := join (a:=385) (n:=192) (m:=56) (z:=2625) (w:=(-676)) s4339x2_3 s4339x3_4
private theorem s4339x0_4 : Sum (candidate 4339) 1 632 2545 := join (a:=1) (n:=384) (m:=248) (z:=596) (w:=1949) s4339x0_2 s4339x2_4
private theorem p4339x0_1 : Sum (page 4339) 0 32 212327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4339x1_2 : Sum (page 4339) 32 32 (-171062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4339x2_3 : Sum (page 4339) 64 32 (-218515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4339x1_3 : Sum (page 4339) 32 64 (-389577) := join (a:=32) (n:=32) (m:=32) (z:=(-171062)) (w:=(-218515)) p4339x1_2 p4339x2_3
private theorem p4339x0_3 : Sum (page 4339) 0 96 (-177250) := join (a:=0) (n:=32) (m:=64) (z:=212327) (w:=(-389577)) p4339x0_1 p4339x1_3
private theorem p4339x3_4 : Sum (page 4339) 96 32 155071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4339x4_5 : Sum (page 4339) 128 32 23044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4339x5_6 : Sum (page 4339) 160 32 7468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4339x4_6 : Sum (page 4339) 128 64 30512 := join (a:=128) (n:=32) (m:=32) (z:=23044) (w:=7468) p4339x4_5 p4339x5_6
private theorem p4339x3_6 : Sum (page 4339) 96 96 185583 := join (a:=96) (n:=32) (m:=64) (z:=155071) (w:=30512) p4339x3_4 p4339x4_6
private theorem p4339x0_6 : Sum (page 4339) 0 192 8333 := join (a:=0) (n:=96) (m:=96) (z:=(-177250)) (w:=185583) p4339x0_3 p4339x3_6
private theorem p4339x6_7 : Sum (page 4339) 192 32 (-100926) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4339x7_8 : Sum (page 4339) 224 32 111520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4339x8_9 : Sum (page 4339) 256 32 90299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4339x7_9 : Sum (page 4339) 224 64 201819 := join (a:=224) (n:=32) (m:=32) (z:=111520) (w:=90299) p4339x7_8 p4339x8_9
private theorem p4339x6_9 : Sum (page 4339) 192 96 100893 := join (a:=192) (n:=32) (m:=64) (z:=(-100926)) (w:=201819) p4339x6_7 p4339x7_9
private theorem p4339x9_10 : Sum (page 4339) 288 32 (-160563) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4339x10_11 : Sum (page 4339) 320 32 (-51787) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4339x11_12 : Sum (page 4339) 352 4 27268 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4339x10_12 : Sum (page 4339) 320 36 (-24519) := join (a:=320) (n:=32) (m:=4) (z:=(-51787)) (w:=27268) p4339x10_11 p4339x11_12
private theorem p4339x9_12 : Sum (page 4339) 288 68 (-185082) := join (a:=288) (n:=32) (m:=36) (z:=(-160563)) (w:=(-24519)) p4339x9_10 p4339x10_12
private theorem p4339x6_12 : Sum (page 4339) 192 164 (-84189) := join (a:=192) (n:=96) (m:=68) (z:=100893) (w:=(-185082)) p4339x6_9 p4339x9_12
private theorem p4339x0_12 : Sum (page 4339) 0 356 (-75856) := join (a:=0) (n:=192) (m:=164) (z:=8333) (w:=(-84189)) p4339x0_6 p4339x6_12
private theorem r4339 : Mixed 4339 4340 := rect_one (certify (K:=632) (blocks:=356) (s:=2545) (t:=(-75856)) (by decide +kernel) s4339x0_4 p4339x0_12 (by decide +kernel))
private theorem g4339 : Mixed 4340 4349 := from_sparse (skip_interval (n:=9) (w:=0x40d8080a08158080604) (by decide +kernel))
private theorem s4349x0_1 : Sum (candidate 4349) 1 192 (-2258) := checked (by decide +kernel)
private theorem s4349x1_2 : Sum (candidate 4349) 193 192 2737 := checked (by decide +kernel)
private theorem s4349x0_2 : Sum (candidate 4349) 1 384 479 := join (a:=1) (n:=192) (m:=192) (z:=(-2258)) (w:=2737) s4349x0_1 s4349x1_2
private theorem s4349x2_3 : Sum (candidate 4349) 385 192 3044 := checked (by decide +kernel)
private theorem s4349x3_4 : Sum (candidate 4349) 577 54 (-701) := checked (by decide +kernel)
private theorem s4349x2_4 : Sum (candidate 4349) 385 246 2343 := join (a:=385) (n:=192) (m:=54) (z:=3044) (w:=(-701)) s4349x2_3 s4349x3_4
private theorem s4349x0_4 : Sum (candidate 4349) 1 630 2822 := join (a:=1) (n:=384) (m:=246) (z:=479) (w:=2343) s4349x0_2 s4349x2_4
private theorem p4349x0_1 : Sum (page 4349) 0 32 211868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4349x1_2 : Sum (page 4349) 32 32 (-170697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4349x2_3 : Sum (page 4349) 64 32 (-218181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4349x1_3 : Sum (page 4349) 32 64 (-388878) := join (a:=32) (n:=32) (m:=32) (z:=(-170697)) (w:=(-218181)) p4349x1_2 p4349x2_3
private theorem p4349x0_3 : Sum (page 4349) 0 96 (-177010) := join (a:=0) (n:=32) (m:=64) (z:=211868) (w:=(-388878)) p4349x0_1 p4349x1_3
private theorem p4349x3_4 : Sum (page 4349) 96 32 154592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4349x4_5 : Sum (page 4349) 128 32 23037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4349x5_6 : Sum (page 4349) 160 32 7494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4349x4_6 : Sum (page 4349) 128 64 30531 := join (a:=128) (n:=32) (m:=32) (z:=23037) (w:=7494) p4349x4_5 p4349x5_6
private theorem p4349x3_6 : Sum (page 4349) 96 96 185123 := join (a:=96) (n:=32) (m:=64) (z:=154592) (w:=30531) p4349x3_4 p4349x4_6
private theorem p4349x0_6 : Sum (page 4349) 0 192 8113 := join (a:=0) (n:=96) (m:=96) (z:=(-177010)) (w:=185123) p4349x0_3 p4349x3_6
private theorem p4349x6_7 : Sum (page 4349) 192 32 (-100751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4349x7_8 : Sum (page 4349) 224 32 111219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4349x8_9 : Sum (page 4349) 256 32 90101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4349x7_9 : Sum (page 4349) 224 64 201320 := join (a:=224) (n:=32) (m:=32) (z:=111219) (w:=90101) p4349x7_8 p4349x8_9
private theorem p4349x6_9 : Sum (page 4349) 192 96 100569 := join (a:=192) (n:=32) (m:=64) (z:=(-100751)) (w:=201320) p4349x6_7 p4349x7_9
private theorem p4349x9_10 : Sum (page 4349) 288 32 (-160120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4349x10_11 : Sum (page 4349) 320 32 (-51663) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4349x11_12 : Sum (page 4349) 352 4 27200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4349x10_12 : Sum (page 4349) 320 36 (-24463) := join (a:=320) (n:=32) (m:=4) (z:=(-51663)) (w:=27200) p4349x10_11 p4349x11_12
private theorem p4349x9_12 : Sum (page 4349) 288 68 (-184583) := join (a:=288) (n:=32) (m:=36) (z:=(-160120)) (w:=(-24463)) p4349x9_10 p4349x10_12
private theorem p4349x6_12 : Sum (page 4349) 192 164 (-84014) := join (a:=192) (n:=96) (m:=68) (z:=100569) (w:=(-184583)) p4349x6_9 p4349x9_12
private theorem p4349x0_12 : Sum (page 4349) 0 356 (-75901) := join (a:=0) (n:=192) (m:=164) (z:=8113) (w:=(-84014)) p4349x0_6 p4349x6_12
private theorem r4349 : Mixed 4349 4350 := rect_one (certify (K:=630) (blocks:=356) (s:=2822) (t:=(-75901)) (by decide +kernel) s4349x0_4 p4349x0_12 (by decide +kernel))
private theorem g4349 : Mixed 4350 4357 := from_sparse (skip_interval (n:=7) (w:=0x100a02018442602) (by decide +kernel))
private theorem s4357x0_1 : Sum (candidate 4357) 1 192 (-2736) := checked (by decide +kernel)
private theorem s4357x1_2 : Sum (candidate 4357) 193 192 2697 := checked (by decide +kernel)
private theorem s4357x0_2 : Sum (candidate 4357) 1 384 (-39) := join (a:=1) (n:=192) (m:=192) (z:=(-2736)) (w:=2697) s4357x0_1 s4357x1_2
private theorem s4357x2_3 : Sum (candidate 4357) 385 192 3251 := checked (by decide +kernel)
private theorem s4357x3_4 : Sum (candidate 4357) 577 53 (-650) := checked (by decide +kernel)
private theorem s4357x2_4 : Sum (candidate 4357) 385 245 2601 := join (a:=385) (n:=192) (m:=53) (z:=3251) (w:=(-650)) s4357x2_3 s4357x3_4
private theorem s4357x0_4 : Sum (candidate 4357) 1 629 2562 := join (a:=1) (n:=384) (m:=245) (z:=(-39)) (w:=2601) s4357x0_2 s4357x2_4
private theorem p4357x0_1 : Sum (page 4357) 0 32 211442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4357x1_2 : Sum (page 4357) 32 32 (-170384) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4357x2_3 : Sum (page 4357) 64 32 (-217642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4357x1_3 : Sum (page 4357) 32 64 (-388026) := join (a:=32) (n:=32) (m:=32) (z:=(-170384)) (w:=(-217642)) p4357x1_2 p4357x2_3
private theorem p4357x0_3 : Sum (page 4357) 0 96 (-176584) := join (a:=0) (n:=32) (m:=64) (z:=211442) (w:=(-388026)) p4357x0_1 p4357x1_3
private theorem p4357x3_4 : Sum (page 4357) 96 32 154441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4357x4_5 : Sum (page 4357) 128 32 22993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4357x5_6 : Sum (page 4357) 160 32 7424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4357x4_6 : Sum (page 4357) 128 64 30417 := join (a:=128) (n:=32) (m:=32) (z:=22993) (w:=7424) p4357x4_5 p4357x5_6
private theorem p4357x3_6 : Sum (page 4357) 96 96 184858 := join (a:=96) (n:=32) (m:=64) (z:=154441) (w:=30417) p4357x3_4 p4357x4_6
private theorem p4357x0_6 : Sum (page 4357) 0 192 8274 := join (a:=0) (n:=96) (m:=96) (z:=(-176584)) (w:=184858) p4357x0_3 p4357x3_6
private theorem p4357x6_7 : Sum (page 4357) 192 32 (-100576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4357x7_8 : Sum (page 4357) 224 32 111001 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4357x8_9 : Sum (page 4357) 256 32 90131 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4357x7_9 : Sum (page 4357) 224 64 201132 := join (a:=224) (n:=32) (m:=32) (z:=111001) (w:=90131) p4357x7_8 p4357x8_9
private theorem p4357x6_9 : Sum (page 4357) 192 96 100556 := join (a:=192) (n:=32) (m:=64) (z:=(-100576)) (w:=201132) p4357x6_7 p4357x7_9
private theorem p4357x9_10 : Sum (page 4357) 288 32 (-159922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4357x10_11 : Sum (page 4357) 320 32 (-51547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4357x11_12 : Sum (page 4357) 352 4 27114 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4357x10_12 : Sum (page 4357) 320 36 (-24433) := join (a:=320) (n:=32) (m:=4) (z:=(-51547)) (w:=27114) p4357x10_11 p4357x11_12
private theorem p4357x9_12 : Sum (page 4357) 288 68 (-184355) := join (a:=288) (n:=32) (m:=36) (z:=(-159922)) (w:=(-24433)) p4357x9_10 p4357x10_12
private theorem p4357x6_12 : Sum (page 4357) 192 164 (-83799) := join (a:=192) (n:=96) (m:=68) (z:=100556) (w:=(-184355)) p4357x6_9 p4357x9_12
private theorem p4357x0_12 : Sum (page 4357) 0 356 (-75525) := join (a:=0) (n:=192) (m:=164) (z:=8274) (w:=(-83799)) p4357x0_6 p4357x6_12
private theorem r4357 : Mixed 4357 4358 := rect_one (certify (K:=629) (blocks:=356) (s:=2562) (t:=(-75525)) (by decide +kernel) s4357x0_4 p4357x0_12 (by decide +kernel))
private theorem g4357 : Mixed 4358 4363 := from_sparse (skip_interval (n:=5) (w:=0x2188200602) (by decide +kernel))
private theorem s4363x0_1 : Sum (candidate 4363) 1 192 (-2482) := checked (by decide +kernel)
private theorem s4363x1_2 : Sum (candidate 4363) 193 192 2500 := checked (by decide +kernel)
private theorem s4363x0_2 : Sum (candidate 4363) 1 384 18 := join (a:=1) (n:=192) (m:=192) (z:=(-2482)) (w:=2500) s4363x0_1 s4363x1_2
private theorem s4363x2_3 : Sum (candidate 4363) 385 192 3202 := checked (by decide +kernel)
private theorem s4363x3_4 : Sum (candidate 4363) 577 54 (-928) := checked (by decide +kernel)
private theorem s4363x2_4 : Sum (candidate 4363) 385 246 2274 := join (a:=385) (n:=192) (m:=54) (z:=3202) (w:=(-928)) s4363x2_3 s4363x3_4
private theorem s4363x0_4 : Sum (candidate 4363) 1 630 2292 := join (a:=1) (n:=384) (m:=246) (z:=18) (w:=2274) s4363x0_2 s4363x2_4
private theorem p4363x0_1 : Sum (page 4363) 0 32 211151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4363x1_2 : Sum (page 4363) 32 32 (-170092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4363x2_3 : Sum (page 4363) 64 32 (-217406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4363x1_3 : Sum (page 4363) 32 64 (-387498) := join (a:=32) (n:=32) (m:=32) (z:=(-170092)) (w:=(-217406)) p4363x1_2 p4363x2_3
private theorem p4363x0_3 : Sum (page 4363) 0 96 (-176347) := join (a:=0) (n:=32) (m:=64) (z:=211151) (w:=(-387498)) p4363x0_1 p4363x1_3
private theorem p4363x3_4 : Sum (page 4363) 96 32 154222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4363x4_5 : Sum (page 4363) 128 32 22931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4363x5_6 : Sum (page 4363) 160 32 7421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4363x4_6 : Sum (page 4363) 128 64 30352 := join (a:=128) (n:=32) (m:=32) (z:=22931) (w:=7421) p4363x4_5 p4363x5_6
private theorem p4363x3_6 : Sum (page 4363) 96 96 184574 := join (a:=96) (n:=32) (m:=64) (z:=154222) (w:=30352) p4363x3_4 p4363x4_6
private theorem p4363x0_6 : Sum (page 4363) 0 192 8227 := join (a:=0) (n:=96) (m:=96) (z:=(-176347)) (w:=184574) p4363x0_3 p4363x3_6
private theorem p4363x6_7 : Sum (page 4363) 192 32 (-100388) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4363x7_8 : Sum (page 4363) 224 32 110856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4363x8_9 : Sum (page 4363) 256 32 89967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4363x7_9 : Sum (page 4363) 224 64 200823 := join (a:=224) (n:=32) (m:=32) (z:=110856) (w:=89967) p4363x7_8 p4363x8_9
private theorem p4363x6_9 : Sum (page 4363) 192 96 100435 := join (a:=192) (n:=32) (m:=64) (z:=(-100388)) (w:=200823) p4363x6_7 p4363x7_9
private theorem p4363x9_10 : Sum (page 4363) 288 32 (-159686) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4363x10_11 : Sum (page 4363) 320 32 (-51468) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4363x11_12 : Sum (page 4363) 352 3 23971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4363x10_12 : Sum (page 4363) 320 35 (-27497) := join (a:=320) (n:=32) (m:=3) (z:=(-51468)) (w:=23971) p4363x10_11 p4363x11_12
private theorem p4363x9_12 : Sum (page 4363) 288 67 (-187183) := join (a:=288) (n:=32) (m:=35) (z:=(-159686)) (w:=(-27497)) p4363x9_10 p4363x10_12
private theorem p4363x6_12 : Sum (page 4363) 192 163 (-86748) := join (a:=192) (n:=96) (m:=67) (z:=100435) (w:=(-187183)) p4363x6_9 p4363x9_12
private theorem p4363x0_12 : Sum (page 4363) 0 355 (-78521) := join (a:=0) (n:=192) (m:=163) (z:=8227) (w:=(-86748)) p4363x0_6 p4363x6_12
private theorem r4363 : Mixed 4363 4364 := rect_one (certify (K:=630) (blocks:=355) (s:=2292) (t:=(-78521)) (by decide +kernel) s4363x0_4 p4363x0_12 (by decide +kernel))
private theorem g4363 : Mixed 4364 4373 := from_sparse (skip_interval (n:=9) (w:=0x4018082210058081204) (by decide +kernel))
private theorem s4373x0_1 : Sum (candidate 4373) 1 192 (-2589) := checked (by decide +kernel)
private theorem s4373x1_2 : Sum (candidate 4373) 193 192 2368 := checked (by decide +kernel)
private theorem s4373x0_2 : Sum (candidate 4373) 1 384 (-221) := join (a:=1) (n:=192) (m:=192) (z:=(-2589)) (w:=2368) s4373x0_1 s4373x1_2
private theorem s4373x2_3 : Sum (candidate 4373) 385 192 3587 := checked (by decide +kernel)
private theorem s4373x3_4 : Sum (candidate 4373) 577 53 (-990) := checked (by decide +kernel)
private theorem s4373x2_4 : Sum (candidate 4373) 385 245 2597 := join (a:=385) (n:=192) (m:=53) (z:=3587) (w:=(-990)) s4373x2_3 s4373x3_4
private theorem s4373x0_4 : Sum (candidate 4373) 1 629 2376 := join (a:=1) (n:=384) (m:=245) (z:=(-221)) (w:=2597) s4373x0_2 s4373x2_4
private theorem p4373x0_1 : Sum (page 4373) 0 32 210642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4373x1_2 : Sum (page 4373) 32 32 (-169717) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4373x2_3 : Sum (page 4373) 64 32 (-216941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4373x1_3 : Sum (page 4373) 32 64 (-386658) := join (a:=32) (n:=32) (m:=32) (z:=(-169717)) (w:=(-216941)) p4373x1_2 p4373x2_3
private theorem p4373x0_3 : Sum (page 4373) 0 96 (-176016) := join (a:=0) (n:=32) (m:=64) (z:=210642) (w:=(-386658)) p4373x0_1 p4373x1_3
private theorem p4373x3_4 : Sum (page 4373) 96 32 153900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4373x4_5 : Sum (page 4373) 128 32 22824 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4373x5_6 : Sum (page 4373) 160 32 7424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4373x4_6 : Sum (page 4373) 128 64 30248 := join (a:=128) (n:=32) (m:=32) (z:=22824) (w:=7424) p4373x4_5 p4373x5_6
private theorem p4373x3_6 : Sum (page 4373) 96 96 184148 := join (a:=96) (n:=32) (m:=64) (z:=153900) (w:=30248) p4373x3_4 p4373x4_6
private theorem p4373x0_6 : Sum (page 4373) 0 192 8132 := join (a:=0) (n:=96) (m:=96) (z:=(-176016)) (w:=184148) p4373x0_3 p4373x3_6
private theorem p4373x6_7 : Sum (page 4373) 192 32 (-100133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4373x7_8 : Sum (page 4373) 224 32 110554 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4373x8_9 : Sum (page 4373) 256 32 89697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4373x7_9 : Sum (page 4373) 224 64 200251 := join (a:=224) (n:=32) (m:=32) (z:=110554) (w:=89697) p4373x7_8 p4373x8_9
private theorem p4373x6_9 : Sum (page 4373) 192 96 100118 := join (a:=192) (n:=32) (m:=64) (z:=(-100133)) (w:=200251) p4373x6_7 p4373x7_9
private theorem p4373x9_10 : Sum (page 4373) 288 32 (-159271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4373x10_11 : Sum (page 4373) 320 32 (-51375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4373x11_12 : Sum (page 4373) 352 3 23912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4373x10_12 : Sum (page 4373) 320 35 (-27463) := join (a:=320) (n:=32) (m:=3) (z:=(-51375)) (w:=23912) p4373x10_11 p4373x11_12
private theorem p4373x9_12 : Sum (page 4373) 288 67 (-186734) := join (a:=288) (n:=32) (m:=35) (z:=(-159271)) (w:=(-27463)) p4373x9_10 p4373x10_12
private theorem p4373x6_12 : Sum (page 4373) 192 163 (-86616) := join (a:=192) (n:=96) (m:=67) (z:=100118) (w:=(-186734)) p4373x6_9 p4373x9_12
private theorem p4373x0_12 : Sum (page 4373) 0 355 (-78484) := join (a:=0) (n:=192) (m:=163) (z:=8132) (w:=(-86616)) p4373x0_6 p4373x6_12
private theorem r4373 : Mixed 4373 4374 := rect_one (certify (K:=629) (blocks:=355) (s:=2376) (t:=(-78484)) (by decide +kernel) s4373x0_4 p4373x0_12 (by decide +kernel))
private theorem g4373 : Mixed 4374 4391 := from_sparse (skip_interval (n:=17) (w:=0x2018105202028801202068103a02018200e02) (by decide +kernel))
private theorem s4391x0_1 : Sum (candidate 4391) 1 192 (-2516) := checked (by decide +kernel)
private theorem s4391x1_2 : Sum (candidate 4391) 193 192 2315 := checked (by decide +kernel)
private theorem s4391x0_2 : Sum (candidate 4391) 1 384 (-201) := join (a:=1) (n:=192) (m:=192) (z:=(-2516)) (w:=2315) s4391x0_1 s4391x1_2
private theorem s4391x2_3 : Sum (candidate 4391) 385 192 3651 := checked (by decide +kernel)
private theorem s4391x3_4 : Sum (candidate 4391) 577 52 (-1171) := checked (by decide +kernel)
private theorem s4391x2_4 : Sum (candidate 4391) 385 244 2480 := join (a:=385) (n:=192) (m:=52) (z:=3651) (w:=(-1171)) s4391x2_3 s4391x3_4
private theorem s4391x0_4 : Sum (candidate 4391) 1 628 2279 := join (a:=1) (n:=384) (m:=244) (z:=(-201)) (w:=2480) s4391x0_2 s4391x2_4
private theorem p4391x0_1 : Sum (page 4391) 0 32 209862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4391x1_2 : Sum (page 4391) 32 32 (-169064) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4391x2_3 : Sum (page 4391) 64 32 (-215986) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4391x1_3 : Sum (page 4391) 32 64 (-385050) := join (a:=32) (n:=32) (m:=32) (z:=(-169064)) (w:=(-215986)) p4391x1_2 p4391x2_3
private theorem p4391x0_3 : Sum (page 4391) 0 96 (-175188) := join (a:=0) (n:=32) (m:=64) (z:=209862) (w:=(-385050)) p4391x0_1 p4391x1_3
private theorem p4391x3_4 : Sum (page 4391) 96 32 153123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4391x4_5 : Sum (page 4391) 128 32 22697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4391x5_6 : Sum (page 4391) 160 32 7397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4391x4_6 : Sum (page 4391) 128 64 30094 := join (a:=128) (n:=32) (m:=32) (z:=22697) (w:=7397) p4391x4_5 p4391x5_6
private theorem p4391x3_6 : Sum (page 4391) 96 96 183217 := join (a:=96) (n:=32) (m:=64) (z:=153123) (w:=30094) p4391x3_4 p4391x4_6
private theorem p4391x0_6 : Sum (page 4391) 0 192 8029 := join (a:=0) (n:=96) (m:=96) (z:=(-175188)) (w:=183217) p4391x0_3 p4391x3_6
private theorem p4391x6_7 : Sum (page 4391) 192 32 (-99782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4391x7_8 : Sum (page 4391) 224 32 110133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4391x8_9 : Sum (page 4391) 256 32 89301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4391x7_9 : Sum (page 4391) 224 64 199434 := join (a:=224) (n:=32) (m:=32) (z:=110133) (w:=89301) p4391x7_8 p4391x8_9
private theorem p4391x6_9 : Sum (page 4391) 192 96 99652 := join (a:=192) (n:=32) (m:=64) (z:=(-99782)) (w:=199434) p4391x6_7 p4391x7_9
private theorem p4391x9_10 : Sum (page 4391) 288 32 (-158644) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4391x10_11 : Sum (page 4391) 320 32 (-51176) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4391x11_12 : Sum (page 4391) 352 2 (-10667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4391x10_12 : Sum (page 4391) 320 34 (-61843) := join (a:=320) (n:=32) (m:=2) (z:=(-51176)) (w:=(-10667)) p4391x10_11 p4391x11_12
private theorem p4391x9_12 : Sum (page 4391) 288 66 (-220487) := join (a:=288) (n:=32) (m:=34) (z:=(-158644)) (w:=(-61843)) p4391x9_10 p4391x10_12
private theorem p4391x6_12 : Sum (page 4391) 192 162 (-120835) := join (a:=192) (n:=96) (m:=66) (z:=99652) (w:=(-220487)) p4391x6_9 p4391x9_12
private theorem p4391x0_12 : Sum (page 4391) 0 354 (-112806) := join (a:=0) (n:=192) (m:=162) (z:=8029) (w:=(-120835)) p4391x0_6 p4391x6_12
private theorem r4391 : Mixed 4391 4392 := rect_one (certify (K:=628) (blocks:=354) (s:=2279) (t:=(-112806)) (by decide +kernel) s4391x0_4 p4391x0_12 (by decide +kernel))
private theorem g4391 : Mixed 4392 4397 := from_sparse (skip_interval (n:=5) (w:=0x4018082e08) (by decide +kernel))
private theorem s4397x0_1 : Sum (candidate 4397) 1 192 (-2879) := checked (by decide +kernel)
private theorem s4397x1_2 : Sum (candidate 4397) 193 192 2310 := checked (by decide +kernel)
private theorem s4397x0_2 : Sum (candidate 4397) 1 384 (-569) := join (a:=1) (n:=192) (m:=192) (z:=(-2879)) (w:=2310) s4397x0_1 s4397x1_2
private theorem s4397x2_3 : Sum (candidate 4397) 385 192 3835 := checked (by decide +kernel)
private theorem s4397x3_4 : Sum (candidate 4397) 577 51 (-1051) := checked (by decide +kernel)
private theorem s4397x2_4 : Sum (candidate 4397) 385 243 2784 := join (a:=385) (n:=192) (m:=51) (z:=3835) (w:=(-1051)) s4397x2_3 s4397x3_4
private theorem s4397x0_4 : Sum (candidate 4397) 1 627 2215 := join (a:=1) (n:=384) (m:=243) (z:=(-569)) (w:=2784) s4397x0_2 s4397x2_4
private theorem p4397x0_1 : Sum (page 4397) 0 32 209517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4397x1_2 : Sum (page 4397) 32 32 (-168808) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4397x2_3 : Sum (page 4397) 64 32 (-215694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4397x1_3 : Sum (page 4397) 32 64 (-384502) := join (a:=32) (n:=32) (m:=32) (z:=(-168808)) (w:=(-215694)) p4397x1_2 p4397x2_3
private theorem p4397x0_3 : Sum (page 4397) 0 96 (-174985) := join (a:=0) (n:=32) (m:=64) (z:=209517) (w:=(-384502)) p4397x0_1 p4397x1_3
private theorem p4397x3_4 : Sum (page 4397) 96 32 153005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4397x4_5 : Sum (page 4397) 128 32 22653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4397x5_6 : Sum (page 4397) 160 32 7376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4397x4_6 : Sum (page 4397) 128 64 30029 := join (a:=128) (n:=32) (m:=32) (z:=22653) (w:=7376) p4397x4_5 p4397x5_6
private theorem p4397x3_6 : Sum (page 4397) 96 96 183034 := join (a:=96) (n:=32) (m:=64) (z:=153005) (w:=30029) p4397x3_4 p4397x4_6
private theorem p4397x0_6 : Sum (page 4397) 0 192 8049 := join (a:=0) (n:=96) (m:=96) (z:=(-174985)) (w:=183034) p4397x0_3 p4397x3_6
private theorem p4397x6_7 : Sum (page 4397) 192 32 (-99661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4397x7_8 : Sum (page 4397) 224 32 109949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4397x8_9 : Sum (page 4397) 256 32 89248 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4397x7_9 : Sum (page 4397) 224 64 199197 := join (a:=224) (n:=32) (m:=32) (z:=109949) (w:=89248) p4397x7_8 p4397x8_9
private theorem p4397x6_9 : Sum (page 4397) 192 96 99536 := join (a:=192) (n:=32) (m:=64) (z:=(-99661)) (w:=199197) p4397x6_7 p4397x7_9
private theorem p4397x9_10 : Sum (page 4397) 288 32 (-158402) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4397x10_11 : Sum (page 4397) 320 32 (-51086) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4397x11_12 : Sum (page 4397) 352 2 (-10663) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4397x10_12 : Sum (page 4397) 320 34 (-61749) := join (a:=320) (n:=32) (m:=2) (z:=(-51086)) (w:=(-10663)) p4397x10_11 p4397x11_12
private theorem p4397x9_12 : Sum (page 4397) 288 66 (-220151) := join (a:=288) (n:=32) (m:=34) (z:=(-158402)) (w:=(-61749)) p4397x9_10 p4397x10_12
private theorem p4397x6_12 : Sum (page 4397) 192 162 (-120615) := join (a:=192) (n:=96) (m:=66) (z:=99536) (w:=(-220151)) p4397x6_9 p4397x9_12
private theorem p4397x0_12 : Sum (page 4397) 0 354 (-112566) := join (a:=0) (n:=192) (m:=162) (z:=8049) (w:=(-120615)) p4397x0_6 p4397x6_12
private theorem r4397 : Mixed 4397 4398 := rect_one (certify (K:=627) (blocks:=354) (s:=2215) (t:=(-112566)) (by decide +kernel) s4397x0_4 p4397x0_12 (by decide +kernel))
private theorem g4397 : Mixed 4398 4409 := from_sparse (skip_interval (n:=11) (w:=0x200602028100e020d8406a02) (by decide +kernel))
private theorem s4409x0_1 : Sum (candidate 4409) 1 192 (-2790) := checked (by decide +kernel)
private theorem s4409x1_2 : Sum (candidate 4409) 193 192 2239 := checked (by decide +kernel)
private theorem s4409x0_2 : Sum (candidate 4409) 1 384 (-551) := join (a:=1) (n:=192) (m:=192) (z:=(-2790)) (w:=2239) s4409x0_1 s4409x1_2
private theorem s4409x2_3 : Sum (candidate 4409) 385 192 3716 := checked (by decide +kernel)
private theorem s4409x3_4 : Sum (candidate 4409) 577 51 (-1319) := checked (by decide +kernel)
private theorem s4409x2_4 : Sum (candidate 4409) 385 243 2397 := join (a:=385) (n:=192) (m:=51) (z:=3716) (w:=(-1319)) s4409x2_3 s4409x3_4
private theorem s4409x0_4 : Sum (candidate 4409) 1 627 1846 := join (a:=1) (n:=384) (m:=243) (z:=(-551)) (w:=2397) s4409x0_2 s4409x2_4
private theorem p4409x0_1 : Sum (page 4409) 0 32 208957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4409x1_2 : Sum (page 4409) 32 32 (-168363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4409x2_3 : Sum (page 4409) 64 32 (-215140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4409x1_3 : Sum (page 4409) 32 64 (-383503) := join (a:=32) (n:=32) (m:=32) (z:=(-168363)) (w:=(-215140)) p4409x1_2 p4409x2_3
private theorem p4409x0_3 : Sum (page 4409) 0 96 (-174546) := join (a:=0) (n:=32) (m:=64) (z:=208957) (w:=(-383503)) p4409x0_1 p4409x1_3
private theorem p4409x3_4 : Sum (page 4409) 96 32 152568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4409x4_5 : Sum (page 4409) 128 32 22625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4409x5_6 : Sum (page 4409) 160 32 7357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4409x4_6 : Sum (page 4409) 128 64 29982 := join (a:=128) (n:=32) (m:=32) (z:=22625) (w:=7357) p4409x4_5 p4409x5_6
private theorem p4409x3_6 : Sum (page 4409) 96 96 182550 := join (a:=96) (n:=32) (m:=64) (z:=152568) (w:=29982) p4409x3_4 p4409x4_6
private theorem p4409x0_6 : Sum (page 4409) 0 192 8004 := join (a:=0) (n:=96) (m:=96) (z:=(-174546)) (w:=182550) p4409x0_3 p4409x3_6
private theorem p4409x6_7 : Sum (page 4409) 192 32 (-99348) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4409x7_8 : Sum (page 4409) 224 32 109654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4409x8_9 : Sum (page 4409) 256 32 88996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4409x7_9 : Sum (page 4409) 224 64 198650 := join (a:=224) (n:=32) (m:=32) (z:=109654) (w:=88996) p4409x7_8 p4409x8_9
private theorem p4409x6_9 : Sum (page 4409) 192 96 99302 := join (a:=192) (n:=32) (m:=64) (z:=(-99348)) (w:=198650) p4409x6_7 p4409x7_9
private theorem p4409x9_10 : Sum (page 4409) 288 32 (-157980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4409x10_11 : Sum (page 4409) 320 32 (-50896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4409x11_12 : Sum (page 4409) 352 1 1913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4409x10_12 : Sum (page 4409) 320 33 (-48983) := join (a:=320) (n:=32) (m:=1) (z:=(-50896)) (w:=1913) p4409x10_11 p4409x11_12
private theorem p4409x9_12 : Sum (page 4409) 288 65 (-206963) := join (a:=288) (n:=32) (m:=33) (z:=(-157980)) (w:=(-48983)) p4409x9_10 p4409x10_12
private theorem p4409x6_12 : Sum (page 4409) 192 161 (-107661) := join (a:=192) (n:=96) (m:=65) (z:=99302) (w:=(-206963)) p4409x6_9 p4409x9_12
private theorem p4409x0_12 : Sum (page 4409) 0 353 (-99657) := join (a:=0) (n:=192) (m:=161) (z:=8004) (w:=(-107661)) p4409x0_6 p4409x6_12
private theorem r4409 : Mixed 4409 4410 := rect_one (certify (K:=627) (blocks:=353) (s:=1846) (t:=(-99657)) (by decide +kernel) s4409x0_4 p4409x0_12 (by decide +kernel))
private theorem g4409 : Mixed 4410 4421 := from_sparse (skip_interval (n:=11) (w:=0x101202039000a02018101602) (by decide +kernel))
private theorem s4421x0_1 : Sum (candidate 4421) 1 192 (-2744) := checked (by decide +kernel)
private theorem s4421x1_2 : Sum (candidate 4421) 193 192 2037 := checked (by decide +kernel)
private theorem s4421x0_2 : Sum (candidate 4421) 1 384 (-707) := join (a:=1) (n:=192) (m:=192) (z:=(-2744)) (w:=2037) s4421x0_1 s4421x1_2
private theorem s4421x2_3 : Sum (candidate 4421) 385 192 4012 := checked (by decide +kernel)
private theorem s4421x3_4 : Sum (candidate 4421) 577 49 (-1326) := checked (by decide +kernel)
private theorem s4421x2_4 : Sum (candidate 4421) 385 241 2686 := join (a:=385) (n:=192) (m:=49) (z:=4012) (w:=(-1326)) s4421x2_3 s4421x3_4
private theorem s4421x0_4 : Sum (candidate 4421) 1 625 1979 := join (a:=1) (n:=384) (m:=241) (z:=(-707)) (w:=2686) s4421x0_2 s4421x2_4
private theorem p4421x0_1 : Sum (page 4421) 0 32 208323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4421x1_2 : Sum (page 4421) 32 32 (-167903) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4421x2_3 : Sum (page 4421) 64 32 (-214509) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4421x1_3 : Sum (page 4421) 32 64 (-382412) := join (a:=32) (n:=32) (m:=32) (z:=(-167903)) (w:=(-214509)) p4421x1_2 p4421x2_3
private theorem p4421x0_3 : Sum (page 4421) 0 96 (-174089) := join (a:=0) (n:=32) (m:=64) (z:=208323) (w:=(-382412)) p4421x0_1 p4421x1_3
private theorem p4421x3_4 : Sum (page 4421) 96 32 152129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4421x4_5 : Sum (page 4421) 128 32 22596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4421x5_6 : Sum (page 4421) 160 32 7272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4421x4_6 : Sum (page 4421) 128 64 29868 := join (a:=128) (n:=32) (m:=32) (z:=22596) (w:=7272) p4421x4_5 p4421x5_6
private theorem p4421x3_6 : Sum (page 4421) 96 96 181997 := join (a:=96) (n:=32) (m:=64) (z:=152129) (w:=29868) p4421x3_4 p4421x4_6
private theorem p4421x0_6 : Sum (page 4421) 0 192 7908 := join (a:=0) (n:=96) (m:=96) (z:=(-174089)) (w:=181997) p4421x0_3 p4421x3_6
private theorem p4421x6_7 : Sum (page 4421) 192 32 (-99136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4421x7_8 : Sum (page 4421) 224 32 109341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4421x8_9 : Sum (page 4421) 256 32 88773 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4421x7_9 : Sum (page 4421) 224 64 198114 := join (a:=224) (n:=32) (m:=32) (z:=109341) (w:=88773) p4421x7_8 p4421x8_9
private theorem p4421x6_9 : Sum (page 4421) 192 96 98978 := join (a:=192) (n:=32) (m:=64) (z:=(-99136)) (w:=198114) p4421x6_7 p4421x7_9
private theorem p4421x9_10 : Sum (page 4421) 288 32 (-157517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4421x10_11 : Sum (page 4421) 320 32 (-50768) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4421x11_12 : Sum (page 4421) 352 1 1921 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4421x10_12 : Sum (page 4421) 320 33 (-48847) := join (a:=320) (n:=32) (m:=1) (z:=(-50768)) (w:=1921) p4421x10_11 p4421x11_12
private theorem p4421x9_12 : Sum (page 4421) 288 65 (-206364) := join (a:=288) (n:=32) (m:=33) (z:=(-157517)) (w:=(-48847)) p4421x9_10 p4421x10_12
private theorem p4421x6_12 : Sum (page 4421) 192 161 (-107386) := join (a:=192) (n:=96) (m:=65) (z:=98978) (w:=(-206364)) p4421x6_9 p4421x9_12
private theorem p4421x0_12 : Sum (page 4421) 0 353 (-99478) := join (a:=0) (n:=192) (m:=161) (z:=7908) (w:=(-107386)) p4421x0_6 p4421x6_12
private theorem r4421 : Mixed 4421 4422 := rect_one (certify (K:=625) (blocks:=353) (s:=1979) (t:=(-99478)) (by decide +kernel) s4421x0_4 p4421x0_12 (by decide +kernel))
private theorem g4421 : Mixed 4422 4423 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s4423x0_1 : Sum (candidate 4423) 1 192 (-2725) := checked (by decide +kernel)
private theorem s4423x1_2 : Sum (candidate 4423) 193 192 2013 := checked (by decide +kernel)
private theorem s4423x0_2 : Sum (candidate 4423) 1 384 (-712) := join (a:=1) (n:=192) (m:=192) (z:=(-2725)) (w:=2013) s4423x0_1 s4423x1_2
private theorem s4423x2_3 : Sum (candidate 4423) 385 192 4008 := checked (by decide +kernel)
private theorem s4423x3_4 : Sum (candidate 4423) 577 49 (-1381) := checked (by decide +kernel)
private theorem s4423x2_4 : Sum (candidate 4423) 385 241 2627 := join (a:=385) (n:=192) (m:=49) (z:=4008) (w:=(-1381)) s4423x2_3 s4423x3_4
private theorem s4423x0_4 : Sum (candidate 4423) 1 625 1915 := join (a:=1) (n:=384) (m:=241) (z:=(-712)) (w:=2627) s4423x0_2 s4423x2_4
private theorem p4423x0_1 : Sum (page 4423) 0 32 208216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4423x1_2 : Sum (page 4423) 32 32 (-167748) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4423x2_3 : Sum (page 4423) 64 32 (-214480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4423x1_3 : Sum (page 4423) 32 64 (-382228) := join (a:=32) (n:=32) (m:=32) (z:=(-167748)) (w:=(-214480)) p4423x1_2 p4423x2_3
private theorem p4423x0_3 : Sum (page 4423) 0 96 (-174012) := join (a:=0) (n:=32) (m:=64) (z:=208216) (w:=(-382228)) p4423x0_1 p4423x1_3
private theorem p4423x3_4 : Sum (page 4423) 96 32 152061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4423x4_5 : Sum (page 4423) 128 32 22584 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4423x5_6 : Sum (page 4423) 160 32 7388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4423x4_6 : Sum (page 4423) 128 64 29972 := join (a:=128) (n:=32) (m:=32) (z:=22584) (w:=7388) p4423x4_5 p4423x5_6
private theorem p4423x3_6 : Sum (page 4423) 96 96 182033 := join (a:=96) (n:=32) (m:=64) (z:=152061) (w:=29972) p4423x3_4 p4423x4_6
private theorem p4423x0_6 : Sum (page 4423) 0 192 8021 := join (a:=0) (n:=96) (m:=96) (z:=(-174012)) (w:=182033) p4423x0_3 p4423x3_6
private theorem p4423x6_7 : Sum (page 4423) 192 32 (-99021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4423x7_8 : Sum (page 4423) 224 32 109284 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4423x8_9 : Sum (page 4423) 256 32 88700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4423x7_9 : Sum (page 4423) 224 64 197984 := join (a:=224) (n:=32) (m:=32) (z:=109284) (w:=88700) p4423x7_8 p4423x8_9
private theorem p4423x6_9 : Sum (page 4423) 192 96 98963 := join (a:=192) (n:=32) (m:=64) (z:=(-99021)) (w:=197984) p4423x6_7 p4423x7_9
private theorem p4423x9_10 : Sum (page 4423) 288 32 (-157536) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4423x10_11 : Sum (page 4423) 320 32 (-50771) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4423x11_12 : Sum (page 4423) 352 1 1909 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4423x10_12 : Sum (page 4423) 320 33 (-48862) := join (a:=320) (n:=32) (m:=1) (z:=(-50771)) (w:=1909) p4423x10_11 p4423x11_12
private theorem p4423x9_12 : Sum (page 4423) 288 65 (-206398) := join (a:=288) (n:=32) (m:=33) (z:=(-157536)) (w:=(-48862)) p4423x9_10 p4423x10_12
private theorem p4423x6_12 : Sum (page 4423) 192 161 (-107435) := join (a:=192) (n:=96) (m:=65) (z:=98963) (w:=(-206398)) p4423x6_9 p4423x9_12
private theorem p4423x0_12 : Sum (page 4423) 0 353 (-99414) := join (a:=0) (n:=192) (m:=161) (z:=8021) (w:=(-107435)) p4423x0_6 p4423x6_12
private theorem r4423 : Mixed 4423 4424 := rect_one (certify (K:=625) (blocks:=353) (s:=1915) (t:=(-99414)) (by decide +kernel) s4423x0_4 p4423x0_12 (by decide +kernel))
private theorem g4423 : Mixed 4424 4441 := from_sparse (skip_interval (n:=17) (w:=0x80b8081204028081610018085604098080608) (by decide +kernel))
private theorem s4441x0_1 : Sum (candidate 4441) 1 192 (-2786) := checked (by decide +kernel)
private theorem s4441x1_2 : Sum (candidate 4441) 193 192 1804 := checked (by decide +kernel)
private theorem s4441x0_2 : Sum (candidate 4441) 1 384 (-982) := join (a:=1) (n:=192) (m:=192) (z:=(-2786)) (w:=1804) s4441x0_1 s4441x1_2
private theorem s4441x2_3 : Sum (candidate 4441) 385 192 4236 := checked (by decide +kernel)
private theorem s4441x3_4 : Sum (candidate 4441) 577 48 (-1681) := checked (by decide +kernel)
private theorem s4441x2_4 : Sum (candidate 4441) 385 240 2555 := join (a:=385) (n:=192) (m:=48) (z:=4236) (w:=(-1681)) s4441x2_3 s4441x3_4
private theorem s4441x0_4 : Sum (candidate 4441) 1 624 1573 := join (a:=1) (n:=384) (m:=240) (z:=(-982)) (w:=2555) s4441x0_2 s4441x2_4
private theorem p4441x0_1 : Sum (page 4441) 0 32 207395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4441x1_2 : Sum (page 4441) 32 32 (-167198) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4441x0_2 : Sum (page 4441) 0 64 40197 := join (a:=0) (n:=32) (m:=32) (z:=207395) (w:=(-167198)) p4441x0_1 p4441x1_2
private theorem p4441x2_3 : Sum (page 4441) 64 32 (-213539) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4441x3_4 : Sum (page 4441) 96 32 151482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4441x4_5 : Sum (page 4441) 128 32 22515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4441x3_5 : Sum (page 4441) 96 64 173997 := join (a:=96) (n:=32) (m:=32) (z:=151482) (w:=22515) p4441x3_4 p4441x4_5
private theorem p4441x2_5 : Sum (page 4441) 64 96 (-39542) := join (a:=64) (n:=32) (m:=64) (z:=(-213539)) (w:=173997) p4441x2_3 p4441x3_5
private theorem p4441x0_5 : Sum (page 4441) 0 160 655 := join (a:=0) (n:=64) (m:=96) (z:=40197) (w:=(-39542)) p4441x0_2 p4441x2_5
private theorem p4441x5_6 : Sum (page 4441) 160 32 7301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4441x6_7 : Sum (page 4441) 192 32 (-98590) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4441x7_8 : Sum (page 4441) 224 32 108886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4441x6_8 : Sum (page 4441) 192 64 10296 := join (a:=192) (n:=32) (m:=32) (z:=(-98590)) (w:=108886) p4441x6_7 p4441x7_8
private theorem p4441x5_8 : Sum (page 4441) 160 96 17597 := join (a:=160) (n:=32) (m:=64) (z:=7301) (w:=10296) p4441x5_6 p4441x6_8
private theorem p4441x8_9 : Sum (page 4441) 256 32 88327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4441x9_10 : Sum (page 4441) 288 32 (-156816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4441x10_11 : Sum (page 4441) 320 32 (-50551) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4441x9_11 : Sum (page 4441) 288 64 (-207367) := join (a:=288) (n:=32) (m:=32) (z:=(-156816)) (w:=(-50551)) p4441x9_10 p4441x10_11
private theorem p4441x8_11 : Sum (page 4441) 256 96 (-119040) := join (a:=256) (n:=32) (m:=64) (z:=88327) (w:=(-207367)) p4441x8_9 p4441x9_11
private theorem p4441x5_11 : Sum (page 4441) 160 192 (-101443) := join (a:=160) (n:=96) (m:=96) (z:=17597) (w:=(-119040)) p4441x5_8 p4441x8_11
private theorem p4441x0_11 : Sum (page 4441) 0 352 (-100788) := join (a:=0) (n:=160) (m:=192) (z:=655) (w:=(-101443)) p4441x0_5 p4441x5_11
private theorem r4441 : Mixed 4441 4442 := rect_one (certify (K:=624) (blocks:=352) (s:=1573) (t:=(-100788)) (by decide +kernel) s4441x0_4 p4441x0_11 (by decide +kernel))
private theorem g4441 : Mixed 4442 4447 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s4447x0_1 : Sum (candidate 4447) 1 192 (-2211) := checked (by decide +kernel)
private theorem s4447x1_2 : Sum (candidate 4447) 193 192 1438 := checked (by decide +kernel)
private theorem s4447x0_2 : Sum (candidate 4447) 1 384 (-773) := join (a:=1) (n:=192) (m:=192) (z:=(-2211)) (w:=1438) s4447x0_1 s4447x1_2
private theorem s4447x2_3 : Sum (candidate 4447) 385 192 4279 := checked (by decide +kernel)
private theorem s4447x3_4 : Sum (candidate 4447) 577 47 (-1664) := checked (by decide +kernel)
private theorem s4447x2_4 : Sum (candidate 4447) 385 239 2615 := join (a:=385) (n:=192) (m:=47) (z:=4279) (w:=(-1664)) s4447x2_3 s4447x3_4
private theorem s4447x0_4 : Sum (candidate 4447) 1 623 1842 := join (a:=1) (n:=384) (m:=239) (z:=(-773)) (w:=2615) s4447x0_2 s4447x2_4
private theorem p4447x0_1 : Sum (page 4447) 0 32 207118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4447x1_2 : Sum (page 4447) 32 32 (-166901) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4447x0_2 : Sum (page 4447) 0 64 40217 := join (a:=0) (n:=32) (m:=32) (z:=207118) (w:=(-166901)) p4447x0_1 p4447x1_2
private theorem p4447x2_3 : Sum (page 4447) 64 32 (-213260) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4447x3_4 : Sum (page 4447) 96 32 151223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4447x4_5 : Sum (page 4447) 128 32 22468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4447x3_5 : Sum (page 4447) 96 64 173691 := join (a:=96) (n:=32) (m:=32) (z:=151223) (w:=22468) p4447x3_4 p4447x4_5
private theorem p4447x2_5 : Sum (page 4447) 64 96 (-39569) := join (a:=64) (n:=32) (m:=64) (z:=(-213260)) (w:=173691) p4447x2_3 p4447x3_5
private theorem p4447x0_5 : Sum (page 4447) 0 160 648 := join (a:=0) (n:=64) (m:=96) (z:=40217) (w:=(-39569)) p4447x0_2 p4447x2_5
private theorem p4447x5_6 : Sum (page 4447) 160 32 7297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4447x6_7 : Sum (page 4447) 192 32 (-98561) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4447x7_8 : Sum (page 4447) 224 32 108687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4447x6_8 : Sum (page 4447) 192 64 10126 := join (a:=192) (n:=32) (m:=32) (z:=(-98561)) (w:=108687) p4447x6_7 p4447x7_8
private theorem p4447x5_8 : Sum (page 4447) 160 96 17423 := join (a:=160) (n:=32) (m:=64) (z:=7297) (w:=10126) p4447x5_6 p4447x6_8
private theorem p4447x8_9 : Sum (page 4447) 256 32 88189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4447x9_10 : Sum (page 4447) 288 32 (-156613) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4447x10_11 : Sum (page 4447) 320 32 (-50545) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4447x9_11 : Sum (page 4447) 288 64 (-207158) := join (a:=288) (n:=32) (m:=32) (z:=(-156613)) (w:=(-50545)) p4447x9_10 p4447x10_11
private theorem p4447x8_11 : Sum (page 4447) 256 96 (-118969) := join (a:=256) (n:=32) (m:=64) (z:=88189) (w:=(-207158)) p4447x8_9 p4447x9_11
private theorem p4447x5_11 : Sum (page 4447) 160 192 (-101546) := join (a:=160) (n:=96) (m:=96) (z:=17423) (w:=(-118969)) p4447x5_8 p4447x8_11
private theorem p4447x0_11 : Sum (page 4447) 0 352 (-100898) := join (a:=0) (n:=160) (m:=192) (z:=648) (w:=(-101546)) p4447x0_5 p4447x5_11
private theorem r4447 : Mixed 4447 4448 := rect_one (certify (K:=623) (blocks:=352) (s:=1842) (t:=(-100898)) (by decide +kernel) s4447x0_4 p4447x0_11 (by decide +kernel))
private theorem g4447 : Mixed 4448 4451 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s4451x0_1 : Sum (candidate 4451) 1 192 (-2777) := checked (by decide +kernel)
private theorem s4451x1_2 : Sum (candidate 4451) 193 192 1747 := checked (by decide +kernel)
private theorem s4451x0_2 : Sum (candidate 4451) 1 384 (-1030) := join (a:=1) (n:=192) (m:=192) (z:=(-2777)) (w:=1747) s4451x0_1 s4451x1_2
private theorem s4451x2_3 : Sum (candidate 4451) 385 192 4454 := checked (by decide +kernel)
private theorem s4451x3_4 : Sum (candidate 4451) 577 47 (-1816) := checked (by decide +kernel)
private theorem s4451x2_4 : Sum (candidate 4451) 385 239 2638 := join (a:=385) (n:=192) (m:=47) (z:=4454) (w:=(-1816)) s4451x2_3 s4451x3_4
private theorem s4451x0_4 : Sum (candidate 4451) 1 623 1608 := join (a:=1) (n:=384) (m:=239) (z:=(-1030)) (w:=2638) s4451x0_2 s4451x2_4
private theorem p4451x0_1 : Sum (page 4451) 0 32 206954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4451x1_2 : Sum (page 4451) 32 32 (-166755) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4451x0_2 : Sum (page 4451) 0 64 40199 := join (a:=0) (n:=32) (m:=32) (z:=206954) (w:=(-166755)) p4451x0_1 p4451x1_2
private theorem p4451x2_3 : Sum (page 4451) 64 32 (-213044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4451x3_4 : Sum (page 4451) 96 32 151099 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4451x4_5 : Sum (page 4451) 128 32 22449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4451x3_5 : Sum (page 4451) 96 64 173548 := join (a:=96) (n:=32) (m:=32) (z:=151099) (w:=22449) p4451x3_4 p4451x4_5
private theorem p4451x2_5 : Sum (page 4451) 64 96 (-39496) := join (a:=64) (n:=32) (m:=64) (z:=(-213044)) (w:=173548) p4451x2_3 p4451x3_5
private theorem p4451x0_5 : Sum (page 4451) 0 160 703 := join (a:=0) (n:=64) (m:=96) (z:=40199) (w:=(-39496)) p4451x0_2 p4451x2_5
private theorem p4451x5_6 : Sum (page 4451) 160 32 7231 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4451x6_7 : Sum (page 4451) 192 32 (-98490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4451x7_8 : Sum (page 4451) 224 32 108660 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4451x6_8 : Sum (page 4451) 192 64 10170 := join (a:=192) (n:=32) (m:=32) (z:=(-98490)) (w:=108660) p4451x6_7 p4451x7_8
private theorem p4451x5_8 : Sum (page 4451) 160 96 17401 := join (a:=160) (n:=32) (m:=64) (z:=7231) (w:=10170) p4451x5_6 p4451x6_8
private theorem p4451x8_9 : Sum (page 4451) 256 32 88203 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4451x9_10 : Sum (page 4451) 288 32 (-156466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4451x10_11 : Sum (page 4451) 320 32 (-50505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4451x9_11 : Sum (page 4451) 288 64 (-206971) := join (a:=288) (n:=32) (m:=32) (z:=(-156466)) (w:=(-50505)) p4451x9_10 p4451x10_11
private theorem p4451x8_11 : Sum (page 4451) 256 96 (-118768) := join (a:=256) (n:=32) (m:=64) (z:=88203) (w:=(-206971)) p4451x8_9 p4451x9_11
private theorem p4451x5_11 : Sum (page 4451) 160 192 (-101367) := join (a:=160) (n:=96) (m:=96) (z:=17401) (w:=(-118768)) p4451x5_8 p4451x8_11
private theorem p4451x0_11 : Sum (page 4451) 0 352 (-100664) := join (a:=0) (n:=160) (m:=192) (z:=703) (w:=(-101367)) p4451x0_5 p4451x5_11
private theorem r4451 : Mixed 4451 4452 := rect_one (certify (K:=623) (blocks:=352) (s:=1608) (t:=(-100664)) (by decide +kernel) s4451x0_4 p4451x0_11 (by decide +kernel))
private theorem g4451 : Mixed 4452 4457 := from_sparse (skip_interval (n:=5) (w:=0x81b8087a04) (by decide +kernel))
private theorem s4457x0_1 : Sum (candidate 4457) 1 192 (-3028) := checked (by decide +kernel)
private theorem s4457x1_2 : Sum (candidate 4457) 193 192 1914 := checked (by decide +kernel)
private theorem s4457x0_2 : Sum (candidate 4457) 1 384 (-1114) := join (a:=1) (n:=192) (m:=192) (z:=(-3028)) (w:=1914) s4457x0_1 s4457x1_2
private theorem s4457x2_3 : Sum (candidate 4457) 385 192 4421 := checked (by decide +kernel)
private theorem s4457x3_4 : Sum (candidate 4457) 577 46 (-1764) := checked (by decide +kernel)
private theorem s4457x2_4 : Sum (candidate 4457) 385 238 2657 := join (a:=385) (n:=192) (m:=46) (z:=4421) (w:=(-1764)) s4457x2_3 s4457x3_4
private theorem s4457x0_4 : Sum (candidate 4457) 1 622 1543 := join (a:=1) (n:=384) (m:=238) (z:=(-1114)) (w:=2657) s4457x0_2 s4457x2_4
private theorem p4457x0_1 : Sum (page 4457) 0 32 206717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4457x1_2 : Sum (page 4457) 32 32 (-166555) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4457x0_2 : Sum (page 4457) 0 64 40162 := join (a:=0) (n:=32) (m:=32) (z:=206717) (w:=(-166555)) p4457x0_1 p4457x1_2
private theorem p4457x2_3 : Sum (page 4457) 64 32 (-212853) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4457x3_4 : Sum (page 4457) 96 32 150893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4457x4_5 : Sum (page 4457) 128 32 22450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4457x3_5 : Sum (page 4457) 96 64 173343 := join (a:=96) (n:=32) (m:=32) (z:=150893) (w:=22450) p4457x3_4 p4457x4_5
private theorem p4457x2_5 : Sum (page 4457) 64 96 (-39510) := join (a:=64) (n:=32) (m:=64) (z:=(-212853)) (w:=173343) p4457x2_3 p4457x3_5
private theorem p4457x0_5 : Sum (page 4457) 0 160 652 := join (a:=0) (n:=64) (m:=96) (z:=40162) (w:=(-39510)) p4457x0_2 p4457x2_5
private theorem p4457x5_6 : Sum (page 4457) 160 32 7318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4457x6_7 : Sum (page 4457) 192 32 (-98241) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4457x7_8 : Sum (page 4457) 224 32 108443 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4457x6_8 : Sum (page 4457) 192 64 10202 := join (a:=192) (n:=32) (m:=32) (z:=(-98241)) (w:=108443) p4457x6_7 p4457x7_8
private theorem p4457x5_8 : Sum (page 4457) 160 96 17520 := join (a:=160) (n:=32) (m:=64) (z:=7318) (w:=10202) p4457x5_6 p4457x6_8
private theorem p4457x8_9 : Sum (page 4457) 256 32 88040 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4457x9_10 : Sum (page 4457) 288 32 (-156272) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4457x10_11 : Sum (page 4457) 320 32 (-50380) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4457x9_11 : Sum (page 4457) 288 64 (-206652) := join (a:=288) (n:=32) (m:=32) (z:=(-156272)) (w:=(-50380)) p4457x9_10 p4457x10_11
private theorem p4457x8_11 : Sum (page 4457) 256 96 (-118612) := join (a:=256) (n:=32) (m:=64) (z:=88040) (w:=(-206652)) p4457x8_9 p4457x9_11
private theorem p4457x5_11 : Sum (page 4457) 160 192 (-101092) := join (a:=160) (n:=96) (m:=96) (z:=17520) (w:=(-118612)) p4457x5_8 p4457x8_11
private theorem p4457x0_11 : Sum (page 4457) 0 352 (-100440) := join (a:=0) (n:=160) (m:=192) (z:=652) (w:=(-101092)) p4457x0_5 p4457x5_11
private theorem r4457 : Mixed 4457 4458 := rect_one (certify (K:=622) (blocks:=352) (s:=1543) (t:=(-100440)) (by decide +kernel) s4457x0_4 p4457x0_11 (by decide +kernel))
private theorem g4457 : Mixed 4458 4463 := from_sparse (skip_interval (n:=5) (w:=0x2018101a02) (by decide +kernel))
private theorem s4463x0_1 : Sum (candidate 4463) 1 192 (-2891) := checked (by decide +kernel)
private theorem s4463x1_2 : Sum (candidate 4463) 193 192 1691 := checked (by decide +kernel)
private theorem s4463x0_2 : Sum (candidate 4463) 1 384 (-1200) := join (a:=1) (n:=192) (m:=192) (z:=(-2891)) (w:=1691) s4463x0_1 s4463x1_2
private theorem s4463x2_3 : Sum (candidate 4463) 385 192 4611 := checked (by decide +kernel)
private theorem s4463x3_4 : Sum (candidate 4463) 577 47 (-2192) := checked (by decide +kernel)
private theorem s4463x2_4 : Sum (candidate 4463) 385 239 2419 := join (a:=385) (n:=192) (m:=47) (z:=4611) (w:=(-2192)) s4463x2_3 s4463x3_4
private theorem s4463x0_4 : Sum (candidate 4463) 1 623 1219 := join (a:=1) (n:=384) (m:=239) (z:=(-1200)) (w:=2419) s4463x0_2 s4463x2_4
private theorem p4463x0_1 : Sum (page 4463) 0 32 206387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4463x1_2 : Sum (page 4463) 32 32 (-166333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4463x0_2 : Sum (page 4463) 0 64 40054 := join (a:=0) (n:=32) (m:=32) (z:=206387) (w:=(-166333)) p4463x0_1 p4463x1_2
private theorem p4463x2_3 : Sum (page 4463) 64 32 (-212503) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4463x3_4 : Sum (page 4463) 96 32 150728 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4463x4_5 : Sum (page 4463) 128 32 22364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4463x3_5 : Sum (page 4463) 96 64 173092 := join (a:=96) (n:=32) (m:=32) (z:=150728) (w:=22364) p4463x3_4 p4463x4_5
private theorem p4463x2_5 : Sum (page 4463) 64 96 (-39411) := join (a:=64) (n:=32) (m:=64) (z:=(-212503)) (w:=173092) p4463x2_3 p4463x3_5
private theorem p4463x0_5 : Sum (page 4463) 0 160 643 := join (a:=0) (n:=64) (m:=96) (z:=40054) (w:=(-39411)) p4463x0_2 p4463x2_5
private theorem p4463x5_6 : Sum (page 4463) 160 32 7302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4463x6_7 : Sum (page 4463) 192 32 (-98100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4463x7_8 : Sum (page 4463) 224 32 108325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4463x6_8 : Sum (page 4463) 192 64 10225 := join (a:=192) (n:=32) (m:=32) (z:=(-98100)) (w:=108325) p4463x6_7 p4463x7_8
private theorem p4463x5_8 : Sum (page 4463) 160 96 17527 := join (a:=160) (n:=32) (m:=64) (z:=7302) (w:=10225) p4463x5_6 p4463x6_8
private theorem p4463x8_9 : Sum (page 4463) 256 32 87892 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4463x9_10 : Sum (page 4463) 288 32 (-156044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4463x10_11 : Sum (page 4463) 320 31 (-80197) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4463x9_11 : Sum (page 4463) 288 63 (-236241) := join (a:=288) (n:=32) (m:=31) (z:=(-156044)) (w:=(-80197)) p4463x9_10 p4463x10_11
private theorem p4463x8_11 : Sum (page 4463) 256 95 (-148349) := join (a:=256) (n:=32) (m:=63) (z:=87892) (w:=(-236241)) p4463x8_9 p4463x9_11
private theorem p4463x5_11 : Sum (page 4463) 160 191 (-130822) := join (a:=160) (n:=96) (m:=95) (z:=17527) (w:=(-148349)) p4463x5_8 p4463x8_11
private theorem p4463x0_11 : Sum (page 4463) 0 351 (-130179) := join (a:=0) (n:=160) (m:=191) (z:=643) (w:=(-130822)) p4463x0_5 p4463x5_11
private theorem r4463 : Mixed 4463 4464 := rect_one (certify (K:=623) (blocks:=351) (s:=1219) (t:=(-130179)) (by decide +kernel) s4463x0_4 p4463x0_11 (by decide +kernel))
private theorem g4463 : Mixed 4464 4481 := from_sparse (skip_interval (n:=17) (w:=0x23018084a040c8081208088085204018080a10) (by decide +kernel))
private theorem s4481x0_1 : Sum (candidate 4481) 1 192 (-2928) := checked (by decide +kernel)
private theorem s4481x1_2 : Sum (candidate 4481) 193 192 1656 := checked (by decide +kernel)
private theorem s4481x0_2 : Sum (candidate 4481) 1 384 (-1272) := join (a:=1) (n:=192) (m:=192) (z:=(-2928)) (w:=1656) s4481x0_1 s4481x1_2
private theorem s4481x2_3 : Sum (candidate 4481) 385 192 4976 := checked (by decide +kernel)
private theorem s4481x3_4 : Sum (candidate 4481) 577 44 (-2231) := checked (by decide +kernel)
private theorem s4481x2_4 : Sum (candidate 4481) 385 236 2745 := join (a:=385) (n:=192) (m:=44) (z:=4976) (w:=(-2231)) s4481x2_3 s4481x3_4
private theorem s4481x0_4 : Sum (candidate 4481) 1 620 1473 := join (a:=1) (n:=384) (m:=236) (z:=(-1272)) (w:=2745) s4481x0_2 s4481x2_4
private theorem p4481x0_1 : Sum (page 4481) 0 32 205590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4481x1_2 : Sum (page 4481) 32 32 (-165650) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4481x0_2 : Sum (page 4481) 0 64 39940 := join (a:=0) (n:=32) (m:=32) (z:=205590) (w:=(-165650)) p4481x0_1 p4481x1_2
private theorem p4481x2_3 : Sum (page 4481) 64 32 (-211698) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4481x3_4 : Sum (page 4481) 96 32 150104 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4481x4_5 : Sum (page 4481) 128 32 22275 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4481x3_5 : Sum (page 4481) 96 64 172379 := join (a:=96) (n:=32) (m:=32) (z:=150104) (w:=22275) p4481x3_4 p4481x4_5
private theorem p4481x2_5 : Sum (page 4481) 64 96 (-39319) := join (a:=64) (n:=32) (m:=64) (z:=(-211698)) (w:=172379) p4481x2_3 p4481x3_5
private theorem p4481x0_5 : Sum (page 4481) 0 160 621 := join (a:=0) (n:=64) (m:=96) (z:=39940) (w:=(-39319)) p4481x0_2 p4481x2_5
private theorem p4481x5_6 : Sum (page 4481) 160 32 7300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4481x6_7 : Sum (page 4481) 192 32 (-97747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4481x7_8 : Sum (page 4481) 224 32 107912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4481x6_8 : Sum (page 4481) 192 64 10165 := join (a:=192) (n:=32) (m:=32) (z:=(-97747)) (w:=107912) p4481x6_7 p4481x7_8
private theorem p4481x5_8 : Sum (page 4481) 160 96 17465 := join (a:=160) (n:=32) (m:=64) (z:=7300) (w:=10165) p4481x5_6 p4481x6_8
private theorem p4481x8_9 : Sum (page 4481) 256 32 87467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4481x9_10 : Sum (page 4481) 288 32 (-155464) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4481x10_11 : Sum (page 4481) 320 31 (-79901) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4481x9_11 : Sum (page 4481) 288 63 (-235365) := join (a:=288) (n:=32) (m:=31) (z:=(-155464)) (w:=(-79901)) p4481x9_10 p4481x10_11
private theorem p4481x8_11 : Sum (page 4481) 256 95 (-147898) := join (a:=256) (n:=32) (m:=63) (z:=87467) (w:=(-235365)) p4481x8_9 p4481x9_11
private theorem p4481x5_11 : Sum (page 4481) 160 191 (-130433) := join (a:=160) (n:=96) (m:=95) (z:=17465) (w:=(-147898)) p4481x5_8 p4481x8_11
private theorem p4481x0_11 : Sum (page 4481) 0 351 (-129812) := join (a:=0) (n:=160) (m:=191) (z:=621) (w:=(-130433)) p4481x0_5 p4481x5_11
private theorem r4481 : Mixed 4481 4482 := rect_one (certify (K:=620) (blocks:=351) (s:=1473) (t:=(-129812)) (by decide +kernel) s4481x0_4 p4481x0_11 (by decide +kernel))
private theorem g4481 : Mixed 4482 4483 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s4483x0_1 : Sum (candidate 4483) 1 192 (-2945) := checked (by decide +kernel)
private theorem s4483x1_2 : Sum (candidate 4483) 193 192 1513 := checked (by decide +kernel)
private theorem s4483x0_2 : Sum (candidate 4483) 1 384 (-1432) := join (a:=1) (n:=192) (m:=192) (z:=(-2945)) (w:=1513) s4483x0_1 s4483x1_2
private theorem s4483x2_3 : Sum (candidate 4483) 385 192 5029 := checked (by decide +kernel)
private theorem s4483x3_4 : Sum (candidate 4483) 577 44 (-2222) := checked (by decide +kernel)
private theorem s4483x2_4 : Sum (candidate 4483) 385 236 2807 := join (a:=385) (n:=192) (m:=44) (z:=5029) (w:=(-2222)) s4483x2_3 s4483x3_4
private theorem s4483x0_4 : Sum (candidate 4483) 1 620 1375 := join (a:=1) (n:=384) (m:=236) (z:=(-1432)) (w:=2807) s4483x0_2 s4483x2_4
private theorem p4483x0_1 : Sum (page 4483) 0 32 205502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4483x1_2 : Sum (page 4483) 32 32 (-165611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4483x0_2 : Sum (page 4483) 0 64 39891 := join (a:=0) (n:=32) (m:=32) (z:=205502) (w:=(-165611)) p4483x0_1 p4483x1_2
private theorem p4483x2_3 : Sum (page 4483) 64 32 (-211565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4483x3_4 : Sum (page 4483) 96 32 150054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4483x4_5 : Sum (page 4483) 128 32 22287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4483x3_5 : Sum (page 4483) 96 64 172341 := join (a:=96) (n:=32) (m:=32) (z:=150054) (w:=22287) p4483x3_4 p4483x4_5
private theorem p4483x2_5 : Sum (page 4483) 64 96 (-39224) := join (a:=64) (n:=32) (m:=64) (z:=(-211565)) (w:=172341) p4483x2_3 p4483x3_5
private theorem p4483x0_5 : Sum (page 4483) 0 160 667 := join (a:=0) (n:=64) (m:=96) (z:=39891) (w:=(-39224)) p4483x0_2 p4483x2_5
private theorem p4483x5_6 : Sum (page 4483) 160 32 7174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4483x6_7 : Sum (page 4483) 192 32 (-97758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4483x7_8 : Sum (page 4483) 224 32 107870 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4483x6_8 : Sum (page 4483) 192 64 10112 := join (a:=192) (n:=32) (m:=32) (z:=(-97758)) (w:=107870) p4483x6_7 p4483x7_8
private theorem p4483x5_8 : Sum (page 4483) 160 96 17286 := join (a:=160) (n:=32) (m:=64) (z:=7174) (w:=10112) p4483x5_6 p4483x6_8
private theorem p4483x8_9 : Sum (page 4483) 256 32 87536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4483x9_10 : Sum (page 4483) 288 32 (-155400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4483x10_11 : Sum (page 4483) 320 31 (-79803) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4483x9_11 : Sum (page 4483) 288 63 (-235203) := join (a:=288) (n:=32) (m:=31) (z:=(-155400)) (w:=(-79803)) p4483x9_10 p4483x10_11
private theorem p4483x8_11 : Sum (page 4483) 256 95 (-147667) := join (a:=256) (n:=32) (m:=63) (z:=87536) (w:=(-235203)) p4483x8_9 p4483x9_11
private theorem p4483x5_11 : Sum (page 4483) 160 191 (-130381) := join (a:=160) (n:=96) (m:=95) (z:=17286) (w:=(-147667)) p4483x5_8 p4483x8_11
private theorem p4483x0_11 : Sum (page 4483) 0 351 (-129714) := join (a:=0) (n:=160) (m:=191) (z:=667) (w:=(-130381)) p4483x0_5 p4483x5_11
private theorem r4483 : Mixed 4483 4484 := rect_one (certify (K:=620) (blocks:=351) (s:=1375) (t:=(-129714)) (by decide +kernel) s4483x0_4 p4483x0_11 (by decide +kernel))
private theorem g4483 : Mixed 4484 4489 := from_sparse (skip_interval (n:=5) (w:=0x8038080604) (by decide +kernel))
private theorem s4489x0_1 : Sum (candidate 4489) 1 192 (-2638) := checked (by decide +kernel)
private theorem s4489x1_2 : Sum (candidate 4489) 193 192 1301 := checked (by decide +kernel)
private theorem s4489x0_2 : Sum (candidate 4489) 1 384 (-1337) := join (a:=1) (n:=192) (m:=192) (z:=(-2638)) (w:=1301) s4489x0_1 s4489x1_2
private theorem s4489x2_3 : Sum (candidate 4489) 385 192 4775 := checked (by decide +kernel)
private theorem s4489x3_4 : Sum (candidate 4489) 577 45 (-2716) := checked (by decide +kernel)
private theorem s4489x2_4 : Sum (candidate 4489) 385 237 2059 := join (a:=385) (n:=192) (m:=45) (z:=4775) (w:=(-2716)) s4489x2_3 s4489x3_4
private theorem s4489x0_4 : Sum (candidate 4489) 1 621 722 := join (a:=1) (n:=384) (m:=237) (z:=(-1337)) (w:=2059) s4489x0_2 s4489x2_4
private theorem p4489x0_1 : Sum (page 4489) 0 32 205198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4489x1_2 : Sum (page 4489) 32 32 (-165396) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4489x0_2 : Sum (page 4489) 0 64 39802 := join (a:=0) (n:=32) (m:=32) (z:=205198) (w:=(-165396)) p4489x0_1 p4489x1_2
private theorem p4489x2_3 : Sum (page 4489) 64 32 (-211266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4489x3_4 : Sum (page 4489) 96 32 149861 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4489x4_5 : Sum (page 4489) 128 32 22158 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4489x3_5 : Sum (page 4489) 96 64 172019 := join (a:=96) (n:=32) (m:=32) (z:=149861) (w:=22158) p4489x3_4 p4489x4_5
private theorem p4489x2_5 : Sum (page 4489) 64 96 (-39247) := join (a:=64) (n:=32) (m:=64) (z:=(-211266)) (w:=172019) p4489x2_3 p4489x3_5
private theorem p4489x0_5 : Sum (page 4489) 0 160 555 := join (a:=0) (n:=64) (m:=96) (z:=39802) (w:=(-39247)) p4489x0_2 p4489x2_5
private theorem p4489x5_6 : Sum (page 4489) 160 32 7270 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4489x6_7 : Sum (page 4489) 192 32 (-97483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4489x7_8 : Sum (page 4489) 224 32 107715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4489x6_8 : Sum (page 4489) 192 64 10232 := join (a:=192) (n:=32) (m:=32) (z:=(-97483)) (w:=107715) p4489x6_7 p4489x7_8
private theorem p4489x5_8 : Sum (page 4489) 160 96 17502 := join (a:=160) (n:=32) (m:=64) (z:=7270) (w:=10232) p4489x5_6 p4489x6_8
private theorem p4489x8_9 : Sum (page 4489) 256 32 87501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4489x9_10 : Sum (page 4489) 288 32 (-155168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4489x10_11 : Sum (page 4489) 320 30 (-80279) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4489x9_11 : Sum (page 4489) 288 62 (-235447) := join (a:=288) (n:=32) (m:=30) (z:=(-155168)) (w:=(-80279)) p4489x9_10 p4489x10_11
private theorem p4489x8_11 : Sum (page 4489) 256 94 (-147946) := join (a:=256) (n:=32) (m:=62) (z:=87501) (w:=(-235447)) p4489x8_9 p4489x9_11
private theorem p4489x5_11 : Sum (page 4489) 160 190 (-130444) := join (a:=160) (n:=96) (m:=94) (z:=17502) (w:=(-147946)) p4489x5_8 p4489x8_11
private theorem p4489x0_11 : Sum (page 4489) 0 350 (-129889) := join (a:=0) (n:=160) (m:=190) (z:=555) (w:=(-130444)) p4489x0_5 p4489x5_11
private theorem r4489 : Mixed 4489 4490 := rect_one (certify (K:=621) (blocks:=350) (s:=722) (t:=(-129889)) (by decide +kernel) s4489x0_4 p4489x0_11 (by decide +kernel))
private theorem g4489 : Mixed 4490 4493 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s4493x0_1 : Sum (candidate 4493) 1 192 (-2513) := checked (by decide +kernel)
private theorem s4493x1_2 : Sum (candidate 4493) 193 192 1255 := checked (by decide +kernel)
private theorem s4493x0_2 : Sum (candidate 4493) 1 384 (-1258) := join (a:=1) (n:=192) (m:=192) (z:=(-2513)) (w:=1255) s4493x0_1 s4493x1_2
private theorem s4493x2_3 : Sum (candidate 4493) 385 192 4860 := checked (by decide +kernel)
private theorem s4493x3_4 : Sum (candidate 4493) 577 45 (-2703) := checked (by decide +kernel)
private theorem s4493x2_4 : Sum (candidate 4493) 385 237 2157 := join (a:=385) (n:=192) (m:=45) (z:=4860) (w:=(-2703)) s4493x2_3 s4493x3_4
private theorem s4493x0_4 : Sum (candidate 4493) 1 621 899 := join (a:=1) (n:=384) (m:=237) (z:=(-1258)) (w:=2157) s4493x0_2 s4493x2_4
private theorem p4493x0_1 : Sum (page 4493) 0 32 204975 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4493x1_2 : Sum (page 4493) 32 32 (-165200) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4493x0_2 : Sum (page 4493) 0 64 39775 := join (a:=0) (n:=32) (m:=32) (z:=204975) (w:=(-165200)) p4493x0_1 p4493x1_2
private theorem p4493x2_3 : Sum (page 4493) 64 32 (-211123) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4493x3_4 : Sum (page 4493) 96 32 149707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4493x4_5 : Sum (page 4493) 128 32 22243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4493x3_5 : Sum (page 4493) 96 64 171950 := join (a:=96) (n:=32) (m:=32) (z:=149707) (w:=22243) p4493x3_4 p4493x4_5
private theorem p4493x2_5 : Sum (page 4493) 64 96 (-39173) := join (a:=64) (n:=32) (m:=64) (z:=(-211123)) (w:=171950) p4493x2_3 p4493x3_5
private theorem p4493x0_5 : Sum (page 4493) 0 160 602 := join (a:=0) (n:=64) (m:=96) (z:=39775) (w:=(-39173)) p4493x0_2 p4493x2_5
private theorem p4493x5_6 : Sum (page 4493) 160 32 7236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4493x6_7 : Sum (page 4493) 192 32 (-97454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4493x7_8 : Sum (page 4493) 224 32 107595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4493x6_8 : Sum (page 4493) 192 64 10141 := join (a:=192) (n:=32) (m:=32) (z:=(-97454)) (w:=107595) p4493x6_7 p4493x7_8
private theorem p4493x5_8 : Sum (page 4493) 160 96 17377 := join (a:=160) (n:=32) (m:=64) (z:=7236) (w:=10141) p4493x5_6 p4493x6_8
private theorem p4493x8_9 : Sum (page 4493) 256 32 87222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4493x9_10 : Sum (page 4493) 288 32 (-154973) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4493x10_11 : Sum (page 4493) 320 30 (-80294) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4493x9_11 : Sum (page 4493) 288 62 (-235267) := join (a:=288) (n:=32) (m:=30) (z:=(-154973)) (w:=(-80294)) p4493x9_10 p4493x10_11
private theorem p4493x8_11 : Sum (page 4493) 256 94 (-148045) := join (a:=256) (n:=32) (m:=62) (z:=87222) (w:=(-235267)) p4493x8_9 p4493x9_11
private theorem p4493x5_11 : Sum (page 4493) 160 190 (-130668) := join (a:=160) (n:=96) (m:=94) (z:=17377) (w:=(-148045)) p4493x5_8 p4493x8_11
private theorem p4493x0_11 : Sum (page 4493) 0 350 (-130066) := join (a:=0) (n:=160) (m:=190) (z:=602) (w:=(-130668)) p4493x0_5 p4493x5_11
private theorem r4493 : Mixed 4493 4494 := rect_one (certify (K:=621) (blocks:=350) (s:=899) (t:=(-130066)) (by decide +kernel) s4493x0_4 p4493x0_11 (by decide +kernel))
private theorem g4493 : Mixed 4494 4507 := from_sparse (skip_interval (n:=13) (w:=0x2028200602038101602018400a02) (by decide +kernel))
private theorem s4507x0_1 : Sum (candidate 4507) 1 192 (-2579) := checked (by decide +kernel)
private theorem s4507x1_2 : Sum (candidate 4507) 193 192 1200 := checked (by decide +kernel)
private theorem s4507x0_2 : Sum (candidate 4507) 1 384 (-1379) := join (a:=1) (n:=192) (m:=192) (z:=(-2579)) (w:=1200) s4507x0_1 s4507x1_2
private theorem s4507x2_3 : Sum (candidate 4507) 385 192 4957 := checked (by decide +kernel)
private theorem s4507x3_4 : Sum (candidate 4507) 577 43 (-2738) := checked (by decide +kernel)
private theorem s4507x2_4 : Sum (candidate 4507) 385 235 2219 := join (a:=385) (n:=192) (m:=43) (z:=4957) (w:=(-2738)) s4507x2_3 s4507x3_4
private theorem s4507x0_4 : Sum (candidate 4507) 1 619 840 := join (a:=1) (n:=384) (m:=235) (z:=(-1379)) (w:=2219) s4507x0_2 s4507x2_4
private theorem p4507x0_1 : Sum (page 4507) 0 32 204392 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4507x1_2 : Sum (page 4507) 32 32 (-164734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4507x0_2 : Sum (page 4507) 0 64 39658 := join (a:=0) (n:=32) (m:=32) (z:=204392) (w:=(-164734)) p4507x0_1 p4507x1_2
private theorem p4507x2_3 : Sum (page 4507) 64 32 (-210343) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4507x3_4 : Sum (page 4507) 96 32 149196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4507x4_5 : Sum (page 4507) 128 32 22129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4507x3_5 : Sum (page 4507) 96 64 171325 := join (a:=96) (n:=32) (m:=32) (z:=149196) (w:=22129) p4507x3_4 p4507x4_5
private theorem p4507x2_5 : Sum (page 4507) 64 96 (-39018) := join (a:=64) (n:=32) (m:=64) (z:=(-210343)) (w:=171325) p4507x2_3 p4507x3_5
private theorem p4507x0_5 : Sum (page 4507) 0 160 640 := join (a:=0) (n:=64) (m:=96) (z:=39658) (w:=(-39018)) p4507x0_2 p4507x2_5
private theorem p4507x5_6 : Sum (page 4507) 160 32 7187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4507x6_7 : Sum (page 4507) 192 32 (-97143) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4507x7_8 : Sum (page 4507) 224 32 107245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4507x6_8 : Sum (page 4507) 192 64 10102 := join (a:=192) (n:=32) (m:=32) (z:=(-97143)) (w:=107245) p4507x6_7 p4507x7_8
private theorem p4507x5_8 : Sum (page 4507) 160 96 17289 := join (a:=160) (n:=32) (m:=64) (z:=7187) (w:=10102) p4507x5_6 p4507x6_8
private theorem p4507x8_9 : Sum (page 4507) 256 32 87145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4507x9_10 : Sum (page 4507) 288 32 (-154626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4507x10_11 : Sum (page 4507) 320 30 (-80039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4507x9_11 : Sum (page 4507) 288 62 (-234665) := join (a:=288) (n:=32) (m:=30) (z:=(-154626)) (w:=(-80039)) p4507x9_10 p4507x10_11
private theorem p4507x8_11 : Sum (page 4507) 256 94 (-147520) := join (a:=256) (n:=32) (m:=62) (z:=87145) (w:=(-234665)) p4507x8_9 p4507x9_11
private theorem p4507x5_11 : Sum (page 4507) 160 190 (-130231) := join (a:=160) (n:=96) (m:=94) (z:=17289) (w:=(-147520)) p4507x5_8 p4507x8_11
private theorem p4507x0_11 : Sum (page 4507) 0 350 (-129591) := join (a:=0) (n:=160) (m:=190) (z:=640) (w:=(-130231)) p4507x0_5 p4507x5_11
private theorem r4507 : Mixed 4507 4508 := rect_one (certify (K:=619) (blocks:=350) (s:=840) (t:=(-129591)) (by decide +kernel) s4507x0_4 p4507x0_11 (by decide +kernel))
private theorem g4507 : Mixed 4508 4513 := from_sparse (skip_interval (n:=5) (w:=0x20068083604) (by decide +kernel))
private theorem s4513x0_1 : Sum (candidate 4513) 1 192 (-2407) := checked (by decide +kernel)
private theorem s4513x1_2 : Sum (candidate 4513) 193 192 1162 := checked (by decide +kernel)
private theorem s4513x0_2 : Sum (candidate 4513) 1 384 (-1245) := join (a:=1) (n:=192) (m:=192) (z:=(-2407)) (w:=1162) s4513x0_1 s4513x1_2
private theorem s4513x2_3 : Sum (candidate 4513) 385 192 4823 := checked (by decide +kernel)
private theorem s4513x3_4 : Sum (candidate 4513) 577 44 (-3098) := checked (by decide +kernel)
private theorem s4513x2_4 : Sum (candidate 4513) 385 236 1725 := join (a:=385) (n:=192) (m:=44) (z:=4823) (w:=(-3098)) s4513x2_3 s4513x3_4
private theorem s4513x0_4 : Sum (candidate 4513) 1 620 480 := join (a:=1) (n:=384) (m:=236) (z:=(-1245)) (w:=1725) s4513x0_2 s4513x2_4
private theorem p4513x0_1 : Sum (page 4513) 0 32 204115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4513x1_2 : Sum (page 4513) 32 32 (-164468) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4513x0_2 : Sum (page 4513) 0 64 39647 := join (a:=0) (n:=32) (m:=32) (z:=204115) (w:=(-164468)) p4513x0_1 p4513x1_2
private theorem p4513x2_3 : Sum (page 4513) 64 32 (-210172) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4513x3_4 : Sum (page 4513) 96 32 149071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4513x4_5 : Sum (page 4513) 128 32 22099 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4513x3_5 : Sum (page 4513) 96 64 171170 := join (a:=96) (n:=32) (m:=32) (z:=149071) (w:=22099) p4513x3_4 p4513x4_5
private theorem p4513x2_5 : Sum (page 4513) 64 96 (-39002) := join (a:=64) (n:=32) (m:=64) (z:=(-210172)) (w:=171170) p4513x2_3 p4513x3_5
private theorem p4513x0_5 : Sum (page 4513) 0 160 645 := join (a:=0) (n:=64) (m:=96) (z:=39647) (w:=(-39002)) p4513x0_2 p4513x2_5
private theorem p4513x5_6 : Sum (page 4513) 160 32 7136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4513x6_7 : Sum (page 4513) 192 32 (-97112) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4513x7_8 : Sum (page 4513) 224 32 107159 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4513x6_8 : Sum (page 4513) 192 64 10047 := join (a:=192) (n:=32) (m:=32) (z:=(-97112)) (w:=107159) p4513x6_7 p4513x7_8
private theorem p4513x5_8 : Sum (page 4513) 160 96 17183 := join (a:=160) (n:=32) (m:=64) (z:=7136) (w:=10047) p4513x5_6 p4513x6_8
private theorem p4513x8_9 : Sum (page 4513) 256 32 87024 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4513x9_10 : Sum (page 4513) 288 32 (-154381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4513x10_11 : Sum (page 4513) 320 29 (-75570) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4513x9_11 : Sum (page 4513) 288 61 (-229951) := join (a:=288) (n:=32) (m:=29) (z:=(-154381)) (w:=(-75570)) p4513x9_10 p4513x10_11
private theorem p4513x8_11 : Sum (page 4513) 256 93 (-142927) := join (a:=256) (n:=32) (m:=61) (z:=87024) (w:=(-229951)) p4513x8_9 p4513x9_11
private theorem p4513x5_11 : Sum (page 4513) 160 189 (-125744) := join (a:=160) (n:=96) (m:=93) (z:=17183) (w:=(-142927)) p4513x5_8 p4513x8_11
private theorem p4513x0_11 : Sum (page 4513) 0 349 (-125099) := join (a:=0) (n:=160) (m:=189) (z:=645) (w:=(-125744)) p4513x0_5 p4513x5_11
private theorem r4513 : Mixed 4513 4514 := rect_one (certify (K:=620) (blocks:=349) (s:=480) (t:=(-125099)) (by decide +kernel) s4513x0_4 p4513x0_11 (by decide +kernel))
private theorem g4513 : Mixed 4514 4517 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s4517x0_1 : Sum (candidate 4517) 1 192 (-2922) := checked (by decide +kernel)
private theorem s4517x1_2 : Sum (candidate 4517) 193 192 1391 := checked (by decide +kernel)
private theorem s4517x0_2 : Sum (candidate 4517) 1 384 (-1531) := join (a:=1) (n:=192) (m:=192) (z:=(-2922)) (w:=1391) s4517x0_1 s4517x1_2
private theorem s4517x2_3 : Sum (candidate 4517) 385 192 5118 := checked (by decide +kernel)
private theorem s4517x3_4 : Sum (candidate 4517) 577 43 (-3037) := checked (by decide +kernel)
private theorem s4517x2_4 : Sum (candidate 4517) 385 235 2081 := join (a:=385) (n:=192) (m:=43) (z:=5118) (w:=(-3037)) s4517x2_3 s4517x3_4
private theorem s4517x0_4 : Sum (candidate 4517) 1 619 550 := join (a:=1) (n:=384) (m:=235) (z:=(-1531)) (w:=2081) s4517x0_2 s4517x2_4
private theorem p4517x0_1 : Sum (page 4517) 0 32 203922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4517x1_2 : Sum (page 4517) 32 32 (-164285) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4517x0_2 : Sum (page 4517) 0 64 39637 := join (a:=0) (n:=32) (m:=32) (z:=203922) (w:=(-164285)) p4517x0_1 p4517x1_2
private theorem p4517x2_3 : Sum (page 4517) 64 32 (-209959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4517x3_4 : Sum (page 4517) 96 32 148944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4517x4_5 : Sum (page 4517) 128 32 22138 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4517x3_5 : Sum (page 4517) 96 64 171082 := join (a:=96) (n:=32) (m:=32) (z:=148944) (w:=22138) p4517x3_4 p4517x4_5
private theorem p4517x2_5 : Sum (page 4517) 64 96 (-38877) := join (a:=64) (n:=32) (m:=64) (z:=(-209959)) (w:=171082) p4517x2_3 p4517x3_5
private theorem p4517x0_5 : Sum (page 4517) 0 160 760 := join (a:=0) (n:=64) (m:=96) (z:=39637) (w:=(-38877)) p4517x0_2 p4517x2_5
private theorem p4517x5_6 : Sum (page 4517) 160 32 7084 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4517x6_7 : Sum (page 4517) 192 32 (-96999) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4517x7_8 : Sum (page 4517) 224 32 106982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4517x6_8 : Sum (page 4517) 192 64 9983 := join (a:=192) (n:=32) (m:=32) (z:=(-96999)) (w:=106982) p4517x6_7 p4517x7_8
private theorem p4517x5_8 : Sum (page 4517) 160 96 17067 := join (a:=160) (n:=32) (m:=64) (z:=7084) (w:=9983) p4517x5_6 p4517x6_8
private theorem p4517x8_9 : Sum (page 4517) 256 32 86848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4517x9_10 : Sum (page 4517) 288 32 (-154144) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4517x10_11 : Sum (page 4517) 320 29 (-75499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4517x9_11 : Sum (page 4517) 288 61 (-229643) := join (a:=288) (n:=32) (m:=29) (z:=(-154144)) (w:=(-75499)) p4517x9_10 p4517x10_11
private theorem p4517x8_11 : Sum (page 4517) 256 93 (-142795) := join (a:=256) (n:=32) (m:=61) (z:=86848) (w:=(-229643)) p4517x8_9 p4517x9_11
private theorem p4517x5_11 : Sum (page 4517) 160 189 (-125728) := join (a:=160) (n:=96) (m:=93) (z:=17067) (w:=(-142795)) p4517x5_8 p4517x8_11
private theorem p4517x0_11 : Sum (page 4517) 0 349 (-124968) := join (a:=0) (n:=160) (m:=189) (z:=760) (w:=(-125728)) p4517x0_5 p4517x5_11
private theorem r4517 : Mixed 4517 4518 := rect_one (certify (K:=619) (blocks:=349) (s:=550) (t:=(-124968)) (by decide +kernel) s4517x0_4 p4517x0_11 (by decide +kernel))
private theorem g4517 : Mixed 4518 4519 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s4519x0_1 : Sum (candidate 4519) 1 192 (-2714) := checked (by decide +kernel)
private theorem s4519x1_2 : Sum (candidate 4519) 193 192 1309 := checked (by decide +kernel)
private theorem s4519x0_2 : Sum (candidate 4519) 1 384 (-1405) := join (a:=1) (n:=192) (m:=192) (z:=(-2714)) (w:=1309) s4519x0_1 s4519x1_2
private theorem s4519x2_3 : Sum (candidate 4519) 385 192 4903 := checked (by decide +kernel)
private theorem s4519x3_4 : Sum (candidate 4519) 577 43 (-3149) := checked (by decide +kernel)
private theorem s4519x2_4 : Sum (candidate 4519) 385 235 1754 := join (a:=385) (n:=192) (m:=43) (z:=4903) (w:=(-3149)) s4519x2_3 s4519x3_4
private theorem s4519x0_4 : Sum (candidate 4519) 1 619 349 := join (a:=1) (n:=384) (m:=235) (z:=(-1405)) (w:=1754) s4519x0_2 s4519x2_4
private theorem p4519x0_1 : Sum (page 4519) 0 32 203770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4519x1_2 : Sum (page 4519) 32 32 (-164286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4519x0_2 : Sum (page 4519) 0 64 39484 := join (a:=0) (n:=32) (m:=32) (z:=203770) (w:=(-164286)) p4519x0_1 p4519x1_2
private theorem p4519x2_3 : Sum (page 4519) 64 32 (-209857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4519x3_4 : Sum (page 4519) 96 32 148974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4519x4_5 : Sum (page 4519) 128 32 22135 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4519x3_5 : Sum (page 4519) 96 64 171109 := join (a:=96) (n:=32) (m:=32) (z:=148974) (w:=22135) p4519x3_4 p4519x4_5
private theorem p4519x2_5 : Sum (page 4519) 64 96 (-38748) := join (a:=64) (n:=32) (m:=64) (z:=(-209857)) (w:=171109) p4519x2_3 p4519x3_5
private theorem p4519x0_5 : Sum (page 4519) 0 160 736 := join (a:=0) (n:=64) (m:=96) (z:=39484) (w:=(-38748)) p4519x0_2 p4519x2_5
private theorem p4519x5_6 : Sum (page 4519) 160 32 7236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4519x6_7 : Sum (page 4519) 192 32 (-96908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4519x7_8 : Sum (page 4519) 224 32 106961 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4519x6_8 : Sum (page 4519) 192 64 10053 := join (a:=192) (n:=32) (m:=32) (z:=(-96908)) (w:=106961) p4519x6_7 p4519x7_8
private theorem p4519x5_8 : Sum (page 4519) 160 96 17289 := join (a:=160) (n:=32) (m:=64) (z:=7236) (w:=10053) p4519x5_6 p4519x6_8
private theorem p4519x8_9 : Sum (page 4519) 256 32 86828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4519x9_10 : Sum (page 4519) 288 32 (-154151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4519x10_11 : Sum (page 4519) 320 29 (-75469) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4519x9_11 : Sum (page 4519) 288 61 (-229620) := join (a:=288) (n:=32) (m:=29) (z:=(-154151)) (w:=(-75469)) p4519x9_10 p4519x10_11
private theorem p4519x8_11 : Sum (page 4519) 256 93 (-142792) := join (a:=256) (n:=32) (m:=61) (z:=86828) (w:=(-229620)) p4519x8_9 p4519x9_11
private theorem p4519x5_11 : Sum (page 4519) 160 189 (-125503) := join (a:=160) (n:=96) (m:=93) (z:=17289) (w:=(-142792)) p4519x5_8 p4519x8_11
private theorem p4519x0_11 : Sum (page 4519) 0 349 (-124767) := join (a:=0) (n:=160) (m:=189) (z:=736) (w:=(-125503)) p4519x0_5 p4519x5_11
private theorem r4519 : Mixed 4519 4520 := rect_one (certify (K:=619) (blocks:=349) (s:=349) (t:=(-124767)) (by decide +kernel) s4519x0_4 p4519x0_11 (by decide +kernel))
private theorem g4519 : Mixed 4520 4523 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s4523x0_1 : Sum (candidate 4523) 1 192 (-2643) := checked (by decide +kernel)
private theorem s4523x1_2 : Sum (candidate 4523) 193 192 1044 := checked (by decide +kernel)
private theorem s4523x0_2 : Sum (candidate 4523) 1 384 (-1599) := join (a:=1) (n:=192) (m:=192) (z:=(-2643)) (w:=1044) s4523x0_1 s4523x1_2
private theorem s4523x2_3 : Sum (candidate 4523) 385 192 5077 := checked (by decide +kernel)
private theorem s4523x3_4 : Sum (candidate 4523) 577 42 (-2968) := checked (by decide +kernel)
private theorem s4523x2_4 : Sum (candidate 4523) 385 234 2109 := join (a:=385) (n:=192) (m:=42) (z:=5077) (w:=(-2968)) s4523x2_3 s4523x3_4
private theorem s4523x0_4 : Sum (candidate 4523) 1 618 510 := join (a:=1) (n:=384) (m:=234) (z:=(-1599)) (w:=2109) s4523x0_2 s4523x2_4
private theorem p4523x0_1 : Sum (page 4523) 0 32 203634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4523x1_2 : Sum (page 4523) 32 32 (-164136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4523x0_2 : Sum (page 4523) 0 64 39498 := join (a:=0) (n:=32) (m:=32) (z:=203634) (w:=(-164136)) p4523x0_1 p4523x1_2
private theorem p4523x2_3 : Sum (page 4523) 64 32 (-209691) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4523x3_4 : Sum (page 4523) 96 32 148664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4523x4_5 : Sum (page 4523) 128 32 22088 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4523x3_5 : Sum (page 4523) 96 64 170752 := join (a:=96) (n:=32) (m:=32) (z:=148664) (w:=22088) p4523x3_4 p4523x4_5
private theorem p4523x2_5 : Sum (page 4523) 64 96 (-38939) := join (a:=64) (n:=32) (m:=64) (z:=(-209691)) (w:=170752) p4523x2_3 p4523x3_5
private theorem p4523x0_5 : Sum (page 4523) 0 160 559 := join (a:=0) (n:=64) (m:=96) (z:=39498) (w:=(-38939)) p4523x0_2 p4523x2_5
private theorem p4523x5_6 : Sum (page 4523) 160 32 7127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4523x6_7 : Sum (page 4523) 192 32 (-96838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4523x7_8 : Sum (page 4523) 224 32 106932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4523x6_8 : Sum (page 4523) 192 64 10094 := join (a:=192) (n:=32) (m:=32) (z:=(-96838)) (w:=106932) p4523x6_7 p4523x7_8
private theorem p4523x5_8 : Sum (page 4523) 160 96 17221 := join (a:=160) (n:=32) (m:=64) (z:=7127) (w:=10094) p4523x5_6 p4523x6_8
private theorem p4523x8_9 : Sum (page 4523) 256 32 86780 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4523x9_10 : Sum (page 4523) 288 32 (-153907) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4523x10_11 : Sum (page 4523) 320 29 (-75380) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4523x9_11 : Sum (page 4523) 288 61 (-229287) := join (a:=288) (n:=32) (m:=29) (z:=(-153907)) (w:=(-75380)) p4523x9_10 p4523x10_11
private theorem p4523x8_11 : Sum (page 4523) 256 93 (-142507) := join (a:=256) (n:=32) (m:=61) (z:=86780) (w:=(-229287)) p4523x8_9 p4523x9_11
private theorem p4523x5_11 : Sum (page 4523) 160 189 (-125286) := join (a:=160) (n:=96) (m:=93) (z:=17221) (w:=(-142507)) p4523x5_8 p4523x8_11
private theorem p4523x0_11 : Sum (page 4523) 0 349 (-124727) := join (a:=0) (n:=160) (m:=189) (z:=559) (w:=(-125286)) p4523x0_5 p4523x5_11
private theorem r4523 : Mixed 4523 4524 := rect_one (certify (K:=618) (blocks:=349) (s:=510) (t:=(-124727)) (by decide +kernel) s4523x0_4 p4523x0_11 (by decide +kernel))
private theorem g4523 : Mixed 4524 4547 := from_sparse (skip_interval (n:=23) (w:=0x81240038082604018081a080280806040b8080e10048083204) (by decide +kernel))
private theorem s4547x0_1 : Sum (candidate 4547) 1 192 (-2247) := checked (by decide +kernel)
private theorem s4547x1_2 : Sum (candidate 4547) 193 192 903 := checked (by decide +kernel)
private theorem s4547x0_2 : Sum (candidate 4547) 1 384 (-1344) := join (a:=1) (n:=192) (m:=192) (z:=(-2247)) (w:=903) s4547x0_1 s4547x1_2
private theorem s4547x2_3 : Sum (candidate 4547) 385 192 5110 := checked (by decide +kernel)
private theorem s4547x3_4 : Sum (candidate 4547) 577 41 (-3530) := checked (by decide +kernel)
private theorem s4547x2_4 : Sum (candidate 4547) 385 233 1580 := join (a:=385) (n:=192) (m:=41) (z:=5110) (w:=(-3530)) s4547x2_3 s4547x3_4
private theorem s4547x0_4 : Sum (candidate 4547) 1 617 236 := join (a:=1) (n:=384) (m:=233) (z:=(-1344)) (w:=1580) s4547x0_2 s4547x2_4
private theorem p4547x0_1 : Sum (page 4547) 0 32 202613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4547x1_2 : Sum (page 4547) 32 32 (-163277) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4547x0_2 : Sum (page 4547) 0 64 39336 := join (a:=0) (n:=32) (m:=32) (z:=202613) (w:=(-163277)) p4547x0_1 p4547x1_2
private theorem p4547x2_3 : Sum (page 4547) 64 32 (-208577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4547x3_4 : Sum (page 4547) 96 32 147916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4547x4_5 : Sum (page 4547) 128 32 21907 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4547x3_5 : Sum (page 4547) 96 64 169823 := join (a:=96) (n:=32) (m:=32) (z:=147916) (w:=21907) p4547x3_4 p4547x4_5
private theorem p4547x2_5 : Sum (page 4547) 64 96 (-38754) := join (a:=64) (n:=32) (m:=64) (z:=(-208577)) (w:=169823) p4547x2_3 p4547x3_5
private theorem p4547x0_5 : Sum (page 4547) 0 160 582 := join (a:=0) (n:=64) (m:=96) (z:=39336) (w:=(-38754)) p4547x0_2 p4547x2_5
private theorem p4547x5_6 : Sum (page 4547) 160 32 7098 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4547x6_7 : Sum (page 4547) 192 32 (-96352) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4547x7_8 : Sum (page 4547) 224 32 106294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4547x6_8 : Sum (page 4547) 192 64 9942 := join (a:=192) (n:=32) (m:=32) (z:=(-96352)) (w:=106294) p4547x6_7 p4547x7_8
private theorem p4547x5_8 : Sum (page 4547) 160 96 17040 := join (a:=160) (n:=32) (m:=64) (z:=7098) (w:=9942) p4547x5_6 p4547x6_8
private theorem p4547x8_9 : Sum (page 4547) 256 32 86322 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4547x9_10 : Sum (page 4547) 288 32 (-153221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4547x10_11 : Sum (page 4547) 320 28 (-101506) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4547x9_11 : Sum (page 4547) 288 60 (-254727) := join (a:=288) (n:=32) (m:=28) (z:=(-153221)) (w:=(-101506)) p4547x9_10 p4547x10_11
private theorem p4547x8_11 : Sum (page 4547) 256 92 (-168405) := join (a:=256) (n:=32) (m:=60) (z:=86322) (w:=(-254727)) p4547x8_9 p4547x9_11
private theorem p4547x5_11 : Sum (page 4547) 160 188 (-151365) := join (a:=160) (n:=96) (m:=92) (z:=17040) (w:=(-168405)) p4547x5_8 p4547x8_11
private theorem p4547x0_11 : Sum (page 4547) 0 348 (-150783) := join (a:=0) (n:=160) (m:=188) (z:=582) (w:=(-151365)) p4547x0_5 p4547x5_11
private theorem r4547 : Mixed 4547 4548 := rect_one (certify (K:=617) (blocks:=348) (s:=236) (t:=(-150783)) (by decide +kernel) s4547x0_4 p4547x0_11 (by decide +kernel))
private theorem g4547 : Mixed 4548 4549 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s4549x0_1 : Sum (candidate 4549) 1 192 (-2487) := checked (by decide +kernel)
private theorem s4549x1_2 : Sum (candidate 4549) 193 192 993 := checked (by decide +kernel)
private theorem s4549x0_2 : Sum (candidate 4549) 1 384 (-1494) := join (a:=1) (n:=192) (m:=192) (z:=(-2487)) (w:=993) s4549x0_1 s4549x1_2
private theorem s4549x2_3 : Sum (candidate 4549) 385 192 5115 := checked (by decide +kernel)
private theorem s4549x3_4 : Sum (candidate 4549) 577 40 (-3384) := checked (by decide +kernel)
private theorem s4549x2_4 : Sum (candidate 4549) 385 232 1731 := join (a:=385) (n:=192) (m:=40) (z:=5115) (w:=(-3384)) s4549x2_3 s4549x3_4
private theorem s4549x0_4 : Sum (candidate 4549) 1 616 237 := join (a:=1) (n:=384) (m:=232) (z:=(-1494)) (w:=1731) s4549x0_2 s4549x2_4
private theorem p4549x0_1 : Sum (page 4549) 0 32 202506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4549x1_2 : Sum (page 4549) 32 32 (-163208) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4549x0_2 : Sum (page 4549) 0 64 39298 := join (a:=0) (n:=32) (m:=32) (z:=202506) (w:=(-163208)) p4549x0_1 p4549x1_2
private theorem p4549x2_3 : Sum (page 4549) 64 32 (-208503) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4549x3_4 : Sum (page 4549) 96 32 147894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4549x4_5 : Sum (page 4549) 128 32 21912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4549x3_5 : Sum (page 4549) 96 64 169806 := join (a:=96) (n:=32) (m:=32) (z:=147894) (w:=21912) p4549x3_4 p4549x4_5
private theorem p4549x2_5 : Sum (page 4549) 64 96 (-38697) := join (a:=64) (n:=32) (m:=64) (z:=(-208503)) (w:=169806) p4549x2_3 p4549x3_5
private theorem p4549x0_5 : Sum (page 4549) 0 160 601 := join (a:=0) (n:=64) (m:=96) (z:=39298) (w:=(-38697)) p4549x0_2 p4549x2_5
private theorem p4549x5_6 : Sum (page 4549) 160 32 7160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4549x6_7 : Sum (page 4549) 192 32 (-96318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4549x7_8 : Sum (page 4549) 224 32 106313 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4549x6_8 : Sum (page 4549) 192 64 9995 := join (a:=192) (n:=32) (m:=32) (z:=(-96318)) (w:=106313) p4549x6_7 p4549x7_8
private theorem p4549x5_8 : Sum (page 4549) 160 96 17155 := join (a:=160) (n:=32) (m:=64) (z:=7160) (w:=9995) p4549x5_6 p4549x6_8
private theorem p4549x8_9 : Sum (page 4549) 256 32 86281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4549x9_10 : Sum (page 4549) 288 32 (-153054) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4549x10_11 : Sum (page 4549) 320 28 (-101523) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4549x9_11 : Sum (page 4549) 288 60 (-254577) := join (a:=288) (n:=32) (m:=28) (z:=(-153054)) (w:=(-101523)) p4549x9_10 p4549x10_11
private theorem p4549x8_11 : Sum (page 4549) 256 92 (-168296) := join (a:=256) (n:=32) (m:=60) (z:=86281) (w:=(-254577)) p4549x8_9 p4549x9_11
private theorem p4549x5_11 : Sum (page 4549) 160 188 (-151141) := join (a:=160) (n:=96) (m:=92) (z:=17155) (w:=(-168296)) p4549x5_8 p4549x8_11
private theorem p4549x0_11 : Sum (page 4549) 0 348 (-150540) := join (a:=0) (n:=160) (m:=188) (z:=601) (w:=(-151141)) p4549x0_5 p4549x5_11
private theorem r4549 : Mixed 4549 4550 := rect_one (certify (K:=616) (blocks:=348) (s:=237) (t:=(-150540)) (by decide +kernel) s4549x0_4 p4549x0_11 (by decide +kernel))
private theorem g4549 : Mixed 4550 4561 := from_sparse (skip_interval (n:=11) (w:=0x405e02018100a020e8200602) (by decide +kernel))
private theorem s4561x0_1 : Sum (candidate 4561) 1 192 (-2419) := checked (by decide +kernel)
private theorem s4561x1_2 : Sum (candidate 4561) 193 192 910 := checked (by decide +kernel)
private theorem s4561x0_2 : Sum (candidate 4561) 1 384 (-1509) := join (a:=1) (n:=192) (m:=192) (z:=(-2419)) (w:=910) s4561x0_1 s4561x1_2
private theorem s4561x2_3 : Sum (candidate 4561) 385 192 5120 := checked (by decide +kernel)
private theorem s4561x3_4 : Sum (candidate 4561) 577 39 (-3485) := checked (by decide +kernel)
private theorem s4561x2_4 : Sum (candidate 4561) 385 231 1635 := join (a:=385) (n:=192) (m:=39) (z:=5120) (w:=(-3485)) s4561x2_3 s4561x3_4
private theorem s4561x0_4 : Sum (candidate 4561) 1 615 126 := join (a:=1) (n:=384) (m:=231) (z:=(-1509)) (w:=1635) s4561x0_2 s4561x2_4
private theorem p4561x0_1 : Sum (page 4561) 0 32 201957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4561x1_2 : Sum (page 4561) 32 32 (-162775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4561x0_2 : Sum (page 4561) 0 64 39182 := join (a:=0) (n:=32) (m:=32) (z:=201957) (w:=(-162775)) p4561x0_1 p4561x1_2
private theorem p4561x2_3 : Sum (page 4561) 64 32 (-207870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4561x3_4 : Sum (page 4561) 96 32 147532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4561x4_5 : Sum (page 4561) 128 32 21896 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4561x3_5 : Sum (page 4561) 96 64 169428 := join (a:=96) (n:=32) (m:=32) (z:=147532) (w:=21896) p4561x3_4 p4561x4_5
private theorem p4561x2_5 : Sum (page 4561) 64 96 (-38442) := join (a:=64) (n:=32) (m:=64) (z:=(-207870)) (w:=169428) p4561x2_3 p4561x3_5
private theorem p4561x0_5 : Sum (page 4561) 0 160 740 := join (a:=0) (n:=64) (m:=96) (z:=39182) (w:=(-38442)) p4561x0_2 p4561x2_5
private theorem p4561x5_6 : Sum (page 4561) 160 32 7064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4561x6_7 : Sum (page 4561) 192 32 (-95989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4561x7_8 : Sum (page 4561) 224 32 105966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4561x6_8 : Sum (page 4561) 192 64 9977 := join (a:=192) (n:=32) (m:=32) (z:=(-95989)) (w:=105966) p4561x6_7 p4561x7_8
private theorem p4561x5_8 : Sum (page 4561) 160 96 17041 := join (a:=160) (n:=32) (m:=64) (z:=7064) (w:=9977) p4561x5_6 p4561x6_8
private theorem p4561x8_9 : Sum (page 4561) 256 32 85981 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4561x9_10 : Sum (page 4561) 288 32 (-152721) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4561x10_11 : Sum (page 4561) 320 28 (-101226) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4561x9_11 : Sum (page 4561) 288 60 (-253947) := join (a:=288) (n:=32) (m:=28) (z:=(-152721)) (w:=(-101226)) p4561x9_10 p4561x10_11
private theorem p4561x8_11 : Sum (page 4561) 256 92 (-167966) := join (a:=256) (n:=32) (m:=60) (z:=85981) (w:=(-253947)) p4561x8_9 p4561x9_11
private theorem p4561x5_11 : Sum (page 4561) 160 188 (-150925) := join (a:=160) (n:=96) (m:=92) (z:=17041) (w:=(-167966)) p4561x5_8 p4561x8_11
private theorem p4561x0_11 : Sum (page 4561) 0 348 (-150185) := join (a:=0) (n:=160) (m:=188) (z:=740) (w:=(-150925)) p4561x0_5 p4561x5_11
private theorem r4561 : Mixed 4561 4562 := rect_one (certify (K:=615) (blocks:=348) (s:=126) (t:=(-150185)) (by decide +kernel) s4561x0_4 p4561x0_11 (by decide +kernel))
private theorem g4561 : Mixed 4562 4567 := from_sparse (skip_interval (n:=5) (w:=0x2028103602) (by decide +kernel))
private theorem s4567x0_1 : Sum (candidate 4567) 1 192 (-2688) := checked (by decide +kernel)
private theorem s4567x1_2 : Sum (candidate 4567) 193 192 1138 := checked (by decide +kernel)
private theorem s4567x0_2 : Sum (candidate 4567) 1 384 (-1550) := join (a:=1) (n:=192) (m:=192) (z:=(-2688)) (w:=1138) s4567x0_1 s4567x1_2
private theorem s4567x2_3 : Sum (candidate 4567) 385 192 5138 := checked (by decide +kernel)
private theorem s4567x3_4 : Sum (candidate 4567) 577 40 (-3947) := checked (by decide +kernel)
private theorem s4567x2_4 : Sum (candidate 4567) 385 232 1191 := join (a:=385) (n:=192) (m:=40) (z:=5138) (w:=(-3947)) s4567x2_3 s4567x3_4
private theorem s4567x0_4 : Sum (candidate 4567) 1 616 (-359) := join (a:=1) (n:=384) (m:=232) (z:=(-1550)) (w:=1191) s4567x0_2 s4567x2_4
private theorem p4567x0_1 : Sum (page 4567) 0 32 201700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4567x1_2 : Sum (page 4567) 32 32 (-162584) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4567x0_2 : Sum (page 4567) 0 64 39116 := join (a:=0) (n:=32) (m:=32) (z:=201700) (w:=(-162584)) p4567x0_1 p4567x1_2
private theorem p4567x2_3 : Sum (page 4567) 64 32 (-207605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4567x3_4 : Sum (page 4567) 96 32 147262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4567x4_5 : Sum (page 4567) 128 32 21922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4567x3_5 : Sum (page 4567) 96 64 169184 := join (a:=96) (n:=32) (m:=32) (z:=147262) (w:=21922) p4567x3_4 p4567x4_5
private theorem p4567x2_5 : Sum (page 4567) 64 96 (-38421) := join (a:=64) (n:=32) (m:=64) (z:=(-207605)) (w:=169184) p4567x2_3 p4567x3_5
private theorem p4567x0_5 : Sum (page 4567) 0 160 695 := join (a:=0) (n:=64) (m:=96) (z:=39116) (w:=(-38421)) p4567x0_2 p4567x2_5
private theorem p4567x5_6 : Sum (page 4567) 160 32 7097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4567x6_7 : Sum (page 4567) 192 32 (-95954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4567x7_8 : Sum (page 4567) 224 32 105854 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4567x6_8 : Sum (page 4567) 192 64 9900 := join (a:=192) (n:=32) (m:=32) (z:=(-95954)) (w:=105854) p4567x6_7 p4567x7_8
private theorem p4567x5_8 : Sum (page 4567) 160 96 16997 := join (a:=160) (n:=32) (m:=64) (z:=7097) (w:=9900) p4567x5_6 p4567x6_8
private theorem p4567x8_9 : Sum (page 4567) 256 32 85880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4567x9_10 : Sum (page 4567) 288 32 (-152520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4567x10_11 : Sum (page 4567) 320 27 (-105924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4567x9_11 : Sum (page 4567) 288 59 (-258444) := join (a:=288) (n:=32) (m:=27) (z:=(-152520)) (w:=(-105924)) p4567x9_10 p4567x10_11
private theorem p4567x8_11 : Sum (page 4567) 256 91 (-172564) := join (a:=256) (n:=32) (m:=59) (z:=85880) (w:=(-258444)) p4567x8_9 p4567x9_11
private theorem p4567x5_11 : Sum (page 4567) 160 187 (-155567) := join (a:=160) (n:=96) (m:=91) (z:=16997) (w:=(-172564)) p4567x5_8 p4567x8_11
private theorem p4567x0_11 : Sum (page 4567) 0 347 (-154872) := join (a:=0) (n:=160) (m:=187) (z:=695) (w:=(-155567)) p4567x0_5 p4567x5_11
private theorem r4567 : Mixed 4567 4568 := rect_one (certify (K:=616) (blocks:=347) (s:=(-359)) (t:=(-154872)) (by decide +kernel) s4567x0_4 p4567x0_11 (by decide +kernel))
private theorem g4567 : Mixed 4568 4583 := from_sparse (skip_interval (n:=15) (w:=0x81204098082e20018082204038080608) (by decide +kernel))
private theorem s4583x0_1 : Sum (candidate 4583) 1 192 (-2696) := checked (by decide +kernel)
private theorem s4583x1_2 : Sum (candidate 4583) 193 192 1206 := checked (by decide +kernel)
private theorem s4583x0_2 : Sum (candidate 4583) 1 384 (-1490) := join (a:=1) (n:=192) (m:=192) (z:=(-2696)) (w:=1206) s4583x0_1 s4583x1_2
private theorem s4583x2_3 : Sum (candidate 4583) 385 192 5237 := checked (by decide +kernel)
private theorem s4583x3_4 : Sum (candidate 4583) 577 38 (-4045) := checked (by decide +kernel)
private theorem s4583x2_4 : Sum (candidate 4583) 385 230 1192 := join (a:=385) (n:=192) (m:=38) (z:=5237) (w:=(-4045)) s4583x2_3 s4583x3_4
private theorem s4583x0_4 : Sum (candidate 4583) 1 614 (-298) := join (a:=1) (n:=384) (m:=230) (z:=(-1490)) (w:=1192) s4583x0_2 s4583x2_4
private theorem p4583x0_1 : Sum (page 4583) 0 32 200986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4583x1_2 : Sum (page 4583) 32 32 (-161904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4583x0_2 : Sum (page 4583) 0 64 39082 := join (a:=0) (n:=32) (m:=32) (z:=200986) (w:=(-161904)) p4583x0_1 p4583x1_2
private theorem p4583x2_3 : Sum (page 4583) 64 32 (-206972) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4583x3_4 : Sum (page 4583) 96 32 146787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4583x4_5 : Sum (page 4583) 128 32 21826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4583x3_5 : Sum (page 4583) 96 64 168613 := join (a:=96) (n:=32) (m:=32) (z:=146787) (w:=21826) p4583x3_4 p4583x4_5
private theorem p4583x2_5 : Sum (page 4583) 64 96 (-38359) := join (a:=64) (n:=32) (m:=64) (z:=(-206972)) (w:=168613) p4583x2_3 p4583x3_5
private theorem p4583x0_5 : Sum (page 4583) 0 160 723 := join (a:=0) (n:=64) (m:=96) (z:=39082) (w:=(-38359)) p4583x0_2 p4583x2_5
private theorem p4583x5_6 : Sum (page 4583) 160 32 6972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4583x6_7 : Sum (page 4583) 192 32 (-95560) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4583x7_8 : Sum (page 4583) 224 32 105480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4583x6_8 : Sum (page 4583) 192 64 9920 := join (a:=192) (n:=32) (m:=32) (z:=(-95560)) (w:=105480) p4583x6_7 p4583x7_8
private theorem p4583x5_8 : Sum (page 4583) 160 96 16892 := join (a:=160) (n:=32) (m:=64) (z:=6972) (w:=9920) p4583x5_6 p4583x6_8
private theorem p4583x8_9 : Sum (page 4583) 256 32 85620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4583x9_10 : Sum (page 4583) 288 32 (-152010) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4583x10_11 : Sum (page 4583) 320 27 (-105654) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4583x9_11 : Sum (page 4583) 288 59 (-257664) := join (a:=288) (n:=32) (m:=27) (z:=(-152010)) (w:=(-105654)) p4583x9_10 p4583x10_11
private theorem p4583x8_11 : Sum (page 4583) 256 91 (-172044) := join (a:=256) (n:=32) (m:=59) (z:=85620) (w:=(-257664)) p4583x8_9 p4583x9_11
private theorem p4583x5_11 : Sum (page 4583) 160 187 (-155152) := join (a:=160) (n:=96) (m:=91) (z:=16892) (w:=(-172044)) p4583x5_8 p4583x8_11
private theorem p4583x0_11 : Sum (page 4583) 0 347 (-154429) := join (a:=0) (n:=160) (m:=187) (z:=723) (w:=(-155152)) p4583x0_5 p4583x5_11
private theorem r4583 : Mixed 4583 4584 := rect_one (certify (K:=614) (blocks:=347) (s:=(-298)) (t:=(-154429)) (by decide +kernel) s4583x0_4 p4583x0_11 (by decide +kernel))
private theorem g4583 : Mixed 4584 4591 := from_sparse (skip_interval (n:=7) (w:=0x81a04018080a08) (by decide +kernel))
private theorem s4591x0_1 : Sum (candidate 4591) 1 192 (-2493) := checked (by decide +kernel)
private theorem s4591x1_2 : Sum (candidate 4591) 193 192 1085 := checked (by decide +kernel)
private theorem s4591x0_2 : Sum (candidate 4591) 1 384 (-1408) := join (a:=1) (n:=192) (m:=192) (z:=(-2493)) (w:=1085) s4591x0_1 s4591x1_2
private theorem s4591x2_3 : Sum (candidate 4591) 385 192 5190 := checked (by decide +kernel)
private theorem s4591x3_4 : Sum (candidate 4591) 577 38 (-4276) := checked (by decide +kernel)
private theorem s4591x2_4 : Sum (candidate 4591) 385 230 914 := join (a:=385) (n:=192) (m:=38) (z:=5190) (w:=(-4276)) s4591x2_3 s4591x3_4
private theorem s4591x0_4 : Sum (candidate 4591) 1 614 (-494) := join (a:=1) (n:=384) (m:=230) (z:=(-1408)) (w:=914) s4591x0_2 s4591x2_4
private theorem p4591x0_1 : Sum (page 4591) 0 32 200634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4591x1_2 : Sum (page 4591) 32 32 (-161694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4591x0_2 : Sum (page 4591) 0 64 38940 := join (a:=0) (n:=32) (m:=32) (z:=200634) (w:=(-161694)) p4591x0_1 p4591x1_2
private theorem p4591x2_3 : Sum (page 4591) 64 32 (-206624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4591x3_4 : Sum (page 4591) 96 32 146565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4591x4_5 : Sum (page 4591) 128 32 21727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4591x3_5 : Sum (page 4591) 96 64 168292 := join (a:=96) (n:=32) (m:=32) (z:=146565) (w:=21727) p4591x3_4 p4591x4_5
private theorem p4591x2_5 : Sum (page 4591) 64 96 (-38332) := join (a:=64) (n:=32) (m:=64) (z:=(-206624)) (w:=168292) p4591x2_3 p4591x3_5
private theorem p4591x0_5 : Sum (page 4591) 0 160 608 := join (a:=0) (n:=64) (m:=96) (z:=38940) (w:=(-38332)) p4591x0_2 p4591x2_5
private theorem p4591x5_6 : Sum (page 4591) 160 32 6972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4591x6_7 : Sum (page 4591) 192 32 (-95434) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4591x7_8 : Sum (page 4591) 224 32 105268 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4591x6_8 : Sum (page 4591) 192 64 9834 := join (a:=192) (n:=32) (m:=32) (z:=(-95434)) (w:=105268) p4591x6_7 p4591x7_8
private theorem p4591x5_8 : Sum (page 4591) 160 96 16806 := join (a:=160) (n:=32) (m:=64) (z:=6972) (w:=9834) p4591x5_6 p4591x6_8
private theorem p4591x8_9 : Sum (page 4591) 256 32 85405 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4591x9_10 : Sum (page 4591) 288 32 (-151635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4591x10_11 : Sum (page 4591) 320 26 (-79015) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4591x9_11 : Sum (page 4591) 288 58 (-230650) := join (a:=288) (n:=32) (m:=26) (z:=(-151635)) (w:=(-79015)) p4591x9_10 p4591x10_11
private theorem p4591x8_11 : Sum (page 4591) 256 90 (-145245) := join (a:=256) (n:=32) (m:=58) (z:=85405) (w:=(-230650)) p4591x8_9 p4591x9_11
private theorem p4591x5_11 : Sum (page 4591) 160 186 (-128439) := join (a:=160) (n:=96) (m:=90) (z:=16806) (w:=(-145245)) p4591x5_8 p4591x8_11
private theorem p4591x0_11 : Sum (page 4591) 0 346 (-127831) := join (a:=0) (n:=160) (m:=186) (z:=608) (w:=(-128439)) p4591x0_5 p4591x5_11
private theorem r4591 : Mixed 4591 4592 := rect_one (certify (K:=614) (blocks:=346) (s:=(-494)) (t:=(-127831)) (by decide +kernel) s4591x0_4 p4591x0_11 (by decide +kernel))
private theorem g4591 : Mixed 4592 4597 := from_sparse (skip_interval (n:=5) (w:=0x4028080610) (by decide +kernel))
private theorem s4597x0_1 : Sum (candidate 4597) 1 192 (-2476) := checked (by decide +kernel)
private theorem s4597x1_2 : Sum (candidate 4597) 193 192 1196 := checked (by decide +kernel)
private theorem s4597x0_2 : Sum (candidate 4597) 1 384 (-1280) := join (a:=1) (n:=192) (m:=192) (z:=(-2476)) (w:=1196) s4597x0_1 s4597x1_2
private theorem s4597x2_3 : Sum (candidate 4597) 385 192 4997 := checked (by decide +kernel)
private theorem s4597x3_4 : Sum (candidate 4597) 577 37 (-4243) := checked (by decide +kernel)
private theorem s4597x2_4 : Sum (candidate 4597) 385 229 754 := join (a:=385) (n:=192) (m:=37) (z:=4997) (w:=(-4243)) s4597x2_3 s4597x3_4
private theorem s4597x0_4 : Sum (candidate 4597) 1 613 (-526) := join (a:=1) (n:=384) (m:=229) (z:=(-1280)) (w:=754) s4597x0_2 s4597x2_4
private theorem p4597x0_1 : Sum (page 4597) 0 32 200397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4597x1_2 : Sum (page 4597) 32 32 (-161507) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4597x0_2 : Sum (page 4597) 0 64 38890 := join (a:=0) (n:=32) (m:=32) (z:=200397) (w:=(-161507)) p4597x0_1 p4597x1_2
private theorem p4597x2_3 : Sum (page 4597) 64 32 (-206291) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4597x3_4 : Sum (page 4597) 96 32 146265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4597x4_5 : Sum (page 4597) 128 32 21695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4597x3_5 : Sum (page 4597) 96 64 167960 := join (a:=96) (n:=32) (m:=32) (z:=146265) (w:=21695) p4597x3_4 p4597x4_5
private theorem p4597x2_5 : Sum (page 4597) 64 96 (-38331) := join (a:=64) (n:=32) (m:=64) (z:=(-206291)) (w:=167960) p4597x2_3 p4597x3_5
private theorem p4597x0_5 : Sum (page 4597) 0 160 559 := join (a:=0) (n:=64) (m:=96) (z:=38890) (w:=(-38331)) p4597x0_2 p4597x2_5
private theorem p4597x5_6 : Sum (page 4597) 160 32 7070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4597x6_7 : Sum (page 4597) 192 32 (-95278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4597x7_8 : Sum (page 4597) 224 32 105203 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4597x6_8 : Sum (page 4597) 192 64 9925 := join (a:=192) (n:=32) (m:=32) (z:=(-95278)) (w:=105203) p4597x6_7 p4597x7_8
private theorem p4597x5_8 : Sum (page 4597) 160 96 16995 := join (a:=160) (n:=32) (m:=64) (z:=7070) (w:=9925) p4597x5_6 p4597x6_8
private theorem p4597x8_9 : Sum (page 4597) 256 32 85284 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4597x9_10 : Sum (page 4597) 288 32 (-151449) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4597x10_11 : Sum (page 4597) 320 26 (-78979) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4597x9_11 : Sum (page 4597) 288 58 (-230428) := join (a:=288) (n:=32) (m:=26) (z:=(-151449)) (w:=(-78979)) p4597x9_10 p4597x10_11
private theorem p4597x8_11 : Sum (page 4597) 256 90 (-145144) := join (a:=256) (n:=32) (m:=58) (z:=85284) (w:=(-230428)) p4597x8_9 p4597x9_11
private theorem p4597x5_11 : Sum (page 4597) 160 186 (-128149) := join (a:=160) (n:=96) (m:=90) (z:=16995) (w:=(-145144)) p4597x5_8 p4597x8_11
private theorem p4597x0_11 : Sum (page 4597) 0 346 (-127590) := join (a:=0) (n:=160) (m:=186) (z:=559) (w:=(-128149)) p4597x0_5 p4597x5_11
private theorem r4597 : Mixed 4597 4598 := rect_one (certify (K:=613) (blocks:=346) (s:=(-526)) (t:=(-127590)) (by decide +kernel) s4597x0_4 p4597x0_11 (by decide +kernel))
private theorem g4597 : Mixed 4598 4603 := from_sparse (skip_interval (n:=5) (w:=0x2158201202) (by decide +kernel))
private theorem s4603x0_1 : Sum (candidate 4603) 1 192 (-2567) := checked (by decide +kernel)
private theorem s4603x1_2 : Sum (candidate 4603) 193 192 1164 := checked (by decide +kernel)
private theorem s4603x0_2 : Sum (candidate 4603) 1 384 (-1403) := join (a:=1) (n:=192) (m:=192) (z:=(-2567)) (w:=1164) s4603x0_1 s4603x1_2
private theorem s4603x2_3 : Sum (candidate 4603) 385 192 5161 := checked (by decide +kernel)
private theorem s4603x3_4 : Sum (candidate 4603) 577 37 (-4439) := checked (by decide +kernel)
private theorem s4603x2_4 : Sum (candidate 4603) 385 229 722 := join (a:=385) (n:=192) (m:=37) (z:=5161) (w:=(-4439)) s4603x2_3 s4603x3_4
private theorem s4603x0_4 : Sum (candidate 4603) 1 613 (-681) := join (a:=1) (n:=384) (m:=229) (z:=(-1403)) (w:=722) s4603x0_2 s4603x2_4
private theorem p4603x0_1 : Sum (page 4603) 0 32 200210 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4603x1_2 : Sum (page 4603) 32 32 (-161323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4603x0_2 : Sum (page 4603) 0 64 38887 := join (a:=0) (n:=32) (m:=32) (z:=200210) (w:=(-161323)) p4603x0_1 p4603x1_2
private theorem p4603x2_3 : Sum (page 4603) 64 32 (-206072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4603x3_4 : Sum (page 4603) 96 32 146121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4603x4_5 : Sum (page 4603) 128 32 21622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4603x3_5 : Sum (page 4603) 96 64 167743 := join (a:=96) (n:=32) (m:=32) (z:=146121) (w:=21622) p4603x3_4 p4603x4_5
private theorem p4603x2_5 : Sum (page 4603) 64 96 (-38329) := join (a:=64) (n:=32) (m:=64) (z:=(-206072)) (w:=167743) p4603x2_3 p4603x3_5
private theorem p4603x0_5 : Sum (page 4603) 0 160 558 := join (a:=0) (n:=64) (m:=96) (z:=38887) (w:=(-38329)) p4603x0_2 p4603x2_5
private theorem p4603x5_6 : Sum (page 4603) 160 32 7045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4603x6_7 : Sum (page 4603) 192 32 (-95118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4603x7_8 : Sum (page 4603) 224 32 105048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4603x6_8 : Sum (page 4603) 192 64 9930 := join (a:=192) (n:=32) (m:=32) (z:=(-95118)) (w:=105048) p4603x6_7 p4603x7_8
private theorem p4603x5_8 : Sum (page 4603) 160 96 16975 := join (a:=160) (n:=32) (m:=64) (z:=7045) (w:=9930) p4603x5_6 p4603x6_8
private theorem p4603x8_9 : Sum (page 4603) 256 32 85200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4603x9_10 : Sum (page 4603) 288 32 (-151300) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4603x10_11 : Sum (page 4603) 320 26 (-78868) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4603x9_11 : Sum (page 4603) 288 58 (-230168) := join (a:=288) (n:=32) (m:=26) (z:=(-151300)) (w:=(-78868)) p4603x9_10 p4603x10_11
private theorem p4603x8_11 : Sum (page 4603) 256 90 (-144968) := join (a:=256) (n:=32) (m:=58) (z:=85200) (w:=(-230168)) p4603x8_9 p4603x9_11
private theorem p4603x5_11 : Sum (page 4603) 160 186 (-127993) := join (a:=160) (n:=96) (m:=90) (z:=16975) (w:=(-144968)) p4603x5_8 p4603x8_11
private theorem p4603x0_11 : Sum (page 4603) 0 346 (-127435) := join (a:=0) (n:=160) (m:=186) (z:=558) (w:=(-127993)) p4603x0_5 p4603x5_11
private theorem r4603 : Mixed 4603 4604 := rect_one (certify (K:=613) (blocks:=346) (s:=(-681)) (t:=(-127435)) (by decide +kernel) s4603x0_4 p4603x0_11 (by decide +kernel))
private theorem g4603 : Mixed 4604 4621 := from_sparse (skip_interval (n:=17) (w:=0x40f8082608028080e04018081609088080604) (by decide +kernel))
private theorem s4621x0_1 : Sum (candidate 4621) 1 192 (-2220) := checked (by decide +kernel)
private theorem s4621x1_2 : Sum (candidate 4621) 193 192 922 := checked (by decide +kernel)
private theorem s4621x0_2 : Sum (candidate 4621) 1 384 (-1298) := join (a:=1) (n:=192) (m:=192) (z:=(-2220)) (w:=922) s4621x0_1 s4621x1_2
private theorem s4621x2_3 : Sum (candidate 4621) 385 192 4985 := checked (by decide +kernel)
private theorem s4621x3_4 : Sum (candidate 4621) 577 36 (-4665) := checked (by decide +kernel)
private theorem s4621x2_4 : Sum (candidate 4621) 385 228 320 := join (a:=385) (n:=192) (m:=36) (z:=4985) (w:=(-4665)) s4621x2_3 s4621x3_4
private theorem s4621x0_4 : Sum (candidate 4621) 1 612 (-978) := join (a:=1) (n:=384) (m:=228) (z:=(-1298)) (w:=320) s4621x0_2 s4621x2_4
private theorem p4621x0_1 : Sum (page 4621) 0 32 199361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4621x1_2 : Sum (page 4621) 32 32 (-160655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4621x0_2 : Sum (page 4621) 0 64 38706 := join (a:=0) (n:=32) (m:=32) (z:=199361) (w:=(-160655)) p4621x0_1 p4621x1_2
private theorem p4621x2_3 : Sum (page 4621) 64 32 (-205278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4621x3_4 : Sum (page 4621) 96 32 145580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4621x4_5 : Sum (page 4621) 128 32 21583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4621x3_5 : Sum (page 4621) 96 64 167163 := join (a:=96) (n:=32) (m:=32) (z:=145580) (w:=21583) p4621x3_4 p4621x4_5
private theorem p4621x2_5 : Sum (page 4621) 64 96 (-38115) := join (a:=64) (n:=32) (m:=64) (z:=(-205278)) (w:=167163) p4621x2_3 p4621x3_5
private theorem p4621x0_5 : Sum (page 4621) 0 160 591 := join (a:=0) (n:=64) (m:=96) (z:=38706) (w:=(-38115)) p4621x0_2 p4621x2_5
private theorem p4621x5_6 : Sum (page 4621) 160 32 7137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4621x6_7 : Sum (page 4621) 192 32 (-94783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4621x7_8 : Sum (page 4621) 224 32 104630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4621x6_8 : Sum (page 4621) 192 64 9847 := join (a:=192) (n:=32) (m:=32) (z:=(-94783)) (w:=104630) p4621x6_7 p4621x7_8
private theorem p4621x5_8 : Sum (page 4621) 160 96 16984 := join (a:=160) (n:=32) (m:=64) (z:=7137) (w:=9847) p4621x5_6 p4621x6_8
private theorem p4621x8_9 : Sum (page 4621) 256 32 84866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4621x9_10 : Sum (page 4621) 288 32 (-150812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4621x10_11 : Sum (page 4621) 320 25 (-62646) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4621x9_11 : Sum (page 4621) 288 57 (-213458) := join (a:=288) (n:=32) (m:=25) (z:=(-150812)) (w:=(-62646)) p4621x9_10 p4621x10_11
private theorem p4621x8_11 : Sum (page 4621) 256 89 (-128592) := join (a:=256) (n:=32) (m:=57) (z:=84866) (w:=(-213458)) p4621x8_9 p4621x9_11
private theorem p4621x5_11 : Sum (page 4621) 160 185 (-111608) := join (a:=160) (n:=96) (m:=89) (z:=16984) (w:=(-128592)) p4621x5_8 p4621x8_11
private theorem p4621x0_11 : Sum (page 4621) 0 345 (-111017) := join (a:=0) (n:=160) (m:=185) (z:=591) (w:=(-111608)) p4621x0_5 p4621x5_11
private theorem r4621 : Mixed 4621 4622 := rect_one (certify (K:=612) (blocks:=345) (s:=(-978)) (t:=(-111017)) (by decide +kernel) s4621x0_4 p4621x0_11 (by decide +kernel))
private theorem g4621 : Mixed 4622 4637 := from_sparse (skip_interval (n:=15) (w:=0x101202148201602018100e02128400602) (by decide +kernel))
private theorem s4637x0_1 : Sum (candidate 4637) 1 192 (-2503) := checked (by decide +kernel)
private theorem s4637x1_2 : Sum (candidate 4637) 193 192 870 := checked (by decide +kernel)
private theorem s4637x0_2 : Sum (candidate 4637) 1 384 (-1633) := join (a:=1) (n:=192) (m:=192) (z:=(-2503)) (w:=870) s4637x0_1 s4637x1_2
private theorem s4637x2_3 : Sum (candidate 4637) 385 192 5187 := checked (by decide +kernel)
private theorem s4637x3_4 : Sum (candidate 4637) 577 34 (-4690) := checked (by decide +kernel)
private theorem s4637x2_4 : Sum (candidate 4637) 385 226 497 := join (a:=385) (n:=192) (m:=34) (z:=5187) (w:=(-4690)) s4637x2_3 s4637x3_4
private theorem s4637x0_4 : Sum (candidate 4637) 1 610 (-1136) := join (a:=1) (n:=384) (m:=226) (z:=(-1633)) (w:=497) s4637x0_2 s4637x2_4
private theorem p4637x0_1 : Sum (page 4637) 0 32 198660 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4637x1_2 : Sum (page 4637) 32 32 (-160139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4637x0_2 : Sum (page 4637) 0 64 38521 := join (a:=0) (n:=32) (m:=32) (z:=198660) (w:=(-160139)) p4637x0_1 p4637x1_2
private theorem p4637x2_3 : Sum (page 4637) 64 32 (-204517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4637x3_4 : Sum (page 4637) 96 32 145077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4637x4_5 : Sum (page 4637) 128 32 21488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4637x3_5 : Sum (page 4637) 96 64 166565 := join (a:=96) (n:=32) (m:=32) (z:=145077) (w:=21488) p4637x3_4 p4637x4_5
private theorem p4637x2_5 : Sum (page 4637) 64 96 (-37952) := join (a:=64) (n:=32) (m:=64) (z:=(-204517)) (w:=166565) p4637x2_3 p4637x3_5
private theorem p4637x0_5 : Sum (page 4637) 0 160 569 := join (a:=0) (n:=64) (m:=96) (z:=38521) (w:=(-37952)) p4637x0_2 p4637x2_5
private theorem p4637x5_6 : Sum (page 4637) 160 32 7005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4637x6_7 : Sum (page 4637) 192 32 (-94436) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4637x7_8 : Sum (page 4637) 224 32 104280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4637x6_8 : Sum (page 4637) 192 64 9844 := join (a:=192) (n:=32) (m:=32) (z:=(-94436)) (w:=104280) p4637x6_7 p4637x7_8
private theorem p4637x5_8 : Sum (page 4637) 160 96 16849 := join (a:=160) (n:=32) (m:=64) (z:=7005) (w:=9844) p4637x5_6 p4637x6_8
private theorem p4637x8_9 : Sum (page 4637) 256 32 84651 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4637x9_10 : Sum (page 4637) 288 32 (-150148) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4637x10_11 : Sum (page 4637) 320 25 (-62414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4637x9_11 : Sum (page 4637) 288 57 (-212562) := join (a:=288) (n:=32) (m:=25) (z:=(-150148)) (w:=(-62414)) p4637x9_10 p4637x10_11
private theorem p4637x8_11 : Sum (page 4637) 256 89 (-127911) := join (a:=256) (n:=32) (m:=57) (z:=84651) (w:=(-212562)) p4637x8_9 p4637x9_11
private theorem p4637x5_11 : Sum (page 4637) 160 185 (-111062) := join (a:=160) (n:=96) (m:=89) (z:=16849) (w:=(-127911)) p4637x5_8 p4637x8_11
private theorem p4637x0_11 : Sum (page 4637) 0 345 (-110493) := join (a:=0) (n:=160) (m:=185) (z:=569) (w:=(-111062)) p4637x0_5 p4637x5_11
private theorem r4637 : Mixed 4637 4638 := rect_one (certify (K:=610) (blocks:=345) (s:=(-1136)) (t:=(-110493)) (by decide +kernel) s4637x0_4 p4637x0_11 (by decide +kernel))
private theorem g4637 : Mixed 4638 4639 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s4639x0_1 : Sum (candidate 4639) 1 192 (-2456) := checked (by decide +kernel)
private theorem s4639x1_2 : Sum (candidate 4639) 193 192 1089 := checked (by decide +kernel)
private theorem s4639x0_2 : Sum (candidate 4639) 1 384 (-1367) := join (a:=1) (n:=192) (m:=192) (z:=(-2456)) (w:=1089) s4639x0_1 s4639x1_2
private theorem s4639x2_3 : Sum (candidate 4639) 385 192 4927 := checked (by decide +kernel)
private theorem s4639x3_4 : Sum (candidate 4639) 577 34 (-4752) := checked (by decide +kernel)
private theorem s4639x2_4 : Sum (candidate 4639) 385 226 175 := join (a:=385) (n:=192) (m:=34) (z:=4927) (w:=(-4752)) s4639x2_3 s4639x3_4
private theorem s4639x0_4 : Sum (candidate 4639) 1 610 (-1192) := join (a:=1) (n:=384) (m:=226) (z:=(-1367)) (w:=175) s4639x0_2 s4639x2_4
private theorem p4639x0_1 : Sum (page 4639) 0 32 198527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4639x1_2 : Sum (page 4639) 32 32 (-160034) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4639x0_2 : Sum (page 4639) 0 64 38493 := join (a:=0) (n:=32) (m:=32) (z:=198527) (w:=(-160034)) p4639x0_1 p4639x1_2
private theorem p4639x2_3 : Sum (page 4639) 64 32 (-204380) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4639x3_4 : Sum (page 4639) 96 32 144983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4639x4_5 : Sum (page 4639) 128 32 21600 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4639x3_5 : Sum (page 4639) 96 64 166583 := join (a:=96) (n:=32) (m:=32) (z:=144983) (w:=21600) p4639x3_4 p4639x4_5
private theorem p4639x2_5 : Sum (page 4639) 64 96 (-37797) := join (a:=64) (n:=32) (m:=64) (z:=(-204380)) (w:=166583) p4639x2_3 p4639x3_5
private theorem p4639x0_5 : Sum (page 4639) 0 160 696 := join (a:=0) (n:=64) (m:=96) (z:=38493) (w:=(-37797)) p4639x0_2 p4639x2_5
private theorem p4639x5_6 : Sum (page 4639) 160 32 7016 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4639x6_7 : Sum (page 4639) 192 32 (-94431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4639x7_8 : Sum (page 4639) 224 32 104333 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4639x6_8 : Sum (page 4639) 192 64 9902 := join (a:=192) (n:=32) (m:=32) (z:=(-94431)) (w:=104333) p4639x6_7 p4639x7_8
private theorem p4639x5_8 : Sum (page 4639) 160 96 16918 := join (a:=160) (n:=32) (m:=64) (z:=7016) (w:=9902) p4639x5_6 p4639x6_8
private theorem p4639x8_9 : Sum (page 4639) 256 32 84468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4639x9_10 : Sum (page 4639) 288 32 (-150100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4639x10_11 : Sum (page 4639) 320 25 (-62419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4639x9_11 : Sum (page 4639) 288 57 (-212519) := join (a:=288) (n:=32) (m:=25) (z:=(-150100)) (w:=(-62419)) p4639x9_10 p4639x10_11
private theorem p4639x8_11 : Sum (page 4639) 256 89 (-128051) := join (a:=256) (n:=32) (m:=57) (z:=84468) (w:=(-212519)) p4639x8_9 p4639x9_11
private theorem p4639x5_11 : Sum (page 4639) 160 185 (-111133) := join (a:=160) (n:=96) (m:=89) (z:=16918) (w:=(-128051)) p4639x5_8 p4639x8_11
private theorem p4639x0_11 : Sum (page 4639) 0 345 (-110437) := join (a:=0) (n:=160) (m:=185) (z:=696) (w:=(-111133)) p4639x0_5 p4639x5_11
private theorem r4639 : Mixed 4639 4640 := rect_one (certify (K:=610) (blocks:=345) (s:=(-1192)) (t:=(-110437)) (by decide +kernel) s4639x0_4 p4639x0_11 (by decide +kernel))
private theorem g4639 : Mixed 4640 4643 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s4643x0_1 : Sum (candidate 4643) 1 192 (-2637) := checked (by decide +kernel)
private theorem s4643x1_2 : Sum (candidate 4643) 193 192 1163 := checked (by decide +kernel)
private theorem s4643x0_2 : Sum (candidate 4643) 1 384 (-1474) := join (a:=1) (n:=192) (m:=192) (z:=(-2637)) (w:=1163) s4643x0_1 s4643x1_2
private theorem s4643x2_3 : Sum (candidate 4643) 385 192 5086 := checked (by decide +kernel)
private theorem s4643x3_4 : Sum (candidate 4643) 577 35 (-5111) := checked (by decide +kernel)
private theorem s4643x2_4 : Sum (candidate 4643) 385 227 (-25) := join (a:=385) (n:=192) (m:=35) (z:=5086) (w:=(-5111)) s4643x2_3 s4643x3_4
private theorem s4643x0_4 : Sum (candidate 4643) 1 611 (-1499) := join (a:=1) (n:=384) (m:=227) (z:=(-1474)) (w:=(-25)) s4643x0_2 s4643x2_4
private theorem p4643x0_1 : Sum (page 4643) 0 32 198383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4643x1_2 : Sum (page 4643) 32 32 (-159886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4643x0_2 : Sum (page 4643) 0 64 38497 := join (a:=0) (n:=32) (m:=32) (z:=198383) (w:=(-159886)) p4643x0_1 p4643x1_2
private theorem p4643x2_3 : Sum (page 4643) 64 32 (-204312) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4643x3_4 : Sum (page 4643) 96 32 144906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4643x4_5 : Sum (page 4643) 128 32 21509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4643x3_5 : Sum (page 4643) 96 64 166415 := join (a:=96) (n:=32) (m:=32) (z:=144906) (w:=21509) p4643x3_4 p4643x4_5
private theorem p4643x2_5 : Sum (page 4643) 64 96 (-37897) := join (a:=64) (n:=32) (m:=64) (z:=(-204312)) (w:=166415) p4643x2_3 p4643x3_5
private theorem p4643x0_5 : Sum (page 4643) 0 160 600 := join (a:=0) (n:=64) (m:=96) (z:=38497) (w:=(-37897)) p4643x0_2 p4643x2_5
private theorem p4643x5_6 : Sum (page 4643) 160 32 7029 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4643x6_7 : Sum (page 4643) 192 32 (-94360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4643x7_8 : Sum (page 4643) 224 32 104147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4643x6_8 : Sum (page 4643) 192 64 9787 := join (a:=192) (n:=32) (m:=32) (z:=(-94360)) (w:=104147) p4643x6_7 p4643x7_8
private theorem p4643x5_8 : Sum (page 4643) 160 96 16816 := join (a:=160) (n:=32) (m:=64) (z:=7029) (w:=9787) p4643x5_6 p4643x6_8
private theorem p4643x8_9 : Sum (page 4643) 256 32 84575 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4643x9_10 : Sum (page 4643) 288 32 (-150022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4643x10_11 : Sum (page 4643) 320 24 (-83056) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4643x9_11 : Sum (page 4643) 288 56 (-233078) := join (a:=288) (n:=32) (m:=24) (z:=(-150022)) (w:=(-83056)) p4643x9_10 p4643x10_11
private theorem p4643x8_11 : Sum (page 4643) 256 88 (-148503) := join (a:=256) (n:=32) (m:=56) (z:=84575) (w:=(-233078)) p4643x8_9 p4643x9_11
private theorem p4643x5_11 : Sum (page 4643) 160 184 (-131687) := join (a:=160) (n:=96) (m:=88) (z:=16816) (w:=(-148503)) p4643x5_8 p4643x8_11
private theorem p4643x0_11 : Sum (page 4643) 0 344 (-131087) := join (a:=0) (n:=160) (m:=184) (z:=600) (w:=(-131687)) p4643x0_5 p4643x5_11
private theorem r4643 : Mixed 4643 4644 := rect_one (certify (K:=611) (blocks:=344) (s:=(-1499)) (t:=(-131087)) (by decide +kernel) s4643x0_4 p4643x0_11 (by decide +kernel))
private theorem g4643 : Mixed 4644 4649 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s4649x0_1 : Sum (candidate 4649) 1 192 (-2201) := checked (by decide +kernel)
private theorem s4649x1_2 : Sum (candidate 4649) 193 192 868 := checked (by decide +kernel)
private theorem s4649x0_2 : Sum (candidate 4649) 1 384 (-1333) := join (a:=1) (n:=192) (m:=192) (z:=(-2201)) (w:=868) s4649x0_1 s4649x1_2
private theorem s4649x2_3 : Sum (candidate 4649) 385 192 5041 := checked (by decide +kernel)
private theorem s4649x3_4 : Sum (candidate 4649) 577 34 (-5067) := checked (by decide +kernel)
private theorem s4649x2_4 : Sum (candidate 4649) 385 226 (-26) := join (a:=385) (n:=192) (m:=34) (z:=5041) (w:=(-5067)) s4649x2_3 s4649x3_4
private theorem s4649x0_4 : Sum (candidate 4649) 1 610 (-1359) := join (a:=1) (n:=384) (m:=226) (z:=(-1333)) (w:=(-26)) s4649x0_2 s4649x2_4
private theorem p4649x0_1 : Sum (page 4649) 0 32 198162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4649x1_2 : Sum (page 4649) 32 32 (-159712) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4649x0_2 : Sum (page 4649) 0 64 38450 := join (a:=0) (n:=32) (m:=32) (z:=198162) (w:=(-159712)) p4649x0_1 p4649x1_2
private theorem p4649x2_3 : Sum (page 4649) 64 32 (-204038) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4649x3_4 : Sum (page 4649) 96 32 144693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4649x4_5 : Sum (page 4649) 128 32 21421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4649x3_5 : Sum (page 4649) 96 64 166114 := join (a:=96) (n:=32) (m:=32) (z:=144693) (w:=21421) p4649x3_4 p4649x4_5
private theorem p4649x2_5 : Sum (page 4649) 64 96 (-37924) := join (a:=64) (n:=32) (m:=64) (z:=(-204038)) (w:=166114) p4649x2_3 p4649x3_5
private theorem p4649x0_5 : Sum (page 4649) 0 160 526 := join (a:=0) (n:=64) (m:=96) (z:=38450) (w:=(-37924)) p4649x0_2 p4649x2_5
private theorem p4649x5_6 : Sum (page 4649) 160 32 6934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4649x6_7 : Sum (page 4649) 192 32 (-94189) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4649x7_8 : Sum (page 4649) 224 32 104020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4649x6_8 : Sum (page 4649) 192 64 9831 := join (a:=192) (n:=32) (m:=32) (z:=(-94189)) (w:=104020) p4649x6_7 p4649x7_8
private theorem p4649x5_8 : Sum (page 4649) 160 96 16765 := join (a:=160) (n:=32) (m:=64) (z:=6934) (w:=9831) p4649x5_6 p4649x6_8
private theorem p4649x8_9 : Sum (page 4649) 256 32 84485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4649x9_10 : Sum (page 4649) 288 32 (-149849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4649x10_11 : Sum (page 4649) 320 24 (-82937) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4649x9_11 : Sum (page 4649) 288 56 (-232786) := join (a:=288) (n:=32) (m:=24) (z:=(-149849)) (w:=(-82937)) p4649x9_10 p4649x10_11
private theorem p4649x8_11 : Sum (page 4649) 256 88 (-148301) := join (a:=256) (n:=32) (m:=56) (z:=84485) (w:=(-232786)) p4649x8_9 p4649x9_11
private theorem p4649x5_11 : Sum (page 4649) 160 184 (-131536) := join (a:=160) (n:=96) (m:=88) (z:=16765) (w:=(-148301)) p4649x5_8 p4649x8_11
private theorem p4649x0_11 : Sum (page 4649) 0 344 (-131010) := join (a:=0) (n:=160) (m:=184) (z:=526) (w:=(-131536)) p4649x0_5 p4649x5_11
private theorem r4649 : Mixed 4649 4650 := rect_one (certify (K:=610) (blocks:=344) (s:=(-1359)) (t:=(-131010)) (by decide +kernel) s4649x0_4 p4649x0_11 (by decide +kernel))
private theorem g4649 : Mixed 4650 4651 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s4651x0_1 : Sum (candidate 4651) 1 192 (-2300) := checked (by decide +kernel)
private theorem s4651x1_2 : Sum (candidate 4651) 193 192 896 := checked (by decide +kernel)
private theorem s4651x0_2 : Sum (candidate 4651) 1 384 (-1404) := join (a:=1) (n:=192) (m:=192) (z:=(-2300)) (w:=896) s4651x0_1 s4651x1_2
private theorem s4651x2_3 : Sum (candidate 4651) 385 192 5013 := checked (by decide +kernel)
private theorem s4651x3_4 : Sum (candidate 4651) 577 34 (-5133) := checked (by decide +kernel)
private theorem s4651x2_4 : Sum (candidate 4651) 385 226 (-120) := join (a:=385) (n:=192) (m:=34) (z:=5013) (w:=(-5133)) s4651x2_3 s4651x3_4
private theorem s4651x0_4 : Sum (candidate 4651) 1 610 (-1524) := join (a:=1) (n:=384) (m:=226) (z:=(-1404)) (w:=(-120)) s4651x0_2 s4651x2_4
private theorem p4651x0_1 : Sum (page 4651) 0 32 198075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4651x1_2 : Sum (page 4651) 32 32 (-159598) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4651x0_2 : Sum (page 4651) 0 64 38477 := join (a:=0) (n:=32) (m:=32) (z:=198075) (w:=(-159598)) p4651x0_1 p4651x1_2
private theorem p4651x2_3 : Sum (page 4651) 64 32 (-203931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4651x3_4 : Sum (page 4651) 96 32 144612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4651x4_5 : Sum (page 4651) 128 32 21513 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4651x3_5 : Sum (page 4651) 96 64 166125 := join (a:=96) (n:=32) (m:=32) (z:=144612) (w:=21513) p4651x3_4 p4651x4_5
private theorem p4651x2_5 : Sum (page 4651) 64 96 (-37806) := join (a:=64) (n:=32) (m:=64) (z:=(-203931)) (w:=166125) p4651x2_3 p4651x3_5
private theorem p4651x0_5 : Sum (page 4651) 0 160 671 := join (a:=0) (n:=64) (m:=96) (z:=38477) (w:=(-37806)) p4651x0_2 p4651x2_5
private theorem p4651x5_6 : Sum (page 4651) 160 32 6963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4651x6_7 : Sum (page 4651) 192 32 (-94144) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4651x7_8 : Sum (page 4651) 224 32 103912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4651x6_8 : Sum (page 4651) 192 64 9768 := join (a:=192) (n:=32) (m:=32) (z:=(-94144)) (w:=103912) p4651x6_7 p4651x7_8
private theorem p4651x5_8 : Sum (page 4651) 160 96 16731 := join (a:=160) (n:=32) (m:=64) (z:=6963) (w:=9768) p4651x5_6 p4651x6_8
private theorem p4651x8_9 : Sum (page 4651) 256 32 84337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4651x9_10 : Sum (page 4651) 288 32 (-149662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4651x10_11 : Sum (page 4651) 320 24 (-82922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4651x9_11 : Sum (page 4651) 288 56 (-232584) := join (a:=288) (n:=32) (m:=24) (z:=(-149662)) (w:=(-82922)) p4651x9_10 p4651x10_11
private theorem p4651x8_11 : Sum (page 4651) 256 88 (-148247) := join (a:=256) (n:=32) (m:=56) (z:=84337) (w:=(-232584)) p4651x8_9 p4651x9_11
private theorem p4651x5_11 : Sum (page 4651) 160 184 (-131516) := join (a:=160) (n:=96) (m:=88) (z:=16731) (w:=(-148247)) p4651x5_8 p4651x8_11
private theorem p4651x0_11 : Sum (page 4651) 0 344 (-130845) := join (a:=0) (n:=160) (m:=184) (z:=671) (w:=(-131516)) p4651x0_5 p4651x5_11
private theorem r4651 : Mixed 4651 4652 := rect_one (certify (K:=610) (blocks:=344) (s:=(-1524)) (t:=(-130845)) (by decide +kernel) s4651x0_4 p4651x0_11 (by decide +kernel))
private theorem g4651 : Mixed 4652 4657 := from_sparse (skip_interval (n:=5) (w:=0x10028081204) (by decide +kernel))
private theorem s4657x0_1 : Sum (candidate 4657) 1 192 (-2541) := checked (by decide +kernel)
private theorem s4657x1_2 : Sum (candidate 4657) 193 192 1116 := checked (by decide +kernel)
private theorem s4657x0_2 : Sum (candidate 4657) 1 384 (-1425) := join (a:=1) (n:=192) (m:=192) (z:=(-2541)) (w:=1116) s4657x0_1 s4657x1_2
private theorem s4657x2_3 : Sum (candidate 4657) 385 192 5093 := checked (by decide +kernel)
private theorem s4657x3_4 : Sum (candidate 4657) 577 33 (-5084) := checked (by decide +kernel)
private theorem s4657x2_4 : Sum (candidate 4657) 385 225 9 := join (a:=385) (n:=192) (m:=33) (z:=5093) (w:=(-5084)) s4657x2_3 s4657x3_4
private theorem s4657x0_4 : Sum (candidate 4657) 1 609 (-1416) := join (a:=1) (n:=384) (m:=225) (z:=(-1425)) (w:=9) s4657x0_2 s4657x2_4
private theorem p4657x0_1 : Sum (page 4657) 0 32 197786 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4657x1_2 : Sum (page 4657) 32 32 (-159442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4657x0_2 : Sum (page 4657) 0 64 38344 := join (a:=0) (n:=32) (m:=32) (z:=197786) (w:=(-159442)) p4657x0_1 p4657x1_2
private theorem p4657x2_3 : Sum (page 4657) 64 32 (-203624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4657x3_4 : Sum (page 4657) 96 32 144502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4657x4_5 : Sum (page 4657) 128 32 21509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4657x3_5 : Sum (page 4657) 96 64 166011 := join (a:=96) (n:=32) (m:=32) (z:=144502) (w:=21509) p4657x3_4 p4657x4_5
private theorem p4657x2_5 : Sum (page 4657) 64 96 (-37613) := join (a:=64) (n:=32) (m:=64) (z:=(-203624)) (w:=166011) p4657x2_3 p4657x3_5
private theorem p4657x0_5 : Sum (page 4657) 0 160 731 := join (a:=0) (n:=64) (m:=96) (z:=38344) (w:=(-37613)) p4657x0_2 p4657x2_5
private theorem p4657x5_6 : Sum (page 4657) 160 32 6925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4657x6_7 : Sum (page 4657) 192 32 (-94062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4657x7_8 : Sum (page 4657) 224 32 103749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4657x6_8 : Sum (page 4657) 192 64 9687 := join (a:=192) (n:=32) (m:=32) (z:=(-94062)) (w:=103749) p4657x6_7 p4657x7_8
private theorem p4657x5_8 : Sum (page 4657) 160 96 16612 := join (a:=160) (n:=32) (m:=64) (z:=6925) (w:=9687) p4657x5_6 p4657x6_8
private theorem p4657x8_9 : Sum (page 4657) 256 32 84233 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4657x9_10 : Sum (page 4657) 288 32 (-149540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4657x10_11 : Sum (page 4657) 320 24 (-82772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4657x9_11 : Sum (page 4657) 288 56 (-232312) := join (a:=288) (n:=32) (m:=24) (z:=(-149540)) (w:=(-82772)) p4657x9_10 p4657x10_11
private theorem p4657x8_11 : Sum (page 4657) 256 88 (-148079) := join (a:=256) (n:=32) (m:=56) (z:=84233) (w:=(-232312)) p4657x8_9 p4657x9_11
private theorem p4657x5_11 : Sum (page 4657) 160 184 (-131467) := join (a:=160) (n:=96) (m:=88) (z:=16612) (w:=(-148079)) p4657x5_8 p4657x8_11
private theorem p4657x0_11 : Sum (page 4657) 0 344 (-130736) := join (a:=0) (n:=160) (m:=184) (z:=731) (w:=(-131467)) p4657x0_5 p4657x5_11
private theorem r4657 : Mixed 4657 4658 := rect_one (certify (K:=609) (blocks:=344) (s:=(-1416)) (t:=(-130736)) (by decide +kernel) s4657x0_4 p4657x0_11 (by decide +kernel))
private theorem g4657 : Mixed 4658 4663 := from_sparse (skip_interval (n:=5) (w:=0x21d8100602) (by decide +kernel))
private theorem s4663x0_1 : Sum (candidate 4663) 1 192 (-2488) := checked (by decide +kernel)
private theorem s4663x1_2 : Sum (candidate 4663) 193 192 1088 := checked (by decide +kernel)
private theorem s4663x0_2 : Sum (candidate 4663) 1 384 (-1400) := join (a:=1) (n:=192) (m:=192) (z:=(-2488)) (w:=1088) s4663x0_1 s4663x1_2
private theorem s4663x2_3 : Sum (candidate 4663) 385 192 4927 := checked (by decide +kernel)
private theorem s4663x3_4 : Sum (candidate 4663) 577 32 (-4960) := checked (by decide +kernel)
private theorem s4663x2_4 : Sum (candidate 4663) 385 224 (-33) := join (a:=385) (n:=192) (m:=32) (z:=4927) (w:=(-4960)) s4663x2_3 s4663x3_4
private theorem s4663x0_4 : Sum (candidate 4663) 1 608 (-1433) := join (a:=1) (n:=384) (m:=224) (z:=(-1400)) (w:=(-33)) s4663x0_2 s4663x2_4
private theorem p4663x0_1 : Sum (page 4663) 0 32 197581 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4663x1_2 : Sum (page 4663) 32 32 (-159234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4663x0_2 : Sum (page 4663) 0 64 38347 := join (a:=0) (n:=32) (m:=32) (z:=197581) (w:=(-159234)) p4663x0_1 p4663x1_2
private theorem p4663x2_3 : Sum (page 4663) 64 32 (-203393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4663x3_4 : Sum (page 4663) 96 32 144288 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4663x4_5 : Sum (page 4663) 128 32 21495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4663x3_5 : Sum (page 4663) 96 64 165783 := join (a:=96) (n:=32) (m:=32) (z:=144288) (w:=21495) p4663x3_4 p4663x4_5
private theorem p4663x2_5 : Sum (page 4663) 64 96 (-37610) := join (a:=64) (n:=32) (m:=64) (z:=(-203393)) (w:=165783) p4663x2_3 p4663x3_5
private theorem p4663x0_5 : Sum (page 4663) 0 160 737 := join (a:=0) (n:=64) (m:=96) (z:=38347) (w:=(-37610)) p4663x0_2 p4663x2_5
private theorem p4663x5_6 : Sum (page 4663) 160 32 6962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4663x6_7 : Sum (page 4663) 192 32 (-94002) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4663x7_8 : Sum (page 4663) 224 32 103714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4663x6_8 : Sum (page 4663) 192 64 9712 := join (a:=192) (n:=32) (m:=32) (z:=(-94002)) (w:=103714) p4663x6_7 p4663x7_8
private theorem p4663x5_8 : Sum (page 4663) 160 96 16674 := join (a:=160) (n:=32) (m:=64) (z:=6962) (w:=9712) p4663x5_6 p4663x6_8
private theorem p4663x8_9 : Sum (page 4663) 256 32 84134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4663x9_10 : Sum (page 4663) 288 32 (-149332) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4663x10_11 : Sum (page 4663) 320 24 (-82715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4663x9_11 : Sum (page 4663) 288 56 (-232047) := join (a:=288) (n:=32) (m:=24) (z:=(-149332)) (w:=(-82715)) p4663x9_10 p4663x10_11
private theorem p4663x8_11 : Sum (page 4663) 256 88 (-147913) := join (a:=256) (n:=32) (m:=56) (z:=84134) (w:=(-232047)) p4663x8_9 p4663x9_11
private theorem p4663x5_11 : Sum (page 4663) 160 184 (-131239) := join (a:=160) (n:=96) (m:=88) (z:=16674) (w:=(-147913)) p4663x5_8 p4663x8_11
private theorem p4663x0_11 : Sum (page 4663) 0 344 (-130502) := join (a:=0) (n:=160) (m:=184) (z:=737) (w:=(-131239)) p4663x0_5 p4663x5_11
private theorem r4663 : Mixed 4663 4664 := rect_one (certify (K:=608) (blocks:=344) (s:=(-1433)) (t:=(-130502)) (by decide +kernel) s4663x0_4 p4663x0_11 (by decide +kernel))
private theorem g4663 : Mixed 4664 4673 := from_sparse (skip_interval (n:=9) (w:=0x400d8080e04068080608) (by decide +kernel))
private theorem h0_1 : Mixed 4261 4262 := r4261
private theorem h1_2 : Mixed 4262 4271 := g4261
private theorem h2_3 : Mixed 4271 4272 := r4271
private theorem h1_3 : Mixed 4262 4272 := mixed_join (b:=4271) h1_2 h2_3
private theorem h0_3 : Mixed 4261 4272 := mixed_join (b:=4262) h0_1 h1_3
private theorem h3_4 : Mixed 4272 4273 := g4271
private theorem h4_5 : Mixed 4273 4274 := r4273
private theorem h5_6 : Mixed 4274 4283 := g4273
private theorem h4_6 : Mixed 4273 4283 := mixed_join (b:=4274) h4_5 h5_6
private theorem h3_6 : Mixed 4272 4283 := mixed_join (b:=4273) h3_4 h4_6
private theorem h0_6 : Mixed 4261 4283 := mixed_join (b:=4272) h0_3 h3_6
private theorem h6_7 : Mixed 4283 4284 := r4283
private theorem h7_8 : Mixed 4284 4289 := g4283
private theorem h8_9 : Mixed 4289 4290 := r4289
private theorem h7_9 : Mixed 4284 4290 := mixed_join (b:=4289) h7_8 h8_9
private theorem h6_9 : Mixed 4283 4290 := mixed_join (b:=4284) h6_7 h7_9
private theorem h9_10 : Mixed 4290 4297 := g4289
private theorem h10_11 : Mixed 4297 4298 := r4297
private theorem h11_12 : Mixed 4298 4327 := g4297
private theorem h10_12 : Mixed 4297 4327 := mixed_join (b:=4298) h10_11 h11_12
private theorem h9_12 : Mixed 4290 4327 := mixed_join (b:=4297) h9_10 h10_12
private theorem h6_12 : Mixed 4283 4327 := mixed_join (b:=4290) h6_9 h9_12
private theorem h0_12 : Mixed 4261 4327 := mixed_join (b:=4283) h0_6 h6_12
private theorem h12_13 : Mixed 4327 4328 := r4327
private theorem h13_14 : Mixed 4328 4337 := g4327
private theorem h14_15 : Mixed 4337 4338 := r4337
private theorem h13_15 : Mixed 4328 4338 := mixed_join (b:=4337) h13_14 h14_15
private theorem h12_15 : Mixed 4327 4338 := mixed_join (b:=4328) h12_13 h13_15
private theorem h15_16 : Mixed 4338 4339 := g4337
private theorem h16_17 : Mixed 4339 4340 := r4339
private theorem h17_18 : Mixed 4340 4349 := g4339
private theorem h16_18 : Mixed 4339 4349 := mixed_join (b:=4340) h16_17 h17_18
private theorem h15_18 : Mixed 4338 4349 := mixed_join (b:=4339) h15_16 h16_18
private theorem h12_18 : Mixed 4327 4349 := mixed_join (b:=4338) h12_15 h15_18
private theorem h18_19 : Mixed 4349 4350 := r4349
private theorem h19_20 : Mixed 4350 4357 := g4349
private theorem h20_21 : Mixed 4357 4358 := r4357
private theorem h19_21 : Mixed 4350 4358 := mixed_join (b:=4357) h19_20 h20_21
private theorem h18_21 : Mixed 4349 4358 := mixed_join (b:=4350) h18_19 h19_21
private theorem h21_22 : Mixed 4358 4363 := g4357
private theorem h22_23 : Mixed 4363 4364 := r4363
private theorem h23_24 : Mixed 4364 4373 := g4363
private theorem h22_24 : Mixed 4363 4373 := mixed_join (b:=4364) h22_23 h23_24
private theorem h21_24 : Mixed 4358 4373 := mixed_join (b:=4363) h21_22 h22_24
private theorem h18_24 : Mixed 4349 4373 := mixed_join (b:=4358) h18_21 h21_24
private theorem h12_24 : Mixed 4327 4373 := mixed_join (b:=4349) h12_18 h18_24
private theorem h0_24 : Mixed 4261 4373 := mixed_join (b:=4327) h0_12 h12_24
private theorem h24_25 : Mixed 4373 4374 := r4373
private theorem h25_26 : Mixed 4374 4391 := g4373
private theorem h26_27 : Mixed 4391 4392 := r4391
private theorem h25_27 : Mixed 4374 4392 := mixed_join (b:=4391) h25_26 h26_27
private theorem h24_27 : Mixed 4373 4392 := mixed_join (b:=4374) h24_25 h25_27
private theorem h27_28 : Mixed 4392 4397 := g4391
private theorem h28_29 : Mixed 4397 4398 := r4397
private theorem h29_30 : Mixed 4398 4409 := g4397
private theorem h28_30 : Mixed 4397 4409 := mixed_join (b:=4398) h28_29 h29_30
private theorem h27_30 : Mixed 4392 4409 := mixed_join (b:=4397) h27_28 h28_30
private theorem h24_30 : Mixed 4373 4409 := mixed_join (b:=4392) h24_27 h27_30
private theorem h30_31 : Mixed 4409 4410 := r4409
private theorem h31_32 : Mixed 4410 4421 := g4409
private theorem h32_33 : Mixed 4421 4422 := r4421
private theorem h31_33 : Mixed 4410 4422 := mixed_join (b:=4421) h31_32 h32_33
private theorem h30_33 : Mixed 4409 4422 := mixed_join (b:=4410) h30_31 h31_33
private theorem h33_34 : Mixed 4422 4423 := g4421
private theorem h34_35 : Mixed 4423 4424 := r4423
private theorem h35_36 : Mixed 4424 4441 := g4423
private theorem h34_36 : Mixed 4423 4441 := mixed_join (b:=4424) h34_35 h35_36
private theorem h33_36 : Mixed 4422 4441 := mixed_join (b:=4423) h33_34 h34_36
private theorem h30_36 : Mixed 4409 4441 := mixed_join (b:=4422) h30_33 h33_36
private theorem h24_36 : Mixed 4373 4441 := mixed_join (b:=4409) h24_30 h30_36
private theorem h36_37 : Mixed 4441 4442 := r4441
private theorem h37_38 : Mixed 4442 4447 := g4441
private theorem h38_39 : Mixed 4447 4448 := r4447
private theorem h37_39 : Mixed 4442 4448 := mixed_join (b:=4447) h37_38 h38_39
private theorem h36_39 : Mixed 4441 4448 := mixed_join (b:=4442) h36_37 h37_39
private theorem h39_40 : Mixed 4448 4451 := g4447
private theorem h40_41 : Mixed 4451 4452 := r4451
private theorem h41_42 : Mixed 4452 4457 := g4451
private theorem h40_42 : Mixed 4451 4457 := mixed_join (b:=4452) h40_41 h41_42
private theorem h39_42 : Mixed 4448 4457 := mixed_join (b:=4451) h39_40 h40_42
private theorem h36_42 : Mixed 4441 4457 := mixed_join (b:=4448) h36_39 h39_42
private theorem h42_43 : Mixed 4457 4458 := r4457
private theorem h43_44 : Mixed 4458 4463 := g4457
private theorem h44_45 : Mixed 4463 4464 := r4463
private theorem h43_45 : Mixed 4458 4464 := mixed_join (b:=4463) h43_44 h44_45
private theorem h42_45 : Mixed 4457 4464 := mixed_join (b:=4458) h42_43 h43_45
private theorem h45_46 : Mixed 4464 4481 := g4463
private theorem h46_47 : Mixed 4481 4482 := r4481
private theorem h47_48 : Mixed 4482 4483 := g4481
private theorem h46_48 : Mixed 4481 4483 := mixed_join (b:=4482) h46_47 h47_48
private theorem h45_48 : Mixed 4464 4483 := mixed_join (b:=4481) h45_46 h46_48
private theorem h42_48 : Mixed 4457 4483 := mixed_join (b:=4464) h42_45 h45_48
private theorem h36_48 : Mixed 4441 4483 := mixed_join (b:=4457) h36_42 h42_48
private theorem h24_48 : Mixed 4373 4483 := mixed_join (b:=4441) h24_36 h36_48
private theorem h0_48 : Mixed 4261 4483 := mixed_join (b:=4373) h0_24 h24_48
private theorem h48_49 : Mixed 4483 4484 := r4483
private theorem h49_50 : Mixed 4484 4489 := g4483
private theorem h50_51 : Mixed 4489 4490 := r4489
private theorem h49_51 : Mixed 4484 4490 := mixed_join (b:=4489) h49_50 h50_51
private theorem h48_51 : Mixed 4483 4490 := mixed_join (b:=4484) h48_49 h49_51
private theorem h51_52 : Mixed 4490 4493 := g4489
private theorem h52_53 : Mixed 4493 4494 := r4493
private theorem h53_54 : Mixed 4494 4507 := g4493
private theorem h52_54 : Mixed 4493 4507 := mixed_join (b:=4494) h52_53 h53_54
private theorem h51_54 : Mixed 4490 4507 := mixed_join (b:=4493) h51_52 h52_54
private theorem h48_54 : Mixed 4483 4507 := mixed_join (b:=4490) h48_51 h51_54
private theorem h54_55 : Mixed 4507 4508 := r4507
private theorem h55_56 : Mixed 4508 4513 := g4507
private theorem h56_57 : Mixed 4513 4514 := r4513
private theorem h55_57 : Mixed 4508 4514 := mixed_join (b:=4513) h55_56 h56_57
private theorem h54_57 : Mixed 4507 4514 := mixed_join (b:=4508) h54_55 h55_57
private theorem h57_58 : Mixed 4514 4517 := g4513
private theorem h58_59 : Mixed 4517 4518 := r4517
private theorem h59_60 : Mixed 4518 4519 := g4517
private theorem h58_60 : Mixed 4517 4519 := mixed_join (b:=4518) h58_59 h59_60
private theorem h57_60 : Mixed 4514 4519 := mixed_join (b:=4517) h57_58 h58_60
private theorem h54_60 : Mixed 4507 4519 := mixed_join (b:=4514) h54_57 h57_60
private theorem h48_60 : Mixed 4483 4519 := mixed_join (b:=4507) h48_54 h54_60
private theorem h60_61 : Mixed 4519 4520 := r4519
private theorem h61_62 : Mixed 4520 4523 := g4519
private theorem h62_63 : Mixed 4523 4524 := r4523
private theorem h61_63 : Mixed 4520 4524 := mixed_join (b:=4523) h61_62 h62_63
private theorem h60_63 : Mixed 4519 4524 := mixed_join (b:=4520) h60_61 h61_63
private theorem h63_64 : Mixed 4524 4547 := g4523
private theorem h64_65 : Mixed 4547 4548 := r4547
private theorem h65_66 : Mixed 4548 4549 := g4547
private theorem h64_66 : Mixed 4547 4549 := mixed_join (b:=4548) h64_65 h65_66
private theorem h63_66 : Mixed 4524 4549 := mixed_join (b:=4547) h63_64 h64_66
private theorem h60_66 : Mixed 4519 4549 := mixed_join (b:=4524) h60_63 h63_66
private theorem h66_67 : Mixed 4549 4550 := r4549
private theorem h67_68 : Mixed 4550 4561 := g4549
private theorem h68_69 : Mixed 4561 4562 := r4561
private theorem h67_69 : Mixed 4550 4562 := mixed_join (b:=4561) h67_68 h68_69
private theorem h66_69 : Mixed 4549 4562 := mixed_join (b:=4550) h66_67 h67_69
private theorem h69_70 : Mixed 4562 4567 := g4561
private theorem h70_71 : Mixed 4567 4568 := r4567
private theorem h71_72 : Mixed 4568 4583 := g4567
private theorem h70_72 : Mixed 4567 4583 := mixed_join (b:=4568) h70_71 h71_72
private theorem h69_72 : Mixed 4562 4583 := mixed_join (b:=4567) h69_70 h70_72
private theorem h66_72 : Mixed 4549 4583 := mixed_join (b:=4562) h66_69 h69_72
private theorem h60_72 : Mixed 4519 4583 := mixed_join (b:=4549) h60_66 h66_72
private theorem h48_72 : Mixed 4483 4583 := mixed_join (b:=4519) h48_60 h60_72
private theorem h72_73 : Mixed 4583 4584 := r4583
private theorem h73_74 : Mixed 4584 4591 := g4583
private theorem h74_75 : Mixed 4591 4592 := r4591
private theorem h73_75 : Mixed 4584 4592 := mixed_join (b:=4591) h73_74 h74_75
private theorem h72_75 : Mixed 4583 4592 := mixed_join (b:=4584) h72_73 h73_75
private theorem h75_76 : Mixed 4592 4597 := g4591
private theorem h76_77 : Mixed 4597 4598 := r4597
private theorem h77_78 : Mixed 4598 4603 := g4597
private theorem h76_78 : Mixed 4597 4603 := mixed_join (b:=4598) h76_77 h77_78
private theorem h75_78 : Mixed 4592 4603 := mixed_join (b:=4597) h75_76 h76_78
private theorem h72_78 : Mixed 4583 4603 := mixed_join (b:=4592) h72_75 h75_78
private theorem h78_79 : Mixed 4603 4604 := r4603
private theorem h79_80 : Mixed 4604 4621 := g4603
private theorem h80_81 : Mixed 4621 4622 := r4621
private theorem h79_81 : Mixed 4604 4622 := mixed_join (b:=4621) h79_80 h80_81
private theorem h78_81 : Mixed 4603 4622 := mixed_join (b:=4604) h78_79 h79_81
private theorem h81_82 : Mixed 4622 4637 := g4621
private theorem h82_83 : Mixed 4637 4638 := r4637
private theorem h83_84 : Mixed 4638 4639 := g4637
private theorem h82_84 : Mixed 4637 4639 := mixed_join (b:=4638) h82_83 h83_84
private theorem h81_84 : Mixed 4622 4639 := mixed_join (b:=4637) h81_82 h82_84
private theorem h78_84 : Mixed 4603 4639 := mixed_join (b:=4622) h78_81 h81_84
private theorem h72_84 : Mixed 4583 4639 := mixed_join (b:=4603) h72_78 h78_84
private theorem h84_85 : Mixed 4639 4640 := r4639
private theorem h85_86 : Mixed 4640 4643 := g4639
private theorem h86_87 : Mixed 4643 4644 := r4643
private theorem h85_87 : Mixed 4640 4644 := mixed_join (b:=4643) h85_86 h86_87
private theorem h84_87 : Mixed 4639 4644 := mixed_join (b:=4640) h84_85 h85_87
private theorem h87_88 : Mixed 4644 4649 := g4643
private theorem h88_89 : Mixed 4649 4650 := r4649
private theorem h89_90 : Mixed 4650 4651 := g4649
private theorem h88_90 : Mixed 4649 4651 := mixed_join (b:=4650) h88_89 h89_90
private theorem h87_90 : Mixed 4644 4651 := mixed_join (b:=4649) h87_88 h88_90
private theorem h84_90 : Mixed 4639 4651 := mixed_join (b:=4644) h84_87 h87_90
private theorem h90_91 : Mixed 4651 4652 := r4651
private theorem h91_92 : Mixed 4652 4657 := g4651
private theorem h92_93 : Mixed 4657 4658 := r4657
private theorem h91_93 : Mixed 4652 4658 := mixed_join (b:=4657) h91_92 h92_93
private theorem h90_93 : Mixed 4651 4658 := mixed_join (b:=4652) h90_91 h91_93
private theorem h93_94 : Mixed 4658 4663 := g4657
private theorem h94_95 : Mixed 4663 4664 := r4663
private theorem h95_96 : Mixed 4664 4673 := g4663
private theorem h94_96 : Mixed 4663 4673 := mixed_join (b:=4664) h94_95 h95_96
private theorem h93_96 : Mixed 4658 4673 := mixed_join (b:=4663) h93_94 h94_96
private theorem h90_96 : Mixed 4651 4673 := mixed_join (b:=4658) h90_93 h93_96
private theorem h84_96 : Mixed 4639 4673 := mixed_join (b:=4651) h84_90 h90_96
private theorem h72_96 : Mixed 4583 4673 := mixed_join (b:=4639) h72_84 h84_96
private theorem h48_96 : Mixed 4483 4673 := mixed_join (b:=4583) h48_72 h72_96
private theorem h0_96 : Mixed 4261 4673 := mixed_join (b:=4483) h0_48 h48_96
public theorem rows : Mixed 4261 4673 := h0_96
end ButheNumeric.Rect.RectGroup013
