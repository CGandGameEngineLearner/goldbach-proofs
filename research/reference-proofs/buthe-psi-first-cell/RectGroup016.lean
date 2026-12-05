module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup016
private theorem s5483x0_1 : Sum (candidate 5483) 1 192 2695 := checked (by decide +kernel)
private theorem s5483x1_2 : Sum (candidate 5483) 193 192 (-6026) := checked (by decide +kernel)
private theorem s5483x2_3 : Sum (candidate 5483) 385 177 (-4869) := checked (by decide +kernel)
private theorem s5483x1_3 : Sum (candidate 5483) 193 369 (-10895) := join (a:=193) (n:=192) (m:=177) (z:=(-6026)) (w:=(-4869)) s5483x1_2 s5483x2_3
private theorem s5483x0_3 : Sum (candidate 5483) 1 561 (-8200) := join (a:=1) (n:=192) (m:=369) (z:=2695) (w:=(-10895)) s5483x0_1 s5483x1_3
private theorem p5483x0_1 : Sum (page 5483) 0 32 168011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5483x1_2 : Sum (page 5483) 32 32 (-135366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5483x0_2 : Sum (page 5483) 0 64 32645 := join (a:=0) (n:=32) (m:=32) (z:=168011) (w:=(-135366)) p5483x0_1 p5483x1_2
private theorem p5483x2_3 : Sum (page 5483) 64 32 (-172965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5483x3_4 : Sum (page 5483) 96 32 122725 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5483x4_5 : Sum (page 5483) 128 32 18225 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5483x3_5 : Sum (page 5483) 96 64 140950 := join (a:=96) (n:=32) (m:=32) (z:=122725) (w:=18225) p5483x3_4 p5483x4_5
private theorem p5483x2_5 : Sum (page 5483) 64 96 (-32015) := join (a:=64) (n:=32) (m:=64) (z:=(-172965)) (w:=140950) p5483x2_3 p5483x3_5
private theorem p5483x0_5 : Sum (page 5483) 0 160 630 := join (a:=0) (n:=64) (m:=96) (z:=32645) (w:=(-32015)) p5483x0_2 p5483x2_5
private theorem p5483x5_6 : Sum (page 5483) 160 32 5890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5483x6_7 : Sum (page 5483) 192 32 (-79834) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5483x5_7 : Sum (page 5483) 160 64 (-73944) := join (a:=160) (n:=32) (m:=32) (z:=5890) (w:=(-79834)) p5483x5_6 p5483x6_7
private theorem p5483x7_8 : Sum (page 5483) 224 32 88161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5483x8_9 : Sum (page 5483) 256 32 71634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5483x9_10 : Sum (page 5483) 288 29 (-112501) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5483x8_10 : Sum (page 5483) 256 61 (-40867) := join (a:=256) (n:=32) (m:=29) (z:=71634) (w:=(-112501)) p5483x8_9 p5483x9_10
private theorem p5483x7_10 : Sum (page 5483) 224 93 47294 := join (a:=224) (n:=32) (m:=61) (z:=88161) (w:=(-40867)) p5483x7_8 p5483x8_10
private theorem p5483x5_10 : Sum (page 5483) 160 157 (-26650) := join (a:=160) (n:=64) (m:=93) (z:=(-73944)) (w:=47294) p5483x5_7 p5483x7_10
private theorem p5483x0_10 : Sum (page 5483) 0 317 (-26020) := join (a:=0) (n:=160) (m:=157) (z:=630) (w:=(-26650)) p5483x0_5 p5483x5_10
private theorem r5483 : Mixed 5483 5484 := rect_one (certify (K:=561) (blocks:=317) (s:=(-8200)) (t:=(-26020)) (by decide +kernel) s5483x0_3 p5483x0_10 (by decide +kernel))
private theorem g5483 : Mixed 5484 5501 := from_sparse (skip_interval (n:=17) (w:=0x4048082e08028080604098081610018080a04) (by decide +kernel))
private theorem s5501x0_1 : Sum (candidate 5501) 1 192 2211 := checked (by decide +kernel)
private theorem s5501x1_2 : Sum (candidate 5501) 193 192 (-5455) := checked (by decide +kernel)
private theorem s5501x2_3 : Sum (candidate 5501) 385 177 (-4941) := checked (by decide +kernel)
private theorem s5501x1_3 : Sum (candidate 5501) 193 369 (-10396) := join (a:=193) (n:=192) (m:=177) (z:=(-5455)) (w:=(-4941)) s5501x1_2 s5501x2_3
private theorem s5501x0_3 : Sum (candidate 5501) 1 561 (-8185) := join (a:=1) (n:=192) (m:=369) (z:=2211) (w:=(-10396)) s5501x0_1 s5501x1_3
private theorem p5501x0_1 : Sum (page 5501) 0 32 167476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5501x1_2 : Sum (page 5501) 32 32 (-134935) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5501x0_2 : Sum (page 5501) 0 64 32541 := join (a:=0) (n:=32) (m:=32) (z:=167476) (w:=(-134935)) p5501x0_1 p5501x1_2
private theorem p5501x2_3 : Sum (page 5501) 64 32 (-172409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5501x3_4 : Sum (page 5501) 96 32 122321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5501x4_5 : Sum (page 5501) 128 32 18162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5501x3_5 : Sum (page 5501) 96 64 140483 := join (a:=96) (n:=32) (m:=32) (z:=122321) (w:=18162) p5501x3_4 p5501x4_5
private theorem p5501x2_5 : Sum (page 5501) 64 96 (-31926) := join (a:=64) (n:=32) (m:=64) (z:=(-172409)) (w:=140483) p5501x2_3 p5501x3_5
private theorem p5501x0_5 : Sum (page 5501) 0 160 615 := join (a:=0) (n:=64) (m:=96) (z:=32541) (w:=(-31926)) p5501x0_2 p5501x2_5
private theorem p5501x5_6 : Sum (page 5501) 160 32 5853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5501x6_7 : Sum (page 5501) 192 32 (-79592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5501x5_7 : Sum (page 5501) 160 64 (-73739) := join (a:=160) (n:=32) (m:=32) (z:=5853) (w:=(-79592)) p5501x5_6 p5501x6_7
private theorem p5501x7_8 : Sum (page 5501) 224 32 87925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5501x8_9 : Sum (page 5501) 256 32 71394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5501x9_10 : Sum (page 5501) 288 28 (-86424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5501x8_10 : Sum (page 5501) 256 60 (-15030) := join (a:=256) (n:=32) (m:=28) (z:=71394) (w:=(-86424)) p5501x8_9 p5501x9_10
private theorem p5501x7_10 : Sum (page 5501) 224 92 72895 := join (a:=224) (n:=32) (m:=60) (z:=87925) (w:=(-15030)) p5501x7_8 p5501x8_10
private theorem p5501x5_10 : Sum (page 5501) 160 156 (-844) := join (a:=160) (n:=64) (m:=92) (z:=(-73739)) (w:=72895) p5501x5_7 p5501x7_10
private theorem p5501x0_10 : Sum (page 5501) 0 316 (-229) := join (a:=0) (n:=160) (m:=156) (z:=615) (w:=(-844)) p5501x0_5 p5501x5_10
private theorem r5501 : Mixed 5501 5502 := rect_one (certify (K:=561) (blocks:=316) (s:=(-8185)) (t:=(-229)) (by decide +kernel) s5501x0_3 p5501x0_10 (by decide +kernel))
private theorem g5501 : Mixed 5502 5503 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s5503x0_1 : Sum (candidate 5503) 1 192 2407 := checked (by decide +kernel)
private theorem s5503x1_2 : Sum (candidate 5503) 193 192 (-5538) := checked (by decide +kernel)
private theorem s5503x2_3 : Sum (candidate 5503) 385 177 (-5080) := checked (by decide +kernel)
private theorem s5503x1_3 : Sum (candidate 5503) 193 369 (-10618) := join (a:=193) (n:=192) (m:=177) (z:=(-5538)) (w:=(-5080)) s5503x1_2 s5503x2_3
private theorem s5503x0_3 : Sum (candidate 5503) 1 561 (-8211) := join (a:=1) (n:=192) (m:=369) (z:=2407) (w:=(-10618)) s5503x0_1 s5503x1_3
private theorem p5503x0_1 : Sum (page 5503) 0 32 167369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5503x1_2 : Sum (page 5503) 32 32 (-134914) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5503x0_2 : Sum (page 5503) 0 64 32455 := join (a:=0) (n:=32) (m:=32) (z:=167369) (w:=(-134914)) p5503x0_1 p5503x1_2
private theorem p5503x2_3 : Sum (page 5503) 64 32 (-172342) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5503x3_4 : Sum (page 5503) 96 32 122270 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5503x4_5 : Sum (page 5503) 128 32 18178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5503x3_5 : Sum (page 5503) 96 64 140448 := join (a:=96) (n:=32) (m:=32) (z:=122270) (w:=18178) p5503x3_4 p5503x4_5
private theorem p5503x2_5 : Sum (page 5503) 64 96 (-31894) := join (a:=64) (n:=32) (m:=64) (z:=(-172342)) (w:=140448) p5503x2_3 p5503x3_5
private theorem p5503x0_5 : Sum (page 5503) 0 160 561 := join (a:=0) (n:=64) (m:=96) (z:=32455) (w:=(-31894)) p5503x0_2 p5503x2_5
private theorem p5503x5_6 : Sum (page 5503) 160 32 5929 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5503x6_7 : Sum (page 5503) 192 32 (-79561) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5503x5_7 : Sum (page 5503) 160 64 (-73632) := join (a:=160) (n:=32) (m:=32) (z:=5929) (w:=(-79561)) p5503x5_6 p5503x6_7
private theorem p5503x7_8 : Sum (page 5503) 224 32 87801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5503x8_9 : Sum (page 5503) 256 32 71330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5503x9_10 : Sum (page 5503) 288 28 (-86263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5503x8_10 : Sum (page 5503) 256 60 (-14933) := join (a:=256) (n:=32) (m:=28) (z:=71330) (w:=(-86263)) p5503x8_9 p5503x9_10
private theorem p5503x7_10 : Sum (page 5503) 224 92 72868 := join (a:=224) (n:=32) (m:=60) (z:=87801) (w:=(-14933)) p5503x7_8 p5503x8_10
private theorem p5503x5_10 : Sum (page 5503) 160 156 (-764) := join (a:=160) (n:=64) (m:=92) (z:=(-73632)) (w:=72868) p5503x5_7 p5503x7_10
private theorem p5503x0_10 : Sum (page 5503) 0 316 (-203) := join (a:=0) (n:=160) (m:=156) (z:=561) (w:=(-764)) p5503x0_5 p5503x5_10
private theorem r5503 : Mixed 5503 5504 := rect_one (certify (K:=561) (blocks:=316) (s:=(-8211)) (t:=(-203)) (by decide +kernel) s5503x0_3 p5503x0_10 (by decide +kernel))
private theorem g5503 : Mixed 5504 5507 := from_sparse (skip_interval (n:=3) (w:=0x8062b) (by decide +kernel))
private theorem s5507x0_1 : Sum (candidate 5507) 1 192 2788 := checked (by decide +kernel)
private theorem s5507x1_2 : Sum (candidate 5507) 193 192 (-5779) := checked (by decide +kernel)
private theorem s5507x2_3 : Sum (candidate 5507) 385 177 (-5155) := checked (by decide +kernel)
private theorem s5507x1_3 : Sum (candidate 5507) 193 369 (-10934) := join (a:=193) (n:=192) (m:=177) (z:=(-5779)) (w:=(-5155)) s5507x1_2 s5507x2_3
private theorem s5507x0_3 : Sum (candidate 5507) 1 561 (-8146) := join (a:=1) (n:=192) (m:=369) (z:=2788) (w:=(-10934)) s5507x0_1 s5507x1_3
private theorem p5507x0_1 : Sum (page 5507) 0 32 167238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5507x1_2 : Sum (page 5507) 32 32 (-134787) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5507x0_2 : Sum (page 5507) 0 64 32451 := join (a:=0) (n:=32) (m:=32) (z:=167238) (w:=(-134787)) p5507x0_1 p5507x1_2
private theorem p5507x2_3 : Sum (page 5507) 64 32 (-172205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5507x3_4 : Sum (page 5507) 96 32 122187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5507x4_5 : Sum (page 5507) 128 32 18155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5507x3_5 : Sum (page 5507) 96 64 140342 := join (a:=96) (n:=32) (m:=32) (z:=122187) (w:=18155) p5507x3_4 p5507x4_5
private theorem p5507x2_5 : Sum (page 5507) 64 96 (-31863) := join (a:=64) (n:=32) (m:=64) (z:=(-172205)) (w:=140342) p5507x2_3 p5507x3_5
private theorem p5507x0_5 : Sum (page 5507) 0 160 588 := join (a:=0) (n:=64) (m:=96) (z:=32451) (w:=(-31863)) p5507x0_2 p5507x2_5
private theorem p5507x5_6 : Sum (page 5507) 160 32 5829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5507x6_7 : Sum (page 5507) 192 32 (-79505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5507x5_7 : Sum (page 5507) 160 64 (-73676) := join (a:=160) (n:=32) (m:=32) (z:=5829) (w:=(-79505)) p5507x5_6 p5507x6_7
private theorem p5507x7_8 : Sum (page 5507) 224 32 87842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5507x8_9 : Sum (page 5507) 256 32 71263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5507x9_10 : Sum (page 5507) 288 28 (-86285) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5507x8_10 : Sum (page 5507) 256 60 (-15022) := join (a:=256) (n:=32) (m:=28) (z:=71263) (w:=(-86285)) p5507x8_9 p5507x9_10
private theorem p5507x7_10 : Sum (page 5507) 224 92 72820 := join (a:=224) (n:=32) (m:=60) (z:=87842) (w:=(-15022)) p5507x7_8 p5507x8_10
private theorem p5507x5_10 : Sum (page 5507) 160 156 (-856) := join (a:=160) (n:=64) (m:=92) (z:=(-73676)) (w:=72820) p5507x5_7 p5507x7_10
private theorem p5507x0_10 : Sum (page 5507) 0 316 (-268) := join (a:=0) (n:=160) (m:=156) (z:=588) (w:=(-856)) p5507x0_5 p5507x5_10
private theorem r5507 : Mixed 5507 5508 := rect_one (certify (K:=561) (blocks:=316) (s:=(-8146)) (t:=(-268)) (by decide +kernel) s5507x0_3 p5507x0_10 (by decide +kernel))
private theorem g5507 : Mixed 5508 5519 := from_sparse (skip_interval (n:=11) (w:=0x81204028084a08018080e04) (by decide +kernel))
private theorem s5519x0_1 : Sum (candidate 5519) 1 192 2485 := checked (by decide +kernel)
private theorem s5519x1_2 : Sum (candidate 5519) 193 192 (-5279) := checked (by decide +kernel)
private theorem s5519x2_3 : Sum (candidate 5519) 385 175 (-5145) := checked (by decide +kernel)
private theorem s5519x1_3 : Sum (candidate 5519) 193 367 (-10424) := join (a:=193) (n:=192) (m:=175) (z:=(-5279)) (w:=(-5145)) s5519x1_2 s5519x2_3
private theorem s5519x0_3 : Sum (candidate 5519) 1 559 (-7939) := join (a:=1) (n:=192) (m:=367) (z:=2485) (w:=(-10424)) s5519x0_1 s5519x1_3
private theorem p5519x0_1 : Sum (page 5519) 0 32 166869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5519x1_2 : Sum (page 5519) 32 32 (-134542) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5519x0_2 : Sum (page 5519) 0 64 32327 := join (a:=0) (n:=32) (m:=32) (z:=166869) (w:=(-134542)) p5519x0_1 p5519x1_2
private theorem p5519x2_3 : Sum (page 5519) 64 32 (-171824) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5519x3_4 : Sum (page 5519) 96 32 121899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5519x4_5 : Sum (page 5519) 128 32 18119 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5519x3_5 : Sum (page 5519) 96 64 140018 := join (a:=96) (n:=32) (m:=32) (z:=121899) (w:=18119) p5519x3_4 p5519x4_5
private theorem p5519x2_5 : Sum (page 5519) 64 96 (-31806) := join (a:=64) (n:=32) (m:=64) (z:=(-171824)) (w:=140018) p5519x2_3 p5519x3_5
private theorem p5519x0_5 : Sum (page 5519) 0 160 521 := join (a:=0) (n:=64) (m:=96) (z:=32327) (w:=(-31806)) p5519x0_2 p5519x2_5
private theorem p5519x5_6 : Sum (page 5519) 160 32 5908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5519x6_7 : Sum (page 5519) 192 32 (-79366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5519x5_7 : Sum (page 5519) 160 64 (-73458) := join (a:=160) (n:=32) (m:=32) (z:=5908) (w:=(-79366)) p5519x5_6 p5519x6_7
private theorem p5519x7_8 : Sum (page 5519) 224 32 87534 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5519x8_9 : Sum (page 5519) 256 32 71129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5519x9_10 : Sum (page 5519) 288 28 (-86171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5519x8_10 : Sum (page 5519) 256 60 (-15042) := join (a:=256) (n:=32) (m:=28) (z:=71129) (w:=(-86171)) p5519x8_9 p5519x9_10
private theorem p5519x7_10 : Sum (page 5519) 224 92 72492 := join (a:=224) (n:=32) (m:=60) (z:=87534) (w:=(-15042)) p5519x7_8 p5519x8_10
private theorem p5519x5_10 : Sum (page 5519) 160 156 (-966) := join (a:=160) (n:=64) (m:=92) (z:=(-73458)) (w:=72492) p5519x5_7 p5519x7_10
private theorem p5519x0_10 : Sum (page 5519) 0 316 (-445) := join (a:=0) (n:=160) (m:=156) (z:=521) (w:=(-966)) p5519x0_5 p5519x5_10
private theorem r5519 : Mixed 5519 5520 := rect_one (certify (K:=559) (blocks:=316) (s:=(-7939)) (t:=(-445)) (by decide +kernel) s5519x0_3 p5519x0_10 (by decide +kernel))
private theorem g5519 : Mixed 5520 5521 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s5521x0_1 : Sum (candidate 5521) 1 192 2191 := checked (by decide +kernel)
private theorem s5521x1_2 : Sum (candidate 5521) 193 192 (-5225) := checked (by decide +kernel)
private theorem s5521x2_3 : Sum (candidate 5521) 385 175 (-5079) := checked (by decide +kernel)
private theorem s5521x1_3 : Sum (candidate 5521) 193 367 (-10304) := join (a:=193) (n:=192) (m:=175) (z:=(-5225)) (w:=(-5079)) s5521x1_2 s5521x2_3
private theorem s5521x0_3 : Sum (candidate 5521) 1 559 (-8113) := join (a:=1) (n:=192) (m:=367) (z:=2191) (w:=(-10304)) s5521x0_1 s5521x1_3
private theorem p5521x0_1 : Sum (page 5521) 0 32 166831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5521x1_2 : Sum (page 5521) 32 32 (-134471) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5521x0_2 : Sum (page 5521) 0 64 32360 := join (a:=0) (n:=32) (m:=32) (z:=166831) (w:=(-134471)) p5521x0_1 p5521x1_2
private theorem p5521x2_3 : Sum (page 5521) 64 32 (-171741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5521x3_4 : Sum (page 5521) 96 32 121851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5521x4_5 : Sum (page 5521) 128 32 18059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5521x3_5 : Sum (page 5521) 96 64 139910 := join (a:=96) (n:=32) (m:=32) (z:=121851) (w:=18059) p5521x3_4 p5521x4_5
private theorem p5521x2_5 : Sum (page 5521) 64 96 (-31831) := join (a:=64) (n:=32) (m:=64) (z:=(-171741)) (w:=139910) p5521x2_3 p5521x3_5
private theorem p5521x0_5 : Sum (page 5521) 0 160 529 := join (a:=0) (n:=64) (m:=96) (z:=32360) (w:=(-31831)) p5521x0_2 p5521x2_5
private theorem p5521x5_6 : Sum (page 5521) 160 32 5925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5521x6_7 : Sum (page 5521) 192 32 (-79257) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5521x5_7 : Sum (page 5521) 160 64 (-73332) := join (a:=160) (n:=32) (m:=32) (z:=5925) (w:=(-79257)) p5521x5_6 p5521x6_7
private theorem p5521x7_8 : Sum (page 5521) 224 32 87505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5521x8_9 : Sum (page 5521) 256 32 71034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5521x9_10 : Sum (page 5521) 288 28 (-86007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5521x8_10 : Sum (page 5521) 256 60 (-14973) := join (a:=256) (n:=32) (m:=28) (z:=71034) (w:=(-86007)) p5521x8_9 p5521x9_10
private theorem p5521x7_10 : Sum (page 5521) 224 92 72532 := join (a:=224) (n:=32) (m:=60) (z:=87505) (w:=(-14973)) p5521x7_8 p5521x8_10
private theorem p5521x5_10 : Sum (page 5521) 160 156 (-800) := join (a:=160) (n:=64) (m:=92) (z:=(-73332)) (w:=72532) p5521x5_7 p5521x7_10
private theorem p5521x0_10 : Sum (page 5521) 0 316 (-271) := join (a:=0) (n:=160) (m:=156) (z:=529) (w:=(-800)) p5521x0_5 p5521x5_10
private theorem r5521 : Mixed 5521 5522 := rect_one (certify (K:=559) (blocks:=316) (s:=(-8113)) (t:=(-271)) (by decide +kernel) s5521x0_3 p5521x0_10 (by decide +kernel))
private theorem g5521 : Mixed 5522 5527 := from_sparse (skip_interval (n:=5) (w:=0x20c8100602) (by decide +kernel))
private theorem s5527x0_1 : Sum (candidate 5527) 1 192 2165 := checked (by decide +kernel)
private theorem s5527x1_2 : Sum (candidate 5527) 193 192 (-5108) := checked (by decide +kernel)
private theorem s5527x2_3 : Sum (candidate 5527) 385 175 (-5124) := checked (by decide +kernel)
private theorem s5527x1_3 : Sum (candidate 5527) 193 367 (-10232) := join (a:=193) (n:=192) (m:=175) (z:=(-5108)) (w:=(-5124)) s5527x1_2 s5527x2_3
private theorem s5527x0_3 : Sum (candidate 5527) 1 559 (-8067) := join (a:=1) (n:=192) (m:=367) (z:=2165) (w:=(-10232)) s5527x0_1 s5527x1_3
private theorem p5527x0_1 : Sum (page 5527) 0 32 166697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5527x1_2 : Sum (page 5527) 32 32 (-134280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5527x0_2 : Sum (page 5527) 0 64 32417 := join (a:=0) (n:=32) (m:=32) (z:=166697) (w:=(-134280)) p5527x0_1 p5527x1_2
private theorem p5527x2_3 : Sum (page 5527) 64 32 (-171601) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5527x3_4 : Sum (page 5527) 96 32 121650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5527x4_5 : Sum (page 5527) 128 32 18096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5527x3_5 : Sum (page 5527) 96 64 139746 := join (a:=96) (n:=32) (m:=32) (z:=121650) (w:=18096) p5527x3_4 p5527x4_5
private theorem p5527x2_5 : Sum (page 5527) 64 96 (-31855) := join (a:=64) (n:=32) (m:=64) (z:=(-171601)) (w:=139746) p5527x2_3 p5527x3_5
private theorem p5527x0_5 : Sum (page 5527) 0 160 562 := join (a:=0) (n:=64) (m:=96) (z:=32417) (w:=(-31855)) p5527x0_2 p5527x2_5
private theorem p5527x5_6 : Sum (page 5527) 160 32 5894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5527x6_7 : Sum (page 5527) 192 32 (-79190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5527x5_7 : Sum (page 5527) 160 64 (-73296) := join (a:=160) (n:=32) (m:=32) (z:=5894) (w:=(-79190)) p5527x5_6 p5527x6_7
private theorem p5527x7_8 : Sum (page 5527) 224 32 87379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5527x8_9 : Sum (page 5527) 256 32 71022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5527x9_10 : Sum (page 5527) 288 28 (-85984) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5527x8_10 : Sum (page 5527) 256 60 (-14962) := join (a:=256) (n:=32) (m:=28) (z:=71022) (w:=(-85984)) p5527x8_9 p5527x9_10
private theorem p5527x7_10 : Sum (page 5527) 224 92 72417 := join (a:=224) (n:=32) (m:=60) (z:=87379) (w:=(-14962)) p5527x7_8 p5527x8_10
private theorem p5527x5_10 : Sum (page 5527) 160 156 (-879) := join (a:=160) (n:=64) (m:=92) (z:=(-73296)) (w:=72417) p5527x5_7 p5527x7_10
private theorem p5527x0_10 : Sum (page 5527) 0 316 (-317) := join (a:=0) (n:=160) (m:=156) (z:=562) (w:=(-879)) p5527x0_5 p5527x5_10
private theorem r5527 : Mixed 5527 5528 := rect_one (certify (K:=559) (blocks:=316) (s:=(-8067)) (t:=(-317)) (by decide +kernel) s5527x0_3 p5527x0_10 (by decide +kernel))
private theorem g5527 : Mixed 5528 5531 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s5531x0_1 : Sum (candidate 5531) 1 192 2291 := checked (by decide +kernel)
private theorem s5531x1_2 : Sum (candidate 5531) 193 192 (-5225) := checked (by decide +kernel)
private theorem s5531x2_3 : Sum (candidate 5531) 385 174 (-5227) := checked (by decide +kernel)
private theorem s5531x1_3 : Sum (candidate 5531) 193 366 (-10452) := join (a:=193) (n:=192) (m:=174) (z:=(-5225)) (w:=(-5227)) s5531x1_2 s5531x2_3
private theorem s5531x0_3 : Sum (candidate 5531) 1 558 (-8161) := join (a:=1) (n:=192) (m:=366) (z:=2291) (w:=(-10452)) s5531x0_1 s5531x1_3
private theorem p5531x0_1 : Sum (page 5531) 0 32 166520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5531x1_2 : Sum (page 5531) 32 32 (-134233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5531x0_2 : Sum (page 5531) 0 64 32287 := join (a:=0) (n:=32) (m:=32) (z:=166520) (w:=(-134233)) p5531x0_1 p5531x1_2
private theorem p5531x2_3 : Sum (page 5531) 64 32 (-171445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5531x3_4 : Sum (page 5531) 96 32 121689 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5531x4_5 : Sum (page 5531) 128 32 18047 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5531x3_5 : Sum (page 5531) 96 64 139736 := join (a:=96) (n:=32) (m:=32) (z:=121689) (w:=18047) p5531x3_4 p5531x4_5
private theorem p5531x2_5 : Sum (page 5531) 64 96 (-31709) := join (a:=64) (n:=32) (m:=64) (z:=(-171445)) (w:=139736) p5531x2_3 p5531x3_5
private theorem p5531x0_5 : Sum (page 5531) 0 160 578 := join (a:=0) (n:=64) (m:=96) (z:=32287) (w:=(-31709)) p5531x0_2 p5531x2_5
private theorem p5531x5_6 : Sum (page 5531) 160 32 5927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5531x6_7 : Sum (page 5531) 192 32 (-79231) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5531x5_7 : Sum (page 5531) 160 64 (-73304) := join (a:=160) (n:=32) (m:=32) (z:=5927) (w:=(-79231)) p5531x5_6 p5531x6_7
private theorem p5531x7_8 : Sum (page 5531) 224 32 87478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5531x8_9 : Sum (page 5531) 256 32 70909 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5531x9_10 : Sum (page 5531) 288 28 (-85869) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5531x8_10 : Sum (page 5531) 256 60 (-14960) := join (a:=256) (n:=32) (m:=28) (z:=70909) (w:=(-85869)) p5531x8_9 p5531x9_10
private theorem p5531x7_10 : Sum (page 5531) 224 92 72518 := join (a:=224) (n:=32) (m:=60) (z:=87478) (w:=(-14960)) p5531x7_8 p5531x8_10
private theorem p5531x5_10 : Sum (page 5531) 160 156 (-786) := join (a:=160) (n:=64) (m:=92) (z:=(-73304)) (w:=72518) p5531x5_7 p5531x7_10
private theorem p5531x0_10 : Sum (page 5531) 0 316 (-208) := join (a:=0) (n:=160) (m:=156) (z:=578) (w:=(-786)) p5531x0_5 p5531x5_10
private theorem r5531 : Mixed 5531 5532 := rect_one (certify (K:=558) (blocks:=316) (s:=(-8161)) (t:=(-208)) (by decide +kernel) s5531x0_3 p5531x0_10 (by decide +kernel))
private theorem g5531 : Mixed 5532 5557 := from_sparse (skip_interval (n:=25) (w:=0x4028081210038083e04018080a080b80806040e80862200d8081604) (by decide +kernel))
private theorem s5557x0_1 : Sum (candidate 5557) 1 192 2311 := checked (by decide +kernel)
private theorem s5557x1_2 : Sum (candidate 5557) 193 192 (-4641) := checked (by decide +kernel)
private theorem s5557x2_3 : Sum (candidate 5557) 385 173 (-5587) := checked (by decide +kernel)
private theorem s5557x1_3 : Sum (candidate 5557) 193 365 (-10228) := join (a:=193) (n:=192) (m:=173) (z:=(-4641)) (w:=(-5587)) s5557x1_2 s5557x2_3
private theorem s5557x0_3 : Sum (candidate 5557) 1 557 (-7917) := join (a:=1) (n:=192) (m:=365) (z:=2311) (w:=(-10228)) s5557x0_1 s5557x1_3
private theorem p5557x0_1 : Sum (page 5557) 0 32 165760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5557x1_2 : Sum (page 5557) 32 32 (-133546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5557x0_2 : Sum (page 5557) 0 64 32214 := join (a:=0) (n:=32) (m:=32) (z:=165760) (w:=(-133546)) p5557x0_1 p5557x1_2
private theorem p5557x2_3 : Sum (page 5557) 64 32 (-170707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5557x3_4 : Sum (page 5557) 96 32 121073 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5557x4_5 : Sum (page 5557) 128 32 18002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5557x3_5 : Sum (page 5557) 96 64 139075 := join (a:=96) (n:=32) (m:=32) (z:=121073) (w:=18002) p5557x3_4 p5557x4_5
private theorem p5557x2_5 : Sum (page 5557) 64 96 (-31632) := join (a:=64) (n:=32) (m:=64) (z:=(-170707)) (w:=139075) p5557x2_3 p5557x3_5
private theorem p5557x0_5 : Sum (page 5557) 0 160 582 := join (a:=0) (n:=64) (m:=96) (z:=32214) (w:=(-31632)) p5557x0_2 p5557x2_5
private theorem p5557x5_6 : Sum (page 5557) 160 32 5855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5557x6_7 : Sum (page 5557) 192 32 (-78846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5557x5_7 : Sum (page 5557) 160 64 (-72991) := join (a:=160) (n:=32) (m:=32) (z:=5855) (w:=(-78846)) p5557x5_6 p5557x6_7
private theorem p5557x7_8 : Sum (page 5557) 224 32 86886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5557x8_9 : Sum (page 5557) 256 32 70580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5557x9_10 : Sum (page 5557) 288 27 (-82709) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5557x8_10 : Sum (page 5557) 256 59 (-12129) := join (a:=256) (n:=32) (m:=27) (z:=70580) (w:=(-82709)) p5557x8_9 p5557x9_10
private theorem p5557x7_10 : Sum (page 5557) 224 91 74757 := join (a:=224) (n:=32) (m:=59) (z:=86886) (w:=(-12129)) p5557x7_8 p5557x8_10
private theorem p5557x5_10 : Sum (page 5557) 160 155 1766 := join (a:=160) (n:=64) (m:=91) (z:=(-72991)) (w:=74757) p5557x5_7 p5557x7_10
private theorem p5557x0_10 : Sum (page 5557) 0 315 2348 := join (a:=0) (n:=160) (m:=155) (z:=582) (w:=1766) p5557x0_5 p5557x5_10
private theorem r5557 : Mixed 5557 5558 := rect_one (certify (K:=557) (blocks:=315) (s:=(-7917)) (t:=2348) (by decide +kernel) s5557x0_3 p5557x0_10 (by decide +kernel))
private theorem g5557 : Mixed 5558 5563 := from_sparse (skip_interval (n:=5) (w:=0x2218200602) (by decide +kernel))
private theorem s5563x0_1 : Sum (candidate 5563) 1 192 2107 := checked (by decide +kernel)
private theorem s5563x1_2 : Sum (candidate 5563) 193 192 (-4765) := checked (by decide +kernel)
private theorem s5563x2_3 : Sum (candidate 5563) 385 173 (-5427) := checked (by decide +kernel)
private theorem s5563x1_3 : Sum (candidate 5563) 193 365 (-10192) := join (a:=193) (n:=192) (m:=173) (z:=(-4765)) (w:=(-5427)) s5563x1_2 s5563x2_3
private theorem s5563x0_3 : Sum (candidate 5563) 1 557 (-8085) := join (a:=1) (n:=192) (m:=365) (z:=2107) (w:=(-10192)) s5563x0_1 s5563x1_3
private theorem p5563x0_1 : Sum (page 5563) 0 32 165547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5563x1_2 : Sum (page 5563) 32 32 (-133445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5563x0_2 : Sum (page 5563) 0 64 32102 := join (a:=0) (n:=32) (m:=32) (z:=165547) (w:=(-133445)) p5563x0_1 p5563x1_2
private theorem p5563x2_3 : Sum (page 5563) 64 32 (-170423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5563x3_4 : Sum (page 5563) 96 32 120901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5563x4_5 : Sum (page 5563) 128 32 17908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5563x3_5 : Sum (page 5563) 96 64 138809 := join (a:=96) (n:=32) (m:=32) (z:=120901) (w:=17908) p5563x3_4 p5563x4_5
private theorem p5563x2_5 : Sum (page 5563) 64 96 (-31614) := join (a:=64) (n:=32) (m:=64) (z:=(-170423)) (w:=138809) p5563x2_3 p5563x3_5
private theorem p5563x0_5 : Sum (page 5563) 0 160 488 := join (a:=0) (n:=64) (m:=96) (z:=32102) (w:=(-31614)) p5563x0_2 p5563x2_5
private theorem p5563x5_6 : Sum (page 5563) 160 32 5841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5563x6_7 : Sum (page 5563) 192 32 (-78733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5563x5_7 : Sum (page 5563) 160 64 (-72892) := join (a:=160) (n:=32) (m:=32) (z:=5841) (w:=(-78733)) p5563x5_6 p5563x6_7
private theorem p5563x7_8 : Sum (page 5563) 224 32 86927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5563x8_9 : Sum (page 5563) 256 32 70585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5563x9_10 : Sum (page 5563) 288 27 (-82592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5563x8_10 : Sum (page 5563) 256 59 (-12007) := join (a:=256) (n:=32) (m:=27) (z:=70585) (w:=(-82592)) p5563x8_9 p5563x9_10
private theorem p5563x7_10 : Sum (page 5563) 224 91 74920 := join (a:=224) (n:=32) (m:=59) (z:=86927) (w:=(-12007)) p5563x7_8 p5563x8_10
private theorem p5563x5_10 : Sum (page 5563) 160 155 2028 := join (a:=160) (n:=64) (m:=91) (z:=(-72892)) (w:=74920) p5563x5_7 p5563x7_10
private theorem p5563x0_10 : Sum (page 5563) 0 315 2516 := join (a:=0) (n:=160) (m:=155) (z:=488) (w:=2028) p5563x0_5 p5563x5_10
private theorem r5563 : Mixed 5563 5564 := rect_one (certify (K:=557) (blocks:=315) (s:=(-8085)) (t:=2516) (by decide +kernel) s5563x0_3 p5563x0_10 (by decide +kernel))
private theorem g5563 : Mixed 5564 5569 := from_sparse (skip_interval (n:=5) (w:=0x40098080604) (by decide +kernel))
private theorem s5569x0_1 : Sum (candidate 5569) 1 192 2208 := checked (by decide +kernel)
private theorem s5569x1_2 : Sum (candidate 5569) 193 192 (-4439) := checked (by decide +kernel)
private theorem s5569x2_3 : Sum (candidate 5569) 385 172 (-5700) := checked (by decide +kernel)
private theorem s5569x1_3 : Sum (candidate 5569) 193 364 (-10139) := join (a:=193) (n:=192) (m:=172) (z:=(-4439)) (w:=(-5700)) s5569x1_2 s5569x2_3
private theorem s5569x0_3 : Sum (candidate 5569) 1 556 (-7931) := join (a:=1) (n:=192) (m:=364) (z:=2208) (w:=(-10139)) s5569x0_1 s5569x1_3
private theorem p5569x0_1 : Sum (page 5569) 0 32 165406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5569x1_2 : Sum (page 5569) 32 32 (-133335) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5569x0_2 : Sum (page 5569) 0 64 32071 := join (a:=0) (n:=32) (m:=32) (z:=165406) (w:=(-133335)) p5569x0_1 p5569x1_2
private theorem p5569x2_3 : Sum (page 5569) 64 32 (-170330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5569x3_4 : Sum (page 5569) 96 32 120770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5569x4_5 : Sum (page 5569) 128 32 17950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5569x3_5 : Sum (page 5569) 96 64 138720 := join (a:=96) (n:=32) (m:=32) (z:=120770) (w:=17950) p5569x3_4 p5569x4_5
private theorem p5569x2_5 : Sum (page 5569) 64 96 (-31610) := join (a:=64) (n:=32) (m:=64) (z:=(-170330)) (w:=138720) p5569x2_3 p5569x3_5
private theorem p5569x0_5 : Sum (page 5569) 0 160 461 := join (a:=0) (n:=64) (m:=96) (z:=32071) (w:=(-31610)) p5569x0_2 p5569x2_5
private theorem p5569x5_6 : Sum (page 5569) 160 32 5833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5569x6_7 : Sum (page 5569) 192 32 (-78638) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5569x5_7 : Sum (page 5569) 160 64 (-72805) := join (a:=160) (n:=32) (m:=32) (z:=5833) (w:=(-78638)) p5569x5_6 p5569x6_7
private theorem p5569x7_8 : Sum (page 5569) 224 32 86858 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5569x8_9 : Sum (page 5569) 256 32 70413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5569x9_10 : Sum (page 5569) 288 27 (-82555) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5569x8_10 : Sum (page 5569) 256 59 (-12142) := join (a:=256) (n:=32) (m:=27) (z:=70413) (w:=(-82555)) p5569x8_9 p5569x9_10
private theorem p5569x7_10 : Sum (page 5569) 224 91 74716 := join (a:=224) (n:=32) (m:=59) (z:=86858) (w:=(-12142)) p5569x7_8 p5569x8_10
private theorem p5569x5_10 : Sum (page 5569) 160 155 1911 := join (a:=160) (n:=64) (m:=91) (z:=(-72805)) (w:=74716) p5569x5_7 p5569x7_10
private theorem p5569x0_10 : Sum (page 5569) 0 315 2372 := join (a:=0) (n:=160) (m:=155) (z:=461) (w:=1911) p5569x0_5 p5569x5_10
private theorem r5569 : Mixed 5569 5570 := rect_one (certify (K:=556) (blocks:=315) (s:=(-7931)) (t:=2372) (by decide +kernel) s5569x0_3 p5569x0_10 (by decide +kernel))
private theorem g5569 : Mixed 5570 5573 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s5573x0_1 : Sum (candidate 5573) 1 192 1748 := checked (by decide +kernel)
private theorem s5573x1_2 : Sum (candidate 5573) 193 192 (-4141) := checked (by decide +kernel)
private theorem s5573x2_3 : Sum (candidate 5573) 385 174 (-5649) := checked (by decide +kernel)
private theorem s5573x1_3 : Sum (candidate 5573) 193 366 (-9790) := join (a:=193) (n:=192) (m:=174) (z:=(-4141)) (w:=(-5649)) s5573x1_2 s5573x2_3
private theorem s5573x0_3 : Sum (candidate 5573) 1 558 (-8042) := join (a:=1) (n:=192) (m:=366) (z:=1748) (w:=(-9790)) s5573x0_1 s5573x1_3
private theorem p5573x0_1 : Sum (page 5573) 0 32 165337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5573x1_2 : Sum (page 5573) 32 32 (-133216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5573x0_2 : Sum (page 5573) 0 64 32121 := join (a:=0) (n:=32) (m:=32) (z:=165337) (w:=(-133216)) p5573x0_1 p5573x1_2
private theorem p5573x2_3 : Sum (page 5573) 64 32 (-170146) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5573x3_4 : Sum (page 5573) 96 32 120643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5573x4_5 : Sum (page 5573) 128 32 17945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5573x3_5 : Sum (page 5573) 96 64 138588 := join (a:=96) (n:=32) (m:=32) (z:=120643) (w:=17945) p5573x3_4 p5573x4_5
private theorem p5573x2_5 : Sum (page 5573) 64 96 (-31558) := join (a:=64) (n:=32) (m:=64) (z:=(-170146)) (w:=138588) p5573x2_3 p5573x3_5
private theorem p5573x0_5 : Sum (page 5573) 0 160 563 := join (a:=0) (n:=64) (m:=96) (z:=32121) (w:=(-31558)) p5573x0_2 p5573x2_5
private theorem p5573x5_6 : Sum (page 5573) 160 32 5901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5573x6_7 : Sum (page 5573) 192 32 (-78640) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5573x5_7 : Sum (page 5573) 160 64 (-72739) := join (a:=160) (n:=32) (m:=32) (z:=5901) (w:=(-78640)) p5573x5_6 p5573x6_7
private theorem p5573x7_8 : Sum (page 5573) 224 32 86779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5573x8_9 : Sum (page 5573) 256 32 70389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5573x9_10 : Sum (page 5573) 288 26 (-57419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5573x8_10 : Sum (page 5573) 256 58 12970 := join (a:=256) (n:=32) (m:=26) (z:=70389) (w:=(-57419)) p5573x8_9 p5573x9_10
private theorem p5573x7_10 : Sum (page 5573) 224 90 99749 := join (a:=224) (n:=32) (m:=58) (z:=86779) (w:=12970) p5573x7_8 p5573x8_10
private theorem p5573x5_10 : Sum (page 5573) 160 154 27010 := join (a:=160) (n:=64) (m:=90) (z:=(-72739)) (w:=99749) p5573x5_7 p5573x7_10
private theorem p5573x0_10 : Sum (page 5573) 0 314 27573 := join (a:=0) (n:=160) (m:=154) (z:=563) (w:=27010) p5573x0_5 p5573x5_10
private theorem r5573 : Mixed 5573 5574 := rect_one (certify (K:=558) (blocks:=314) (s:=(-8042)) (t:=27573) (by decide +kernel) s5573x0_3 p5573x0_10 (by decide +kernel))
private theorem g5573 : Mixed 5574 5581 := from_sparse (skip_interval (n:=7) (w:=0x100e02018203202) (by decide +kernel))
private theorem s5581x0_1 : Sum (candidate 5581) 1 192 1776 := checked (by decide +kernel)
private theorem s5581x1_2 : Sum (candidate 5581) 193 192 (-4220) := checked (by decide +kernel)
private theorem s5581x2_3 : Sum (candidate 5581) 385 173 (-5681) := checked (by decide +kernel)
private theorem s5581x1_3 : Sum (candidate 5581) 193 365 (-9901) := join (a:=193) (n:=192) (m:=173) (z:=(-4220)) (w:=(-5681)) s5581x1_2 s5581x2_3
private theorem s5581x0_3 : Sum (candidate 5581) 1 557 (-8125) := join (a:=1) (n:=192) (m:=365) (z:=1776) (w:=(-9901)) s5581x0_1 s5581x1_3
private theorem p5581x0_1 : Sum (page 5581) 0 32 165064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5581x1_2 : Sum (page 5581) 32 32 (-133036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5581x0_2 : Sum (page 5581) 0 64 32028 := join (a:=0) (n:=32) (m:=32) (z:=165064) (w:=(-133036)) p5581x0_1 p5581x1_2
private theorem p5581x2_3 : Sum (page 5581) 64 32 (-169894) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5581x3_4 : Sum (page 5581) 96 32 120551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5581x4_5 : Sum (page 5581) 128 32 17952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5581x3_5 : Sum (page 5581) 96 64 138503 := join (a:=96) (n:=32) (m:=32) (z:=120551) (w:=17952) p5581x3_4 p5581x4_5
private theorem p5581x2_5 : Sum (page 5581) 64 96 (-31391) := join (a:=64) (n:=32) (m:=64) (z:=(-169894)) (w:=138503) p5581x2_3 p5581x3_5
private theorem p5581x0_5 : Sum (page 5581) 0 160 637 := join (a:=0) (n:=64) (m:=96) (z:=32028) (w:=(-31391)) p5581x0_2 p5581x2_5
private theorem p5581x5_6 : Sum (page 5581) 160 32 5815 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5581x6_7 : Sum (page 5581) 192 32 (-78507) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5581x5_7 : Sum (page 5581) 160 64 (-72692) := join (a:=160) (n:=32) (m:=32) (z:=5815) (w:=(-78507)) p5581x5_6 p5581x6_7
private theorem p5581x7_8 : Sum (page 5581) 224 32 86657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5581x8_9 : Sum (page 5581) 256 32 70326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5581x9_10 : Sum (page 5581) 288 26 (-57307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5581x8_10 : Sum (page 5581) 256 58 13019 := join (a:=256) (n:=32) (m:=26) (z:=70326) (w:=(-57307)) p5581x8_9 p5581x9_10
private theorem p5581x7_10 : Sum (page 5581) 224 90 99676 := join (a:=224) (n:=32) (m:=58) (z:=86657) (w:=13019) p5581x7_8 p5581x8_10
private theorem p5581x5_10 : Sum (page 5581) 160 154 26984 := join (a:=160) (n:=64) (m:=90) (z:=(-72692)) (w:=99676) p5581x5_7 p5581x7_10
private theorem p5581x0_10 : Sum (page 5581) 0 314 27621 := join (a:=0) (n:=160) (m:=154) (z:=637) (w:=26984) p5581x0_5 p5581x5_10
private theorem r5581 : Mixed 5581 5582 := rect_one (certify (K:=557) (blocks:=314) (s:=(-8125)) (t:=27621) (by decide +kernel) s5581x0_3 p5581x0_10 (by decide +kernel))
private theorem g5581 : Mixed 5582 5591 := from_sparse (skip_interval (n:=9) (w:=0x20b8104a02028400602) (by decide +kernel))
private theorem s5591x0_1 : Sum (candidate 5591) 1 192 1733 := checked (by decide +kernel)
private theorem s5591x1_2 : Sum (candidate 5591) 193 192 (-4051) := checked (by decide +kernel)
private theorem s5591x2_3 : Sum (candidate 5591) 385 172 (-5677) := checked (by decide +kernel)
private theorem s5591x1_3 : Sum (candidate 5591) 193 364 (-9728) := join (a:=193) (n:=192) (m:=172) (z:=(-4051)) (w:=(-5677)) s5591x1_2 s5591x2_3
private theorem s5591x0_3 : Sum (candidate 5591) 1 556 (-7995) := join (a:=1) (n:=192) (m:=364) (z:=1733) (w:=(-9728)) s5591x0_1 s5591x1_3
private theorem p5591x0_1 : Sum (page 5591) 0 32 164739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5591x1_2 : Sum (page 5591) 32 32 (-132718) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5591x0_2 : Sum (page 5591) 0 64 32021 := join (a:=0) (n:=32) (m:=32) (z:=164739) (w:=(-132718)) p5591x0_1 p5591x1_2
private theorem p5591x2_3 : Sum (page 5591) 64 32 (-169650) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5591x3_4 : Sum (page 5591) 96 32 120279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5591x4_5 : Sum (page 5591) 128 32 17894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5591x3_5 : Sum (page 5591) 96 64 138173 := join (a:=96) (n:=32) (m:=32) (z:=120279) (w:=17894) p5591x3_4 p5591x4_5
private theorem p5591x2_5 : Sum (page 5591) 64 96 (-31477) := join (a:=64) (n:=32) (m:=64) (z:=(-169650)) (w:=138173) p5591x2_3 p5591x3_5
private theorem p5591x0_5 : Sum (page 5591) 0 160 544 := join (a:=0) (n:=64) (m:=96) (z:=32021) (w:=(-31477)) p5591x0_2 p5591x2_5
private theorem p5591x5_6 : Sum (page 5591) 160 32 5848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5591x6_7 : Sum (page 5591) 192 32 (-78322) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5591x5_7 : Sum (page 5591) 160 64 (-72474) := join (a:=160) (n:=32) (m:=32) (z:=5848) (w:=(-78322)) p5591x5_6 p5591x6_7
private theorem p5591x7_8 : Sum (page 5591) 224 32 86401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5591x8_9 : Sum (page 5591) 256 32 70189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5591x9_10 : Sum (page 5591) 288 26 (-57204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5591x8_10 : Sum (page 5591) 256 58 12985 := join (a:=256) (n:=32) (m:=26) (z:=70189) (w:=(-57204)) p5591x8_9 p5591x9_10
private theorem p5591x7_10 : Sum (page 5591) 224 90 99386 := join (a:=224) (n:=32) (m:=58) (z:=86401) (w:=12985) p5591x7_8 p5591x8_10
private theorem p5591x5_10 : Sum (page 5591) 160 154 26912 := join (a:=160) (n:=64) (m:=90) (z:=(-72474)) (w:=99386) p5591x5_7 p5591x7_10
private theorem p5591x0_10 : Sum (page 5591) 0 314 27456 := join (a:=0) (n:=160) (m:=154) (z:=544) (w:=26912) p5591x0_5 p5591x5_10
private theorem r5591 : Mixed 5591 5592 := rect_one (certify (K:=556) (blocks:=314) (s:=(-7995)) (t:=27456) (by decide +kernel) s5591x0_3 p5591x0_10 (by decide +kernel))
private theorem g5591 : Mixed 5592 5623 := from_sparse (skip_interval (n:=31) (w:=0x80e040180852100280806040f8088e08048080a04068080620058083a04018080e08) (by decide +kernel))
private theorem s5623x0_1 : Sum (candidate 5623) 1 192 1304 := checked (by decide +kernel)
private theorem s5623x1_2 : Sum (candidate 5623) 193 192 (-2969) := checked (by decide +kernel)
private theorem s5623x2_3 : Sum (candidate 5623) 385 170 (-5997) := checked (by decide +kernel)
private theorem s5623x1_3 : Sum (candidate 5623) 193 362 (-8966) := join (a:=193) (n:=192) (m:=170) (z:=(-2969)) (w:=(-5997)) s5623x1_2 s5623x2_3
private theorem s5623x0_3 : Sum (candidate 5623) 1 554 (-7662) := join (a:=1) (n:=192) (m:=362) (z:=1304) (w:=(-8966)) s5623x0_1 s5623x1_3
private theorem p5623x0_1 : Sum (page 5623) 0 32 163816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5623x1_2 : Sum (page 5623) 32 32 (-131989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5623x0_2 : Sum (page 5623) 0 64 31827 := join (a:=0) (n:=32) (m:=32) (z:=163816) (w:=(-131989)) p5623x0_1 p5623x1_2
private theorem p5623x2_3 : Sum (page 5623) 64 32 (-168700) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5623x3_4 : Sum (page 5623) 96 32 119644 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5623x4_5 : Sum (page 5623) 128 32 17781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5623x3_5 : Sum (page 5623) 96 64 137425 := join (a:=96) (n:=32) (m:=32) (z:=119644) (w:=17781) p5623x3_4 p5623x4_5
private theorem p5623x2_5 : Sum (page 5623) 64 96 (-31275) := join (a:=64) (n:=32) (m:=64) (z:=(-168700)) (w:=137425) p5623x2_3 p5623x3_5
private theorem p5623x0_5 : Sum (page 5623) 0 160 552 := join (a:=0) (n:=64) (m:=96) (z:=31827) (w:=(-31275)) p5623x0_2 p5623x2_5
private theorem p5623x5_6 : Sum (page 5623) 160 32 5688 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5623x6_7 : Sum (page 5623) 192 32 (-77931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5623x5_7 : Sum (page 5623) 160 64 (-72243) := join (a:=160) (n:=32) (m:=32) (z:=5688) (w:=(-77931)) p5623x5_6 p5623x6_7
private theorem p5623x7_8 : Sum (page 5623) 224 32 85948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5623x8_9 : Sum (page 5623) 256 32 69730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5623x9_10 : Sum (page 5623) 288 25 (-48624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5623x8_10 : Sum (page 5623) 256 57 21106 := join (a:=256) (n:=32) (m:=25) (z:=69730) (w:=(-48624)) p5623x8_9 p5623x9_10
private theorem p5623x7_10 : Sum (page 5623) 224 89 107054 := join (a:=224) (n:=32) (m:=57) (z:=85948) (w:=21106) p5623x7_8 p5623x8_10
private theorem p5623x5_10 : Sum (page 5623) 160 153 34811 := join (a:=160) (n:=64) (m:=89) (z:=(-72243)) (w:=107054) p5623x5_7 p5623x7_10
private theorem p5623x0_10 : Sum (page 5623) 0 313 35363 := join (a:=0) (n:=160) (m:=153) (z:=552) (w:=34811) p5623x0_5 p5623x5_10
private theorem r5623 : Mixed 5623 5624 := rect_one (certify (K:=554) (blocks:=313) (s:=(-7662)) (t:=35363) (by decide +kernel) s5623x0_3 p5623x0_10 (by decide +kernel))
private theorem g5623 : Mixed 5624 5639 := from_sparse (skip_interval (n:=15) (w:=0x8060402808560b018081a04088081208) (by decide +kernel))
private theorem s5639x0_1 : Sum (candidate 5639) 1 192 1472 := checked (by decide +kernel)
private theorem s5639x1_2 : Sum (candidate 5639) 193 192 (-2984) := checked (by decide +kernel)
private theorem s5639x2_3 : Sum (candidate 5639) 385 169 (-6358) := checked (by decide +kernel)
private theorem s5639x1_3 : Sum (candidate 5639) 193 361 (-9342) := join (a:=193) (n:=192) (m:=169) (z:=(-2984)) (w:=(-6358)) s5639x1_2 s5639x2_3
private theorem s5639x0_3 : Sum (candidate 5639) 1 553 (-7870) := join (a:=1) (n:=192) (m:=361) (z:=1472) (w:=(-9342)) s5639x0_1 s5639x1_3
private theorem p5639x0_1 : Sum (page 5639) 0 32 163352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5639x1_2 : Sum (page 5639) 32 32 (-131644) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5639x0_2 : Sum (page 5639) 0 64 31708 := join (a:=0) (n:=32) (m:=32) (z:=163352) (w:=(-131644)) p5639x0_1 p5639x1_2
private theorem p5639x2_3 : Sum (page 5639) 64 32 (-168059) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5639x3_4 : Sum (page 5639) 96 32 119253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5639x4_5 : Sum (page 5639) 128 32 17691 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5639x3_5 : Sum (page 5639) 96 64 136944 := join (a:=96) (n:=32) (m:=32) (z:=119253) (w:=17691) p5639x3_4 p5639x4_5
private theorem p5639x2_5 : Sum (page 5639) 64 96 (-31115) := join (a:=64) (n:=32) (m:=64) (z:=(-168059)) (w:=136944) p5639x2_3 p5639x3_5
private theorem p5639x0_5 : Sum (page 5639) 0 160 593 := join (a:=0) (n:=64) (m:=96) (z:=31708) (w:=(-31115)) p5639x0_2 p5639x2_5
private theorem p5639x5_6 : Sum (page 5639) 160 32 5716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5639x6_7 : Sum (page 5639) 192 32 (-77623) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5639x5_7 : Sum (page 5639) 160 64 (-71907) := join (a:=160) (n:=32) (m:=32) (z:=5716) (w:=(-77623)) p5639x5_6 p5639x6_7
private theorem p5639x7_8 : Sum (page 5639) 224 32 85678 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5639x8_9 : Sum (page 5639) 256 32 69605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5639x9_10 : Sum (page 5639) 288 25 (-48448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5639x8_10 : Sum (page 5639) 256 57 21157 := join (a:=256) (n:=32) (m:=25) (z:=69605) (w:=(-48448)) p5639x8_9 p5639x9_10
private theorem p5639x7_10 : Sum (page 5639) 224 89 106835 := join (a:=224) (n:=32) (m:=57) (z:=85678) (w:=21157) p5639x7_8 p5639x8_10
private theorem p5639x5_10 : Sum (page 5639) 160 153 34928 := join (a:=160) (n:=64) (m:=89) (z:=(-71907)) (w:=106835) p5639x5_7 p5639x7_10
private theorem p5639x0_10 : Sum (page 5639) 0 313 35521 := join (a:=0) (n:=160) (m:=153) (z:=593) (w:=34928) p5639x0_5 p5639x5_10
private theorem r5639 : Mixed 5639 5640 := rect_one (certify (K:=553) (blocks:=313) (s:=(-7870)) (t:=35521) (by decide +kernel) s5639x0_3 p5639x0_10 (by decide +kernel))
private theorem g5639 : Mixed 5640 5641 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s5641x0_1 : Sum (candidate 5641) 1 192 1319 := checked (by decide +kernel)
private theorem s5641x1_2 : Sum (candidate 5641) 193 192 (-2708) := checked (by decide +kernel)
private theorem s5641x2_3 : Sum (candidate 5641) 385 169 (-6468) := checked (by decide +kernel)
private theorem s5641x1_3 : Sum (candidate 5641) 193 361 (-9176) := join (a:=193) (n:=192) (m:=169) (z:=(-2708)) (w:=(-6468)) s5641x1_2 s5641x2_3
private theorem s5641x0_3 : Sum (candidate 5641) 1 553 (-7857) := join (a:=1) (n:=192) (m:=361) (z:=1319) (w:=(-9176)) s5641x0_1 s5641x1_3
private theorem p5641x0_1 : Sum (page 5641) 0 32 163264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5641x1_2 : Sum (page 5641) 32 32 (-131563) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5641x0_2 : Sum (page 5641) 0 64 31701 := join (a:=0) (n:=32) (m:=32) (z:=163264) (w:=(-131563)) p5641x0_1 p5641x1_2
private theorem p5641x2_3 : Sum (page 5641) 64 32 (-168116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5641x3_4 : Sum (page 5641) 96 32 119249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5641x4_5 : Sum (page 5641) 128 32 17730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5641x3_5 : Sum (page 5641) 96 64 136979 := join (a:=96) (n:=32) (m:=32) (z:=119249) (w:=17730) p5641x3_4 p5641x4_5
private theorem p5641x2_5 : Sum (page 5641) 64 96 (-31137) := join (a:=64) (n:=32) (m:=64) (z:=(-168116)) (w:=136979) p5641x2_3 p5641x3_5
private theorem p5641x0_5 : Sum (page 5641) 0 160 564 := join (a:=0) (n:=64) (m:=96) (z:=31701) (w:=(-31137)) p5641x0_2 p5641x2_5
private theorem p5641x5_6 : Sum (page 5641) 160 32 5723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5641x6_7 : Sum (page 5641) 192 32 (-77609) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5641x5_7 : Sum (page 5641) 160 64 (-71886) := join (a:=160) (n:=32) (m:=32) (z:=5723) (w:=(-77609)) p5641x5_6 p5641x6_7
private theorem p5641x7_8 : Sum (page 5641) 224 32 85755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5641x8_9 : Sum (page 5641) 256 32 69530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5641x9_10 : Sum (page 5641) 288 25 (-48455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5641x8_10 : Sum (page 5641) 256 57 21075 := join (a:=256) (n:=32) (m:=25) (z:=69530) (w:=(-48455)) p5641x8_9 p5641x9_10
private theorem p5641x7_10 : Sum (page 5641) 224 89 106830 := join (a:=224) (n:=32) (m:=57) (z:=85755) (w:=21075) p5641x7_8 p5641x8_10
private theorem p5641x5_10 : Sum (page 5641) 160 153 34944 := join (a:=160) (n:=64) (m:=89) (z:=(-71886)) (w:=106830) p5641x5_7 p5641x7_10
private theorem p5641x0_10 : Sum (page 5641) 0 313 35508 := join (a:=0) (n:=160) (m:=153) (z:=564) (w:=34944) p5641x0_5 p5641x5_10
private theorem r5641 : Mixed 5641 5642 := rect_one (certify (K:=553) (blocks:=313) (s:=(-7857)) (t:=35508) (by decide +kernel) s5641x0_3 p5641x0_10 (by decide +kernel))
private theorem g5641 : Mixed 5642 5647 := from_sparse (skip_interval (n:=5) (w:=0x2028103602) (by decide +kernel))
private theorem s5647x0_1 : Sum (candidate 5647) 1 192 1006 := checked (by decide +kernel)
private theorem s5647x1_2 : Sum (candidate 5647) 193 192 (-2450) := checked (by decide +kernel)
private theorem s5647x2_3 : Sum (candidate 5647) 385 170 (-6342) := checked (by decide +kernel)
private theorem s5647x1_3 : Sum (candidate 5647) 193 362 (-8792) := join (a:=193) (n:=192) (m:=170) (z:=(-2450)) (w:=(-6342)) s5647x1_2 s5647x2_3
private theorem s5647x0_3 : Sum (candidate 5647) 1 554 (-7786) := join (a:=1) (n:=192) (m:=362) (z:=1006) (w:=(-8792)) s5647x0_1 s5647x1_3
private theorem p5647x0_1 : Sum (page 5647) 0 32 163097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5647x1_2 : Sum (page 5647) 32 32 (-131500) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5647x0_2 : Sum (page 5647) 0 64 31597 := join (a:=0) (n:=32) (m:=32) (z:=163097) (w:=(-131500)) p5647x0_1 p5647x1_2
private theorem p5647x2_3 : Sum (page 5647) 64 32 (-167924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5647x3_4 : Sum (page 5647) 96 32 119210 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5647x4_5 : Sum (page 5647) 128 32 17708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5647x3_5 : Sum (page 5647) 96 64 136918 := join (a:=96) (n:=32) (m:=32) (z:=119210) (w:=17708) p5647x3_4 p5647x4_5
private theorem p5647x2_5 : Sum (page 5647) 64 96 (-31006) := join (a:=64) (n:=32) (m:=64) (z:=(-167924)) (w:=136918) p5647x2_3 p5647x3_5
private theorem p5647x0_5 : Sum (page 5647) 0 160 591 := join (a:=0) (n:=64) (m:=96) (z:=31597) (w:=(-31006)) p5647x0_2 p5647x2_5
private theorem p5647x5_6 : Sum (page 5647) 160 32 5759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5647x6_7 : Sum (page 5647) 192 32 (-77495) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5647x5_7 : Sum (page 5647) 160 64 (-71736) := join (a:=160) (n:=32) (m:=32) (z:=5759) (w:=(-77495)) p5647x5_6 p5647x6_7
private theorem p5647x7_8 : Sum (page 5647) 224 32 85563 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5647x8_9 : Sum (page 5647) 256 32 69492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5647x9_10 : Sum (page 5647) 288 24 (-25709) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5647x8_10 : Sum (page 5647) 256 56 43783 := join (a:=256) (n:=32) (m:=24) (z:=69492) (w:=(-25709)) p5647x8_9 p5647x9_10
private theorem p5647x7_10 : Sum (page 5647) 224 88 129346 := join (a:=224) (n:=32) (m:=56) (z:=85563) (w:=43783) p5647x7_8 p5647x8_10
private theorem p5647x5_10 : Sum (page 5647) 160 152 57610 := join (a:=160) (n:=64) (m:=88) (z:=(-71736)) (w:=129346) p5647x5_7 p5647x7_10
private theorem p5647x0_10 : Sum (page 5647) 0 312 58201 := join (a:=0) (n:=160) (m:=152) (z:=591) (w:=57610) p5647x0_5 p5647x5_10
private theorem r5647 : Mixed 5647 5648 := rect_one (certify (K:=554) (blocks:=312) (s:=(-7786)) (t:=58201) (by decide +kernel) s5647x0_3 p5647x0_10 (by decide +kernel))
private theorem g5647 : Mixed 5648 5651 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s5651x0_1 : Sum (candidate 5651) 1 192 1154 := checked (by decide +kernel)
private theorem s5651x1_2 : Sum (candidate 5651) 193 192 (-2331) := checked (by decide +kernel)
private theorem s5651x2_3 : Sum (candidate 5651) 385 169 (-6408) := checked (by decide +kernel)
private theorem s5651x1_3 : Sum (candidate 5651) 193 361 (-8739) := join (a:=193) (n:=192) (m:=169) (z:=(-2331)) (w:=(-6408)) s5651x1_2 s5651x2_3
private theorem s5651x0_3 : Sum (candidate 5651) 1 553 (-7585) := join (a:=1) (n:=192) (m:=361) (z:=1154) (w:=(-8739)) s5651x0_1 s5651x1_3
private theorem p5651x0_1 : Sum (page 5651) 0 32 163018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5651x1_2 : Sum (page 5651) 32 32 (-131358) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5651x0_2 : Sum (page 5651) 0 64 31660 := join (a:=0) (n:=32) (m:=32) (z:=163018) (w:=(-131358)) p5651x0_1 p5651x1_2
private theorem p5651x2_3 : Sum (page 5651) 64 32 (-167885) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5651x3_4 : Sum (page 5651) 96 32 119095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5651x4_5 : Sum (page 5651) 128 32 17665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5651x3_5 : Sum (page 5651) 96 64 136760 := join (a:=96) (n:=32) (m:=32) (z:=119095) (w:=17665) p5651x3_4 p5651x4_5
private theorem p5651x2_5 : Sum (page 5651) 64 96 (-31125) := join (a:=64) (n:=32) (m:=64) (z:=(-167885)) (w:=136760) p5651x2_3 p5651x3_5
private theorem p5651x0_5 : Sum (page 5651) 0 160 535 := join (a:=0) (n:=64) (m:=96) (z:=31660) (w:=(-31125)) p5651x0_2 p5651x2_5
private theorem p5651x5_6 : Sum (page 5651) 160 32 5744 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5651x6_7 : Sum (page 5651) 192 32 (-77543) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5651x5_7 : Sum (page 5651) 160 64 (-71799) := join (a:=160) (n:=32) (m:=32) (z:=5744) (w:=(-77543)) p5651x5_6 p5651x6_7
private theorem p5651x7_8 : Sum (page 5651) 224 32 85537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5651x8_9 : Sum (page 5651) 256 32 69375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5651x9_10 : Sum (page 5651) 288 24 (-25739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5651x8_10 : Sum (page 5651) 256 56 43636 := join (a:=256) (n:=32) (m:=24) (z:=69375) (w:=(-25739)) p5651x8_9 p5651x9_10
private theorem p5651x7_10 : Sum (page 5651) 224 88 129173 := join (a:=224) (n:=32) (m:=56) (z:=85537) (w:=43636) p5651x7_8 p5651x8_10
private theorem p5651x5_10 : Sum (page 5651) 160 152 57374 := join (a:=160) (n:=64) (m:=88) (z:=(-71799)) (w:=129173) p5651x5_7 p5651x7_10
private theorem p5651x0_10 : Sum (page 5651) 0 312 57909 := join (a:=0) (n:=160) (m:=152) (z:=535) (w:=57374) p5651x0_5 p5651x5_10
private theorem r5651 : Mixed 5651 5652 := rect_one (certify (K:=553) (blocks:=312) (s:=(-7585)) (t:=57909) (by decide +kernel) s5651x0_3 p5651x0_10 (by decide +kernel))
private theorem g5651 : Mixed 5652 5653 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s5653x0_1 : Sum (candidate 5653) 1 192 1335 := checked (by decide +kernel)
private theorem s5653x1_2 : Sum (candidate 5653) 193 192 (-2529) := checked (by decide +kernel)
private theorem s5653x2_3 : Sum (candidate 5653) 385 169 (-6416) := checked (by decide +kernel)
private theorem s5653x1_3 : Sum (candidate 5653) 193 361 (-8945) := join (a:=193) (n:=192) (m:=169) (z:=(-2529)) (w:=(-6416)) s5653x1_2 s5653x2_3
private theorem s5653x0_3 : Sum (candidate 5653) 1 553 (-7610) := join (a:=1) (n:=192) (m:=361) (z:=1335) (w:=(-8945)) s5653x0_1 s5653x1_3
private theorem p5653x0_1 : Sum (page 5653) 0 32 162937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5653x1_2 : Sum (page 5653) 32 32 (-131317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5653x0_2 : Sum (page 5653) 0 64 31620 := join (a:=0) (n:=32) (m:=32) (z:=162937) (w:=(-131317)) p5653x0_1 p5653x1_2
private theorem p5653x2_3 : Sum (page 5653) 64 32 (-167762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5653x3_4 : Sum (page 5653) 96 32 118967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5653x4_5 : Sum (page 5653) 128 32 17617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5653x3_5 : Sum (page 5653) 96 64 136584 := join (a:=96) (n:=32) (m:=32) (z:=118967) (w:=17617) p5653x3_4 p5653x4_5
private theorem p5653x2_5 : Sum (page 5653) 64 96 (-31178) := join (a:=64) (n:=32) (m:=64) (z:=(-167762)) (w:=136584) p5653x2_3 p5653x3_5
private theorem p5653x0_5 : Sum (page 5653) 0 160 442 := join (a:=0) (n:=64) (m:=96) (z:=31620) (w:=(-31178)) p5653x0_2 p5653x2_5
private theorem p5653x5_6 : Sum (page 5653) 160 32 5747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5653x6_7 : Sum (page 5653) 192 32 (-77445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5653x5_7 : Sum (page 5653) 160 64 (-71698) := join (a:=160) (n:=32) (m:=32) (z:=5747) (w:=(-77445)) p5653x5_6 p5653x6_7
private theorem p5653x7_8 : Sum (page 5653) 224 32 85488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5653x8_9 : Sum (page 5653) 256 32 69383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5653x9_10 : Sum (page 5653) 288 24 (-25681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5653x8_10 : Sum (page 5653) 256 56 43702 := join (a:=256) (n:=32) (m:=24) (z:=69383) (w:=(-25681)) p5653x8_9 p5653x9_10
private theorem p5653x7_10 : Sum (page 5653) 224 88 129190 := join (a:=224) (n:=32) (m:=56) (z:=85488) (w:=43702) p5653x7_8 p5653x8_10
private theorem p5653x5_10 : Sum (page 5653) 160 152 57492 := join (a:=160) (n:=64) (m:=88) (z:=(-71698)) (w:=129190) p5653x5_7 p5653x7_10
private theorem p5653x0_10 : Sum (page 5653) 0 312 57934 := join (a:=0) (n:=160) (m:=152) (z:=442) (w:=57492) p5653x0_5 p5653x5_10
private theorem r5653 : Mixed 5653 5654 := rect_one (certify (K:=553) (blocks:=312) (s:=(-7610)) (t:=57934) (by decide +kernel) s5653x0_3 p5653x0_10 (by decide +kernel))
private theorem g5653 : Mixed 5654 5657 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s5657x0_1 : Sum (candidate 5657) 1 192 1480 := checked (by decide +kernel)
private theorem s5657x1_2 : Sum (candidate 5657) 193 192 (-2611) := checked (by decide +kernel)
private theorem s5657x2_3 : Sum (candidate 5657) 385 169 (-6479) := checked (by decide +kernel)
private theorem s5657x1_3 : Sum (candidate 5657) 193 361 (-9090) := join (a:=193) (n:=192) (m:=169) (z:=(-2611)) (w:=(-6479)) s5657x1_2 s5657x2_3
private theorem s5657x0_3 : Sum (candidate 5657) 1 553 (-7610) := join (a:=1) (n:=192) (m:=361) (z:=1480) (w:=(-9090)) s5657x0_1 s5657x1_3
private theorem p5657x0_1 : Sum (page 5657) 0 32 162843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5657x1_2 : Sum (page 5657) 32 32 (-131239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5657x0_2 : Sum (page 5657) 0 64 31604 := join (a:=0) (n:=32) (m:=32) (z:=162843) (w:=(-131239)) p5657x0_1 p5657x1_2
private theorem p5657x2_3 : Sum (page 5657) 64 32 (-167639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5657x3_4 : Sum (page 5657) 96 32 118902 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5657x4_5 : Sum (page 5657) 128 32 17615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5657x3_5 : Sum (page 5657) 96 64 136517 := join (a:=96) (n:=32) (m:=32) (z:=118902) (w:=17615) p5657x3_4 p5657x4_5
private theorem p5657x2_5 : Sum (page 5657) 64 96 (-31122) := join (a:=64) (n:=32) (m:=64) (z:=(-167639)) (w:=136517) p5657x2_3 p5657x3_5
private theorem p5657x0_5 : Sum (page 5657) 0 160 482 := join (a:=0) (n:=64) (m:=96) (z:=31604) (w:=(-31122)) p5657x0_2 p5657x2_5
private theorem p5657x5_6 : Sum (page 5657) 160 32 5738 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5657x6_7 : Sum (page 5657) 192 32 (-77451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5657x5_7 : Sum (page 5657) 160 64 (-71713) := join (a:=160) (n:=32) (m:=32) (z:=5738) (w:=(-77451)) p5657x5_6 p5657x6_7
private theorem p5657x7_8 : Sum (page 5657) 224 32 85463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5657x8_9 : Sum (page 5657) 256 32 69383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5657x9_10 : Sum (page 5657) 288 24 (-25681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5657x8_10 : Sum (page 5657) 256 56 43702 := join (a:=256) (n:=32) (m:=24) (z:=69383) (w:=(-25681)) p5657x8_9 p5657x9_10
private theorem p5657x7_10 : Sum (page 5657) 224 88 129165 := join (a:=224) (n:=32) (m:=56) (z:=85463) (w:=43702) p5657x7_8 p5657x8_10
private theorem p5657x5_10 : Sum (page 5657) 160 152 57452 := join (a:=160) (n:=64) (m:=88) (z:=(-71713)) (w:=129165) p5657x5_7 p5657x7_10
private theorem p5657x0_10 : Sum (page 5657) 0 312 57934 := join (a:=0) (n:=160) (m:=152) (z:=482) (w:=57452) p5657x0_5 p5657x5_10
private theorem r5657 : Mixed 5657 5658 := rect_one (certify (K:=553) (blocks:=312) (s:=(-7610)) (t:=57934) (by decide +kernel) s5657x0_3 p5657x0_10 (by decide +kernel))
private theorem g5657 : Mixed 5658 5659 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s5659x0_1 : Sum (candidate 5659) 1 192 1303 := checked (by decide +kernel)
private theorem s5659x1_2 : Sum (candidate 5659) 193 192 (-2526) := checked (by decide +kernel)
private theorem s5659x2_3 : Sum (candidate 5659) 385 169 (-6453) := checked (by decide +kernel)
private theorem s5659x1_3 : Sum (candidate 5659) 193 361 (-8979) := join (a:=193) (n:=192) (m:=169) (z:=(-2526)) (w:=(-6453)) s5659x1_2 s5659x2_3
private theorem s5659x0_3 : Sum (candidate 5659) 1 553 (-7676) := join (a:=1) (n:=192) (m:=361) (z:=1303) (w:=(-8979)) s5659x0_1 s5659x1_3
private theorem p5659x0_1 : Sum (page 5659) 0 32 162786 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5659x1_2 : Sum (page 5659) 32 32 (-131136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5659x0_2 : Sum (page 5659) 0 64 31650 := join (a:=0) (n:=32) (m:=32) (z:=162786) (w:=(-131136)) p5659x0_1 p5659x1_2
private theorem p5659x2_3 : Sum (page 5659) 64 32 (-167500) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5659x3_4 : Sum (page 5659) 96 32 118865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5659x4_5 : Sum (page 5659) 128 32 17640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5659x3_5 : Sum (page 5659) 96 64 136505 := join (a:=96) (n:=32) (m:=32) (z:=118865) (w:=17640) p5659x3_4 p5659x4_5
private theorem p5659x2_5 : Sum (page 5659) 64 96 (-30995) := join (a:=64) (n:=32) (m:=64) (z:=(-167500)) (w:=136505) p5659x2_3 p5659x3_5
private theorem p5659x0_5 : Sum (page 5659) 0 160 655 := join (a:=0) (n:=64) (m:=96) (z:=31650) (w:=(-30995)) p5659x0_2 p5659x2_5
private theorem p5659x5_6 : Sum (page 5659) 160 32 5704 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5659x6_7 : Sum (page 5659) 192 32 (-77432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5659x5_7 : Sum (page 5659) 160 64 (-71728) := join (a:=160) (n:=32) (m:=32) (z:=5704) (w:=(-77432)) p5659x5_6 p5659x6_7
private theorem p5659x7_8 : Sum (page 5659) 224 32 85416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5659x8_9 : Sum (page 5659) 256 32 69260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5659x9_10 : Sum (page 5659) 288 24 (-25603) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5659x8_10 : Sum (page 5659) 256 56 43657 := join (a:=256) (n:=32) (m:=24) (z:=69260) (w:=(-25603)) p5659x8_9 p5659x9_10
private theorem p5659x7_10 : Sum (page 5659) 224 88 129073 := join (a:=224) (n:=32) (m:=56) (z:=85416) (w:=43657) p5659x7_8 p5659x8_10
private theorem p5659x5_10 : Sum (page 5659) 160 152 57345 := join (a:=160) (n:=64) (m:=88) (z:=(-71728)) (w:=129073) p5659x5_7 p5659x7_10
private theorem p5659x0_10 : Sum (page 5659) 0 312 58000 := join (a:=0) (n:=160) (m:=152) (z:=655) (w:=57345) p5659x0_5 p5659x5_10
private theorem r5659 : Mixed 5659 5660 := rect_one (certify (K:=553) (blocks:=312) (s:=(-7676)) (t:=58000) (by decide +kernel) s5659x0_3 p5659x0_10 (by decide +kernel))
private theorem g5659 : Mixed 5660 5669 := from_sparse (skip_interval (n:=9) (w:=0x4018080a20038081204) (by decide +kernel))
private theorem s5669x0_1 : Sum (candidate 5669) 1 192 861 := checked (by decide +kernel)
private theorem s5669x1_2 : Sum (candidate 5669) 193 192 (-2014) := checked (by decide +kernel)
private theorem s5669x2_3 : Sum (candidate 5669) 385 168 (-6501) := checked (by decide +kernel)
private theorem s5669x1_3 : Sum (candidate 5669) 193 360 (-8515) := join (a:=193) (n:=192) (m:=168) (z:=(-2014)) (w:=(-6501)) s5669x1_2 s5669x2_3
private theorem s5669x0_3 : Sum (candidate 5669) 1 552 (-7654) := join (a:=1) (n:=192) (m:=360) (z:=861) (w:=(-8515)) s5669x0_1 s5669x1_3
private theorem p5669x0_1 : Sum (page 5669) 0 32 162507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5669x1_2 : Sum (page 5669) 32 32 (-130960) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5669x0_2 : Sum (page 5669) 0 64 31547 := join (a:=0) (n:=32) (m:=32) (z:=162507) (w:=(-130960)) p5669x0_1 p5669x1_2
private theorem p5669x2_3 : Sum (page 5669) 64 32 (-167325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5669x3_4 : Sum (page 5669) 96 32 118683 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5669x4_5 : Sum (page 5669) 128 32 17641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5669x3_5 : Sum (page 5669) 96 64 136324 := join (a:=96) (n:=32) (m:=32) (z:=118683) (w:=17641) p5669x3_4 p5669x4_5
private theorem p5669x2_5 : Sum (page 5669) 64 96 (-31001) := join (a:=64) (n:=32) (m:=64) (z:=(-167325)) (w:=136324) p5669x2_3 p5669x3_5
private theorem p5669x0_5 : Sum (page 5669) 0 160 546 := join (a:=0) (n:=64) (m:=96) (z:=31547) (w:=(-31001)) p5669x0_2 p5669x2_5
private theorem p5669x5_6 : Sum (page 5669) 160 32 5749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5669x6_7 : Sum (page 5669) 192 32 (-77241) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5669x5_7 : Sum (page 5669) 160 64 (-71492) := join (a:=160) (n:=32) (m:=32) (z:=5749) (w:=(-77241)) p5669x5_6 p5669x6_7
private theorem p5669x7_8 : Sum (page 5669) 224 32 85232 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5669x8_9 : Sum (page 5669) 256 32 69166 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5669x9_10 : Sum (page 5669) 288 24 (-25565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5669x8_10 : Sum (page 5669) 256 56 43601 := join (a:=256) (n:=32) (m:=24) (z:=69166) (w:=(-25565)) p5669x8_9 p5669x9_10
private theorem p5669x7_10 : Sum (page 5669) 224 88 128833 := join (a:=224) (n:=32) (m:=56) (z:=85232) (w:=43601) p5669x7_8 p5669x8_10
private theorem p5669x5_10 : Sum (page 5669) 160 152 57341 := join (a:=160) (n:=64) (m:=88) (z:=(-71492)) (w:=128833) p5669x5_7 p5669x7_10
private theorem p5669x0_10 : Sum (page 5669) 0 312 57887 := join (a:=0) (n:=160) (m:=152) (z:=546) (w:=57341) p5669x0_5 p5669x5_10
private theorem r5669 : Mixed 5669 5670 := rect_one (certify (K:=552) (blocks:=312) (s:=(-7654)) (t:=57887) (by decide +kernel) s5669x0_3 p5669x0_10 (by decide +kernel))
private theorem g5669 : Mixed 5670 5683 := from_sparse (skip_interval (n:=13) (w:=0x2068401202038103202018206a02) (by decide +kernel))
private theorem s5683x0_1 : Sum (candidate 5683) 1 192 1035 := checked (by decide +kernel)
private theorem s5683x1_2 : Sum (candidate 5683) 193 192 (-1957) := checked (by decide +kernel)
private theorem s5683x2_3 : Sum (candidate 5683) 385 168 (-6543) := checked (by decide +kernel)
private theorem s5683x1_3 : Sum (candidate 5683) 193 360 (-8500) := join (a:=193) (n:=192) (m:=168) (z:=(-1957)) (w:=(-6543)) s5683x1_2 s5683x2_3
private theorem s5683x0_3 : Sum (candidate 5683) 1 552 (-7465) := join (a:=1) (n:=192) (m:=360) (z:=1035) (w:=(-8500)) s5683x0_1 s5683x1_3
private theorem p5683x0_1 : Sum (page 5683) 0 32 162122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5683x1_2 : Sum (page 5683) 32 32 (-130620) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5683x0_2 : Sum (page 5683) 0 64 31502 := join (a:=0) (n:=32) (m:=32) (z:=162122) (w:=(-130620)) p5683x0_1 p5683x1_2
private theorem p5683x2_3 : Sum (page 5683) 64 32 (-166881) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5683x3_4 : Sum (page 5683) 96 32 118365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5683x4_5 : Sum (page 5683) 128 32 17512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5683x3_5 : Sum (page 5683) 96 64 135877 := join (a:=96) (n:=32) (m:=32) (z:=118365) (w:=17512) p5683x3_4 p5683x4_5
private theorem p5683x2_5 : Sum (page 5683) 64 96 (-31004) := join (a:=64) (n:=32) (m:=64) (z:=(-166881)) (w:=135877) p5683x2_3 p5683x3_5
private theorem p5683x0_5 : Sum (page 5683) 0 160 498 := join (a:=0) (n:=64) (m:=96) (z:=31502) (w:=(-31004)) p5683x0_2 p5683x2_5
private theorem p5683x5_6 : Sum (page 5683) 160 32 5655 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5683x6_7 : Sum (page 5683) 192 32 (-77064) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5683x5_7 : Sum (page 5683) 160 64 (-71409) := join (a:=160) (n:=32) (m:=32) (z:=5655) (w:=(-77064)) p5683x5_6 p5683x6_7
private theorem p5683x7_8 : Sum (page 5683) 224 32 85103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5683x8_9 : Sum (page 5683) 256 32 69031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5683x9_10 : Sum (page 5683) 288 23 (-28837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5683x8_10 : Sum (page 5683) 256 55 40194 := join (a:=256) (n:=32) (m:=23) (z:=69031) (w:=(-28837)) p5683x8_9 p5683x9_10
private theorem p5683x7_10 : Sum (page 5683) 224 87 125297 := join (a:=224) (n:=32) (m:=55) (z:=85103) (w:=40194) p5683x7_8 p5683x8_10
private theorem p5683x5_10 : Sum (page 5683) 160 151 53888 := join (a:=160) (n:=64) (m:=87) (z:=(-71409)) (w:=125297) p5683x5_7 p5683x7_10
private theorem p5683x0_10 : Sum (page 5683) 0 311 54386 := join (a:=0) (n:=160) (m:=151) (z:=498) (w:=53888) p5683x0_5 p5683x5_10
private theorem r5683 : Mixed 5683 5684 := rect_one (certify (K:=552) (blocks:=311) (s:=(-7465)) (t:=54386) (by decide +kernel) s5683x0_3 p5683x0_10 (by decide +kernel))
private theorem g5683 : Mixed 5684 5689 := from_sparse (skip_interval (n:=5) (w:=0x8178080604) (by decide +kernel))
private theorem s5689x0_1 : Sum (candidate 5689) 1 192 1067 := checked (by decide +kernel)
private theorem s5689x1_2 : Sum (candidate 5689) 193 192 (-1932) := checked (by decide +kernel)
private theorem s5689x2_3 : Sum (candidate 5689) 385 167 (-6599) := checked (by decide +kernel)
private theorem s5689x1_3 : Sum (candidate 5689) 193 359 (-8531) := join (a:=193) (n:=192) (m:=167) (z:=(-1932)) (w:=(-6599)) s5689x1_2 s5689x2_3
private theorem s5689x0_3 : Sum (candidate 5689) 1 551 (-7464) := join (a:=1) (n:=192) (m:=359) (z:=1067) (w:=(-8531)) s5689x0_1 s5689x1_3
private theorem p5689x0_1 : Sum (page 5689) 0 32 161884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5689x1_2 : Sum (page 5689) 32 32 (-130423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5689x0_2 : Sum (page 5689) 0 64 31461 := join (a:=0) (n:=32) (m:=32) (z:=161884) (w:=(-130423)) p5689x0_1 p5689x1_2
private theorem p5689x2_3 : Sum (page 5689) 64 32 (-166726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5689x3_4 : Sum (page 5689) 96 32 118299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5689x4_5 : Sum (page 5689) 128 32 17501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5689x3_5 : Sum (page 5689) 96 64 135800 := join (a:=96) (n:=32) (m:=32) (z:=118299) (w:=17501) p5689x3_4 p5689x4_5
private theorem p5689x2_5 : Sum (page 5689) 64 96 (-30926) := join (a:=64) (n:=32) (m:=64) (z:=(-166726)) (w:=135800) p5689x2_3 p5689x3_5
private theorem p5689x0_5 : Sum (page 5689) 0 160 535 := join (a:=0) (n:=64) (m:=96) (z:=31461) (w:=(-30926)) p5689x0_2 p5689x2_5
private theorem p5689x5_6 : Sum (page 5689) 160 32 5692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5689x6_7 : Sum (page 5689) 192 32 (-76968) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5689x5_7 : Sum (page 5689) 160 64 (-71276) := join (a:=160) (n:=32) (m:=32) (z:=5692) (w:=(-76968)) p5689x5_6 p5689x6_7
private theorem p5689x7_8 : Sum (page 5689) 224 32 84919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5689x8_9 : Sum (page 5689) 256 32 68959 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5689x9_10 : Sum (page 5689) 288 23 (-28837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5689x8_10 : Sum (page 5689) 256 55 40122 := join (a:=256) (n:=32) (m:=23) (z:=68959) (w:=(-28837)) p5689x8_9 p5689x9_10
private theorem p5689x7_10 : Sum (page 5689) 224 87 125041 := join (a:=224) (n:=32) (m:=55) (z:=84919) (w:=40122) p5689x7_8 p5689x8_10
private theorem p5689x5_10 : Sum (page 5689) 160 151 53765 := join (a:=160) (n:=64) (m:=87) (z:=(-71276)) (w:=125041) p5689x5_7 p5689x7_10
private theorem p5689x0_10 : Sum (page 5689) 0 311 54300 := join (a:=0) (n:=160) (m:=151) (z:=535) (w:=53765) p5689x0_5 p5689x5_10
private theorem r5689 : Mixed 5689 5690 := rect_one (certify (K:=551) (blocks:=311) (s:=(-7464)) (t:=54300) (by decide +kernel) s5689x0_3 p5689x0_10 (by decide +kernel))
private theorem g5689 : Mixed 5690 5693 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s5693x0_1 : Sum (candidate 5693) 1 192 1016 := checked (by decide +kernel)
private theorem s5693x1_2 : Sum (candidate 5693) 193 192 (-1906) := checked (by decide +kernel)
private theorem s5693x2_3 : Sum (candidate 5693) 385 167 (-6418) := checked (by decide +kernel)
private theorem s5693x1_3 : Sum (candidate 5693) 193 359 (-8324) := join (a:=193) (n:=192) (m:=167) (z:=(-1906)) (w:=(-6418)) s5693x1_2 s5693x2_3
private theorem s5693x0_3 : Sum (candidate 5693) 1 551 (-7308) := join (a:=1) (n:=192) (m:=359) (z:=1016) (w:=(-8324)) s5693x0_1 s5693x1_3
private theorem p5693x0_1 : Sum (page 5693) 0 32 161762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5693x1_2 : Sum (page 5693) 32 32 (-130366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5693x0_2 : Sum (page 5693) 0 64 31396 := join (a:=0) (n:=32) (m:=32) (z:=161762) (w:=(-130366)) p5693x0_1 p5693x1_2
private theorem p5693x2_3 : Sum (page 5693) 64 32 (-166594) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5693x3_4 : Sum (page 5693) 96 32 118157 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5693x4_5 : Sum (page 5693) 128 32 17437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5693x3_5 : Sum (page 5693) 96 64 135594 := join (a:=96) (n:=32) (m:=32) (z:=118157) (w:=17437) p5693x3_4 p5693x4_5
private theorem p5693x2_5 : Sum (page 5693) 64 96 (-31000) := join (a:=64) (n:=32) (m:=64) (z:=(-166594)) (w:=135594) p5693x2_3 p5693x3_5
private theorem p5693x0_5 : Sum (page 5693) 0 160 396 := join (a:=0) (n:=64) (m:=96) (z:=31396) (w:=(-31000)) p5693x0_2 p5693x2_5
private theorem p5693x5_6 : Sum (page 5693) 160 32 5665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5693x6_7 : Sum (page 5693) 192 32 (-76984) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5693x5_7 : Sum (page 5693) 160 64 (-71319) := join (a:=160) (n:=32) (m:=32) (z:=5665) (w:=(-76984)) p5693x5_6 p5693x6_7
private theorem p5693x7_8 : Sum (page 5693) 224 32 84911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5693x8_9 : Sum (page 5693) 256 32 68949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5693x9_10 : Sum (page 5693) 288 23 (-28793) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5693x8_10 : Sum (page 5693) 256 55 40156 := join (a:=256) (n:=32) (m:=23) (z:=68949) (w:=(-28793)) p5693x8_9 p5693x9_10
private theorem p5693x7_10 : Sum (page 5693) 224 87 125067 := join (a:=224) (n:=32) (m:=55) (z:=84911) (w:=40156) p5693x7_8 p5693x8_10
private theorem p5693x5_10 : Sum (page 5693) 160 151 53748 := join (a:=160) (n:=64) (m:=87) (z:=(-71319)) (w:=125067) p5693x5_7 p5693x7_10
private theorem p5693x0_10 : Sum (page 5693) 0 311 54144 := join (a:=0) (n:=160) (m:=151) (z:=396) (w:=53748) p5693x0_5 p5693x5_10
private theorem r5693 : Mixed 5693 5694 := rect_one (certify (K:=551) (blocks:=311) (s:=(-7308)) (t:=54144) (by decide +kernel) s5693x0_3 p5693x0_10 (by decide +kernel))
private theorem g5693 : Mixed 5694 5701 := from_sparse (skip_interval (n:=7) (w:=0x1052020d9000a02) (by decide +kernel))
private theorem s5701x0_1 : Sum (candidate 5701) 1 192 699 := checked (by decide +kernel)
private theorem s5701x1_2 : Sum (candidate 5701) 193 192 (-1522) := checked (by decide +kernel)
private theorem s5701x2_3 : Sum (candidate 5701) 385 166 (-6630) := checked (by decide +kernel)
private theorem s5701x1_3 : Sum (candidate 5701) 193 358 (-8152) := join (a:=193) (n:=192) (m:=166) (z:=(-1522)) (w:=(-6630)) s5701x1_2 s5701x2_3
private theorem s5701x0_3 : Sum (candidate 5701) 1 550 (-7453) := join (a:=1) (n:=192) (m:=358) (z:=699) (w:=(-8152)) s5701x0_1 s5701x1_3
private theorem p5701x0_1 : Sum (page 5701) 0 32 161608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5701x1_2 : Sum (page 5701) 32 32 (-130217) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5701x0_2 : Sum (page 5701) 0 64 31391 := join (a:=0) (n:=32) (m:=32) (z:=161608) (w:=(-130217)) p5701x0_1 p5701x1_2
private theorem p5701x2_3 : Sum (page 5701) 64 32 (-166352) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5701x3_4 : Sum (page 5701) 96 32 117987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5701x4_5 : Sum (page 5701) 128 32 17604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5701x3_5 : Sum (page 5701) 96 64 135591 := join (a:=96) (n:=32) (m:=32) (z:=117987) (w:=17604) p5701x3_4 p5701x4_5
private theorem p5701x2_5 : Sum (page 5701) 64 96 (-30761) := join (a:=64) (n:=32) (m:=64) (z:=(-166352)) (w:=135591) p5701x2_3 p5701x3_5
private theorem p5701x0_5 : Sum (page 5701) 0 160 630 := join (a:=0) (n:=64) (m:=96) (z:=31391) (w:=(-30761)) p5701x0_2 p5701x2_5
private theorem p5701x5_6 : Sum (page 5701) 160 32 5684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5701x6_7 : Sum (page 5701) 192 32 (-76848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5701x5_7 : Sum (page 5701) 160 64 (-71164) := join (a:=160) (n:=32) (m:=32) (z:=5684) (w:=(-76848)) p5701x5_6 p5701x6_7
private theorem p5701x7_8 : Sum (page 5701) 224 32 84781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5701x8_9 : Sum (page 5701) 256 32 68775 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5701x9_10 : Sum (page 5701) 288 23 (-28818) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5701x8_10 : Sum (page 5701) 256 55 39957 := join (a:=256) (n:=32) (m:=23) (z:=68775) (w:=(-28818)) p5701x8_9 p5701x9_10
private theorem p5701x7_10 : Sum (page 5701) 224 87 124738 := join (a:=224) (n:=32) (m:=55) (z:=84781) (w:=39957) p5701x7_8 p5701x8_10
private theorem p5701x5_10 : Sum (page 5701) 160 151 53574 := join (a:=160) (n:=64) (m:=87) (z:=(-71164)) (w:=124738) p5701x5_7 p5701x7_10
private theorem p5701x0_10 : Sum (page 5701) 0 311 54204 := join (a:=0) (n:=160) (m:=151) (z:=630) (w:=53574) p5701x0_5 p5701x5_10
private theorem r5701 : Mixed 5701 5702 := rect_one (certify (K:=550) (blocks:=311) (s:=(-7453)) (t:=54204) (by decide +kernel) s5701x0_3 p5701x0_10 (by decide +kernel))
private theorem g5701 : Mixed 5702 5711 := from_sparse (skip_interval (n:=9) (w:=0x2018101a02028200602) (by decide +kernel))
private theorem s5711x0_1 : Sum (candidate 5711) 1 192 846 := checked (by decide +kernel)
private theorem s5711x1_2 : Sum (candidate 5711) 193 192 (-1633) := checked (by decide +kernel)
private theorem s5711x2_3 : Sum (candidate 5711) 385 165 (-6664) := checked (by decide +kernel)
private theorem s5711x1_3 : Sum (candidate 5711) 193 357 (-8297) := join (a:=193) (n:=192) (m:=165) (z:=(-1633)) (w:=(-6664)) s5711x1_2 s5711x2_3
private theorem s5711x0_3 : Sum (candidate 5711) 1 549 (-7451) := join (a:=1) (n:=192) (m:=357) (z:=846) (w:=(-8297)) s5711x0_1 s5711x1_3
private theorem p5711x0_1 : Sum (page 5711) 0 32 161257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5711x1_2 : Sum (page 5711) 32 32 (-129917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5711x0_2 : Sum (page 5711) 0 64 31340 := join (a:=0) (n:=32) (m:=32) (z:=161257) (w:=(-129917)) p5711x0_1 p5711x1_2
private theorem p5711x2_3 : Sum (page 5711) 64 32 (-166138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5711x3_4 : Sum (page 5711) 96 32 117743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5711x4_5 : Sum (page 5711) 128 32 17516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5711x3_5 : Sum (page 5711) 96 64 135259 := join (a:=96) (n:=32) (m:=32) (z:=117743) (w:=17516) p5711x3_4 p5711x4_5
private theorem p5711x2_5 : Sum (page 5711) 64 96 (-30879) := join (a:=64) (n:=32) (m:=64) (z:=(-166138)) (w:=135259) p5711x2_3 p5711x3_5
private theorem p5711x0_5 : Sum (page 5711) 0 160 461 := join (a:=0) (n:=64) (m:=96) (z:=31340) (w:=(-30879)) p5711x0_2 p5711x2_5
private theorem p5711x5_6 : Sum (page 5711) 160 32 5742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5711x6_7 : Sum (page 5711) 192 32 (-76668) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5711x5_7 : Sum (page 5711) 160 64 (-70926) := join (a:=160) (n:=32) (m:=32) (z:=5742) (w:=(-76668)) p5711x5_6 p5711x6_7
private theorem p5711x7_8 : Sum (page 5711) 224 32 84680 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5711x8_9 : Sum (page 5711) 256 32 68639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5711x9_10 : Sum (page 5711) 288 23 (-28737) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5711x8_10 : Sum (page 5711) 256 55 39902 := join (a:=256) (n:=32) (m:=23) (z:=68639) (w:=(-28737)) p5711x8_9 p5711x9_10
private theorem p5711x7_10 : Sum (page 5711) 224 87 124582 := join (a:=224) (n:=32) (m:=55) (z:=84680) (w:=39902) p5711x7_8 p5711x8_10
private theorem p5711x5_10 : Sum (page 5711) 160 151 53656 := join (a:=160) (n:=64) (m:=87) (z:=(-70926)) (w:=124582) p5711x5_7 p5711x7_10
private theorem p5711x0_10 : Sum (page 5711) 0 311 54117 := join (a:=0) (n:=160) (m:=151) (z:=461) (w:=53656) p5711x0_5 p5711x5_10
private theorem r5711 : Mixed 5711 5712 := rect_one (certify (K:=549) (blocks:=311) (s:=(-7451)) (t:=54117) (by decide +kernel) s5711x0_3 p5711x0_10 (by decide +kernel))
private theorem g5711 : Mixed 5712 5717 := from_sparse (skip_interval (n:=5) (w:=0x4048083a10) (by decide +kernel))
private theorem s5717x0_1 : Sum (candidate 5717) 1 192 819 := checked (by decide +kernel)
private theorem s5717x1_2 : Sum (candidate 5717) 193 192 (-1779) := checked (by decide +kernel)
private theorem s5717x2_3 : Sum (candidate 5717) 385 167 (-6339) := checked (by decide +kernel)
private theorem s5717x1_3 : Sum (candidate 5717) 193 359 (-8118) := join (a:=193) (n:=192) (m:=167) (z:=(-1779)) (w:=(-6339)) s5717x1_2 s5717x2_3
private theorem s5717x0_3 : Sum (candidate 5717) 1 551 (-7299) := join (a:=1) (n:=192) (m:=359) (z:=819) (w:=(-8118)) s5717x0_1 s5717x1_3
private theorem p5717x0_1 : Sum (page 5717) 0 32 161164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5717x1_2 : Sum (page 5717) 32 32 (-129858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5717x0_2 : Sum (page 5717) 0 64 31306 := join (a:=0) (n:=32) (m:=32) (z:=161164) (w:=(-129858)) p5717x0_1 p5717x1_2
private theorem p5717x2_3 : Sum (page 5717) 64 32 (-165859) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5717x3_4 : Sum (page 5717) 96 32 117635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5717x4_5 : Sum (page 5717) 128 32 17461 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5717x3_5 : Sum (page 5717) 96 64 135096 := join (a:=96) (n:=32) (m:=32) (z:=117635) (w:=17461) p5717x3_4 p5717x4_5
private theorem p5717x2_5 : Sum (page 5717) 64 96 (-30763) := join (a:=64) (n:=32) (m:=64) (z:=(-165859)) (w:=135096) p5717x2_3 p5717x3_5
private theorem p5717x0_5 : Sum (page 5717) 0 160 543 := join (a:=0) (n:=64) (m:=96) (z:=31306) (w:=(-30763)) p5717x0_2 p5717x2_5
private theorem p5717x5_6 : Sum (page 5717) 160 32 5729 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5717x6_7 : Sum (page 5717) 192 32 (-76602) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5717x5_7 : Sum (page 5717) 160 64 (-70873) := join (a:=160) (n:=32) (m:=32) (z:=5729) (w:=(-76602)) p5717x5_6 p5717x6_7
private theorem p5717x7_8 : Sum (page 5717) 224 32 84547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5717x8_9 : Sum (page 5717) 256 32 68589 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5717x9_10 : Sum (page 5717) 288 22 (-19304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5717x8_10 : Sum (page 5717) 256 54 49285 := join (a:=256) (n:=32) (m:=22) (z:=68589) (w:=(-19304)) p5717x8_9 p5717x9_10
private theorem p5717x7_10 : Sum (page 5717) 224 86 133832 := join (a:=224) (n:=32) (m:=54) (z:=84547) (w:=49285) p5717x7_8 p5717x8_10
private theorem p5717x5_10 : Sum (page 5717) 160 150 62959 := join (a:=160) (n:=64) (m:=86) (z:=(-70873)) (w:=133832) p5717x5_7 p5717x7_10
private theorem p5717x0_10 : Sum (page 5717) 0 310 63502 := join (a:=0) (n:=160) (m:=150) (z:=543) (w:=62959) p5717x0_5 p5717x5_10
private theorem r5717 : Mixed 5717 5718 := rect_one (certify (K:=551) (blocks:=310) (s:=(-7299)) (t:=63502) (by decide +kernel) s5717x0_3 p5717x0_10 (by decide +kernel))
private theorem g5717 : Mixed 5718 5737 := from_sparse (skip_interval (n:=19) (w:=0x200a020481016020888006020c8107602018200e02) (by decide +kernel))
private theorem s5737x0_1 : Sum (candidate 5737) 1 192 602 := checked (by decide +kernel)
private theorem s5737x1_2 : Sum (candidate 5737) 193 192 (-1266) := checked (by decide +kernel)
private theorem s5737x2_3 : Sum (candidate 5737) 385 165 (-6411) := checked (by decide +kernel)
private theorem s5737x1_3 : Sum (candidate 5737) 193 357 (-7677) := join (a:=193) (n:=192) (m:=165) (z:=(-1266)) (w:=(-6411)) s5737x1_2 s5737x2_3
private theorem s5737x0_3 : Sum (candidate 5737) 1 549 (-7075) := join (a:=1) (n:=192) (m:=357) (z:=602) (w:=(-7677)) s5737x0_1 s5737x1_3
private theorem p5737x0_1 : Sum (page 5737) 0 32 160565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5737x1_2 : Sum (page 5737) 32 32 (-129372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5737x0_2 : Sum (page 5737) 0 64 31193 := join (a:=0) (n:=32) (m:=32) (z:=160565) (w:=(-129372)) p5737x0_1 p5737x1_2
private theorem p5737x2_3 : Sum (page 5737) 64 32 (-165330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5737x3_4 : Sum (page 5737) 96 32 117180 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5737x4_5 : Sum (page 5737) 128 32 17406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5737x3_5 : Sum (page 5737) 96 64 134586 := join (a:=96) (n:=32) (m:=32) (z:=117180) (w:=17406) p5737x3_4 p5737x4_5
private theorem p5737x2_5 : Sum (page 5737) 64 96 (-30744) := join (a:=64) (n:=32) (m:=64) (z:=(-165330)) (w:=134586) p5737x2_3 p5737x3_5
private theorem p5737x0_5 : Sum (page 5737) 0 160 449 := join (a:=0) (n:=64) (m:=96) (z:=31193) (w:=(-30744)) p5737x0_2 p5737x2_5
private theorem p5737x5_6 : Sum (page 5737) 160 32 5623 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5737x6_7 : Sum (page 5737) 192 32 (-76335) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5737x5_7 : Sum (page 5737) 160 64 (-70712) := join (a:=160) (n:=32) (m:=32) (z:=5623) (w:=(-76335)) p5737x5_6 p5737x6_7
private theorem p5737x7_8 : Sum (page 5737) 224 32 84262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5737x8_9 : Sum (page 5737) 256 32 68326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5737x9_10 : Sum (page 5737) 288 22 (-19251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5737x8_10 : Sum (page 5737) 256 54 49075 := join (a:=256) (n:=32) (m:=22) (z:=68326) (w:=(-19251)) p5737x8_9 p5737x9_10
private theorem p5737x7_10 : Sum (page 5737) 224 86 133337 := join (a:=224) (n:=32) (m:=54) (z:=84262) (w:=49075) p5737x7_8 p5737x8_10
private theorem p5737x5_10 : Sum (page 5737) 160 150 62625 := join (a:=160) (n:=64) (m:=86) (z:=(-70712)) (w:=133337) p5737x5_7 p5737x7_10
private theorem p5737x0_10 : Sum (page 5737) 0 310 63074 := join (a:=0) (n:=160) (m:=150) (z:=449) (w:=62625) p5737x0_5 p5737x5_10
private theorem r5737 : Mixed 5737 5738 := rect_one (certify (K:=549) (blocks:=310) (s:=(-7075)) (t:=63074) (by decide +kernel) s5737x0_3 p5737x0_10 (by decide +kernel))
private theorem g5737 : Mixed 5738 5741 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s5741x0_1 : Sum (candidate 5741) 1 192 399 := checked (by decide +kernel)
private theorem s5741x1_2 : Sum (candidate 5741) 193 192 (-1274) := checked (by decide +kernel)
private theorem s5741x2_3 : Sum (candidate 5741) 385 164 (-6281) := checked (by decide +kernel)
private theorem s5741x1_3 : Sum (candidate 5741) 193 356 (-7555) := join (a:=193) (n:=192) (m:=164) (z:=(-1274)) (w:=(-6281)) s5741x1_2 s5741x2_3
private theorem s5741x0_3 : Sum (candidate 5741) 1 548 (-7156) := join (a:=1) (n:=192) (m:=356) (z:=399) (w:=(-7555)) s5741x0_1 s5741x1_3
private theorem p5741x0_1 : Sum (page 5741) 0 32 160460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5741x1_2 : Sum (page 5741) 32 32 (-129304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5741x0_2 : Sum (page 5741) 0 64 31156 := join (a:=0) (n:=32) (m:=32) (z:=160460) (w:=(-129304)) p5741x0_1 p5741x1_2
private theorem p5741x2_3 : Sum (page 5741) 64 32 (-165163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5741x3_4 : Sum (page 5741) 96 32 117136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5741x4_5 : Sum (page 5741) 128 32 17281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5741x3_5 : Sum (page 5741) 96 64 134417 := join (a:=96) (n:=32) (m:=32) (z:=117136) (w:=17281) p5741x3_4 p5741x4_5
private theorem p5741x2_5 : Sum (page 5741) 64 96 (-30746) := join (a:=64) (n:=32) (m:=64) (z:=(-165163)) (w:=134417) p5741x2_3 p5741x3_5
private theorem p5741x0_5 : Sum (page 5741) 0 160 410 := join (a:=0) (n:=64) (m:=96) (z:=31156) (w:=(-30746)) p5741x0_2 p5741x2_5
private theorem p5741x5_6 : Sum (page 5741) 160 32 5650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5741x6_7 : Sum (page 5741) 192 32 (-76338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5741x5_7 : Sum (page 5741) 160 64 (-70688) := join (a:=160) (n:=32) (m:=32) (z:=5650) (w:=(-76338)) p5741x5_6 p5741x6_7
private theorem p5741x7_8 : Sum (page 5741) 224 32 84175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5741x8_9 : Sum (page 5741) 256 32 68416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5741x9_10 : Sum (page 5741) 288 22 (-19260) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5741x8_10 : Sum (page 5741) 256 54 49156 := join (a:=256) (n:=32) (m:=22) (z:=68416) (w:=(-19260)) p5741x8_9 p5741x9_10
private theorem p5741x7_10 : Sum (page 5741) 224 86 133331 := join (a:=224) (n:=32) (m:=54) (z:=84175) (w:=49156) p5741x7_8 p5741x8_10
private theorem p5741x5_10 : Sum (page 5741) 160 150 62643 := join (a:=160) (n:=64) (m:=86) (z:=(-70688)) (w:=133331) p5741x5_7 p5741x7_10
private theorem p5741x0_10 : Sum (page 5741) 0 310 63053 := join (a:=0) (n:=160) (m:=150) (z:=410) (w:=62643) p5741x0_5 p5741x5_10
private theorem r5741 : Mixed 5741 5742 := rect_one (certify (K:=548) (blocks:=310) (s:=(-7156)) (t:=63053) (by decide +kernel) s5741x0_3 p5741x0_10 (by decide +kernel))
private theorem g5741 : Mixed 5742 5743 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s5743x0_1 : Sum (candidate 5743) 1 192 448 := checked (by decide +kernel)
private theorem s5743x1_2 : Sum (candidate 5743) 193 192 (-1465) := checked (by decide +kernel)
private theorem s5743x2_3 : Sum (candidate 5743) 385 164 (-6409) := checked (by decide +kernel)
private theorem s5743x1_3 : Sum (candidate 5743) 193 356 (-7874) := join (a:=193) (n:=192) (m:=164) (z:=(-1465)) (w:=(-6409)) s5743x1_2 s5743x2_3
private theorem s5743x0_3 : Sum (candidate 5743) 1 548 (-7426) := join (a:=1) (n:=192) (m:=356) (z:=448) (w:=(-7874)) s5743x0_1 s5743x1_3
private theorem p5743x0_1 : Sum (page 5743) 0 32 160351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5743x1_2 : Sum (page 5743) 32 32 (-129206) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5743x0_2 : Sum (page 5743) 0 64 31145 := join (a:=0) (n:=32) (m:=32) (z:=160351) (w:=(-129206)) p5743x0_1 p5743x1_2
private theorem p5743x2_3 : Sum (page 5743) 64 32 (-165098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5743x3_4 : Sum (page 5743) 96 32 117119 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5743x4_5 : Sum (page 5743) 128 32 17407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5743x3_5 : Sum (page 5743) 96 64 134526 := join (a:=96) (n:=32) (m:=32) (z:=117119) (w:=17407) p5743x3_4 p5743x4_5
private theorem p5743x2_5 : Sum (page 5743) 64 96 (-30572) := join (a:=64) (n:=32) (m:=64) (z:=(-165098)) (w:=134526) p5743x2_3 p5743x3_5
private theorem p5743x0_5 : Sum (page 5743) 0 160 573 := join (a:=0) (n:=64) (m:=96) (z:=31145) (w:=(-30572)) p5743x0_2 p5743x2_5
private theorem p5743x5_6 : Sum (page 5743) 160 32 5620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5743x6_7 : Sum (page 5743) 192 32 (-76232) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5743x5_7 : Sum (page 5743) 160 64 (-70612) := join (a:=160) (n:=32) (m:=32) (z:=5620) (w:=(-76232)) p5743x5_6 p5743x6_7
private theorem p5743x7_8 : Sum (page 5743) 224 32 84253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5743x8_9 : Sum (page 5743) 256 32 68343 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5743x9_10 : Sum (page 5743) 288 22 (-19234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5743x8_10 : Sum (page 5743) 256 54 49109 := join (a:=256) (n:=32) (m:=22) (z:=68343) (w:=(-19234)) p5743x8_9 p5743x9_10
private theorem p5743x7_10 : Sum (page 5743) 224 86 133362 := join (a:=224) (n:=32) (m:=54) (z:=84253) (w:=49109) p5743x7_8 p5743x8_10
private theorem p5743x5_10 : Sum (page 5743) 160 150 62750 := join (a:=160) (n:=64) (m:=86) (z:=(-70612)) (w:=133362) p5743x5_7 p5743x7_10
private theorem p5743x0_10 : Sum (page 5743) 0 310 63323 := join (a:=0) (n:=160) (m:=150) (z:=573) (w:=62750) p5743x0_5 p5743x5_10
private theorem r5743 : Mixed 5743 5744 := rect_one (certify (K:=548) (blocks:=310) (s:=(-7426)) (t:=63323) (by decide +kernel) s5743x0_3 p5743x0_10 (by decide +kernel))
private theorem g5743 : Mixed 5744 5749 := from_sparse (skip_interval (n:=5) (w:=0x4038080610) (by decide +kernel))
private theorem s5749x0_1 : Sum (candidate 5749) 1 192 675 := checked (by decide +kernel)
private theorem s5749x1_2 : Sum (candidate 5749) 193 192 (-1419) := checked (by decide +kernel)
private theorem s5749x2_3 : Sum (candidate 5749) 385 163 (-6569) := checked (by decide +kernel)
private theorem s5749x1_3 : Sum (candidate 5749) 193 355 (-7988) := join (a:=193) (n:=192) (m:=163) (z:=(-1419)) (w:=(-6569)) s5749x1_2 s5749x2_3
private theorem s5749x0_3 : Sum (candidate 5749) 1 547 (-7313) := join (a:=1) (n:=192) (m:=355) (z:=675) (w:=(-7988)) s5749x0_1 s5749x1_3
private theorem p5749x0_1 : Sum (page 5749) 0 32 160213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5749x1_2 : Sum (page 5749) 32 32 (-129119) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5749x0_2 : Sum (page 5749) 0 64 31094 := join (a:=0) (n:=32) (m:=32) (z:=160213) (w:=(-129119)) p5749x0_1 p5749x1_2
private theorem p5749x2_3 : Sum (page 5749) 64 32 (-164921) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5749x3_4 : Sum (page 5749) 96 32 116962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5749x4_5 : Sum (page 5749) 128 32 17426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5749x3_5 : Sum (page 5749) 96 64 134388 := join (a:=96) (n:=32) (m:=32) (z:=116962) (w:=17426) p5749x3_4 p5749x4_5
private theorem p5749x2_5 : Sum (page 5749) 64 96 (-30533) := join (a:=64) (n:=32) (m:=64) (z:=(-164921)) (w:=134388) p5749x2_3 p5749x3_5
private theorem p5749x0_5 : Sum (page 5749) 0 160 561 := join (a:=0) (n:=64) (m:=96) (z:=31094) (w:=(-30533)) p5749x0_2 p5749x2_5
private theorem p5749x5_6 : Sum (page 5749) 160 32 5637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5749x6_7 : Sum (page 5749) 192 32 (-76128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5749x5_7 : Sum (page 5749) 160 64 (-70491) := join (a:=160) (n:=32) (m:=32) (z:=5637) (w:=(-76128)) p5749x5_6 p5749x6_7
private theorem p5749x7_8 : Sum (page 5749) 224 32 84062 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5749x8_9 : Sum (page 5749) 256 32 68179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5749x9_10 : Sum (page 5749) 288 22 (-19203) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5749x8_10 : Sum (page 5749) 256 54 48976 := join (a:=256) (n:=32) (m:=22) (z:=68179) (w:=(-19203)) p5749x8_9 p5749x9_10
private theorem p5749x7_10 : Sum (page 5749) 224 86 133038 := join (a:=224) (n:=32) (m:=54) (z:=84062) (w:=48976) p5749x7_8 p5749x8_10
private theorem p5749x5_10 : Sum (page 5749) 160 150 62547 := join (a:=160) (n:=64) (m:=86) (z:=(-70491)) (w:=133038) p5749x5_7 p5749x7_10
private theorem p5749x0_10 : Sum (page 5749) 0 310 63108 := join (a:=0) (n:=160) (m:=150) (z:=561) (w:=62547) p5749x0_5 p5749x5_10
private theorem r5749 : Mixed 5749 5750 := rect_one (certify (K:=547) (blocks:=310) (s:=(-7313)) (t:=63108) (by decide +kernel) s5749x0_3 p5749x0_10 (by decide +kernel))
private theorem g5749 : Mixed 5750 5779 := from_sparse (skip_interval (n:=29) (w:=0x21a84006020b8103a02048209202028100602038b41a02018100a02058208e02) (by decide +kernel))
private theorem s5779x0_1 : Sum (candidate 5779) 1 192 286 := checked (by decide +kernel)
private theorem s5779x1_2 : Sum (candidate 5779) 193 192 (-1213) := checked (by decide +kernel)
private theorem s5779x2_3 : Sum (candidate 5779) 385 162 (-6242) := checked (by decide +kernel)
private theorem s5779x1_3 : Sum (candidate 5779) 193 354 (-7455) := join (a:=193) (n:=192) (m:=162) (z:=(-1213)) (w:=(-6242)) s5779x1_2 s5779x2_3
private theorem s5779x0_3 : Sum (candidate 5779) 1 546 (-7169) := join (a:=1) (n:=192) (m:=354) (z:=286) (w:=(-7455)) s5779x0_1 s5779x1_3
private theorem p5779x0_1 : Sum (page 5779) 0 32 159416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5779x1_2 : Sum (page 5779) 32 32 (-128453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5779x0_2 : Sum (page 5779) 0 64 30963 := join (a:=0) (n:=32) (m:=32) (z:=159416) (w:=(-128453)) p5779x0_1 p5779x1_2
private theorem p5779x2_3 : Sum (page 5779) 64 32 (-164025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5779x3_4 : Sum (page 5779) 96 32 116333 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5779x4_5 : Sum (page 5779) 128 32 17329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5779x3_5 : Sum (page 5779) 96 64 133662 := join (a:=96) (n:=32) (m:=32) (z:=116333) (w:=17329) p5779x3_4 p5779x4_5
private theorem p5779x2_5 : Sum (page 5779) 64 96 (-30363) := join (a:=64) (n:=32) (m:=64) (z:=(-164025)) (w:=133662) p5779x2_3 p5779x3_5
private theorem p5779x0_5 : Sum (page 5779) 0 160 600 := join (a:=0) (n:=64) (m:=96) (z:=30963) (w:=(-30363)) p5779x0_2 p5779x2_5
private theorem p5779x5_6 : Sum (page 5779) 160 32 5596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5779x6_7 : Sum (page 5779) 192 32 (-75730) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5779x5_7 : Sum (page 5779) 160 64 (-70134) := join (a:=160) (n:=32) (m:=32) (z:=5596) (w:=(-75730)) p5779x5_6 p5779x6_7
private theorem p5779x7_8 : Sum (page 5779) 224 32 83616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5779x8_9 : Sum (page 5779) 256 32 67893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5779x9_10 : Sum (page 5779) 288 21 (-8193) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5779x8_10 : Sum (page 5779) 256 53 59700 := join (a:=256) (n:=32) (m:=21) (z:=67893) (w:=(-8193)) p5779x8_9 p5779x9_10
private theorem p5779x7_10 : Sum (page 5779) 224 85 143316 := join (a:=224) (n:=32) (m:=53) (z:=83616) (w:=59700) p5779x7_8 p5779x8_10
private theorem p5779x5_10 : Sum (page 5779) 160 149 73182 := join (a:=160) (n:=64) (m:=85) (z:=(-70134)) (w:=143316) p5779x5_7 p5779x7_10
private theorem p5779x0_10 : Sum (page 5779) 0 309 73782 := join (a:=0) (n:=160) (m:=149) (z:=600) (w:=73182) p5779x0_5 p5779x5_10
private theorem r5779 : Mixed 5779 5780 := rect_one (certify (K:=546) (blocks:=309) (s:=(-7169)) (t:=73782) (by decide +kernel) s5779x0_3 p5779x0_10 (by decide +kernel))
private theorem g5779 : Mixed 5780 5783 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s5783x0_1 : Sum (candidate 5783) 1 192 24 := checked (by decide +kernel)
private theorem s5783x1_2 : Sum (candidate 5783) 193 192 (-564) := checked (by decide +kernel)
private theorem s5783x2_3 : Sum (candidate 5783) 385 162 (-6390) := checked (by decide +kernel)
private theorem s5783x1_3 : Sum (candidate 5783) 193 354 (-6954) := join (a:=193) (n:=192) (m:=162) (z:=(-564)) (w:=(-6390)) s5783x1_2 s5783x2_3
private theorem s5783x0_3 : Sum (candidate 5783) 1 546 (-6930) := join (a:=1) (n:=192) (m:=354) (z:=24) (w:=(-6954)) s5783x0_1 s5783x1_3
private theorem p5783x0_1 : Sum (page 5783) 0 32 159299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5783x1_2 : Sum (page 5783) 32 32 (-128339) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5783x0_2 : Sum (page 5783) 0 64 30960 := join (a:=0) (n:=32) (m:=32) (z:=159299) (w:=(-128339)) p5783x0_1 p5783x1_2
private theorem p5783x2_3 : Sum (page 5783) 64 32 (-163972) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5783x3_4 : Sum (page 5783) 96 32 116297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5783x4_5 : Sum (page 5783) 128 32 17292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5783x3_5 : Sum (page 5783) 96 64 133589 := join (a:=96) (n:=32) (m:=32) (z:=116297) (w:=17292) p5783x3_4 p5783x4_5
private theorem p5783x2_5 : Sum (page 5783) 64 96 (-30383) := join (a:=64) (n:=32) (m:=64) (z:=(-163972)) (w:=133589) p5783x2_3 p5783x3_5
private theorem p5783x0_5 : Sum (page 5783) 0 160 577 := join (a:=0) (n:=64) (m:=96) (z:=30960) (w:=(-30383)) p5783x0_2 p5783x2_5
private theorem p5783x5_6 : Sum (page 5783) 160 32 5568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5783x6_7 : Sum (page 5783) 192 32 (-75769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5783x5_7 : Sum (page 5783) 160 64 (-70201) := join (a:=160) (n:=32) (m:=32) (z:=5568) (w:=(-75769)) p5783x5_6 p5783x6_7
private theorem p5783x7_8 : Sum (page 5783) 224 32 83583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5783x8_9 : Sum (page 5783) 256 32 67795 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5783x9_10 : Sum (page 5783) 288 21 (-8211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5783x8_10 : Sum (page 5783) 256 53 59584 := join (a:=256) (n:=32) (m:=21) (z:=67795) (w:=(-8211)) p5783x8_9 p5783x9_10
private theorem p5783x7_10 : Sum (page 5783) 224 85 143167 := join (a:=224) (n:=32) (m:=53) (z:=83583) (w:=59584) p5783x7_8 p5783x8_10
private theorem p5783x5_10 : Sum (page 5783) 160 149 72966 := join (a:=160) (n:=64) (m:=85) (z:=(-70201)) (w:=143167) p5783x5_7 p5783x7_10
private theorem p5783x0_10 : Sum (page 5783) 0 309 73543 := join (a:=0) (n:=160) (m:=149) (z:=577) (w:=72966) p5783x0_5 p5783x5_10
private theorem r5783 : Mixed 5783 5784 := rect_one (certify (K:=546) (blocks:=309) (s:=(-6930)) (t:=73543) (by decide +kernel) s5783x0_3 p5783x0_10 (by decide +kernel))
private theorem g5783 : Mixed 5784 5791 := from_sparse (skip_interval (n:=7) (w:=0x80e04048080a08) (by decide +kernel))
private theorem s5791x0_1 : Sum (candidate 5791) 1 192 (-38) := checked (by decide +kernel)
private theorem s5791x1_2 : Sum (candidate 5791) 193 192 (-729) := checked (by decide +kernel)
private theorem s5791x2_3 : Sum (candidate 5791) 385 163 (-5985) := checked (by decide +kernel)
private theorem s5791x1_3 : Sum (candidate 5791) 193 355 (-6714) := join (a:=193) (n:=192) (m:=163) (z:=(-729)) (w:=(-5985)) s5791x1_2 s5791x2_3
private theorem s5791x0_3 : Sum (candidate 5791) 1 547 (-6752) := join (a:=1) (n:=192) (m:=355) (z:=(-38)) (w:=(-6714)) s5791x0_1 s5791x1_3
private theorem p5791x0_1 : Sum (page 5791) 0 32 159063 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5791x1_2 : Sum (page 5791) 32 32 (-128203) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5791x0_2 : Sum (page 5791) 0 64 30860 := join (a:=0) (n:=32) (m:=32) (z:=159063) (w:=(-128203)) p5791x0_1 p5791x1_2
private theorem p5791x2_3 : Sum (page 5791) 64 32 (-163741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5791x3_4 : Sum (page 5791) 96 32 116188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5791x4_5 : Sum (page 5791) 128 32 17234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5791x3_5 : Sum (page 5791) 96 64 133422 := join (a:=96) (n:=32) (m:=32) (z:=116188) (w:=17234) p5791x3_4 p5791x4_5
private theorem p5791x2_5 : Sum (page 5791) 64 96 (-30319) := join (a:=64) (n:=32) (m:=64) (z:=(-163741)) (w:=133422) p5791x2_3 p5791x3_5
private theorem p5791x0_5 : Sum (page 5791) 0 160 541 := join (a:=0) (n:=64) (m:=96) (z:=30860) (w:=(-30319)) p5791x0_2 p5791x2_5
private theorem p5791x5_6 : Sum (page 5791) 160 32 5603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5791x6_7 : Sum (page 5791) 192 32 (-75632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5791x5_7 : Sum (page 5791) 160 64 (-70029) := join (a:=160) (n:=32) (m:=32) (z:=5603) (w:=(-75632)) p5791x5_6 p5791x6_7
private theorem p5791x7_8 : Sum (page 5791) 224 32 83475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5791x8_9 : Sum (page 5791) 256 32 67693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5791x9_10 : Sum (page 5791) 288 20 12 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5791x8_10 : Sum (page 5791) 256 52 67705 := join (a:=256) (n:=32) (m:=20) (z:=67693) (w:=12) p5791x8_9 p5791x9_10
private theorem p5791x7_10 : Sum (page 5791) 224 84 151180 := join (a:=224) (n:=32) (m:=52) (z:=83475) (w:=67705) p5791x7_8 p5791x8_10
private theorem p5791x5_10 : Sum (page 5791) 160 148 81151 := join (a:=160) (n:=64) (m:=84) (z:=(-70029)) (w:=151180) p5791x5_7 p5791x7_10
private theorem p5791x0_10 : Sum (page 5791) 0 308 81692 := join (a:=0) (n:=160) (m:=148) (z:=541) (w:=81151) p5791x0_5 p5791x5_10
private theorem r5791 : Mixed 5791 5792 := rect_one (certify (K:=547) (blocks:=308) (s:=(-6752)) (t:=81692) (by decide +kernel) s5791x0_3 p5791x0_10 (by decide +kernel))
private theorem g5791 : Mixed 5792 5801 := from_sparse (skip_interval (n:=9) (w:=0x8018081604028080620) (by decide +kernel))
private theorem s5801x0_1 : Sum (candidate 5801) 1 192 (-31) := checked (by decide +kernel)
private theorem s5801x1_2 : Sum (candidate 5801) 193 192 (-956) := checked (by decide +kernel)
private theorem s5801x2_3 : Sum (candidate 5801) 385 162 (-5868) := checked (by decide +kernel)
private theorem s5801x1_3 : Sum (candidate 5801) 193 354 (-6824) := join (a:=193) (n:=192) (m:=162) (z:=(-956)) (w:=(-5868)) s5801x1_2 s5801x2_3
private theorem s5801x0_3 : Sum (candidate 5801) 1 546 (-6855) := join (a:=1) (n:=192) (m:=354) (z:=(-31)) (w:=(-6824)) s5801x0_1 s5801x1_3
private theorem p5801x0_1 : Sum (page 5801) 0 32 158724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5801x1_2 : Sum (page 5801) 32 32 (-127891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5801x0_2 : Sum (page 5801) 0 64 30833 := join (a:=0) (n:=32) (m:=32) (z:=158724) (w:=(-127891)) p5801x0_1 p5801x1_2
private theorem p5801x2_3 : Sum (page 5801) 64 32 (-163401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5801x3_4 : Sum (page 5801) 96 32 115953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5801x4_5 : Sum (page 5801) 128 32 17256 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5801x3_5 : Sum (page 5801) 96 64 133209 := join (a:=96) (n:=32) (m:=32) (z:=115953) (w:=17256) p5801x3_4 p5801x4_5
private theorem p5801x2_5 : Sum (page 5801) 64 96 (-30192) := join (a:=64) (n:=32) (m:=64) (z:=(-163401)) (w:=133209) p5801x2_3 p5801x3_5
private theorem p5801x0_5 : Sum (page 5801) 0 160 641 := join (a:=0) (n:=64) (m:=96) (z:=30833) (w:=(-30192)) p5801x0_2 p5801x2_5
private theorem p5801x5_6 : Sum (page 5801) 160 32 5583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5801x6_7 : Sum (page 5801) 192 32 (-75528) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5801x5_7 : Sum (page 5801) 160 64 (-69945) := join (a:=160) (n:=32) (m:=32) (z:=5583) (w:=(-75528)) p5801x5_6 p5801x6_7
private theorem p5801x7_8 : Sum (page 5801) 224 32 83329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5801x8_9 : Sum (page 5801) 256 32 67628 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5801x9_10 : Sum (page 5801) 288 20 5 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5801x8_10 : Sum (page 5801) 256 52 67633 := join (a:=256) (n:=32) (m:=20) (z:=67628) (w:=5) p5801x8_9 p5801x9_10
private theorem p5801x7_10 : Sum (page 5801) 224 84 150962 := join (a:=224) (n:=32) (m:=52) (z:=83329) (w:=67633) p5801x7_8 p5801x8_10
private theorem p5801x5_10 : Sum (page 5801) 160 148 81017 := join (a:=160) (n:=64) (m:=84) (z:=(-69945)) (w:=150962) p5801x5_7 p5801x7_10
private theorem p5801x0_10 : Sum (page 5801) 0 308 81658 := join (a:=0) (n:=160) (m:=148) (z:=641) (w:=81017) p5801x0_5 p5801x5_10
private theorem r5801 : Mixed 5801 5802 := rect_one (certify (K:=546) (blocks:=308) (s:=(-6855)) (t:=81658) (by decide +kernel) s5801x0_3 p5801x0_10 (by decide +kernel))
private theorem g5801 : Mixed 5802 5807 := from_sparse (skip_interval (n:=5) (w:=0x20d8100e02) (by decide +kernel))
private theorem s5807x0_1 : Sum (candidate 5807) 1 192 107 := checked (by decide +kernel)
private theorem s5807x1_2 : Sum (candidate 5807) 193 192 (-679) := checked (by decide +kernel)
private theorem s5807x2_3 : Sum (candidate 5807) 385 162 (-6104) := checked (by decide +kernel)
private theorem s5807x1_3 : Sum (candidate 5807) 193 354 (-6783) := join (a:=193) (n:=192) (m:=162) (z:=(-679)) (w:=(-6104)) s5807x1_2 s5807x2_3
private theorem s5807x0_3 : Sum (candidate 5807) 1 546 (-6676) := join (a:=1) (n:=192) (m:=354) (z:=107) (w:=(-6783)) s5807x0_1 s5807x1_3
private theorem p5807x0_1 : Sum (page 5807) 0 32 158597 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5807x1_2 : Sum (page 5807) 32 32 (-127840) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5807x0_2 : Sum (page 5807) 0 64 30757 := join (a:=0) (n:=32) (m:=32) (z:=158597) (w:=(-127840)) p5807x0_1 p5807x1_2
private theorem p5807x2_3 : Sum (page 5807) 64 32 (-163240) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5807x3_4 : Sum (page 5807) 96 32 115786 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5807x4_5 : Sum (page 5807) 128 32 17122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5807x3_5 : Sum (page 5807) 96 64 132908 := join (a:=96) (n:=32) (m:=32) (z:=115786) (w:=17122) p5807x3_4 p5807x4_5
private theorem p5807x2_5 : Sum (page 5807) 64 96 (-30332) := join (a:=64) (n:=32) (m:=64) (z:=(-163240)) (w:=132908) p5807x2_3 p5807x3_5
private theorem p5807x0_5 : Sum (page 5807) 0 160 425 := join (a:=0) (n:=64) (m:=96) (z:=30757) (w:=(-30332)) p5807x0_2 p5807x2_5
private theorem p5807x5_6 : Sum (page 5807) 160 32 5603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5807x6_7 : Sum (page 5807) 192 32 (-75320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5807x5_7 : Sum (page 5807) 160 64 (-69717) := join (a:=160) (n:=32) (m:=32) (z:=5603) (w:=(-75320)) p5807x5_6 p5807x6_7
private theorem p5807x7_8 : Sum (page 5807) 224 32 83247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5807x8_9 : Sum (page 5807) 256 32 67592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5807x9_10 : Sum (page 5807) 288 20 (-68) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5807x8_10 : Sum (page 5807) 256 52 67524 := join (a:=256) (n:=32) (m:=20) (z:=67592) (w:=(-68)) p5807x8_9 p5807x9_10
private theorem p5807x7_10 : Sum (page 5807) 224 84 150771 := join (a:=224) (n:=32) (m:=52) (z:=83247) (w:=67524) p5807x7_8 p5807x8_10
private theorem p5807x5_10 : Sum (page 5807) 160 148 81054 := join (a:=160) (n:=64) (m:=84) (z:=(-69717)) (w:=150771) p5807x5_7 p5807x7_10
private theorem p5807x0_10 : Sum (page 5807) 0 308 81479 := join (a:=0) (n:=160) (m:=148) (z:=425) (w:=81054) p5807x0_5 p5807x5_10
private theorem r5807 : Mixed 5807 5808 := rect_one (certify (K:=546) (blocks:=308) (s:=(-6676)) (t:=81479) (by decide +kernel) s5807x0_3 p5807x0_10 (by decide +kernel))
private theorem g5807 : Mixed 5808 5813 := from_sparse (skip_interval (n:=5) (w:=0x4018084a10) (by decide +kernel))
private theorem s5813x0_1 : Sum (candidate 5813) 1 192 (-287) := checked (by decide +kernel)
private theorem s5813x1_2 : Sum (candidate 5813) 193 192 (-479) := checked (by decide +kernel)
private theorem s5813x2_3 : Sum (candidate 5813) 385 161 (-5956) := checked (by decide +kernel)
private theorem s5813x1_3 : Sum (candidate 5813) 193 353 (-6435) := join (a:=193) (n:=192) (m:=161) (z:=(-479)) (w:=(-5956)) s5813x1_2 s5813x2_3
private theorem s5813x0_3 : Sum (candidate 5813) 1 545 (-6722) := join (a:=1) (n:=192) (m:=353) (z:=(-287)) (w:=(-6435)) s5813x0_1 s5813x1_3
private theorem p5813x0_1 : Sum (page 5813) 0 32 158481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5813x1_2 : Sum (page 5813) 32 32 (-127708) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5813x0_2 : Sum (page 5813) 0 64 30773 := join (a:=0) (n:=32) (m:=32) (z:=158481) (w:=(-127708)) p5813x0_1 p5813x1_2
private theorem p5813x2_3 : Sum (page 5813) 64 32 (-163155) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5813x3_4 : Sum (page 5813) 96 32 115681 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5813x4_5 : Sum (page 5813) 128 32 17202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5813x3_5 : Sum (page 5813) 96 64 132883 := join (a:=96) (n:=32) (m:=32) (z:=115681) (w:=17202) p5813x3_4 p5813x4_5
private theorem p5813x2_5 : Sum (page 5813) 64 96 (-30272) := join (a:=64) (n:=32) (m:=64) (z:=(-163155)) (w:=132883) p5813x2_3 p5813x3_5
private theorem p5813x0_5 : Sum (page 5813) 0 160 501 := join (a:=0) (n:=64) (m:=96) (z:=30773) (w:=(-30272)) p5813x0_2 p5813x2_5
private theorem p5813x5_6 : Sum (page 5813) 160 32 5521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5813x6_7 : Sum (page 5813) 192 32 (-75275) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5813x5_7 : Sum (page 5813) 160 64 (-69754) := join (a:=160) (n:=32) (m:=32) (z:=5521) (w:=(-75275)) p5813x5_6 p5813x6_7
private theorem p5813x7_8 : Sum (page 5813) 224 32 83204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5813x8_9 : Sum (page 5813) 256 32 67503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5813x9_10 : Sum (page 5813) 288 20 (-66) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5813x8_10 : Sum (page 5813) 256 52 67437 := join (a:=256) (n:=32) (m:=20) (z:=67503) (w:=(-66)) p5813x8_9 p5813x9_10
private theorem p5813x7_10 : Sum (page 5813) 224 84 150641 := join (a:=224) (n:=32) (m:=52) (z:=83204) (w:=67437) p5813x7_8 p5813x8_10
private theorem p5813x5_10 : Sum (page 5813) 160 148 80887 := join (a:=160) (n:=64) (m:=84) (z:=(-69754)) (w:=150641) p5813x5_7 p5813x7_10
private theorem p5813x0_10 : Sum (page 5813) 0 308 81388 := join (a:=0) (n:=160) (m:=148) (z:=501) (w:=80887) p5813x0_5 p5813x5_10
private theorem r5813 : Mixed 5813 5814 := rect_one (certify (K:=545) (blocks:=308) (s:=(-6722)) (t:=81388) (by decide +kernel) s5813x0_3 p5813x0_10 (by decide +kernel))
private theorem g5813 : Mixed 5814 5821 := from_sparse (skip_interval (n:=7) (w:=0x101602018200a02) (by decide +kernel))
private theorem s5821x0_1 : Sum (candidate 5821) 1 192 (-20) := checked (by decide +kernel)
private theorem s5821x1_2 : Sum (candidate 5821) 193 192 (-771) := checked (by decide +kernel)
private theorem s5821x2_3 : Sum (candidate 5821) 385 160 (-6088) := checked (by decide +kernel)
private theorem s5821x1_3 : Sum (candidate 5821) 193 352 (-6859) := join (a:=193) (n:=192) (m:=160) (z:=(-771)) (w:=(-6088)) s5821x1_2 s5821x2_3
private theorem s5821x0_3 : Sum (candidate 5821) 1 544 (-6879) := join (a:=1) (n:=192) (m:=352) (z:=(-20)) (w:=(-6859)) s5821x0_1 s5821x1_3
private theorem p5821x0_1 : Sum (page 5821) 0 32 158222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5821x1_2 : Sum (page 5821) 32 32 (-127471) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5821x0_2 : Sum (page 5821) 0 64 30751 := join (a:=0) (n:=32) (m:=32) (z:=158222) (w:=(-127471)) p5821x0_1 p5821x1_2
private theorem p5821x2_3 : Sum (page 5821) 64 32 (-162970) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5821x3_4 : Sum (page 5821) 96 32 115523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5821x4_5 : Sum (page 5821) 128 32 17094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5821x3_5 : Sum (page 5821) 96 64 132617 := join (a:=96) (n:=32) (m:=32) (z:=115523) (w:=17094) p5821x3_4 p5821x4_5
private theorem p5821x2_5 : Sum (page 5821) 64 96 (-30353) := join (a:=64) (n:=32) (m:=64) (z:=(-162970)) (w:=132617) p5821x2_3 p5821x3_5
private theorem p5821x0_5 : Sum (page 5821) 0 160 398 := join (a:=0) (n:=64) (m:=96) (z:=30751) (w:=(-30353)) p5821x0_2 p5821x2_5
private theorem p5821x5_6 : Sum (page 5821) 160 32 5526 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5821x6_7 : Sum (page 5821) 192 32 (-75138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5821x5_7 : Sum (page 5821) 160 64 (-69612) := join (a:=160) (n:=32) (m:=32) (z:=5526) (w:=(-75138)) p5821x5_6 p5821x6_7
private theorem p5821x7_8 : Sum (page 5821) 224 32 83070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5821x8_9 : Sum (page 5821) 256 32 67496 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5821x9_10 : Sum (page 5821) 288 20 56 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5821x8_10 : Sum (page 5821) 256 52 67552 := join (a:=256) (n:=32) (m:=20) (z:=67496) (w:=56) p5821x8_9 p5821x9_10
private theorem p5821x7_10 : Sum (page 5821) 224 84 150622 := join (a:=224) (n:=32) (m:=52) (z:=83070) (w:=67552) p5821x7_8 p5821x8_10
private theorem p5821x5_10 : Sum (page 5821) 160 148 81010 := join (a:=160) (n:=64) (m:=84) (z:=(-69612)) (w:=150622) p5821x5_7 p5821x7_10
private theorem p5821x0_10 : Sum (page 5821) 0 308 81408 := join (a:=0) (n:=160) (m:=148) (z:=398) (w:=81010) p5821x0_5 p5821x5_10
private theorem r5821 : Mixed 5821 5822 := rect_one (certify (K:=544) (blocks:=308) (s:=(-6879)) (t:=81408) (by decide +kernel) s5821x0_3 p5821x0_10 (by decide +kernel))
private theorem g5821 : Mixed 5822 5827 := from_sparse (skip_interval (n:=5) (w:=0x20c9001202) (by decide +kernel))
private theorem s5827x0_1 : Sum (candidate 5827) 1 192 (-23) := checked (by decide +kernel)
private theorem s5827x1_2 : Sum (candidate 5827) 193 192 (-571) := checked (by decide +kernel)
private theorem s5827x2_3 : Sum (candidate 5827) 385 160 (-6011) := checked (by decide +kernel)
private theorem s5827x1_3 : Sum (candidate 5827) 193 352 (-6582) := join (a:=193) (n:=192) (m:=160) (z:=(-571)) (w:=(-6011)) s5827x1_2 s5827x2_3
private theorem s5827x0_3 : Sum (candidate 5827) 1 544 (-6605) := join (a:=1) (n:=192) (m:=352) (z:=(-23)) (w:=(-6582)) s5827x0_1 s5827x1_3
private theorem p5827x0_1 : Sum (page 5827) 0 32 158096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5827x1_2 : Sum (page 5827) 32 32 (-127430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5827x0_2 : Sum (page 5827) 0 64 30666 := join (a:=0) (n:=32) (m:=32) (z:=158096) (w:=(-127430)) p5827x0_1 p5827x1_2
private theorem p5827x2_3 : Sum (page 5827) 64 32 (-162740) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5827x3_4 : Sum (page 5827) 96 32 115408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5827x4_5 : Sum (page 5827) 128 32 17126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5827x3_5 : Sum (page 5827) 96 64 132534 := join (a:=96) (n:=32) (m:=32) (z:=115408) (w:=17126) p5827x3_4 p5827x4_5
private theorem p5827x2_5 : Sum (page 5827) 64 96 (-30206) := join (a:=64) (n:=32) (m:=64) (z:=(-162740)) (w:=132534) p5827x2_3 p5827x3_5
private theorem p5827x0_5 : Sum (page 5827) 0 160 460 := join (a:=0) (n:=64) (m:=96) (z:=30666) (w:=(-30206)) p5827x0_2 p5827x2_5
private theorem p5827x5_6 : Sum (page 5827) 160 32 5556 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5827x6_7 : Sum (page 5827) 192 32 (-75130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5827x5_7 : Sum (page 5827) 160 64 (-69574) := join (a:=160) (n:=32) (m:=32) (z:=5556) (w:=(-75130)) p5827x5_6 p5827x6_7
private theorem p5827x7_8 : Sum (page 5827) 224 32 83025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5827x8_9 : Sum (page 5827) 256 32 67290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5827x9_10 : Sum (page 5827) 288 20 (-67) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5827x8_10 : Sum (page 5827) 256 52 67223 := join (a:=256) (n:=32) (m:=20) (z:=67290) (w:=(-67)) p5827x8_9 p5827x9_10
private theorem p5827x7_10 : Sum (page 5827) 224 84 150248 := join (a:=224) (n:=32) (m:=52) (z:=83025) (w:=67223) p5827x7_8 p5827x8_10
private theorem p5827x5_10 : Sum (page 5827) 160 148 80674 := join (a:=160) (n:=64) (m:=84) (z:=(-69574)) (w:=150248) p5827x5_7 p5827x7_10
private theorem p5827x0_10 : Sum (page 5827) 0 308 81134 := join (a:=0) (n:=160) (m:=148) (z:=460) (w:=80674) p5827x0_5 p5827x5_10
private theorem r5827 : Mixed 5827 5828 := rect_one (certify (K:=544) (blocks:=308) (s:=(-6605)) (t:=81134) (by decide +kernel) s5827x0_3 p5827x0_10 (by decide +kernel))
private theorem g5827 : Mixed 5828 5839 := from_sparse (skip_interval (n:=11) (w:=0x81a04018082608088080604) (by decide +kernel))
private theorem s5839x0_1 : Sum (candidate 5839) 1 192 (-150) := checked (by decide +kernel)
private theorem s5839x1_2 : Sum (candidate 5839) 193 192 (-336) := checked (by decide +kernel)
private theorem s5839x2_3 : Sum (candidate 5839) 385 160 (-5915) := checked (by decide +kernel)
private theorem s5839x1_3 : Sum (candidate 5839) 193 352 (-6251) := join (a:=193) (n:=192) (m:=160) (z:=(-336)) (w:=(-5915)) s5839x1_2 s5839x2_3
private theorem s5839x0_3 : Sum (candidate 5839) 1 544 (-6401) := join (a:=1) (n:=192) (m:=352) (z:=(-150)) (w:=(-6251)) s5839x0_1 s5839x1_3
private theorem p5839x0_1 : Sum (page 5839) 0 32 157777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5839x1_2 : Sum (page 5839) 32 32 (-127160) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5839x0_2 : Sum (page 5839) 0 64 30617 := join (a:=0) (n:=32) (m:=32) (z:=157777) (w:=(-127160)) p5839x0_1 p5839x1_2
private theorem p5839x2_3 : Sum (page 5839) 64 32 (-162356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5839x3_4 : Sum (page 5839) 96 32 115116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5839x4_5 : Sum (page 5839) 128 32 17145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5839x3_5 : Sum (page 5839) 96 64 132261 := join (a:=96) (n:=32) (m:=32) (z:=115116) (w:=17145) p5839x3_4 p5839x4_5
private theorem p5839x2_5 : Sum (page 5839) 64 96 (-30095) := join (a:=64) (n:=32) (m:=64) (z:=(-162356)) (w:=132261) p5839x2_3 p5839x3_5
private theorem p5839x0_5 : Sum (page 5839) 0 160 522 := join (a:=0) (n:=64) (m:=96) (z:=30617) (w:=(-30095)) p5839x0_2 p5839x2_5
private theorem p5839x5_6 : Sum (page 5839) 160 32 5490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5839x6_7 : Sum (page 5839) 192 32 (-75060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5839x5_7 : Sum (page 5839) 160 64 (-69570) := join (a:=160) (n:=32) (m:=32) (z:=5490) (w:=(-75060)) p5839x5_6 p5839x6_7
private theorem p5839x7_8 : Sum (page 5839) 224 32 82813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5839x8_9 : Sum (page 5839) 256 32 67208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5839x9_10 : Sum (page 5839) 288 19 (-12555) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5839x8_10 : Sum (page 5839) 256 51 54653 := join (a:=256) (n:=32) (m:=19) (z:=67208) (w:=(-12555)) p5839x8_9 p5839x9_10
private theorem p5839x7_10 : Sum (page 5839) 224 83 137466 := join (a:=224) (n:=32) (m:=51) (z:=82813) (w:=54653) p5839x7_8 p5839x8_10
private theorem p5839x5_10 : Sum (page 5839) 160 147 67896 := join (a:=160) (n:=64) (m:=83) (z:=(-69570)) (w:=137466) p5839x5_7 p5839x7_10
private theorem p5839x0_10 : Sum (page 5839) 0 307 68418 := join (a:=0) (n:=160) (m:=147) (z:=522) (w:=67896) p5839x0_5 p5839x5_10
private theorem r5839 : Mixed 5839 5840 := rect_one (certify (K:=544) (blocks:=307) (s:=(-6401)) (t:=68418) (by decide +kernel) s5839x0_3 p5839x0_10 (by decide +kernel))
private theorem g5839 : Mixed 5840 5843 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s5843x0_1 : Sum (candidate 5843) 1 192 (-390) := checked (by decide +kernel)
private theorem s5843x1_2 : Sum (candidate 5843) 193 192 (-288) := checked (by decide +kernel)
private theorem s5843x2_3 : Sum (candidate 5843) 385 160 (-5909) := checked (by decide +kernel)
private theorem s5843x1_3 : Sum (candidate 5843) 193 352 (-6197) := join (a:=193) (n:=192) (m:=160) (z:=(-288)) (w:=(-5909)) s5843x1_2 s5843x2_3
private theorem s5843x0_3 : Sum (candidate 5843) 1 544 (-6587) := join (a:=1) (n:=192) (m:=352) (z:=(-390)) (w:=(-6197)) s5843x0_1 s5843x1_3
private theorem p5843x0_1 : Sum (page 5843) 0 32 157659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5843x1_2 : Sum (page 5843) 32 32 (-127065) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5843x0_2 : Sum (page 5843) 0 64 30594 := join (a:=0) (n:=32) (m:=32) (z:=157659) (w:=(-127065)) p5843x0_1 p5843x1_2
private theorem p5843x2_3 : Sum (page 5843) 64 32 (-162300) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5843x3_4 : Sum (page 5843) 96 32 115133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5843x4_5 : Sum (page 5843) 128 32 17132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5843x3_5 : Sum (page 5843) 96 64 132265 := join (a:=96) (n:=32) (m:=32) (z:=115133) (w:=17132) p5843x3_4 p5843x4_5
private theorem p5843x2_5 : Sum (page 5843) 64 96 (-30035) := join (a:=64) (n:=32) (m:=64) (z:=(-162300)) (w:=132265) p5843x2_3 p5843x3_5
private theorem p5843x0_5 : Sum (page 5843) 0 160 559 := join (a:=0) (n:=64) (m:=96) (z:=30594) (w:=(-30035)) p5843x0_2 p5843x2_5
private theorem p5843x5_6 : Sum (page 5843) 160 32 5617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5843x6_7 : Sum (page 5843) 192 32 (-74893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5843x5_7 : Sum (page 5843) 160 64 (-69276) := join (a:=160) (n:=32) (m:=32) (z:=5617) (w:=(-74893)) p5843x5_6 p5843x6_7
private theorem p5843x7_8 : Sum (page 5843) 224 32 82788 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5843x8_9 : Sum (page 5843) 256 32 67054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5843x9_10 : Sum (page 5843) 288 19 (-12521) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5843x8_10 : Sum (page 5843) 256 51 54533 := join (a:=256) (n:=32) (m:=19) (z:=67054) (w:=(-12521)) p5843x8_9 p5843x9_10
private theorem p5843x7_10 : Sum (page 5843) 224 83 137321 := join (a:=224) (n:=32) (m:=51) (z:=82788) (w:=54533) p5843x7_8 p5843x8_10
private theorem p5843x5_10 : Sum (page 5843) 160 147 68045 := join (a:=160) (n:=64) (m:=83) (z:=(-69276)) (w:=137321) p5843x5_7 p5843x7_10
private theorem p5843x0_10 : Sum (page 5843) 0 307 68604 := join (a:=0) (n:=160) (m:=147) (z:=559) (w:=68045) p5843x0_5 p5843x5_10
private theorem r5843 : Mixed 5843 5844 := rect_one (certify (K:=544) (blocks:=307) (s:=(-6587)) (t:=68604) (by decide +kernel) s5843x0_3 p5843x0_10 (by decide +kernel))
private theorem g5843 : Mixed 5844 5849 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s5849x0_1 : Sum (candidate 5849) 1 192 (-329) := checked (by decide +kernel)
private theorem s5849x1_2 : Sum (candidate 5849) 193 192 (-465) := checked (by decide +kernel)
private theorem s5849x2_3 : Sum (candidate 5849) 385 159 (-5777) := checked (by decide +kernel)
private theorem s5849x1_3 : Sum (candidate 5849) 193 351 (-6242) := join (a:=193) (n:=192) (m:=159) (z:=(-465)) (w:=(-5777)) s5849x1_2 s5849x2_3
private theorem s5849x0_3 : Sum (candidate 5849) 1 543 (-6571) := join (a:=1) (n:=192) (m:=351) (z:=(-329)) (w:=(-6242)) s5849x0_1 s5849x1_3
private theorem p5849x0_1 : Sum (page 5849) 0 32 157515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5849x1_2 : Sum (page 5849) 32 32 (-126919) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5849x0_2 : Sum (page 5849) 0 64 30596 := join (a:=0) (n:=32) (m:=32) (z:=157515) (w:=(-126919)) p5849x0_1 p5849x1_2
private theorem p5849x2_3 : Sum (page 5849) 64 32 (-162112) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5849x3_4 : Sum (page 5849) 96 32 115057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5849x4_5 : Sum (page 5849) 128 32 17116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5849x3_5 : Sum (page 5849) 96 64 132173 := join (a:=96) (n:=32) (m:=32) (z:=115057) (w:=17116) p5849x3_4 p5849x4_5
private theorem p5849x2_5 : Sum (page 5849) 64 96 (-29939) := join (a:=64) (n:=32) (m:=64) (z:=(-162112)) (w:=132173) p5849x2_3 p5849x3_5
private theorem p5849x0_5 : Sum (page 5849) 0 160 657 := join (a:=0) (n:=64) (m:=96) (z:=30596) (w:=(-29939)) p5849x0_2 p5849x2_5
private theorem p5849x5_6 : Sum (page 5849) 160 32 5578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5849x6_7 : Sum (page 5849) 192 32 (-74830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5849x5_7 : Sum (page 5849) 160 64 (-69252) := join (a:=160) (n:=32) (m:=32) (z:=5578) (w:=(-74830)) p5849x5_6 p5849x6_7
private theorem p5849x7_8 : Sum (page 5849) 224 32 82534 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5849x8_9 : Sum (page 5849) 256 32 67074 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5849x9_10 : Sum (page 5849) 288 19 (-12539) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5849x8_10 : Sum (page 5849) 256 51 54535 := join (a:=256) (n:=32) (m:=19) (z:=67074) (w:=(-12539)) p5849x8_9 p5849x9_10
private theorem p5849x7_10 : Sum (page 5849) 224 83 137069 := join (a:=224) (n:=32) (m:=51) (z:=82534) (w:=54535) p5849x7_8 p5849x8_10
private theorem p5849x5_10 : Sum (page 5849) 160 147 67817 := join (a:=160) (n:=64) (m:=83) (z:=(-69252)) (w:=137069) p5849x5_7 p5849x7_10
private theorem p5849x0_10 : Sum (page 5849) 0 307 68474 := join (a:=0) (n:=160) (m:=147) (z:=657) (w:=67817) p5849x0_5 p5849x5_10
private theorem r5849 : Mixed 5849 5850 := rect_one (certify (K:=543) (blocks:=307) (s:=(-6571)) (t:=68474) (by decide +kernel) s5849x0_3 p5849x0_10 (by decide +kernel))
private theorem g5849 : Mixed 5850 5851 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s5851x0_1 : Sum (candidate 5851) 1 192 (-81) := checked (by decide +kernel)
private theorem s5851x1_2 : Sum (candidate 5851) 193 192 (-486) := checked (by decide +kernel)
private theorem s5851x2_3 : Sum (candidate 5851) 385 159 (-5861) := checked (by decide +kernel)
private theorem s5851x1_3 : Sum (candidate 5851) 193 351 (-6347) := join (a:=193) (n:=192) (m:=159) (z:=(-486)) (w:=(-5861)) s5851x1_2 s5851x2_3
private theorem s5851x0_3 : Sum (candidate 5851) 1 543 (-6428) := join (a:=1) (n:=192) (m:=351) (z:=(-81)) (w:=(-6347)) s5851x0_1 s5851x1_3
private theorem p5851x0_1 : Sum (page 5851) 0 32 157439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5851x1_2 : Sum (page 5851) 32 32 (-126851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5851x0_2 : Sum (page 5851) 0 64 30588 := join (a:=0) (n:=32) (m:=32) (z:=157439) (w:=(-126851)) p5851x0_1 p5851x1_2
private theorem p5851x2_3 : Sum (page 5851) 64 32 (-162105) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5851x3_4 : Sum (page 5851) 96 32 114951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5851x4_5 : Sum (page 5851) 128 32 17019 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5851x3_5 : Sum (page 5851) 96 64 131970 := join (a:=96) (n:=32) (m:=32) (z:=114951) (w:=17019) p5851x3_4 p5851x4_5
private theorem p5851x2_5 : Sum (page 5851) 64 96 (-30135) := join (a:=64) (n:=32) (m:=64) (z:=(-162105)) (w:=131970) p5851x2_3 p5851x3_5
private theorem p5851x0_5 : Sum (page 5851) 0 160 453 := join (a:=0) (n:=64) (m:=96) (z:=30588) (w:=(-30135)) p5851x0_2 p5851x2_5
private theorem p5851x5_6 : Sum (page 5851) 160 32 5481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5851x6_7 : Sum (page 5851) 192 32 (-74855) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5851x5_7 : Sum (page 5851) 160 64 (-69374) := join (a:=160) (n:=32) (m:=32) (z:=5481) (w:=(-74855)) p5851x5_6 p5851x6_7
private theorem p5851x7_8 : Sum (page 5851) 224 32 82643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5851x8_9 : Sum (page 5851) 256 32 67086 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5851x9_10 : Sum (page 5851) 288 19 (-12477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5851x8_10 : Sum (page 5851) 256 51 54609 := join (a:=256) (n:=32) (m:=19) (z:=67086) (w:=(-12477)) p5851x8_9 p5851x9_10
private theorem p5851x7_10 : Sum (page 5851) 224 83 137252 := join (a:=224) (n:=32) (m:=51) (z:=82643) (w:=54609) p5851x7_8 p5851x8_10
private theorem p5851x5_10 : Sum (page 5851) 160 147 67878 := join (a:=160) (n:=64) (m:=83) (z:=(-69374)) (w:=137252) p5851x5_7 p5851x7_10
private theorem p5851x0_10 : Sum (page 5851) 0 307 68331 := join (a:=0) (n:=160) (m:=147) (z:=453) (w:=67878) p5851x0_5 p5851x5_10
private theorem r5851 : Mixed 5851 5852 := rect_one (certify (K:=543) (blocks:=307) (s:=(-6428)) (t:=68331) (by decide +kernel) s5851x0_3 p5851x0_10 (by decide +kernel))
private theorem g5851 : Mixed 5852 5857 := from_sparse (skip_interval (n:=5) (w:=0x20028080604) (by decide +kernel))
private theorem s5857x0_1 : Sum (candidate 5857) 1 192 56 := checked (by decide +kernel)
private theorem s5857x1_2 : Sum (candidate 5857) 193 192 (-695) := checked (by decide +kernel)
private theorem s5857x2_3 : Sum (candidate 5857) 385 159 (-5659) := checked (by decide +kernel)
private theorem s5857x1_3 : Sum (candidate 5857) 193 351 (-6354) := join (a:=193) (n:=192) (m:=159) (z:=(-695)) (w:=(-5659)) s5857x1_2 s5857x2_3
private theorem s5857x0_3 : Sum (candidate 5857) 1 543 (-6298) := join (a:=1) (n:=192) (m:=351) (z:=56) (w:=(-6354)) s5857x0_1 s5857x1_3
private theorem p5857x0_1 : Sum (page 5857) 0 32 157301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5857x1_2 : Sum (page 5857) 32 32 (-126811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5857x0_2 : Sum (page 5857) 0 64 30490 := join (a:=0) (n:=32) (m:=32) (z:=157301) (w:=(-126811)) p5857x0_1 p5857x1_2
private theorem p5857x2_3 : Sum (page 5857) 64 32 (-161941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5857x3_4 : Sum (page 5857) 96 32 114853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5857x4_5 : Sum (page 5857) 128 32 17128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5857x3_5 : Sum (page 5857) 96 64 131981 := join (a:=96) (n:=32) (m:=32) (z:=114853) (w:=17128) p5857x3_4 p5857x4_5
private theorem p5857x2_5 : Sum (page 5857) 64 96 (-29960) := join (a:=64) (n:=32) (m:=64) (z:=(-161941)) (w:=131981) p5857x2_3 p5857x3_5
private theorem p5857x0_5 : Sum (page 5857) 0 160 530 := join (a:=0) (n:=64) (m:=96) (z:=30490) (w:=(-29960)) p5857x0_2 p5857x2_5
private theorem p5857x5_6 : Sum (page 5857) 160 32 5472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5857x6_7 : Sum (page 5857) 192 32 (-74725) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5857x5_7 : Sum (page 5857) 160 64 (-69253) := join (a:=160) (n:=32) (m:=32) (z:=5472) (w:=(-74725)) p5857x5_6 p5857x6_7
private theorem p5857x7_8 : Sum (page 5857) 224 32 82451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5857x8_9 : Sum (page 5857) 256 32 66998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5857x9_10 : Sum (page 5857) 288 19 (-12525) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5857x8_10 : Sum (page 5857) 256 51 54473 := join (a:=256) (n:=32) (m:=19) (z:=66998) (w:=(-12525)) p5857x8_9 p5857x9_10
private theorem p5857x7_10 : Sum (page 5857) 224 83 136924 := join (a:=224) (n:=32) (m:=51) (z:=82451) (w:=54473) p5857x7_8 p5857x8_10
private theorem p5857x5_10 : Sum (page 5857) 160 147 67671 := join (a:=160) (n:=64) (m:=83) (z:=(-69253)) (w:=136924) p5857x5_7 p5857x7_10
private theorem p5857x0_10 : Sum (page 5857) 0 307 68201 := join (a:=0) (n:=160) (m:=147) (z:=530) (w:=67671) p5857x0_5 p5857x5_10
private theorem r5857 : Mixed 5857 5858 := rect_one (certify (K:=543) (blocks:=307) (s:=(-6298)) (t:=68201) (by decide +kernel) s5857x0_3 p5857x0_10 (by decide +kernel))
private theorem g5857 : Mixed 5858 5861 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s5861x0_1 : Sum (candidate 5861) 1 192 (-281) := checked (by decide +kernel)
private theorem s5861x1_2 : Sum (candidate 5861) 193 192 (-617) := checked (by decide +kernel)
private theorem s5861x2_3 : Sum (candidate 5861) 385 158 (-5640) := checked (by decide +kernel)
private theorem s5861x1_3 : Sum (candidate 5861) 193 350 (-6257) := join (a:=193) (n:=192) (m:=158) (z:=(-617)) (w:=(-5640)) s5861x1_2 s5861x2_3
private theorem s5861x0_3 : Sum (candidate 5861) 1 542 (-6538) := join (a:=1) (n:=192) (m:=350) (z:=(-281)) (w:=(-6257)) s5861x0_1 s5861x1_3
private theorem p5861x0_1 : Sum (page 5861) 0 32 157188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5861x1_2 : Sum (page 5861) 32 32 (-126673) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5861x0_2 : Sum (page 5861) 0 64 30515 := join (a:=0) (n:=32) (m:=32) (z:=157188) (w:=(-126673)) p5861x0_1 p5861x1_2
private theorem p5861x2_3 : Sum (page 5861) 64 32 (-161848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5861x3_4 : Sum (page 5861) 96 32 114795 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5861x4_5 : Sum (page 5861) 128 32 17071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5861x3_5 : Sum (page 5861) 96 64 131866 := join (a:=96) (n:=32) (m:=32) (z:=114795) (w:=17071) p5861x3_4 p5861x4_5
private theorem p5861x2_5 : Sum (page 5861) 64 96 (-29982) := join (a:=64) (n:=32) (m:=64) (z:=(-161848)) (w:=131866) p5861x2_3 p5861x3_5
private theorem p5861x0_5 : Sum (page 5861) 0 160 533 := join (a:=0) (n:=64) (m:=96) (z:=30515) (w:=(-29982)) p5861x0_2 p5861x2_5
private theorem p5861x5_6 : Sum (page 5861) 160 32 5548 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5861x6_7 : Sum (page 5861) 192 32 (-74814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5861x5_7 : Sum (page 5861) 160 64 (-69266) := join (a:=160) (n:=32) (m:=32) (z:=5548) (w:=(-74814)) p5861x5_6 p5861x6_7
private theorem p5861x7_8 : Sum (page 5861) 224 32 82554 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5861x8_9 : Sum (page 5861) 256 32 66957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5861x9_10 : Sum (page 5861) 288 19 (-12451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5861x8_10 : Sum (page 5861) 256 51 54506 := join (a:=256) (n:=32) (m:=19) (z:=66957) (w:=(-12451)) p5861x8_9 p5861x9_10
private theorem p5861x7_10 : Sum (page 5861) 224 83 137060 := join (a:=224) (n:=32) (m:=51) (z:=82554) (w:=54506) p5861x7_8 p5861x8_10
private theorem p5861x5_10 : Sum (page 5861) 160 147 67794 := join (a:=160) (n:=64) (m:=83) (z:=(-69266)) (w:=137060) p5861x5_7 p5861x7_10
private theorem p5861x0_10 : Sum (page 5861) 0 307 68327 := join (a:=0) (n:=160) (m:=147) (z:=533) (w:=67794) p5861x0_5 p5861x5_10
private theorem r5861 : Mixed 5861 5862 := rect_one (certify (K:=542) (blocks:=307) (s:=(-6538)) (t:=68327) (by decide +kernel) s5861x0_3 p5861x0_10 (by decide +kernel))
private theorem g5861 : Mixed 5862 5867 := from_sparse (skip_interval (n:=5) (w:=0x2018201602) (by decide +kernel))
private theorem s5867x0_1 : Sum (candidate 5867) 1 192 (-434) := checked (by decide +kernel)
private theorem s5867x1_2 : Sum (candidate 5867) 193 192 (-141) := checked (by decide +kernel)
private theorem s5867x2_3 : Sum (candidate 5867) 385 159 (-5662) := checked (by decide +kernel)
private theorem s5867x1_3 : Sum (candidate 5867) 193 351 (-5803) := join (a:=193) (n:=192) (m:=159) (z:=(-141)) (w:=(-5662)) s5867x1_2 s5867x2_3
private theorem s5867x0_3 : Sum (candidate 5867) 1 543 (-6237) := join (a:=1) (n:=192) (m:=351) (z:=(-434)) (w:=(-5803)) s5867x0_1 s5867x1_3
private theorem p5867x0_1 : Sum (page 5867) 0 32 157023 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5867x1_2 : Sum (page 5867) 32 32 (-126531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5867x0_2 : Sum (page 5867) 0 64 30492 := join (a:=0) (n:=32) (m:=32) (z:=157023) (w:=(-126531)) p5867x0_1 p5867x1_2
private theorem p5867x2_3 : Sum (page 5867) 64 32 (-161650) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5867x3_4 : Sum (page 5867) 96 32 114636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5867x4_5 : Sum (page 5867) 128 32 17045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5867x3_5 : Sum (page 5867) 96 64 131681 := join (a:=96) (n:=32) (m:=32) (z:=114636) (w:=17045) p5867x3_4 p5867x4_5
private theorem p5867x2_5 : Sum (page 5867) 64 96 (-29969) := join (a:=64) (n:=32) (m:=64) (z:=(-161650)) (w:=131681) p5867x2_3 p5867x3_5
private theorem p5867x0_5 : Sum (page 5867) 0 160 523 := join (a:=0) (n:=64) (m:=96) (z:=30492) (w:=(-29969)) p5867x0_2 p5867x2_5
private theorem p5867x5_6 : Sum (page 5867) 160 32 5548 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5867x6_7 : Sum (page 5867) 192 32 (-74662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5867x5_7 : Sum (page 5867) 160 64 (-69114) := join (a:=160) (n:=32) (m:=32) (z:=5548) (w:=(-74662)) p5867x5_6 p5867x6_7
private theorem p5867x7_8 : Sum (page 5867) 224 32 82359 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5867x8_9 : Sum (page 5867) 256 32 66865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5867x9_10 : Sum (page 5867) 288 18 (-7063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5867x8_10 : Sum (page 5867) 256 50 59802 := join (a:=256) (n:=32) (m:=18) (z:=66865) (w:=(-7063)) p5867x8_9 p5867x9_10
private theorem p5867x7_10 : Sum (page 5867) 224 82 142161 := join (a:=224) (n:=32) (m:=50) (z:=82359) (w:=59802) p5867x7_8 p5867x8_10
private theorem p5867x5_10 : Sum (page 5867) 160 146 73047 := join (a:=160) (n:=64) (m:=82) (z:=(-69114)) (w:=142161) p5867x5_7 p5867x7_10
private theorem p5867x0_10 : Sum (page 5867) 0 306 73570 := join (a:=0) (n:=160) (m:=146) (z:=523) (w:=73047) p5867x0_5 p5867x5_10
private theorem r5867 : Mixed 5867 5868 := rect_one (certify (K:=543) (blocks:=306) (s:=(-6237)) (t:=73570) (by decide +kernel) s5867x0_3 p5867x0_10 (by decide +kernel))
private theorem g5867 : Mixed 5868 5869 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem h0_1 : Mixed 5483 5484 := r5483
private theorem h1_2 : Mixed 5484 5501 := g5483
private theorem h2_3 : Mixed 5501 5502 := r5501
private theorem h1_3 : Mixed 5484 5502 := mixed_join (b:=5501) h1_2 h2_3
private theorem h0_3 : Mixed 5483 5502 := mixed_join (b:=5484) h0_1 h1_3
private theorem h3_4 : Mixed 5502 5503 := g5501
private theorem h4_5 : Mixed 5503 5504 := r5503
private theorem h5_6 : Mixed 5504 5507 := g5503
private theorem h4_6 : Mixed 5503 5507 := mixed_join (b:=5504) h4_5 h5_6
private theorem h3_6 : Mixed 5502 5507 := mixed_join (b:=5503) h3_4 h4_6
private theorem h0_6 : Mixed 5483 5507 := mixed_join (b:=5502) h0_3 h3_6
private theorem h6_7 : Mixed 5507 5508 := r5507
private theorem h7_8 : Mixed 5508 5519 := g5507
private theorem h8_9 : Mixed 5519 5520 := r5519
private theorem h7_9 : Mixed 5508 5520 := mixed_join (b:=5519) h7_8 h8_9
private theorem h6_9 : Mixed 5507 5520 := mixed_join (b:=5508) h6_7 h7_9
private theorem h9_10 : Mixed 5520 5521 := g5519
private theorem h10_11 : Mixed 5521 5522 := r5521
private theorem h11_12 : Mixed 5522 5527 := g5521
private theorem h10_12 : Mixed 5521 5527 := mixed_join (b:=5522) h10_11 h11_12
private theorem h9_12 : Mixed 5520 5527 := mixed_join (b:=5521) h9_10 h10_12
private theorem h6_12 : Mixed 5507 5527 := mixed_join (b:=5520) h6_9 h9_12
private theorem h0_12 : Mixed 5483 5527 := mixed_join (b:=5507) h0_6 h6_12
private theorem h12_13 : Mixed 5527 5528 := r5527
private theorem h13_14 : Mixed 5528 5531 := g5527
private theorem h14_15 : Mixed 5531 5532 := r5531
private theorem h13_15 : Mixed 5528 5532 := mixed_join (b:=5531) h13_14 h14_15
private theorem h12_15 : Mixed 5527 5532 := mixed_join (b:=5528) h12_13 h13_15
private theorem h15_16 : Mixed 5532 5557 := g5531
private theorem h16_17 : Mixed 5557 5558 := r5557
private theorem h17_18 : Mixed 5558 5563 := g5557
private theorem h16_18 : Mixed 5557 5563 := mixed_join (b:=5558) h16_17 h17_18
private theorem h15_18 : Mixed 5532 5563 := mixed_join (b:=5557) h15_16 h16_18
private theorem h12_18 : Mixed 5527 5563 := mixed_join (b:=5532) h12_15 h15_18
private theorem h18_19 : Mixed 5563 5564 := r5563
private theorem h19_20 : Mixed 5564 5569 := g5563
private theorem h20_21 : Mixed 5569 5570 := r5569
private theorem h19_21 : Mixed 5564 5570 := mixed_join (b:=5569) h19_20 h20_21
private theorem h18_21 : Mixed 5563 5570 := mixed_join (b:=5564) h18_19 h19_21
private theorem h21_22 : Mixed 5570 5573 := g5569
private theorem h22_23 : Mixed 5573 5574 := r5573
private theorem h23_24 : Mixed 5574 5581 := g5573
private theorem h22_24 : Mixed 5573 5581 := mixed_join (b:=5574) h22_23 h23_24
private theorem h21_24 : Mixed 5570 5581 := mixed_join (b:=5573) h21_22 h22_24
private theorem h18_24 : Mixed 5563 5581 := mixed_join (b:=5570) h18_21 h21_24
private theorem h12_24 : Mixed 5527 5581 := mixed_join (b:=5563) h12_18 h18_24
private theorem h0_24 : Mixed 5483 5581 := mixed_join (b:=5527) h0_12 h12_24
private theorem h24_25 : Mixed 5581 5582 := r5581
private theorem h25_26 : Mixed 5582 5591 := g5581
private theorem h26_27 : Mixed 5591 5592 := r5591
private theorem h25_27 : Mixed 5582 5592 := mixed_join (b:=5591) h25_26 h26_27
private theorem h24_27 : Mixed 5581 5592 := mixed_join (b:=5582) h24_25 h25_27
private theorem h27_28 : Mixed 5592 5623 := g5591
private theorem h28_29 : Mixed 5623 5624 := r5623
private theorem h29_30 : Mixed 5624 5639 := g5623
private theorem h28_30 : Mixed 5623 5639 := mixed_join (b:=5624) h28_29 h29_30
private theorem h27_30 : Mixed 5592 5639 := mixed_join (b:=5623) h27_28 h28_30
private theorem h24_30 : Mixed 5581 5639 := mixed_join (b:=5592) h24_27 h27_30
private theorem h30_31 : Mixed 5639 5640 := r5639
private theorem h31_32 : Mixed 5640 5641 := g5639
private theorem h32_33 : Mixed 5641 5642 := r5641
private theorem h31_33 : Mixed 5640 5642 := mixed_join (b:=5641) h31_32 h32_33
private theorem h30_33 : Mixed 5639 5642 := mixed_join (b:=5640) h30_31 h31_33
private theorem h33_34 : Mixed 5642 5647 := g5641
private theorem h34_35 : Mixed 5647 5648 := r5647
private theorem h35_36 : Mixed 5648 5651 := g5647
private theorem h34_36 : Mixed 5647 5651 := mixed_join (b:=5648) h34_35 h35_36
private theorem h33_36 : Mixed 5642 5651 := mixed_join (b:=5647) h33_34 h34_36
private theorem h30_36 : Mixed 5639 5651 := mixed_join (b:=5642) h30_33 h33_36
private theorem h24_36 : Mixed 5581 5651 := mixed_join (b:=5639) h24_30 h30_36
private theorem h36_37 : Mixed 5651 5652 := r5651
private theorem h37_38 : Mixed 5652 5653 := g5651
private theorem h38_39 : Mixed 5653 5654 := r5653
private theorem h37_39 : Mixed 5652 5654 := mixed_join (b:=5653) h37_38 h38_39
private theorem h36_39 : Mixed 5651 5654 := mixed_join (b:=5652) h36_37 h37_39
private theorem h39_40 : Mixed 5654 5657 := g5653
private theorem h40_41 : Mixed 5657 5658 := r5657
private theorem h41_42 : Mixed 5658 5659 := g5657
private theorem h40_42 : Mixed 5657 5659 := mixed_join (b:=5658) h40_41 h41_42
private theorem h39_42 : Mixed 5654 5659 := mixed_join (b:=5657) h39_40 h40_42
private theorem h36_42 : Mixed 5651 5659 := mixed_join (b:=5654) h36_39 h39_42
private theorem h42_43 : Mixed 5659 5660 := r5659
private theorem h43_44 : Mixed 5660 5669 := g5659
private theorem h44_45 : Mixed 5669 5670 := r5669
private theorem h43_45 : Mixed 5660 5670 := mixed_join (b:=5669) h43_44 h44_45
private theorem h42_45 : Mixed 5659 5670 := mixed_join (b:=5660) h42_43 h43_45
private theorem h45_46 : Mixed 5670 5683 := g5669
private theorem h46_47 : Mixed 5683 5684 := r5683
private theorem h47_48 : Mixed 5684 5689 := g5683
private theorem h46_48 : Mixed 5683 5689 := mixed_join (b:=5684) h46_47 h47_48
private theorem h45_48 : Mixed 5670 5689 := mixed_join (b:=5683) h45_46 h46_48
private theorem h42_48 : Mixed 5659 5689 := mixed_join (b:=5670) h42_45 h45_48
private theorem h36_48 : Mixed 5651 5689 := mixed_join (b:=5659) h36_42 h42_48
private theorem h24_48 : Mixed 5581 5689 := mixed_join (b:=5651) h24_36 h36_48
private theorem h0_48 : Mixed 5483 5689 := mixed_join (b:=5581) h0_24 h24_48
private theorem h48_49 : Mixed 5689 5690 := r5689
private theorem h49_50 : Mixed 5690 5693 := g5689
private theorem h50_51 : Mixed 5693 5694 := r5693
private theorem h49_51 : Mixed 5690 5694 := mixed_join (b:=5693) h49_50 h50_51
private theorem h48_51 : Mixed 5689 5694 := mixed_join (b:=5690) h48_49 h49_51
private theorem h51_52 : Mixed 5694 5701 := g5693
private theorem h52_53 : Mixed 5701 5702 := r5701
private theorem h53_54 : Mixed 5702 5711 := g5701
private theorem h52_54 : Mixed 5701 5711 := mixed_join (b:=5702) h52_53 h53_54
private theorem h51_54 : Mixed 5694 5711 := mixed_join (b:=5701) h51_52 h52_54
private theorem h48_54 : Mixed 5689 5711 := mixed_join (b:=5694) h48_51 h51_54
private theorem h54_55 : Mixed 5711 5712 := r5711
private theorem h55_56 : Mixed 5712 5717 := g5711
private theorem h56_57 : Mixed 5717 5718 := r5717
private theorem h55_57 : Mixed 5712 5718 := mixed_join (b:=5717) h55_56 h56_57
private theorem h54_57 : Mixed 5711 5718 := mixed_join (b:=5712) h54_55 h55_57
private theorem h57_58 : Mixed 5718 5737 := g5717
private theorem h58_59 : Mixed 5737 5738 := r5737
private theorem h59_60 : Mixed 5738 5741 := g5737
private theorem h58_60 : Mixed 5737 5741 := mixed_join (b:=5738) h58_59 h59_60
private theorem h57_60 : Mixed 5718 5741 := mixed_join (b:=5737) h57_58 h58_60
private theorem h54_60 : Mixed 5711 5741 := mixed_join (b:=5718) h54_57 h57_60
private theorem h48_60 : Mixed 5689 5741 := mixed_join (b:=5711) h48_54 h54_60
private theorem h60_61 : Mixed 5741 5742 := r5741
private theorem h61_62 : Mixed 5742 5743 := g5741
private theorem h62_63 : Mixed 5743 5744 := r5743
private theorem h61_63 : Mixed 5742 5744 := mixed_join (b:=5743) h61_62 h62_63
private theorem h60_63 : Mixed 5741 5744 := mixed_join (b:=5742) h60_61 h61_63
private theorem h63_64 : Mixed 5744 5749 := g5743
private theorem h64_65 : Mixed 5749 5750 := r5749
private theorem h65_66 : Mixed 5750 5779 := g5749
private theorem h64_66 : Mixed 5749 5779 := mixed_join (b:=5750) h64_65 h65_66
private theorem h63_66 : Mixed 5744 5779 := mixed_join (b:=5749) h63_64 h64_66
private theorem h60_66 : Mixed 5741 5779 := mixed_join (b:=5744) h60_63 h63_66
private theorem h66_67 : Mixed 5779 5780 := r5779
private theorem h67_68 : Mixed 5780 5783 := g5779
private theorem h68_69 : Mixed 5783 5784 := r5783
private theorem h67_69 : Mixed 5780 5784 := mixed_join (b:=5783) h67_68 h68_69
private theorem h66_69 : Mixed 5779 5784 := mixed_join (b:=5780) h66_67 h67_69
private theorem h69_70 : Mixed 5784 5791 := g5783
private theorem h70_71 : Mixed 5791 5792 := r5791
private theorem h71_72 : Mixed 5792 5801 := g5791
private theorem h70_72 : Mixed 5791 5801 := mixed_join (b:=5792) h70_71 h71_72
private theorem h69_72 : Mixed 5784 5801 := mixed_join (b:=5791) h69_70 h70_72
private theorem h66_72 : Mixed 5779 5801 := mixed_join (b:=5784) h66_69 h69_72
private theorem h60_72 : Mixed 5741 5801 := mixed_join (b:=5779) h60_66 h66_72
private theorem h48_72 : Mixed 5689 5801 := mixed_join (b:=5741) h48_60 h60_72
private theorem h72_73 : Mixed 5801 5802 := r5801
private theorem h73_74 : Mixed 5802 5807 := g5801
private theorem h74_75 : Mixed 5807 5808 := r5807
private theorem h73_75 : Mixed 5802 5808 := mixed_join (b:=5807) h73_74 h74_75
private theorem h72_75 : Mixed 5801 5808 := mixed_join (b:=5802) h72_73 h73_75
private theorem h75_76 : Mixed 5808 5813 := g5807
private theorem h76_77 : Mixed 5813 5814 := r5813
private theorem h77_78 : Mixed 5814 5821 := g5813
private theorem h76_78 : Mixed 5813 5821 := mixed_join (b:=5814) h76_77 h77_78
private theorem h75_78 : Mixed 5808 5821 := mixed_join (b:=5813) h75_76 h76_78
private theorem h72_78 : Mixed 5801 5821 := mixed_join (b:=5808) h72_75 h75_78
private theorem h78_79 : Mixed 5821 5822 := r5821
private theorem h79_80 : Mixed 5822 5827 := g5821
private theorem h80_81 : Mixed 5827 5828 := r5827
private theorem h79_81 : Mixed 5822 5828 := mixed_join (b:=5827) h79_80 h80_81
private theorem h78_81 : Mixed 5821 5828 := mixed_join (b:=5822) h78_79 h79_81
private theorem h81_82 : Mixed 5828 5839 := g5827
private theorem h82_83 : Mixed 5839 5840 := r5839
private theorem h83_84 : Mixed 5840 5843 := g5839
private theorem h82_84 : Mixed 5839 5843 := mixed_join (b:=5840) h82_83 h83_84
private theorem h81_84 : Mixed 5828 5843 := mixed_join (b:=5839) h81_82 h82_84
private theorem h78_84 : Mixed 5821 5843 := mixed_join (b:=5828) h78_81 h81_84
private theorem h72_84 : Mixed 5801 5843 := mixed_join (b:=5821) h72_78 h78_84
private theorem h84_85 : Mixed 5843 5844 := r5843
private theorem h85_86 : Mixed 5844 5849 := g5843
private theorem h86_87 : Mixed 5849 5850 := r5849
private theorem h85_87 : Mixed 5844 5850 := mixed_join (b:=5849) h85_86 h86_87
private theorem h84_87 : Mixed 5843 5850 := mixed_join (b:=5844) h84_85 h85_87
private theorem h87_88 : Mixed 5850 5851 := g5849
private theorem h88_89 : Mixed 5851 5852 := r5851
private theorem h89_90 : Mixed 5852 5857 := g5851
private theorem h88_90 : Mixed 5851 5857 := mixed_join (b:=5852) h88_89 h89_90
private theorem h87_90 : Mixed 5850 5857 := mixed_join (b:=5851) h87_88 h88_90
private theorem h84_90 : Mixed 5843 5857 := mixed_join (b:=5850) h84_87 h87_90
private theorem h90_91 : Mixed 5857 5858 := r5857
private theorem h91_92 : Mixed 5858 5861 := g5857
private theorem h92_93 : Mixed 5861 5862 := r5861
private theorem h91_93 : Mixed 5858 5862 := mixed_join (b:=5861) h91_92 h92_93
private theorem h90_93 : Mixed 5857 5862 := mixed_join (b:=5858) h90_91 h91_93
private theorem h93_94 : Mixed 5862 5867 := g5861
private theorem h94_95 : Mixed 5867 5868 := r5867
private theorem h95_96 : Mixed 5868 5869 := g5867
private theorem h94_96 : Mixed 5867 5869 := mixed_join (b:=5868) h94_95 h95_96
private theorem h93_96 : Mixed 5862 5869 := mixed_join (b:=5867) h93_94 h94_96
private theorem h90_96 : Mixed 5857 5869 := mixed_join (b:=5862) h90_93 h93_96
private theorem h84_96 : Mixed 5843 5869 := mixed_join (b:=5857) h84_90 h90_96
private theorem h72_96 : Mixed 5801 5869 := mixed_join (b:=5843) h72_84 h84_96
private theorem h48_96 : Mixed 5689 5869 := mixed_join (b:=5801) h48_72 h72_96
private theorem h0_96 : Mixed 5483 5869 := mixed_join (b:=5689) h0_48 h48_96
public theorem rows : Mixed 5483 5869 := h0_96
end ButheNumeric.Rect.RectGroup016
