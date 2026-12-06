module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup007
private theorem s2027x0_1 : Sum (candidate 2027) 1 192 (-247) := checked (by decide +kernel)
private theorem s2027x1_2 : Sum (candidate 2027) 193 192 (-2442) := checked (by decide +kernel)
private theorem s2027x0_2 : Sum (candidate 2027) 1 384 (-2689) := join (a:=1) (n:=192) (m:=192) (z:=(-247)) (w:=(-2442)) s2027x0_1 s2027x1_2
private theorem s2027x2_3 : Sum (candidate 2027) 385 192 (-385) := checked (by decide +kernel)
private theorem s2027x3_4 : Sum (candidate 2027) 577 192 12302 := checked (by decide +kernel)
private theorem s2027x4_5 : Sum (candidate 2027) 769 156 (-13182) := checked (by decide +kernel)
private theorem s2027x3_5 : Sum (candidate 2027) 577 348 (-880) := join (a:=577) (n:=192) (m:=156) (z:=12302) (w:=(-13182)) s2027x3_4 s2027x4_5
private theorem s2027x2_5 : Sum (candidate 2027) 385 540 (-1265) := join (a:=385) (n:=192) (m:=348) (z:=(-385)) (w:=(-880)) s2027x2_3 s2027x3_5
private theorem s2027x0_5 : Sum (candidate 2027) 1 924 (-3954) := join (a:=1) (n:=384) (m:=540) (z:=(-2689)) (w:=(-1265)) s2027x0_2 s2027x2_5
private theorem p2027x0_1 : Sum (page 2027) 0 32 454487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x1_2 : Sum (page 2027) 32 32 (-366285) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x0_2 : Sum (page 2027) 0 64 88202 := join (a:=0) (n:=32) (m:=32) (z:=454487) (w:=(-366285)) p2027x0_1 p2027x1_2
private theorem p2027x2_3 : Sum (page 2027) 64 32 (-467887) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x3_4 : Sum (page 2027) 96 32 332003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x2_4 : Sum (page 2027) 64 64 (-135884) := join (a:=64) (n:=32) (m:=32) (z:=(-467887)) (w:=332003) p2027x2_3 p2027x3_4
private theorem p2027x0_4 : Sum (page 2027) 0 128 (-47682) := join (a:=0) (n:=64) (m:=64) (z:=88202) (w:=(-135884)) p2027x0_2 p2027x2_4
private theorem p2027x4_5 : Sum (page 2027) 128 32 49308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x5_6 : Sum (page 2027) 160 32 15955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x4_6 : Sum (page 2027) 128 64 65263 := join (a:=128) (n:=32) (m:=32) (z:=49308) (w:=15955) p2027x4_5 p2027x5_6
private theorem p2027x6_7 : Sum (page 2027) 192 32 (-216144) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x7_8 : Sum (page 2027) 224 32 238593 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x6_8 : Sum (page 2027) 192 64 22449 := join (a:=192) (n:=32) (m:=32) (z:=(-216144)) (w:=238593) p2027x6_7 p2027x7_8
private theorem p2027x4_8 : Sum (page 2027) 128 128 87712 := join (a:=128) (n:=64) (m:=64) (z:=65263) (w:=22449) p2027x4_6 p2027x6_8
private theorem p2027x0_8 : Sum (page 2027) 0 256 40030 := join (a:=0) (n:=128) (m:=128) (z:=(-47682)) (w:=87712) p2027x0_4 p2027x4_8
private theorem p2027x8_9 : Sum (page 2027) 256 32 193609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x9_10 : Sum (page 2027) 288 32 (-343858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x8_10 : Sum (page 2027) 256 64 (-150249) := join (a:=256) (n:=32) (m:=32) (z:=193609) (w:=(-343858)) p2027x8_9 p2027x9_10
private theorem p2027x10_11 : Sum (page 2027) 320 32 (-110869) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x11_12 : Sum (page 2027) 352 32 206676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x10_12 : Sum (page 2027) 320 64 95807 := join (a:=320) (n:=32) (m:=32) (z:=(-110869)) (w:=206676) p2027x10_11 p2027x11_12
private theorem p2027x8_12 : Sum (page 2027) 256 128 (-54442) := join (a:=256) (n:=64) (m:=64) (z:=(-150249)) (w:=95807) p2027x8_10 p2027x10_12
private theorem p2027x12_13 : Sum (page 2027) 384 32 157816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x13_14 : Sum (page 2027) 416 32 (-4972) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x12_14 : Sum (page 2027) 384 64 152844 := join (a:=384) (n:=32) (m:=32) (z:=157816) (w:=(-4972)) p2027x12_13 p2027x13_14
private theorem p2027x14_15 : Sum (page 2027) 448 32 (-109864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x15_16 : Sum (page 2027) 480 32 (-139885) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x16_17 : Sum (page 2027) 512 9 11784 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2027x15_17 : Sum (page 2027) 480 41 (-128101) := join (a:=480) (n:=32) (m:=9) (z:=(-139885)) (w:=11784) p2027x15_16 p2027x16_17
private theorem p2027x14_17 : Sum (page 2027) 448 73 (-237965) := join (a:=448) (n:=32) (m:=41) (z:=(-109864)) (w:=(-128101)) p2027x14_15 p2027x15_17
private theorem p2027x12_17 : Sum (page 2027) 384 137 (-85121) := join (a:=384) (n:=64) (m:=73) (z:=152844) (w:=(-237965)) p2027x12_14 p2027x14_17
private theorem p2027x8_17 : Sum (page 2027) 256 265 (-139563) := join (a:=256) (n:=128) (m:=137) (z:=(-54442)) (w:=(-85121)) p2027x8_12 p2027x12_17
private theorem p2027x0_17 : Sum (page 2027) 0 521 (-99533) := join (a:=0) (n:=256) (m:=265) (z:=40030) (w:=(-139563)) p2027x0_8 p2027x8_17
private theorem r2027 : Mixed 2027 2028 := rect_one (certify (K:=924) (blocks:=521) (s:=(-3954)) (t:=(-99533)) (by decide +kernel) s2027x0_5 p2027x0_17 (by decide +kernel))
private theorem g2027 : Mixed 2028 2029 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s2029x0_1 : Sum (candidate 2029) 1 192 (-635) := checked (by decide +kernel)
private theorem s2029x1_2 : Sum (candidate 2029) 193 192 (-2427) := checked (by decide +kernel)
private theorem s2029x0_2 : Sum (candidate 2029) 1 384 (-3062) := join (a:=1) (n:=192) (m:=192) (z:=(-635)) (w:=(-2427)) s2029x0_1 s2029x1_2
private theorem s2029x2_3 : Sum (candidate 2029) 385 192 (-245) := checked (by decide +kernel)
private theorem s2029x3_4 : Sum (candidate 2029) 577 192 12530 := checked (by decide +kernel)
private theorem s2029x4_5 : Sum (candidate 2029) 769 155 (-13297) := checked (by decide +kernel)
private theorem s2029x3_5 : Sum (candidate 2029) 577 347 (-767) := join (a:=577) (n:=192) (m:=155) (z:=12530) (w:=(-13297)) s2029x3_4 s2029x4_5
private theorem s2029x2_5 : Sum (candidate 2029) 385 539 (-1012) := join (a:=385) (n:=192) (m:=347) (z:=(-245)) (w:=(-767)) s2029x2_3 s2029x3_5
private theorem s2029x0_5 : Sum (candidate 2029) 1 923 (-4074) := join (a:=1) (n:=384) (m:=539) (z:=(-3062)) (w:=(-1012)) s2029x0_2 s2029x2_5
private theorem p2029x0_1 : Sum (page 2029) 0 32 453996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x1_2 : Sum (page 2029) 32 32 (-365855) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x0_2 : Sum (page 2029) 0 64 88141 := join (a:=0) (n:=32) (m:=32) (z:=453996) (w:=(-365855)) p2029x0_1 p2029x1_2
private theorem p2029x2_3 : Sum (page 2029) 64 32 (-467547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x3_4 : Sum (page 2029) 96 32 331526 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x2_4 : Sum (page 2029) 64 64 (-136021) := join (a:=64) (n:=32) (m:=32) (z:=(-467547)) (w:=331526) p2029x2_3 p2029x3_4
private theorem p2029x0_4 : Sum (page 2029) 0 128 (-47880) := join (a:=0) (n:=64) (m:=64) (z:=88141) (w:=(-136021)) p2029x0_2 p2029x2_4
private theorem p2029x4_5 : Sum (page 2029) 128 32 49215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x5_6 : Sum (page 2029) 160 32 15974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x4_6 : Sum (page 2029) 128 64 65189 := join (a:=128) (n:=32) (m:=32) (z:=49215) (w:=15974) p2029x4_5 p2029x5_6
private theorem p2029x6_7 : Sum (page 2029) 192 32 (-215982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x7_8 : Sum (page 2029) 224 32 238392 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x6_8 : Sum (page 2029) 192 64 22410 := join (a:=192) (n:=32) (m:=32) (z:=(-215982)) (w:=238392) p2029x6_7 p2029x7_8
private theorem p2029x4_8 : Sum (page 2029) 128 128 87599 := join (a:=128) (n:=64) (m:=64) (z:=65189) (w:=22410) p2029x4_6 p2029x6_8
private theorem p2029x0_8 : Sum (page 2029) 0 256 39719 := join (a:=0) (n:=128) (m:=128) (z:=(-47880)) (w:=87599) p2029x0_4 p2029x4_8
private theorem p2029x8_9 : Sum (page 2029) 256 32 193503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x9_10 : Sum (page 2029) 288 32 (-343300) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x8_10 : Sum (page 2029) 256 64 (-149797) := join (a:=256) (n:=32) (m:=32) (z:=193503) (w:=(-343300)) p2029x8_9 p2029x9_10
private theorem p2029x10_11 : Sum (page 2029) 320 32 (-110772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x11_12 : Sum (page 2029) 352 32 206386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x10_12 : Sum (page 2029) 320 64 95614 := join (a:=320) (n:=32) (m:=32) (z:=(-110772)) (w:=206386) p2029x10_11 p2029x11_12
private theorem p2029x8_12 : Sum (page 2029) 256 128 (-54183) := join (a:=256) (n:=64) (m:=64) (z:=(-149797)) (w:=95614) p2029x8_10 p2029x10_12
private theorem p2029x12_13 : Sum (page 2029) 384 32 157760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x13_14 : Sum (page 2029) 416 32 (-4925) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x12_14 : Sum (page 2029) 384 64 152835 := join (a:=384) (n:=32) (m:=32) (z:=157760) (w:=(-4925)) p2029x12_13 p2029x13_14
private theorem p2029x14_15 : Sum (page 2029) 448 32 (-109728) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x15_16 : Sum (page 2029) 480 32 (-139734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x16_17 : Sum (page 2029) 512 9 11790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2029x15_17 : Sum (page 2029) 480 41 (-127944) := join (a:=480) (n:=32) (m:=9) (z:=(-139734)) (w:=11790) p2029x15_16 p2029x16_17
private theorem p2029x14_17 : Sum (page 2029) 448 73 (-237672) := join (a:=448) (n:=32) (m:=41) (z:=(-109728)) (w:=(-127944)) p2029x14_15 p2029x15_17
private theorem p2029x12_17 : Sum (page 2029) 384 137 (-84837) := join (a:=384) (n:=64) (m:=73) (z:=152835) (w:=(-237672)) p2029x12_14 p2029x14_17
private theorem p2029x8_17 : Sum (page 2029) 256 265 (-139020) := join (a:=256) (n:=128) (m:=137) (z:=(-54183)) (w:=(-84837)) p2029x8_12 p2029x12_17
private theorem p2029x0_17 : Sum (page 2029) 0 521 (-99301) := join (a:=0) (n:=256) (m:=265) (z:=39719) (w:=(-139020)) p2029x0_8 p2029x8_17
private theorem r2029 : Mixed 2029 2030 := rect_one (certify (K:=923) (blocks:=521) (s:=(-4074)) (t:=(-99301)) (by decide +kernel) s2029x0_5 p2029x0_17 (by decide +kernel))
private theorem g2029 : Mixed 2030 2039 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02098400602) (by decide +kernel))
private theorem s2039x0_1 : Sum (candidate 2039) 1 192 39 := checked (by decide +kernel)
private theorem s2039x1_2 : Sum (candidate 2039) 193 192 (-3075) := checked (by decide +kernel)
private theorem s2039x0_2 : Sum (candidate 2039) 1 384 (-3036) := join (a:=1) (n:=192) (m:=192) (z:=39) (w:=(-3075)) s2039x0_1 s2039x1_2
private theorem s2039x2_3 : Sum (candidate 2039) 385 192 (-600) := checked (by decide +kernel)
private theorem s2039x3_4 : Sum (candidate 2039) 577 192 12926 := checked (by decide +kernel)
private theorem s2039x4_5 : Sum (candidate 2039) 769 153 (-13634) := checked (by decide +kernel)
private theorem s2039x3_5 : Sum (candidate 2039) 577 345 (-708) := join (a:=577) (n:=192) (m:=153) (z:=12926) (w:=(-13634)) s2039x3_4 s2039x4_5
private theorem s2039x2_5 : Sum (candidate 2039) 385 537 (-1308) := join (a:=385) (n:=192) (m:=345) (z:=(-600)) (w:=(-708)) s2039x2_3 s2039x3_5
private theorem s2039x0_5 : Sum (candidate 2039) 1 921 (-4344) := join (a:=1) (n:=384) (m:=537) (z:=(-3036)) (w:=(-1308)) s2039x0_2 s2039x2_5
private theorem p2039x0_1 : Sum (page 2039) 0 32 451776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x1_2 : Sum (page 2039) 32 32 (-364011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x0_2 : Sum (page 2039) 0 64 87765 := join (a:=0) (n:=32) (m:=32) (z:=451776) (w:=(-364011)) p2039x0_1 p2039x1_2
private theorem p2039x2_3 : Sum (page 2039) 64 32 (-465191) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x3_4 : Sum (page 2039) 96 32 329959 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x2_4 : Sum (page 2039) 64 64 (-135232) := join (a:=64) (n:=32) (m:=32) (z:=(-465191)) (w:=329959) p2039x2_3 p2039x3_4
private theorem p2039x0_4 : Sum (page 2039) 0 128 (-47467) := join (a:=0) (n:=64) (m:=64) (z:=87765) (w:=(-135232)) p2039x0_2 p2039x2_4
private theorem p2039x4_5 : Sum (page 2039) 128 32 49108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x5_6 : Sum (page 2039) 160 32 15842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x4_6 : Sum (page 2039) 128 64 64950 := join (a:=128) (n:=32) (m:=32) (z:=49108) (w:=15842) p2039x4_5 p2039x5_6
private theorem p2039x6_7 : Sum (page 2039) 192 32 (-214917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x7_8 : Sum (page 2039) 224 32 237329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x6_8 : Sum (page 2039) 192 64 22412 := join (a:=192) (n:=32) (m:=32) (z:=(-214917)) (w:=237329) p2039x6_7 p2039x7_8
private theorem p2039x4_8 : Sum (page 2039) 128 128 87362 := join (a:=128) (n:=64) (m:=64) (z:=64950) (w:=22412) p2039x4_6 p2039x6_8
private theorem p2039x0_8 : Sum (page 2039) 0 256 39895 := join (a:=0) (n:=128) (m:=128) (z:=(-47467)) (w:=87362) p2039x0_4 p2039x4_8
private theorem p2039x8_9 : Sum (page 2039) 256 32 192423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x9_10 : Sum (page 2039) 288 32 (-341727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x8_10 : Sum (page 2039) 256 64 (-149304) := join (a:=256) (n:=32) (m:=32) (z:=192423) (w:=(-341727)) p2039x8_9 p2039x9_10
private theorem p2039x10_11 : Sum (page 2039) 320 32 (-110232) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x11_12 : Sum (page 2039) 352 32 205354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x10_12 : Sum (page 2039) 320 64 95122 := join (a:=320) (n:=32) (m:=32) (z:=(-110232)) (w:=205354) p2039x10_11 p2039x11_12
private theorem p2039x8_12 : Sum (page 2039) 256 128 (-54182) := join (a:=256) (n:=64) (m:=64) (z:=(-149304)) (w:=95122) p2039x8_10 p2039x10_12
private theorem p2039x12_13 : Sum (page 2039) 384 32 156985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x13_14 : Sum (page 2039) 416 32 (-4829) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x12_14 : Sum (page 2039) 384 64 152156 := join (a:=384) (n:=32) (m:=32) (z:=156985) (w:=(-4829)) p2039x12_13 p2039x13_14
private theorem p2039x14_15 : Sum (page 2039) 448 32 (-109265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x15_16 : Sum (page 2039) 480 32 (-139090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x16_17 : Sum (page 2039) 512 8 30099 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2039x15_17 : Sum (page 2039) 480 40 (-108991) := join (a:=480) (n:=32) (m:=8) (z:=(-139090)) (w:=30099) p2039x15_16 p2039x16_17
private theorem p2039x14_17 : Sum (page 2039) 448 72 (-218256) := join (a:=448) (n:=32) (m:=40) (z:=(-109265)) (w:=(-108991)) p2039x14_15 p2039x15_17
private theorem p2039x12_17 : Sum (page 2039) 384 136 (-66100) := join (a:=384) (n:=64) (m:=72) (z:=152156) (w:=(-218256)) p2039x12_14 p2039x14_17
private theorem p2039x8_17 : Sum (page 2039) 256 264 (-120282) := join (a:=256) (n:=128) (m:=136) (z:=(-54182)) (w:=(-66100)) p2039x8_12 p2039x12_17
private theorem p2039x0_17 : Sum (page 2039) 0 520 (-80387) := join (a:=0) (n:=256) (m:=264) (z:=39895) (w:=(-120282)) p2039x0_8 p2039x8_17
private theorem r2039 : Mixed 2039 2040 := rect_one (certify (K:=921) (blocks:=520) (s:=(-4344)) (t:=(-80387)) (by decide +kernel) s2039x0_5 p2039x0_17 (by decide +kernel))
private theorem g2039 : Mixed 2040 2048 := from_sparse (skip_interval (n:=8) (w:=0xb8080a04048081a08) (by decide +kernel))
private theorem s2048x0_1 : Sum (candidate 2048) 1 192 199 := checked (by decide +kernel)
private theorem s2048x1_2 : Sum (candidate 2048) 193 192 (-3459) := checked (by decide +kernel)
private theorem s2048x0_2 : Sum (candidate 2048) 1 384 (-3260) := join (a:=1) (n:=192) (m:=192) (z:=199) (w:=(-3459)) s2048x0_1 s2048x1_2
private theorem s2048x2_3 : Sum (candidate 2048) 385 192 (-797) := checked (by decide +kernel)
private theorem s2048x3_4 : Sum (candidate 2048) 577 192 13130 := checked (by decide +kernel)
private theorem s2048x4_5 : Sum (candidate 2048) 769 152 (-13706) := checked (by decide +kernel)
private theorem s2048x3_5 : Sum (candidate 2048) 577 344 (-576) := join (a:=577) (n:=192) (m:=152) (z:=13130) (w:=(-13706)) s2048x3_4 s2048x4_5
private theorem s2048x2_5 : Sum (candidate 2048) 385 536 (-1373) := join (a:=385) (n:=192) (m:=344) (z:=(-797)) (w:=(-576)) s2048x2_3 s2048x3_5
private theorem s2048x0_5 : Sum (candidate 2048) 1 920 (-4633) := join (a:=1) (n:=384) (m:=536) (z:=(-3260)) (w:=(-1373)) s2048x0_2 s2048x2_5
private theorem p2048x0_1 : Sum (page 2048) 0 32 449805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x1_2 : Sum (page 2048) 32 32 (-362465) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x0_2 : Sum (page 2048) 0 64 87340 := join (a:=0) (n:=32) (m:=32) (z:=449805) (w:=(-362465)) p2048x0_1 p2048x1_2
private theorem p2048x2_3 : Sum (page 2048) 64 32 (-463189) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x3_4 : Sum (page 2048) 96 32 328533 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x2_4 : Sum (page 2048) 64 64 (-134656) := join (a:=64) (n:=32) (m:=32) (z:=(-463189)) (w:=328533) p2048x2_3 p2048x3_4
private theorem p2048x0_4 : Sum (page 2048) 0 128 (-47316) := join (a:=0) (n:=64) (m:=64) (z:=87340) (w:=(-134656)) p2048x0_2 p2048x2_4
private theorem p2048x4_5 : Sum (page 2048) 128 32 48818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x5_6 : Sum (page 2048) 160 32 15816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x4_6 : Sum (page 2048) 128 64 64634 := join (a:=128) (n:=32) (m:=32) (z:=48818) (w:=15816) p2048x4_5 p2048x5_6
private theorem p2048x6_7 : Sum (page 2048) 192 32 (-213915) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x7_8 : Sum (page 2048) 224 32 236160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x6_8 : Sum (page 2048) 192 64 22245 := join (a:=192) (n:=32) (m:=32) (z:=(-213915)) (w:=236160) p2048x6_7 p2048x7_8
private theorem p2048x4_8 : Sum (page 2048) 128 128 86879 := join (a:=128) (n:=64) (m:=64) (z:=64634) (w:=22245) p2048x4_6 p2048x6_8
private theorem p2048x0_8 : Sum (page 2048) 0 256 39563 := join (a:=0) (n:=128) (m:=128) (z:=(-47316)) (w:=86879) p2048x0_4 p2048x4_8
private theorem p2048x8_9 : Sum (page 2048) 256 32 191618 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x9_10 : Sum (page 2048) 288 32 (-340225) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x8_10 : Sum (page 2048) 256 64 (-148607) := join (a:=256) (n:=32) (m:=32) (z:=191618) (w:=(-340225)) p2048x8_9 p2048x9_10
private theorem p2048x10_11 : Sum (page 2048) 320 32 (-109770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x11_12 : Sum (page 2048) 352 32 204488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x10_12 : Sum (page 2048) 320 64 94718 := join (a:=320) (n:=32) (m:=32) (z:=(-109770)) (w:=204488) p2048x10_11 p2048x11_12
private theorem p2048x8_12 : Sum (page 2048) 256 128 (-53889) := join (a:=256) (n:=64) (m:=64) (z:=(-148607)) (w:=94718) p2048x8_10 p2048x10_12
private theorem p2048x12_13 : Sum (page 2048) 384 32 156292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x13_14 : Sum (page 2048) 416 32 (-4849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x12_14 : Sum (page 2048) 384 64 151443 := join (a:=384) (n:=32) (m:=32) (z:=156292) (w:=(-4849)) p2048x12_13 p2048x13_14
private theorem p2048x14_15 : Sum (page 2048) 448 32 (-108713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x15_16 : Sum (page 2048) 480 32 (-138430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x16_17 : Sum (page 2048) 512 6 580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2048x15_17 : Sum (page 2048) 480 38 (-137850) := join (a:=480) (n:=32) (m:=6) (z:=(-138430)) (w:=580) p2048x15_16 p2048x16_17
private theorem p2048x14_17 : Sum (page 2048) 448 70 (-246563) := join (a:=448) (n:=32) (m:=38) (z:=(-108713)) (w:=(-137850)) p2048x14_15 p2048x15_17
private theorem p2048x12_17 : Sum (page 2048) 384 134 (-95120) := join (a:=384) (n:=64) (m:=70) (z:=151443) (w:=(-246563)) p2048x12_14 p2048x14_17
private theorem p2048x8_17 : Sum (page 2048) 256 262 (-149009) := join (a:=256) (n:=128) (m:=134) (z:=(-53889)) (w:=(-95120)) p2048x8_12 p2048x12_17
private theorem p2048x0_17 : Sum (page 2048) 0 518 (-109446) := join (a:=0) (n:=256) (m:=262) (z:=39563) (w:=(-149009)) p2048x0_8 p2048x8_17
private theorem r2048 : Mixed 2048 2049 := rect_one (certify (K:=920) (blocks:=518) (s:=(-4633)) (t:=(-109446)) (by decide +kernel) s2048x0_5 p2048x0_17 (by decide +kernel))
private theorem g2048 : Mixed 2049 2053 := from_sparse (skip_interval (n:=4) (w:=0x201c0403) (by decide +kernel))
private theorem s2053x0_1 : Sum (candidate 2053) 1 192 804 := checked (by decide +kernel)
private theorem s2053x1_2 : Sum (candidate 2053) 193 192 (-4492) := checked (by decide +kernel)
private theorem s2053x0_2 : Sum (candidate 2053) 1 384 (-3688) := join (a:=1) (n:=192) (m:=192) (z:=804) (w:=(-4492)) s2053x0_1 s2053x1_2
private theorem s2053x2_3 : Sum (candidate 2053) 385 192 (-858) := checked (by decide +kernel)
private theorem s2053x3_4 : Sum (candidate 2053) 577 192 13446 := checked (by decide +kernel)
private theorem s2053x4_5 : Sum (candidate 2053) 769 150 (-13691) := checked (by decide +kernel)
private theorem s2053x3_5 : Sum (candidate 2053) 577 342 (-245) := join (a:=577) (n:=192) (m:=150) (z:=13446) (w:=(-13691)) s2053x3_4 s2053x4_5
private theorem s2053x2_5 : Sum (candidate 2053) 385 534 (-1103) := join (a:=385) (n:=192) (m:=342) (z:=(-858)) (w:=(-245)) s2053x2_3 s2053x3_5
private theorem s2053x0_5 : Sum (candidate 2053) 1 918 (-4791) := join (a:=1) (n:=384) (m:=534) (z:=(-3688)) (w:=(-1103)) s2053x0_2 s2053x2_5
private theorem p2053x0_1 : Sum (page 2053) 0 32 448675 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x1_2 : Sum (page 2053) 32 32 (-361626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x0_2 : Sum (page 2053) 0 64 87049 := join (a:=0) (n:=32) (m:=32) (z:=448675) (w:=(-361626)) p2053x0_1 p2053x1_2
private theorem p2053x2_3 : Sum (page 2053) 64 32 (-461918) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x3_4 : Sum (page 2053) 96 32 327783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x2_4 : Sum (page 2053) 64 64 (-134135) := join (a:=64) (n:=32) (m:=32) (z:=(-461918)) (w:=327783) p2053x2_3 p2053x3_4
private theorem p2053x0_4 : Sum (page 2053) 0 128 (-47086) := join (a:=0) (n:=64) (m:=64) (z:=87049) (w:=(-134135)) p2053x0_2 p2053x2_4
private theorem p2053x4_5 : Sum (page 2053) 128 32 48688 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x5_6 : Sum (page 2053) 160 32 15799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x4_6 : Sum (page 2053) 128 64 64487 := join (a:=128) (n:=32) (m:=32) (z:=48688) (w:=15799) p2053x4_5 p2053x5_6
private theorem p2053x6_7 : Sum (page 2053) 192 32 (-213466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x7_8 : Sum (page 2053) 224 32 235546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x6_8 : Sum (page 2053) 192 64 22080 := join (a:=192) (n:=32) (m:=32) (z:=(-213466)) (w:=235546) p2053x6_7 p2053x7_8
private theorem p2053x4_8 : Sum (page 2053) 128 128 86567 := join (a:=128) (n:=64) (m:=64) (z:=64487) (w:=22080) p2053x4_6 p2053x6_8
private theorem p2053x0_8 : Sum (page 2053) 0 256 39481 := join (a:=0) (n:=128) (m:=128) (z:=(-47086)) (w:=86567) p2053x0_4 p2053x4_8
private theorem p2053x8_9 : Sum (page 2053) 256 32 191224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x9_10 : Sum (page 2053) 288 32 (-339315) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x8_10 : Sum (page 2053) 256 64 (-148091) := join (a:=256) (n:=32) (m:=32) (z:=191224) (w:=(-339315)) p2053x8_9 p2053x9_10
private theorem p2053x10_11 : Sum (page 2053) 320 32 (-109459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x11_12 : Sum (page 2053) 352 32 203970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x10_12 : Sum (page 2053) 320 64 94511 := join (a:=320) (n:=32) (m:=32) (z:=(-109459)) (w:=203970) p2053x10_11 p2053x11_12
private theorem p2053x8_12 : Sum (page 2053) 256 128 (-53580) := join (a:=256) (n:=64) (m:=64) (z:=(-148091)) (w:=94511) p2053x8_10 p2053x10_12
private theorem p2053x12_13 : Sum (page 2053) 384 32 155934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x13_14 : Sum (page 2053) 416 32 (-4851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x12_14 : Sum (page 2053) 384 64 151083 := join (a:=384) (n:=32) (m:=32) (z:=155934) (w:=(-4851)) p2053x12_13 p2053x13_14
private theorem p2053x14_15 : Sum (page 2053) 448 32 (-108487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x15_16 : Sum (page 2053) 480 32 (-138130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x16_17 : Sum (page 2053) 512 6 593 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2053x15_17 : Sum (page 2053) 480 38 (-137537) := join (a:=480) (n:=32) (m:=6) (z:=(-138130)) (w:=593) p2053x15_16 p2053x16_17
private theorem p2053x14_17 : Sum (page 2053) 448 70 (-246024) := join (a:=448) (n:=32) (m:=38) (z:=(-108487)) (w:=(-137537)) p2053x14_15 p2053x15_17
private theorem p2053x12_17 : Sum (page 2053) 384 134 (-94941) := join (a:=384) (n:=64) (m:=70) (z:=151083) (w:=(-246024)) p2053x12_14 p2053x14_17
private theorem p2053x8_17 : Sum (page 2053) 256 262 (-148521) := join (a:=256) (n:=128) (m:=134) (z:=(-53580)) (w:=(-94941)) p2053x8_12 p2053x12_17
private theorem p2053x0_17 : Sum (page 2053) 0 518 (-109040) := join (a:=0) (n:=256) (m:=262) (z:=39481) (w:=(-148521)) p2053x0_8 p2053x8_17
private theorem r2053 : Mixed 2053 2054 := rect_one (certify (K:=918) (blocks:=518) (s:=(-4791)) (t:=(-109040)) (by decide +kernel) s2053x0_5 p2053x0_17 (by decide +kernel))
private theorem g2053 : Mixed 2054 2063 := from_sparse (skip_interval (n:=9) (w:=0x2048103a02088200602) (by decide +kernel))
private theorem s2063x0_1 : Sum (candidate 2063) 1 192 788 := checked (by decide +kernel)
private theorem s2063x1_2 : Sum (candidate 2063) 193 192 (-4444) := checked (by decide +kernel)
private theorem s2063x0_2 : Sum (candidate 2063) 1 384 (-3656) := join (a:=1) (n:=192) (m:=192) (z:=788) (w:=(-4444)) s2063x0_1 s2063x1_2
private theorem s2063x2_3 : Sum (candidate 2063) 385 192 (-1060) := checked (by decide +kernel)
private theorem s2063x3_4 : Sum (candidate 2063) 577 192 13828 := checked (by decide +kernel)
private theorem s2063x4_5 : Sum (candidate 2063) 769 149 (-13962) := checked (by decide +kernel)
private theorem s2063x3_5 : Sum (candidate 2063) 577 341 (-134) := join (a:=577) (n:=192) (m:=149) (z:=13828) (w:=(-13962)) s2063x3_4 s2063x4_5
private theorem s2063x2_5 : Sum (candidate 2063) 385 533 (-1194) := join (a:=385) (n:=192) (m:=341) (z:=(-1060)) (w:=(-134)) s2063x2_3 s2063x3_5
private theorem s2063x0_5 : Sum (candidate 2063) 1 917 (-4850) := join (a:=1) (n:=384) (m:=533) (z:=(-3656)) (w:=(-1194)) s2063x0_2 s2063x2_5
private theorem p2063x0_1 : Sum (page 2063) 0 32 446555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x1_2 : Sum (page 2063) 32 32 (-359894) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x0_2 : Sum (page 2063) 0 64 86661 := join (a:=0) (n:=32) (m:=32) (z:=446555) (w:=(-359894)) p2063x0_1 p2063x1_2
private theorem p2063x2_3 : Sum (page 2063) 64 32 (-459748) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x3_4 : Sum (page 2063) 96 32 326118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x2_4 : Sum (page 2063) 64 64 (-133630) := join (a:=64) (n:=32) (m:=32) (z:=(-459748)) (w:=326118) p2063x2_3 p2063x3_4
private theorem p2063x0_4 : Sum (page 2063) 0 128 (-46969) := join (a:=0) (n:=64) (m:=64) (z:=86661) (w:=(-133630)) p2063x0_2 p2063x2_4
private theorem p2063x4_5 : Sum (page 2063) 128 32 48490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x5_6 : Sum (page 2063) 160 32 15732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x4_6 : Sum (page 2063) 128 64 64222 := join (a:=128) (n:=32) (m:=32) (z:=48490) (w:=15732) p2063x4_5 p2063x5_6
private theorem p2063x6_7 : Sum (page 2063) 192 32 (-212448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x7_8 : Sum (page 2063) 224 32 234446 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x6_8 : Sum (page 2063) 192 64 21998 := join (a:=192) (n:=32) (m:=32) (z:=(-212448)) (w:=234446) p2063x6_7 p2063x7_8
private theorem p2063x4_8 : Sum (page 2063) 128 128 86220 := join (a:=128) (n:=64) (m:=64) (z:=64222) (w:=21998) p2063x4_6 p2063x6_8
private theorem p2063x0_8 : Sum (page 2063) 0 256 39251 := join (a:=0) (n:=128) (m:=128) (z:=(-46969)) (w:=86220) p2063x0_4 p2063x4_8
private theorem p2063x8_9 : Sum (page 2063) 256 32 190224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x9_10 : Sum (page 2063) 288 32 (-337777) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x8_10 : Sum (page 2063) 256 64 (-147553) := join (a:=256) (n:=32) (m:=32) (z:=190224) (w:=(-337777)) p2063x8_9 p2063x9_10
private theorem p2063x10_11 : Sum (page 2063) 320 32 (-109027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x11_12 : Sum (page 2063) 352 32 202948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x10_12 : Sum (page 2063) 320 64 93921 := join (a:=320) (n:=32) (m:=32) (z:=(-109027)) (w:=202948) p2063x10_11 p2063x11_12
private theorem p2063x8_12 : Sum (page 2063) 256 128 (-53632) := join (a:=256) (n:=64) (m:=64) (z:=(-147553)) (w:=93921) p2063x8_10 p2063x10_12
private theorem p2063x12_13 : Sum (page 2063) 384 32 155115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x13_14 : Sum (page 2063) 416 32 (-4834) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x12_14 : Sum (page 2063) 384 64 150281 := join (a:=384) (n:=32) (m:=32) (z:=155115) (w:=(-4834)) p2063x12_13 p2063x13_14
private theorem p2063x14_15 : Sum (page 2063) 448 32 (-107937) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x15_16 : Sum (page 2063) 480 32 (-137432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x16_17 : Sum (page 2063) 512 4 (-33317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2063x15_17 : Sum (page 2063) 480 36 (-170749) := join (a:=480) (n:=32) (m:=4) (z:=(-137432)) (w:=(-33317)) p2063x15_16 p2063x16_17
private theorem p2063x14_17 : Sum (page 2063) 448 68 (-278686) := join (a:=448) (n:=32) (m:=36) (z:=(-107937)) (w:=(-170749)) p2063x14_15 p2063x15_17
private theorem p2063x12_17 : Sum (page 2063) 384 132 (-128405) := join (a:=384) (n:=64) (m:=68) (z:=150281) (w:=(-278686)) p2063x12_14 p2063x14_17
private theorem p2063x8_17 : Sum (page 2063) 256 260 (-182037) := join (a:=256) (n:=128) (m:=132) (z:=(-53632)) (w:=(-128405)) p2063x8_12 p2063x12_17
private theorem p2063x0_17 : Sum (page 2063) 0 516 (-142786) := join (a:=0) (n:=256) (m:=260) (z:=39251) (w:=(-182037)) p2063x0_8 p2063x8_17
private theorem r2063 : Mixed 2063 2064 := rect_one (certify (K:=917) (blocks:=516) (s:=(-4850)) (t:=(-142786)) (by decide +kernel) s2063x0_5 p2063x0_17 (by decide +kernel))
private theorem g2063 : Mixed 2064 2069 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s2069x0_1 : Sum (candidate 2069) 1 192 927 := checked (by decide +kernel)
private theorem s2069x1_2 : Sum (candidate 2069) 193 192 (-4647) := checked (by decide +kernel)
private theorem s2069x0_2 : Sum (candidate 2069) 1 384 (-3720) := join (a:=1) (n:=192) (m:=192) (z:=927) (w:=(-4647)) s2069x0_1 s2069x1_2
private theorem s2069x2_3 : Sum (candidate 2069) 385 192 (-1250) := checked (by decide +kernel)
private theorem s2069x3_4 : Sum (candidate 2069) 577 192 13792 := checked (by decide +kernel)
private theorem s2069x4_5 : Sum (candidate 2069) 769 146 (-13867) := checked (by decide +kernel)
private theorem s2069x3_5 : Sum (candidate 2069) 577 338 (-75) := join (a:=577) (n:=192) (m:=146) (z:=13792) (w:=(-13867)) s2069x3_4 s2069x4_5
private theorem s2069x2_5 : Sum (candidate 2069) 385 530 (-1325) := join (a:=385) (n:=192) (m:=338) (z:=(-1250)) (w:=(-75)) s2069x2_3 s2069x3_5
private theorem s2069x0_5 : Sum (candidate 2069) 1 914 (-5045) := join (a:=1) (n:=384) (m:=530) (z:=(-3720)) (w:=(-1325)) s2069x0_2 s2069x2_5
private theorem p2069x0_1 : Sum (page 2069) 0 32 445271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x1_2 : Sum (page 2069) 32 32 (-358837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x0_2 : Sum (page 2069) 0 64 86434 := join (a:=0) (n:=32) (m:=32) (z:=445271) (w:=(-358837)) p2069x0_1 p2069x1_2
private theorem p2069x2_3 : Sum (page 2069) 64 32 (-458453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x3_4 : Sum (page 2069) 96 32 325186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x2_4 : Sum (page 2069) 64 64 (-133267) := join (a:=64) (n:=32) (m:=32) (z:=(-458453)) (w:=325186) p2069x2_3 p2069x3_4
private theorem p2069x0_4 : Sum (page 2069) 0 128 (-46833) := join (a:=0) (n:=64) (m:=64) (z:=86434) (w:=(-133267)) p2069x0_2 p2069x2_4
private theorem p2069x4_5 : Sum (page 2069) 128 32 48287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x5_6 : Sum (page 2069) 160 32 15680 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x4_6 : Sum (page 2069) 128 64 63967 := join (a:=128) (n:=32) (m:=32) (z:=48287) (w:=15680) p2069x4_5 p2069x5_6
private theorem p2069x6_7 : Sum (page 2069) 192 32 (-211769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x7_8 : Sum (page 2069) 224 32 233800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x6_8 : Sum (page 2069) 192 64 22031 := join (a:=192) (n:=32) (m:=32) (z:=(-211769)) (w:=233800) p2069x6_7 p2069x7_8
private theorem p2069x4_8 : Sum (page 2069) 128 128 85998 := join (a:=128) (n:=64) (m:=64) (z:=63967) (w:=22031) p2069x4_6 p2069x6_8
private theorem p2069x0_8 : Sum (page 2069) 0 256 39165 := join (a:=0) (n:=128) (m:=128) (z:=(-46833)) (w:=85998) p2069x0_4 p2069x4_8
private theorem p2069x8_9 : Sum (page 2069) 256 32 189664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x9_10 : Sum (page 2069) 288 32 (-336785) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x8_10 : Sum (page 2069) 256 64 (-147121) := join (a:=256) (n:=32) (m:=32) (z:=189664) (w:=(-336785)) p2069x8_9 p2069x9_10
private theorem p2069x10_11 : Sum (page 2069) 320 32 (-108652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x11_12 : Sum (page 2069) 352 32 202437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x10_12 : Sum (page 2069) 320 64 93785 := join (a:=320) (n:=32) (m:=32) (z:=(-108652)) (w:=202437) p2069x10_11 p2069x11_12
private theorem p2069x8_12 : Sum (page 2069) 256 128 (-53336) := join (a:=256) (n:=64) (m:=64) (z:=(-147121)) (w:=93785) p2069x8_10 p2069x10_12
private theorem p2069x12_13 : Sum (page 2069) 384 32 154769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x13_14 : Sum (page 2069) 416 32 (-4814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x12_14 : Sum (page 2069) 384 64 149955 := join (a:=384) (n:=32) (m:=32) (z:=154769) (w:=(-4814)) p2069x12_13 p2069x13_14
private theorem p2069x14_15 : Sum (page 2069) 448 32 (-107673) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x15_16 : Sum (page 2069) 480 32 (-137024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x16_17 : Sum (page 2069) 512 4 (-33195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2069x15_17 : Sum (page 2069) 480 36 (-170219) := join (a:=480) (n:=32) (m:=4) (z:=(-137024)) (w:=(-33195)) p2069x15_16 p2069x16_17
private theorem p2069x14_17 : Sum (page 2069) 448 68 (-277892) := join (a:=448) (n:=32) (m:=36) (z:=(-107673)) (w:=(-170219)) p2069x14_15 p2069x15_17
private theorem p2069x12_17 : Sum (page 2069) 384 132 (-127937) := join (a:=384) (n:=64) (m:=68) (z:=149955) (w:=(-277892)) p2069x12_14 p2069x14_17
private theorem p2069x8_17 : Sum (page 2069) 256 260 (-181273) := join (a:=256) (n:=128) (m:=132) (z:=(-53336)) (w:=(-127937)) p2069x8_12 p2069x12_17
private theorem p2069x0_17 : Sum (page 2069) 0 516 (-142108) := join (a:=0) (n:=256) (m:=260) (z:=39165) (w:=(-181273)) p2069x0_8 p2069x8_17
private theorem r2069 : Mixed 2069 2070 := rect_one (certify (K:=914) (blocks:=516) (s:=(-5045)) (t:=(-142108)) (by decide +kernel) s2069x0_5 p2069x0_17 (by decide +kernel))
private theorem g2069 : Mixed 2070 2081 := from_sparse (skip_interval (n:=11) (w:=0x8036020f8103202018202602) (by decide +kernel))
private theorem s2081x0_1 : Sum (candidate 2081) 1 192 1593 := checked (by decide +kernel)
private theorem s2081x1_2 : Sum (candidate 2081) 193 192 (-5499) := checked (by decide +kernel)
private theorem s2081x0_2 : Sum (candidate 2081) 1 384 (-3906) := join (a:=1) (n:=192) (m:=192) (z:=1593) (w:=(-5499)) s2081x0_1 s2081x1_2
private theorem s2081x2_3 : Sum (candidate 2081) 385 192 (-1753) := checked (by decide +kernel)
private theorem s2081x3_4 : Sum (candidate 2081) 577 192 13676 := checked (by decide +kernel)
private theorem s2081x4_5 : Sum (candidate 2081) 769 144 (-13827) := checked (by decide +kernel)
private theorem s2081x3_5 : Sum (candidate 2081) 577 336 (-151) := join (a:=577) (n:=192) (m:=144) (z:=13676) (w:=(-13827)) s2081x3_4 s2081x4_5
private theorem s2081x2_5 : Sum (candidate 2081) 385 528 (-1904) := join (a:=385) (n:=192) (m:=336) (z:=(-1753)) (w:=(-151)) s2081x2_3 s2081x3_5
private theorem s2081x0_5 : Sum (candidate 2081) 1 912 (-5810) := join (a:=1) (n:=384) (m:=528) (z:=(-3906)) (w:=(-1904)) s2081x0_2 s2081x2_5
private theorem p2081x0_1 : Sum (page 2081) 0 32 442630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x1_2 : Sum (page 2081) 32 32 (-356737) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x0_2 : Sum (page 2081) 0 64 85893 := join (a:=0) (n:=32) (m:=32) (z:=442630) (w:=(-356737)) p2081x0_1 p2081x1_2
private theorem p2081x2_3 : Sum (page 2081) 64 32 (-455804) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x3_4 : Sum (page 2081) 96 32 323361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x2_4 : Sum (page 2081) 64 64 (-132443) := join (a:=64) (n:=32) (m:=32) (z:=(-455804)) (w:=323361) p2081x2_3 p2081x3_4
private theorem p2081x0_4 : Sum (page 2081) 0 128 (-46550) := join (a:=0) (n:=64) (m:=64) (z:=85893) (w:=(-132443)) p2081x0_2 p2081x2_4
private theorem p2081x4_5 : Sum (page 2081) 128 32 48005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x5_6 : Sum (page 2081) 160 32 15600 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x4_6 : Sum (page 2081) 128 64 63605 := join (a:=128) (n:=32) (m:=32) (z:=48005) (w:=15600) p2081x4_5 p2081x5_6
private theorem p2081x6_7 : Sum (page 2081) 192 32 (-210576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x7_8 : Sum (page 2081) 224 32 232424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x6_8 : Sum (page 2081) 192 64 21848 := join (a:=192) (n:=32) (m:=32) (z:=(-210576)) (w:=232424) p2081x6_7 p2081x7_8
private theorem p2081x4_8 : Sum (page 2081) 128 128 85453 := join (a:=128) (n:=64) (m:=64) (z:=63605) (w:=21848) p2081x4_6 p2081x6_8
private theorem p2081x0_8 : Sum (page 2081) 0 256 38903 := join (a:=0) (n:=128) (m:=128) (z:=(-46550)) (w:=85453) p2081x0_4 p2081x4_8
private theorem p2081x8_9 : Sum (page 2081) 256 32 188606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x9_10 : Sum (page 2081) 288 32 (-334806) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x8_10 : Sum (page 2081) 256 64 (-146200) := join (a:=256) (n:=32) (m:=32) (z:=188606) (w:=(-334806)) p2081x8_9 p2081x9_10
private theorem p2081x10_11 : Sum (page 2081) 320 32 (-107981) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x11_12 : Sum (page 2081) 352 32 201223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x10_12 : Sum (page 2081) 320 64 93242 := join (a:=320) (n:=32) (m:=32) (z:=(-107981)) (w:=201223) p2081x10_11 p2081x11_12
private theorem p2081x8_12 : Sum (page 2081) 256 128 (-52958) := join (a:=256) (n:=64) (m:=64) (z:=(-146200)) (w:=93242) p2081x8_10 p2081x10_12
private theorem p2081x12_13 : Sum (page 2081) 384 32 153885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x13_14 : Sum (page 2081) 416 32 (-4688) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x12_14 : Sum (page 2081) 384 64 149197 := join (a:=384) (n:=32) (m:=32) (z:=153885) (w:=(-4688)) p2081x12_13 p2081x13_14
private theorem p2081x14_15 : Sum (page 2081) 448 32 (-106965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x15_16 : Sum (page 2081) 480 32 (-136255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x16_17 : Sum (page 2081) 512 2 (-46623) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2081x15_17 : Sum (page 2081) 480 34 (-182878) := join (a:=480) (n:=32) (m:=2) (z:=(-136255)) (w:=(-46623)) p2081x15_16 p2081x16_17
private theorem p2081x14_17 : Sum (page 2081) 448 66 (-289843) := join (a:=448) (n:=32) (m:=34) (z:=(-106965)) (w:=(-182878)) p2081x14_15 p2081x15_17
private theorem p2081x12_17 : Sum (page 2081) 384 130 (-140646) := join (a:=384) (n:=64) (m:=66) (z:=149197) (w:=(-289843)) p2081x12_14 p2081x14_17
private theorem p2081x8_17 : Sum (page 2081) 256 258 (-193604) := join (a:=256) (n:=128) (m:=130) (z:=(-52958)) (w:=(-140646)) p2081x8_12 p2081x12_17
private theorem p2081x0_17 : Sum (page 2081) 0 514 (-154701) := join (a:=0) (n:=256) (m:=258) (z:=38903) (w:=(-193604)) p2081x0_8 p2081x8_17
private theorem r2081 : Mixed 2081 2082 := rect_one (certify (K:=912) (blocks:=514) (s:=(-5810)) (t:=(-154701)) (by decide +kernel) s2081x0_5 p2081x0_17 (by decide +kernel))
private theorem g2081 : Mixed 2082 2083 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s2083x0_1 : Sum (candidate 2083) 1 192 1178 := checked (by decide +kernel)
private theorem s2083x1_2 : Sum (candidate 2083) 193 192 (-5437) := checked (by decide +kernel)
private theorem s2083x0_2 : Sum (candidate 2083) 1 384 (-4259) := join (a:=1) (n:=192) (m:=192) (z:=1178) (w:=(-5437)) s2083x0_1 s2083x1_2
private theorem s2083x2_3 : Sum (candidate 2083) 385 192 (-1655) := checked (by decide +kernel)
private theorem s2083x3_4 : Sum (candidate 2083) 577 192 14112 := checked (by decide +kernel)
private theorem s2083x4_5 : Sum (candidate 2083) 769 144 (-13996) := checked (by decide +kernel)
private theorem s2083x3_5 : Sum (candidate 2083) 577 336 116 := join (a:=577) (n:=192) (m:=144) (z:=14112) (w:=(-13996)) s2083x3_4 s2083x4_5
private theorem s2083x2_5 : Sum (candidate 2083) 385 528 (-1539) := join (a:=385) (n:=192) (m:=336) (z:=(-1655)) (w:=116) s2083x2_3 s2083x3_5
private theorem s2083x0_5 : Sum (candidate 2083) 1 912 (-5798) := join (a:=1) (n:=384) (m:=528) (z:=(-4259)) (w:=(-1539)) s2083x0_2 s2083x2_5
private theorem p2083x0_1 : Sum (page 2083) 0 32 442277 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x1_2 : Sum (page 2083) 32 32 (-356324) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x0_2 : Sum (page 2083) 0 64 85953 := join (a:=0) (n:=32) (m:=32) (z:=442277) (w:=(-356324)) p2083x0_1 p2083x1_2
private theorem p2083x2_3 : Sum (page 2083) 64 32 (-455411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x3_4 : Sum (page 2083) 96 32 322989 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x2_4 : Sum (page 2083) 64 64 (-132422) := join (a:=64) (n:=32) (m:=32) (z:=(-455411)) (w:=322989) p2083x2_3 p2083x3_4
private theorem p2083x0_4 : Sum (page 2083) 0 128 (-46469) := join (a:=0) (n:=64) (m:=64) (z:=85953) (w:=(-132422)) p2083x0_2 p2083x2_4
private theorem p2083x4_5 : Sum (page 2083) 128 32 47953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x5_6 : Sum (page 2083) 160 32 15550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x4_6 : Sum (page 2083) 128 64 63503 := join (a:=128) (n:=32) (m:=32) (z:=47953) (w:=15550) p2083x4_5 p2083x5_6
private theorem p2083x6_7 : Sum (page 2083) 192 32 (-210390) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x7_8 : Sum (page 2083) 224 32 232157 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x6_8 : Sum (page 2083) 192 64 21767 := join (a:=192) (n:=32) (m:=32) (z:=(-210390)) (w:=232157) p2083x6_7 p2083x7_8
private theorem p2083x4_8 : Sum (page 2083) 128 128 85270 := join (a:=128) (n:=64) (m:=64) (z:=63503) (w:=21767) p2083x4_6 p2083x6_8
private theorem p2083x0_8 : Sum (page 2083) 0 256 38801 := join (a:=0) (n:=128) (m:=128) (z:=(-46469)) (w:=85270) p2083x0_4 p2083x4_8
private theorem p2083x8_9 : Sum (page 2083) 256 32 188491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x9_10 : Sum (page 2083) 288 32 (-334515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x8_10 : Sum (page 2083) 256 64 (-146024) := join (a:=256) (n:=32) (m:=32) (z:=188491) (w:=(-334515)) p2083x8_9 p2083x9_10
private theorem p2083x10_11 : Sum (page 2083) 320 32 (-107900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x11_12 : Sum (page 2083) 352 32 200996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x10_12 : Sum (page 2083) 320 64 93096 := join (a:=320) (n:=32) (m:=32) (z:=(-107900)) (w:=200996) p2083x10_11 p2083x11_12
private theorem p2083x8_12 : Sum (page 2083) 256 128 (-52928) := join (a:=256) (n:=64) (m:=64) (z:=(-146024)) (w:=93096) p2083x8_10 p2083x10_12
private theorem p2083x12_13 : Sum (page 2083) 384 32 153716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x13_14 : Sum (page 2083) 416 32 (-4718) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x12_14 : Sum (page 2083) 384 64 148998 := join (a:=384) (n:=32) (m:=32) (z:=153716) (w:=(-4718)) p2083x12_13 p2083x13_14
private theorem p2083x14_15 : Sum (page 2083) 448 32 (-106864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x15_16 : Sum (page 2083) 480 32 (-136154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x16_17 : Sum (page 2083) 512 2 (-46566) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2083x15_17 : Sum (page 2083) 480 34 (-182720) := join (a:=480) (n:=32) (m:=2) (z:=(-136154)) (w:=(-46566)) p2083x15_16 p2083x16_17
private theorem p2083x14_17 : Sum (page 2083) 448 66 (-289584) := join (a:=448) (n:=32) (m:=34) (z:=(-106864)) (w:=(-182720)) p2083x14_15 p2083x15_17
private theorem p2083x12_17 : Sum (page 2083) 384 130 (-140586) := join (a:=384) (n:=64) (m:=66) (z:=148998) (w:=(-289584)) p2083x12_14 p2083x14_17
private theorem p2083x8_17 : Sum (page 2083) 256 258 (-193514) := join (a:=256) (n:=128) (m:=130) (z:=(-52928)) (w:=(-140586)) p2083x8_12 p2083x12_17
private theorem p2083x0_17 : Sum (page 2083) 0 514 (-154713) := join (a:=0) (n:=256) (m:=258) (z:=38801) (w:=(-193514)) p2083x0_8 p2083x8_17
private theorem r2083 : Mixed 2083 2084 := rect_one (certify (K:=912) (blocks:=514) (s:=(-5798)) (t:=(-154713)) (by decide +kernel) s2083x0_5 p2083x0_17 (by decide +kernel))
private theorem g2083 : Mixed 2084 2087 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s2087x0_1 : Sum (candidate 2087) 1 192 1983 := checked (by decide +kernel)
private theorem s2087x1_2 : Sum (candidate 2087) 193 192 (-6132) := checked (by decide +kernel)
private theorem s2087x0_2 : Sum (candidate 2087) 1 384 (-4149) := join (a:=1) (n:=192) (m:=192) (z:=1983) (w:=(-6132)) s2087x0_1 s2087x1_2
private theorem s2087x2_3 : Sum (candidate 2087) 385 192 (-1726) := checked (by decide +kernel)
private theorem s2087x3_4 : Sum (candidate 2087) 577 192 13882 := checked (by decide +kernel)
private theorem s2087x4_5 : Sum (candidate 2087) 769 142 (-13673) := checked (by decide +kernel)
private theorem s2087x3_5 : Sum (candidate 2087) 577 334 209 := join (a:=577) (n:=192) (m:=142) (z:=13882) (w:=(-13673)) s2087x3_4 s2087x4_5
private theorem s2087x2_5 : Sum (candidate 2087) 385 526 (-1517) := join (a:=385) (n:=192) (m:=334) (z:=(-1726)) (w:=209) s2087x2_3 s2087x3_5
private theorem s2087x0_5 : Sum (candidate 2087) 1 910 (-5666) := join (a:=1) (n:=384) (m:=526) (z:=(-4149)) (w:=(-1517)) s2087x0_2 s2087x2_5
private theorem p2087x0_1 : Sum (page 2087) 0 32 441348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x1_2 : Sum (page 2087) 32 32 (-355712) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x0_2 : Sum (page 2087) 0 64 85636 := join (a:=0) (n:=32) (m:=32) (z:=441348) (w:=(-355712)) p2087x0_1 p2087x1_2
private theorem p2087x2_3 : Sum (page 2087) 64 32 (-454432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x3_4 : Sum (page 2087) 96 32 322306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x2_4 : Sum (page 2087) 64 64 (-132126) := join (a:=64) (n:=32) (m:=32) (z:=(-454432)) (w:=322306) p2087x2_3 p2087x3_4
private theorem p2087x0_4 : Sum (page 2087) 0 128 (-46490) := join (a:=0) (n:=64) (m:=64) (z:=85636) (w:=(-132126)) p2087x0_2 p2087x2_4
private theorem p2087x4_5 : Sum (page 2087) 128 32 47904 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x5_6 : Sum (page 2087) 160 32 15641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x4_6 : Sum (page 2087) 128 64 63545 := join (a:=128) (n:=32) (m:=32) (z:=47904) (w:=15641) p2087x4_5 p2087x5_6
private theorem p2087x6_7 : Sum (page 2087) 192 32 (-209939) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x7_8 : Sum (page 2087) 224 32 231669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x6_8 : Sum (page 2087) 192 64 21730 := join (a:=192) (n:=32) (m:=32) (z:=(-209939)) (w:=231669) p2087x6_7 p2087x7_8
private theorem p2087x4_8 : Sum (page 2087) 128 128 85275 := join (a:=128) (n:=64) (m:=64) (z:=63545) (w:=21730) p2087x4_6 p2087x6_8
private theorem p2087x0_8 : Sum (page 2087) 0 256 38785 := join (a:=0) (n:=128) (m:=128) (z:=(-46490)) (w:=85275) p2087x0_4 p2087x4_8
private theorem p2087x8_9 : Sum (page 2087) 256 32 188107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x9_10 : Sum (page 2087) 288 32 (-333866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x8_10 : Sum (page 2087) 256 64 (-145759) := join (a:=256) (n:=32) (m:=32) (z:=188107) (w:=(-333866)) p2087x8_9 p2087x9_10
private theorem p2087x10_11 : Sum (page 2087) 320 32 (-107700) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x11_12 : Sum (page 2087) 352 32 200627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x10_12 : Sum (page 2087) 320 64 92927 := join (a:=320) (n:=32) (m:=32) (z:=(-107700)) (w:=200627) p2087x10_11 p2087x11_12
private theorem p2087x8_12 : Sum (page 2087) 256 128 (-52832) := join (a:=256) (n:=64) (m:=64) (z:=(-145759)) (w:=92927) p2087x8_10 p2087x10_12
private theorem p2087x12_13 : Sum (page 2087) 384 32 153317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x13_14 : Sum (page 2087) 416 32 (-4732) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x12_14 : Sum (page 2087) 384 64 148585 := join (a:=384) (n:=32) (m:=32) (z:=153317) (w:=(-4732)) p2087x12_13 p2087x13_14
private theorem p2087x14_15 : Sum (page 2087) 448 32 (-106667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x15_16 : Sum (page 2087) 480 32 (-135889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x16_17 : Sum (page 2087) 512 2 (-46475) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2087x15_17 : Sum (page 2087) 480 34 (-182364) := join (a:=480) (n:=32) (m:=2) (z:=(-135889)) (w:=(-46475)) p2087x15_16 p2087x16_17
private theorem p2087x14_17 : Sum (page 2087) 448 66 (-289031) := join (a:=448) (n:=32) (m:=34) (z:=(-106667)) (w:=(-182364)) p2087x14_15 p2087x15_17
private theorem p2087x12_17 : Sum (page 2087) 384 130 (-140446) := join (a:=384) (n:=64) (m:=66) (z:=148585) (w:=(-289031)) p2087x12_14 p2087x14_17
private theorem p2087x8_17 : Sum (page 2087) 256 258 (-193278) := join (a:=256) (n:=128) (m:=130) (z:=(-52832)) (w:=(-140446)) p2087x8_12 p2087x12_17
private theorem p2087x0_17 : Sum (page 2087) 0 514 (-154493) := join (a:=0) (n:=256) (m:=258) (z:=38785) (w:=(-193278)) p2087x0_8 p2087x8_17
private theorem r2087 : Mixed 2087 2088 := rect_one (certify (K:=910) (blocks:=514) (s:=(-5666)) (t:=(-154493)) (by decide +kernel) s2087x0_5 p2087x0_17 (by decide +kernel))
private theorem g2087 : Mixed 2088 2089 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s2089x0_1 : Sum (candidate 2089) 1 192 1842 := checked (by decide +kernel)
private theorem s2089x1_2 : Sum (candidate 2089) 193 192 (-5713) := checked (by decide +kernel)
private theorem s2089x0_2 : Sum (candidate 2089) 1 384 (-3871) := join (a:=1) (n:=192) (m:=192) (z:=1842) (w:=(-5713)) s2089x0_1 s2089x1_2
private theorem s2089x2_3 : Sum (candidate 2089) 385 192 (-2115) := checked (by decide +kernel)
private theorem s2089x3_4 : Sum (candidate 2089) 577 192 13857 := checked (by decide +kernel)
private theorem s2089x4_5 : Sum (candidate 2089) 769 143 (-13655) := checked (by decide +kernel)
private theorem s2089x3_5 : Sum (candidate 2089) 577 335 202 := join (a:=577) (n:=192) (m:=143) (z:=13857) (w:=(-13655)) s2089x3_4 s2089x4_5
private theorem s2089x2_5 : Sum (candidate 2089) 385 527 (-1913) := join (a:=385) (n:=192) (m:=335) (z:=(-2115)) (w:=202) s2089x2_3 s2089x3_5
private theorem s2089x0_5 : Sum (candidate 2089) 1 911 (-5784) := join (a:=1) (n:=384) (m:=527) (z:=(-3871)) (w:=(-1913)) s2089x0_2 s2089x2_5
private theorem p2089x0_1 : Sum (page 2089) 0 32 440931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x1_2 : Sum (page 2089) 32 32 (-355299) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x0_2 : Sum (page 2089) 0 64 85632 := join (a:=0) (n:=32) (m:=32) (z:=440931) (w:=(-355299)) p2089x0_1 p2089x1_2
private theorem p2089x2_3 : Sum (page 2089) 64 32 (-454088) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x3_4 : Sum (page 2089) 96 32 322011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x2_4 : Sum (page 2089) 64 64 (-132077) := join (a:=64) (n:=32) (m:=32) (z:=(-454088)) (w:=322011) p2089x2_3 p2089x3_4
private theorem p2089x0_4 : Sum (page 2089) 0 128 (-46445) := join (a:=0) (n:=64) (m:=64) (z:=85632) (w:=(-132077)) p2089x0_2 p2089x2_4
private theorem p2089x4_5 : Sum (page 2089) 128 32 47777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x5_6 : Sum (page 2089) 160 32 15444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x4_6 : Sum (page 2089) 128 64 63221 := join (a:=128) (n:=32) (m:=32) (z:=47777) (w:=15444) p2089x4_5 p2089x5_6
private theorem p2089x6_7 : Sum (page 2089) 192 32 (-209749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x7_8 : Sum (page 2089) 224 32 231486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x6_8 : Sum (page 2089) 192 64 21737 := join (a:=192) (n:=32) (m:=32) (z:=(-209749)) (w:=231486) p2089x6_7 p2089x7_8
private theorem p2089x4_8 : Sum (page 2089) 128 128 84958 := join (a:=128) (n:=64) (m:=64) (z:=63221) (w:=21737) p2089x4_6 p2089x6_8
private theorem p2089x0_8 : Sum (page 2089) 0 256 38513 := join (a:=0) (n:=128) (m:=128) (z:=(-46445)) (w:=84958) p2089x0_4 p2089x4_8
private theorem p2089x8_9 : Sum (page 2089) 256 32 187913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x9_10 : Sum (page 2089) 288 32 (-333578) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x8_10 : Sum (page 2089) 256 64 (-145665) := join (a:=256) (n:=32) (m:=32) (z:=187913) (w:=(-333578)) p2089x8_9 p2089x9_10
private theorem p2089x10_11 : Sum (page 2089) 320 32 (-107534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x11_12 : Sum (page 2089) 352 32 200496 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x10_12 : Sum (page 2089) 320 64 92962 := join (a:=320) (n:=32) (m:=32) (z:=(-107534)) (w:=200496) p2089x10_11 p2089x11_12
private theorem p2089x8_12 : Sum (page 2089) 256 128 (-52703) := join (a:=256) (n:=64) (m:=64) (z:=(-145665)) (w:=92962) p2089x8_10 p2089x10_12
private theorem p2089x12_13 : Sum (page 2089) 384 32 153205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x13_14 : Sum (page 2089) 416 32 (-4778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x12_14 : Sum (page 2089) 384 64 148427 := join (a:=384) (n:=32) (m:=32) (z:=153205) (w:=(-4778)) p2089x12_13 p2089x13_14
private theorem p2089x14_15 : Sum (page 2089) 448 32 (-106570) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x15_16 : Sum (page 2089) 480 32 (-135763) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x16_17 : Sum (page 2089) 512 1 1828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2089x15_17 : Sum (page 2089) 480 33 (-133935) := join (a:=480) (n:=32) (m:=1) (z:=(-135763)) (w:=1828) p2089x15_16 p2089x16_17
private theorem p2089x14_17 : Sum (page 2089) 448 65 (-240505) := join (a:=448) (n:=32) (m:=33) (z:=(-106570)) (w:=(-133935)) p2089x14_15 p2089x15_17
private theorem p2089x12_17 : Sum (page 2089) 384 129 (-92078) := join (a:=384) (n:=64) (m:=65) (z:=148427) (w:=(-240505)) p2089x12_14 p2089x14_17
private theorem p2089x8_17 : Sum (page 2089) 256 257 (-144781) := join (a:=256) (n:=128) (m:=129) (z:=(-52703)) (w:=(-92078)) p2089x8_12 p2089x12_17
private theorem p2089x0_17 : Sum (page 2089) 0 513 (-106268) := join (a:=0) (n:=256) (m:=257) (z:=38513) (w:=(-144781)) p2089x0_8 p2089x8_17
private theorem r2089 : Mixed 2089 2090 := rect_one (certify (K:=911) (blocks:=513) (s:=(-5784)) (t:=(-106268)) (by decide +kernel) s2089x0_5 p2089x0_17 (by decide +kernel))
private theorem g2089 : Mixed 2090 2099 := from_sparse (skip_interval (n:=9) (w:=0x2048400a02038100602) (by decide +kernel))
private theorem s2099x0_1 : Sum (candidate 2099) 1 192 1575 := checked (by decide +kernel)
private theorem s2099x1_2 : Sum (candidate 2099) 193 192 (-5725) := checked (by decide +kernel)
private theorem s2099x0_2 : Sum (candidate 2099) 1 384 (-4150) := join (a:=1) (n:=192) (m:=192) (z:=1575) (w:=(-5725)) s2099x0_1 s2099x1_2
private theorem s2099x2_3 : Sum (candidate 2099) 385 192 (-2740) := checked (by decide +kernel)
private theorem s2099x3_4 : Sum (candidate 2099) 577 192 13730 := checked (by decide +kernel)
private theorem s2099x4_5 : Sum (candidate 2099) 769 140 (-13035) := checked (by decide +kernel)
private theorem s2099x3_5 : Sum (candidate 2099) 577 332 695 := join (a:=577) (n:=192) (m:=140) (z:=13730) (w:=(-13035)) s2099x3_4 s2099x4_5
private theorem s2099x2_5 : Sum (candidate 2099) 385 524 (-2045) := join (a:=385) (n:=192) (m:=332) (z:=(-2740)) (w:=695) s2099x2_3 s2099x3_5
private theorem s2099x0_5 : Sum (candidate 2099) 1 908 (-6195) := join (a:=1) (n:=384) (m:=524) (z:=(-4150)) (w:=(-2045)) s2099x0_2 s2099x2_5
private theorem p2099x0_1 : Sum (page 2099) 0 32 438891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x1_2 : Sum (page 2099) 32 32 (-353666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x0_2 : Sum (page 2099) 0 64 85225 := join (a:=0) (n:=32) (m:=32) (z:=438891) (w:=(-353666)) p2099x0_1 p2099x1_2
private theorem p2099x2_3 : Sum (page 2099) 64 32 (-451829) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x3_4 : Sum (page 2099) 96 32 320517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x2_4 : Sum (page 2099) 64 64 (-131312) := join (a:=64) (n:=32) (m:=32) (z:=(-451829)) (w:=320517) p2099x2_3 p2099x3_4
private theorem p2099x0_4 : Sum (page 2099) 0 128 (-46087) := join (a:=0) (n:=64) (m:=64) (z:=85225) (w:=(-131312)) p2099x0_2 p2099x2_4
private theorem p2099x4_5 : Sum (page 2099) 128 32 47550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x5_6 : Sum (page 2099) 160 32 15435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x4_6 : Sum (page 2099) 128 64 62985 := join (a:=128) (n:=32) (m:=32) (z:=47550) (w:=15435) p2099x4_5 p2099x5_6
private theorem p2099x6_7 : Sum (page 2099) 192 32 (-208793) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x7_8 : Sum (page 2099) 224 32 230420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x6_8 : Sum (page 2099) 192 64 21627 := join (a:=192) (n:=32) (m:=32) (z:=(-208793)) (w:=230420) p2099x6_7 p2099x7_8
private theorem p2099x4_8 : Sum (page 2099) 128 128 84612 := join (a:=128) (n:=64) (m:=64) (z:=62985) (w:=21627) p2099x4_6 p2099x6_8
private theorem p2099x0_8 : Sum (page 2099) 0 256 38525 := join (a:=0) (n:=128) (m:=128) (z:=(-46087)) (w:=84612) p2099x0_4 p2099x4_8
private theorem p2099x8_9 : Sum (page 2099) 256 32 187026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x9_10 : Sum (page 2099) 288 32 (-331943) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x8_10 : Sum (page 2099) 256 64 (-144917) := join (a:=256) (n:=32) (m:=32) (z:=187026) (w:=(-331943)) p2099x8_9 p2099x9_10
private theorem p2099x10_11 : Sum (page 2099) 320 32 (-107127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x11_12 : Sum (page 2099) 352 32 199482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x10_12 : Sum (page 2099) 320 64 92355 := join (a:=320) (n:=32) (m:=32) (z:=(-107127)) (w:=199482) p2099x10_11 p2099x11_12
private theorem p2099x8_12 : Sum (page 2099) 256 128 (-52562) := join (a:=256) (n:=64) (m:=64) (z:=(-144917)) (w:=92355) p2099x8_10 p2099x10_12
private theorem p2099x12_13 : Sum (page 2099) 384 32 152517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x13_14 : Sum (page 2099) 416 32 (-4713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x12_14 : Sum (page 2099) 384 64 147804 := join (a:=384) (n:=32) (m:=32) (z:=152517) (w:=(-4713)) p2099x12_13 p2099x13_14
private theorem p2099x14_15 : Sum (page 2099) 448 32 (-106046) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x15_16 : Sum (page 2099) 480 32 (-135025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2099x14_16 : Sum (page 2099) 448 64 (-241071) := join (a:=448) (n:=32) (m:=32) (z:=(-106046)) (w:=(-135025)) p2099x14_15 p2099x15_16
private theorem p2099x12_16 : Sum (page 2099) 384 128 (-93267) := join (a:=384) (n:=64) (m:=64) (z:=147804) (w:=(-241071)) p2099x12_14 p2099x14_16
private theorem p2099x8_16 : Sum (page 2099) 256 256 (-145829) := join (a:=256) (n:=128) (m:=128) (z:=(-52562)) (w:=(-93267)) p2099x8_12 p2099x12_16
private theorem p2099x0_16 : Sum (page 2099) 0 512 (-107304) := join (a:=0) (n:=256) (m:=256) (z:=38525) (w:=(-145829)) p2099x0_8 p2099x8_16
private theorem r2099 : Mixed 2099 2100 := rect_one (certify (K:=908) (blocks:=512) (s:=(-6195)) (t:=(-107304)) (by decide +kernel) s2099x0_5 p2099x0_16 (by decide +kernel))
private theorem g2099 : Mixed 2100 2111 := from_sparse (skip_interval (n:=11) (w:=0x80604158080a08018081604) (by decide +kernel))
private theorem s2111x0_1 : Sum (candidate 2111) 1 192 2393 := checked (by decide +kernel)
private theorem s2111x1_2 : Sum (candidate 2111) 193 192 (-6374) := checked (by decide +kernel)
private theorem s2111x0_2 : Sum (candidate 2111) 1 384 (-3981) := join (a:=1) (n:=192) (m:=192) (z:=2393) (w:=(-6374)) s2111x0_1 s2111x1_2
private theorem s2111x2_3 : Sum (candidate 2111) 385 192 (-3196) := checked (by decide +kernel)
private theorem s2111x3_4 : Sum (candidate 2111) 577 192 13200 := checked (by decide +kernel)
private theorem s2111x4_5 : Sum (candidate 2111) 769 137 (-12406) := checked (by decide +kernel)
private theorem s2111x3_5 : Sum (candidate 2111) 577 329 794 := join (a:=577) (n:=192) (m:=137) (z:=13200) (w:=(-12406)) s2111x3_4 s2111x4_5
private theorem s2111x2_5 : Sum (candidate 2111) 385 521 (-2402) := join (a:=385) (n:=192) (m:=329) (z:=(-3196)) (w:=794) s2111x2_3 s2111x3_5
private theorem s2111x0_5 : Sum (candidate 2111) 1 905 (-6383) := join (a:=1) (n:=384) (m:=521) (z:=(-3981)) (w:=(-2402)) s2111x0_2 s2111x2_5
private theorem p2111x0_1 : Sum (page 2111) 0 32 436348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x1_2 : Sum (page 2111) 32 32 (-351650) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x0_2 : Sum (page 2111) 0 64 84698 := join (a:=0) (n:=32) (m:=32) (z:=436348) (w:=(-351650)) p2111x0_1 p2111x1_2
private theorem p2111x2_3 : Sum (page 2111) 64 32 (-449314) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x3_4 : Sum (page 2111) 96 32 318698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x2_4 : Sum (page 2111) 64 64 (-130616) := join (a:=64) (n:=32) (m:=32) (z:=(-449314)) (w:=318698) p2111x2_3 p2111x3_4
private theorem p2111x0_4 : Sum (page 2111) 0 128 (-45918) := join (a:=0) (n:=64) (m:=64) (z:=84698) (w:=(-130616)) p2111x0_2 p2111x2_4
private theorem p2111x4_5 : Sum (page 2111) 128 32 47367 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x5_6 : Sum (page 2111) 160 32 15359 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x4_6 : Sum (page 2111) 128 64 62726 := join (a:=128) (n:=32) (m:=32) (z:=47367) (w:=15359) p2111x4_5 p2111x5_6
private theorem p2111x6_7 : Sum (page 2111) 192 32 (-207630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x7_8 : Sum (page 2111) 224 32 229100 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x6_8 : Sum (page 2111) 192 64 21470 := join (a:=192) (n:=32) (m:=32) (z:=(-207630)) (w:=229100) p2111x6_7 p2111x7_8
private theorem p2111x4_8 : Sum (page 2111) 128 128 84196 := join (a:=128) (n:=64) (m:=64) (z:=62726) (w:=21470) p2111x4_6 p2111x6_8
private theorem p2111x0_8 : Sum (page 2111) 0 256 38278 := join (a:=0) (n:=128) (m:=128) (z:=(-45918)) (w:=84196) p2111x0_4 p2111x4_8
private theorem p2111x8_9 : Sum (page 2111) 256 32 185951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x9_10 : Sum (page 2111) 288 32 (-330008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x8_10 : Sum (page 2111) 256 64 (-144057) := join (a:=256) (n:=32) (m:=32) (z:=185951) (w:=(-330008)) p2111x8_9 p2111x9_10
private theorem p2111x10_11 : Sum (page 2111) 320 32 (-106420) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x11_12 : Sum (page 2111) 352 32 198359 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x10_12 : Sum (page 2111) 320 64 91939 := join (a:=320) (n:=32) (m:=32) (z:=(-106420)) (w:=198359) p2111x10_11 p2111x11_12
private theorem p2111x8_12 : Sum (page 2111) 256 128 (-52118) := join (a:=256) (n:=64) (m:=64) (z:=(-144057)) (w:=91939) p2111x8_10 p2111x10_12
private theorem p2111x12_13 : Sum (page 2111) 384 32 151603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x13_14 : Sum (page 2111) 416 32 (-4669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x12_14 : Sum (page 2111) 384 64 146934 := join (a:=384) (n:=32) (m:=32) (z:=151603) (w:=(-4669)) p2111x12_13 p2111x13_14
private theorem p2111x14_15 : Sum (page 2111) 448 32 (-105480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x15_16 : Sum (page 2111) 480 31 (-166935) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2111x14_16 : Sum (page 2111) 448 63 (-272415) := join (a:=448) (n:=32) (m:=31) (z:=(-105480)) (w:=(-166935)) p2111x14_15 p2111x15_16
private theorem p2111x12_16 : Sum (page 2111) 384 127 (-125481) := join (a:=384) (n:=64) (m:=63) (z:=146934) (w:=(-272415)) p2111x12_14 p2111x14_16
private theorem p2111x8_16 : Sum (page 2111) 256 255 (-177599) := join (a:=256) (n:=128) (m:=127) (z:=(-52118)) (w:=(-125481)) p2111x8_12 p2111x12_16
private theorem p2111x0_16 : Sum (page 2111) 0 511 (-139321) := join (a:=0) (n:=256) (m:=255) (z:=38278) (w:=(-177599)) p2111x0_8 p2111x8_16
private theorem r2111 : Mixed 2111 2112 := rect_one (certify (K:=905) (blocks:=511) (s:=(-6383)) (t:=(-139321)) (by decide +kernel) s2111x0_5 p2111x0_16 (by decide +kernel))
private theorem g2111 : Mixed 2112 2113 := from_sparse (skip_interval (n:=1) (w:=0x21) (by decide +kernel))
private theorem s2113x0_1 : Sum (candidate 2113) 1 192 2161 := checked (by decide +kernel)
private theorem s2113x1_2 : Sum (candidate 2113) 193 192 (-6305) := checked (by decide +kernel)
private theorem s2113x0_2 : Sum (candidate 2113) 1 384 (-4144) := join (a:=1) (n:=192) (m:=192) (z:=2161) (w:=(-6305)) s2113x0_1 s2113x1_2
private theorem s2113x2_3 : Sum (candidate 2113) 385 192 (-3085) := checked (by decide +kernel)
private theorem s2113x3_4 : Sum (candidate 2113) 577 192 13091 := checked (by decide +kernel)
private theorem s2113x4_5 : Sum (candidate 2113) 769 138 (-12504) := checked (by decide +kernel)
private theorem s2113x3_5 : Sum (candidate 2113) 577 330 587 := join (a:=577) (n:=192) (m:=138) (z:=13091) (w:=(-12504)) s2113x3_4 s2113x4_5
private theorem s2113x2_5 : Sum (candidate 2113) 385 522 (-2498) := join (a:=385) (n:=192) (m:=330) (z:=(-3085)) (w:=587) s2113x2_3 s2113x3_5
private theorem s2113x0_5 : Sum (candidate 2113) 1 906 (-6642) := join (a:=1) (n:=384) (m:=522) (z:=(-4144)) (w:=(-2498)) s2113x0_2 s2113x2_5
private theorem p2113x0_1 : Sum (page 2113) 0 32 435988 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x1_2 : Sum (page 2113) 32 32 (-351363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x0_2 : Sum (page 2113) 0 64 84625 := join (a:=0) (n:=32) (m:=32) (z:=435988) (w:=(-351363)) p2113x0_1 p2113x1_2
private theorem p2113x2_3 : Sum (page 2113) 64 32 (-448918) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x3_4 : Sum (page 2113) 96 32 318433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x2_4 : Sum (page 2113) 64 64 (-130485) := join (a:=64) (n:=32) (m:=32) (z:=(-448918)) (w:=318433) p2113x2_3 p2113x3_4
private theorem p2113x0_4 : Sum (page 2113) 0 128 (-45860) := join (a:=0) (n:=64) (m:=64) (z:=84625) (w:=(-130485)) p2113x0_2 p2113x2_4
private theorem p2113x4_5 : Sum (page 2113) 128 32 47334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x5_6 : Sum (page 2113) 160 32 15370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x4_6 : Sum (page 2113) 128 64 62704 := join (a:=128) (n:=32) (m:=32) (z:=47334) (w:=15370) p2113x4_5 p2113x5_6
private theorem p2113x6_7 : Sum (page 2113) 192 32 (-207394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x7_8 : Sum (page 2113) 224 32 228942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x6_8 : Sum (page 2113) 192 64 21548 := join (a:=192) (n:=32) (m:=32) (z:=(-207394)) (w:=228942) p2113x6_7 p2113x7_8
private theorem p2113x4_8 : Sum (page 2113) 128 128 84252 := join (a:=128) (n:=64) (m:=64) (z:=62704) (w:=21548) p2113x4_6 p2113x6_8
private theorem p2113x0_8 : Sum (page 2113) 0 256 38392 := join (a:=0) (n:=128) (m:=128) (z:=(-45860)) (w:=84252) p2113x0_4 p2113x4_8
private theorem p2113x8_9 : Sum (page 2113) 256 32 185807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x9_10 : Sum (page 2113) 288 32 (-329792) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x8_10 : Sum (page 2113) 256 64 (-143985) := join (a:=256) (n:=32) (m:=32) (z:=185807) (w:=(-329792)) p2113x8_9 p2113x9_10
private theorem p2113x10_11 : Sum (page 2113) 320 32 (-106404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x11_12 : Sum (page 2113) 352 32 198165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x10_12 : Sum (page 2113) 320 64 91761 := join (a:=320) (n:=32) (m:=32) (z:=(-106404)) (w:=198165) p2113x10_11 p2113x11_12
private theorem p2113x8_12 : Sum (page 2113) 256 128 (-52224) := join (a:=256) (n:=64) (m:=64) (z:=(-143985)) (w:=91761) p2113x8_10 p2113x10_12
private theorem p2113x12_13 : Sum (page 2113) 384 32 151460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x13_14 : Sum (page 2113) 416 32 (-4680) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x12_14 : Sum (page 2113) 384 64 146780 := join (a:=384) (n:=32) (m:=32) (z:=151460) (w:=(-4680)) p2113x12_13 p2113x13_14
private theorem p2113x14_15 : Sum (page 2113) 448 32 (-105408) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x15_16 : Sum (page 2113) 480 30 (-141395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2113x14_16 : Sum (page 2113) 448 62 (-246803) := join (a:=448) (n:=32) (m:=30) (z:=(-105408)) (w:=(-141395)) p2113x14_15 p2113x15_16
private theorem p2113x12_16 : Sum (page 2113) 384 126 (-100023) := join (a:=384) (n:=64) (m:=62) (z:=146780) (w:=(-246803)) p2113x12_14 p2113x14_16
private theorem p2113x8_16 : Sum (page 2113) 256 254 (-152247) := join (a:=256) (n:=128) (m:=126) (z:=(-52224)) (w:=(-100023)) p2113x8_12 p2113x12_16
private theorem p2113x0_16 : Sum (page 2113) 0 510 (-113855) := join (a:=0) (n:=256) (m:=254) (z:=38392) (w:=(-152247)) p2113x0_8 p2113x8_16
private theorem r2113 : Mixed 2113 2114 := rect_one (certify (K:=906) (blocks:=510) (s:=(-6642)) (t:=(-113855)) (by decide +kernel) s2113x0_5 p2113x0_16 (by decide +kernel))
private theorem g2113 : Mixed 2114 2129 := from_sparse (skip_interval (n:=15) (w:=0x400602088101602018201a020e8101202) (by decide +kernel))
private theorem s2129x0_1 : Sum (candidate 2129) 1 192 2955 := checked (by decide +kernel)
private theorem s2129x1_2 : Sum (candidate 2129) 193 192 (-6868) := checked (by decide +kernel)
private theorem s2129x0_2 : Sum (candidate 2129) 1 384 (-3913) := join (a:=1) (n:=192) (m:=192) (z:=2955) (w:=(-6868)) s2129x0_1 s2129x1_2
private theorem s2129x2_3 : Sum (candidate 2129) 385 192 (-3575) := checked (by decide +kernel)
private theorem s2129x3_4 : Sum (candidate 2129) 577 192 12011 := checked (by decide +kernel)
private theorem s2129x4_5 : Sum (candidate 2129) 769 134 (-11442) := checked (by decide +kernel)
private theorem s2129x3_5 : Sum (candidate 2129) 577 326 569 := join (a:=577) (n:=192) (m:=134) (z:=12011) (w:=(-11442)) s2129x3_4 s2129x4_5
private theorem s2129x2_5 : Sum (candidate 2129) 385 518 (-3006) := join (a:=385) (n:=192) (m:=326) (z:=(-3575)) (w:=569) s2129x2_3 s2129x3_5
private theorem s2129x0_5 : Sum (candidate 2129) 1 902 (-6919) := join (a:=1) (n:=384) (m:=518) (z:=(-3913)) (w:=(-3006)) s2129x0_2 s2129x2_5
private theorem p2129x0_1 : Sum (page 2129) 0 32 432706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x1_2 : Sum (page 2129) 32 32 (-348674) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x0_2 : Sum (page 2129) 0 64 84032 := join (a:=0) (n:=32) (m:=32) (z:=432706) (w:=(-348674)) p2129x0_1 p2129x1_2
private theorem p2129x2_3 : Sum (page 2129) 64 32 (-445594) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x3_4 : Sum (page 2129) 96 32 315969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x2_4 : Sum (page 2129) 64 64 (-129625) := join (a:=64) (n:=32) (m:=32) (z:=(-445594)) (w:=315969) p2129x2_3 p2129x3_4
private theorem p2129x0_4 : Sum (page 2129) 0 128 (-45593) := join (a:=0) (n:=64) (m:=64) (z:=84032) (w:=(-129625)) p2129x0_2 p2129x2_4
private theorem p2129x4_5 : Sum (page 2129) 128 32 46935 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x5_6 : Sum (page 2129) 160 32 15238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x4_6 : Sum (page 2129) 128 64 62173 := join (a:=128) (n:=32) (m:=32) (z:=46935) (w:=15238) p2129x4_5 p2129x5_6
private theorem p2129x6_7 : Sum (page 2129) 192 32 (-205748) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x7_8 : Sum (page 2129) 224 32 227209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x6_8 : Sum (page 2129) 192 64 21461 := join (a:=192) (n:=32) (m:=32) (z:=(-205748)) (w:=227209) p2129x6_7 p2129x7_8
private theorem p2129x4_8 : Sum (page 2129) 128 128 83634 := join (a:=128) (n:=64) (m:=64) (z:=62173) (w:=21461) p2129x4_6 p2129x6_8
private theorem p2129x0_8 : Sum (page 2129) 0 256 38041 := join (a:=0) (n:=128) (m:=128) (z:=(-45593)) (w:=83634) p2129x0_4 p2129x4_8
private theorem p2129x8_9 : Sum (page 2129) 256 32 184289 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x9_10 : Sum (page 2129) 288 32 (-327252) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x8_10 : Sum (page 2129) 256 64 (-142963) := join (a:=256) (n:=32) (m:=32) (z:=184289) (w:=(-327252)) p2129x8_9 p2129x9_10
private theorem p2129x10_11 : Sum (page 2129) 320 32 (-105579) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x11_12 : Sum (page 2129) 352 32 196702 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x10_12 : Sum (page 2129) 320 64 91123 := join (a:=320) (n:=32) (m:=32) (z:=(-105579)) (w:=196702) p2129x10_11 p2129x11_12
private theorem p2129x8_12 : Sum (page 2129) 256 128 (-51840) := join (a:=256) (n:=64) (m:=64) (z:=(-142963)) (w:=91123) p2129x8_10 p2129x10_12
private theorem p2129x12_13 : Sum (page 2129) 384 32 150301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x13_14 : Sum (page 2129) 416 32 (-4668) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x12_14 : Sum (page 2129) 384 64 145633 := join (a:=384) (n:=32) (m:=32) (z:=150301) (w:=(-4668)) p2129x12_13 p2129x13_14
private theorem p2129x14_15 : Sum (page 2129) 448 32 (-104548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x15_16 : Sum (page 2129) 480 28 (-139430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2129x14_16 : Sum (page 2129) 448 60 (-243978) := join (a:=448) (n:=32) (m:=28) (z:=(-104548)) (w:=(-139430)) p2129x14_15 p2129x15_16
private theorem p2129x12_16 : Sum (page 2129) 384 124 (-98345) := join (a:=384) (n:=64) (m:=60) (z:=145633) (w:=(-243978)) p2129x12_14 p2129x14_16
private theorem p2129x8_16 : Sum (page 2129) 256 252 (-150185) := join (a:=256) (n:=128) (m:=124) (z:=(-51840)) (w:=(-98345)) p2129x8_12 p2129x12_16
private theorem p2129x0_16 : Sum (page 2129) 0 508 (-112144) := join (a:=0) (n:=256) (m:=252) (z:=38041) (w:=(-150185)) p2129x0_8 p2129x8_16
private theorem r2129 : Mixed 2129 2130 := rect_one (certify (K:=902) (blocks:=508) (s:=(-6919)) (t:=(-112144)) (by decide +kernel) s2129x0_5 p2129x0_16 (by decide +kernel))
private theorem g2129 : Mixed 2130 2131 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s2131x0_1 : Sum (candidate 2131) 1 192 3058 := checked (by decide +kernel)
private theorem s2131x1_2 : Sum (candidate 2131) 193 192 (-7210) := checked (by decide +kernel)
private theorem s2131x0_2 : Sum (candidate 2131) 1 384 (-4152) := join (a:=1) (n:=192) (m:=192) (z:=3058) (w:=(-7210)) s2131x0_1 s2131x1_2
private theorem s2131x2_3 : Sum (candidate 2131) 385 192 (-3647) := checked (by decide +kernel)
private theorem s2131x3_4 : Sum (candidate 2131) 577 192 12136 := checked (by decide +kernel)
private theorem s2131x4_5 : Sum (candidate 2131) 769 134 (-11575) := checked (by decide +kernel)
private theorem s2131x3_5 : Sum (candidate 2131) 577 326 561 := join (a:=577) (n:=192) (m:=134) (z:=12136) (w:=(-11575)) s2131x3_4 s2131x4_5
private theorem s2131x2_5 : Sum (candidate 2131) 385 518 (-3086) := join (a:=385) (n:=192) (m:=326) (z:=(-3647)) (w:=561) s2131x2_3 s2131x3_5
private theorem s2131x0_5 : Sum (candidate 2131) 1 902 (-7238) := join (a:=1) (n:=384) (m:=518) (z:=(-4152)) (w:=(-3086)) s2131x0_2 s2131x2_5
private theorem p2131x0_1 : Sum (page 2131) 0 32 432312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x1_2 : Sum (page 2131) 32 32 (-348311) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x0_2 : Sum (page 2131) 0 64 84001 := join (a:=0) (n:=32) (m:=32) (z:=432312) (w:=(-348311)) p2131x0_1 p2131x1_2
private theorem p2131x2_3 : Sum (page 2131) 64 32 (-445059) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x3_4 : Sum (page 2131) 96 32 315674 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x2_4 : Sum (page 2131) 64 64 (-129385) := join (a:=64) (n:=32) (m:=32) (z:=(-445059)) (w:=315674) p2131x2_3 p2131x3_4
private theorem p2131x0_4 : Sum (page 2131) 0 128 (-45384) := join (a:=0) (n:=64) (m:=64) (z:=84001) (w:=(-129385)) p2131x0_2 p2131x2_4
private theorem p2131x4_5 : Sum (page 2131) 128 32 46884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x5_6 : Sum (page 2131) 160 32 15249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x4_6 : Sum (page 2131) 128 64 62133 := join (a:=128) (n:=32) (m:=32) (z:=46884) (w:=15249) p2131x4_5 p2131x5_6
private theorem p2131x6_7 : Sum (page 2131) 192 32 (-205547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x7_8 : Sum (page 2131) 224 32 227000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x6_8 : Sum (page 2131) 192 64 21453 := join (a:=192) (n:=32) (m:=32) (z:=(-205547)) (w:=227000) p2131x6_7 p2131x7_8
private theorem p2131x4_8 : Sum (page 2131) 128 128 83586 := join (a:=128) (n:=64) (m:=64) (z:=62133) (w:=21453) p2131x4_6 p2131x6_8
private theorem p2131x0_8 : Sum (page 2131) 0 256 38202 := join (a:=0) (n:=128) (m:=128) (z:=(-45384)) (w:=83586) p2131x0_4 p2131x4_8
private theorem p2131x8_9 : Sum (page 2131) 256 32 184177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x9_10 : Sum (page 2131) 288 32 (-326925) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x8_10 : Sum (page 2131) 256 64 (-142748) := join (a:=256) (n:=32) (m:=32) (z:=184177) (w:=(-326925)) p2131x8_9 p2131x9_10
private theorem p2131x10_11 : Sum (page 2131) 320 32 (-105480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x11_12 : Sum (page 2131) 352 32 196471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x10_12 : Sum (page 2131) 320 64 90991 := join (a:=320) (n:=32) (m:=32) (z:=(-105480)) (w:=196471) p2131x10_11 p2131x11_12
private theorem p2131x8_12 : Sum (page 2131) 256 128 (-51757) := join (a:=256) (n:=64) (m:=64) (z:=(-142748)) (w:=90991) p2131x8_10 p2131x10_12
private theorem p2131x12_13 : Sum (page 2131) 384 32 150200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x13_14 : Sum (page 2131) 416 32 (-4671) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x12_14 : Sum (page 2131) 384 64 145529 := join (a:=384) (n:=32) (m:=32) (z:=150200) (w:=(-4671)) p2131x12_13 p2131x13_14
private theorem p2131x14_15 : Sum (page 2131) 448 32 (-104484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x15_16 : Sum (page 2131) 480 28 (-139315) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2131x14_16 : Sum (page 2131) 448 60 (-243799) := join (a:=448) (n:=32) (m:=28) (z:=(-104484)) (w:=(-139315)) p2131x14_15 p2131x15_16
private theorem p2131x12_16 : Sum (page 2131) 384 124 (-98270) := join (a:=384) (n:=64) (m:=60) (z:=145529) (w:=(-243799)) p2131x12_14 p2131x14_16
private theorem p2131x8_16 : Sum (page 2131) 256 252 (-150027) := join (a:=256) (n:=128) (m:=124) (z:=(-51757)) (w:=(-98270)) p2131x8_12 p2131x12_16
private theorem p2131x0_16 : Sum (page 2131) 0 508 (-111825) := join (a:=0) (n:=256) (m:=252) (z:=38202) (w:=(-150027)) p2131x0_8 p2131x8_16
private theorem r2131 : Mixed 2131 2132 := rect_one (certify (K:=902) (blocks:=508) (s:=(-7238)) (t:=(-111825)) (by decide +kernel) s2131x0_5 p2131x0_16 (by decide +kernel))
private theorem g2131 : Mixed 2132 2137 := from_sparse (skip_interval (n:=5) (w:=0x8028083604) (by decide +kernel))
private theorem s2137x0_1 : Sum (candidate 2137) 1 192 2542 := checked (by decide +kernel)
private theorem s2137x1_2 : Sum (candidate 2137) 193 192 (-6853) := checked (by decide +kernel)
private theorem s2137x0_2 : Sum (candidate 2137) 1 384 (-4311) := join (a:=1) (n:=192) (m:=192) (z:=2542) (w:=(-6853)) s2137x0_1 s2137x1_2
private theorem s2137x2_3 : Sum (candidate 2137) 385 192 (-3341) := checked (by decide +kernel)
private theorem s2137x3_4 : Sum (candidate 2137) 577 192 11555 := checked (by decide +kernel)
private theorem s2137x4_5 : Sum (candidate 2137) 769 133 (-11082) := checked (by decide +kernel)
private theorem s2137x3_5 : Sum (candidate 2137) 577 325 473 := join (a:=577) (n:=192) (m:=133) (z:=11555) (w:=(-11082)) s2137x3_4 s2137x4_5
private theorem s2137x2_5 : Sum (candidate 2137) 385 517 (-2868) := join (a:=385) (n:=192) (m:=325) (z:=(-3341)) (w:=473) s2137x2_3 s2137x3_5
private theorem s2137x0_5 : Sum (candidate 2137) 1 901 (-7179) := join (a:=1) (n:=384) (m:=517) (z:=(-4311)) (w:=(-2868)) s2137x0_2 s2137x2_5
private theorem p2137x0_1 : Sum (page 2137) 0 32 431088 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x1_2 : Sum (page 2137) 32 32 (-347469) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x0_2 : Sum (page 2137) 0 64 83619 := join (a:=0) (n:=32) (m:=32) (z:=431088) (w:=(-347469)) p2137x0_1 p2137x1_2
private theorem p2137x2_3 : Sum (page 2137) 64 32 (-443809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x3_4 : Sum (page 2137) 96 32 314709 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x2_4 : Sum (page 2137) 64 64 (-129100) := join (a:=64) (n:=32) (m:=32) (z:=(-443809)) (w:=314709) p2137x2_3 p2137x3_4
private theorem p2137x0_4 : Sum (page 2137) 0 128 (-45481) := join (a:=0) (n:=64) (m:=64) (z:=83619) (w:=(-129100)) p2137x0_2 p2137x2_4
private theorem p2137x4_5 : Sum (page 2137) 128 32 46793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x5_6 : Sum (page 2137) 160 32 15117 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x4_6 : Sum (page 2137) 128 64 61910 := join (a:=128) (n:=32) (m:=32) (z:=46793) (w:=15117) p2137x4_5 p2137x5_6
private theorem p2137x6_7 : Sum (page 2137) 192 32 (-205042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x7_8 : Sum (page 2137) 224 32 226391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x6_8 : Sum (page 2137) 192 64 21349 := join (a:=192) (n:=32) (m:=32) (z:=(-205042)) (w:=226391) p2137x6_7 p2137x7_8
private theorem p2137x4_8 : Sum (page 2137) 128 128 83259 := join (a:=128) (n:=64) (m:=64) (z:=61910) (w:=21349) p2137x4_6 p2137x6_8
private theorem p2137x0_8 : Sum (page 2137) 0 256 37778 := join (a:=0) (n:=128) (m:=128) (z:=(-45481)) (w:=83259) p2137x0_4 p2137x4_8
private theorem p2137x8_9 : Sum (page 2137) 256 32 183692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x9_10 : Sum (page 2137) 288 32 (-326021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x8_10 : Sum (page 2137) 256 64 (-142329) := join (a:=256) (n:=32) (m:=32) (z:=183692) (w:=(-326021)) p2137x8_9 p2137x9_10
private theorem p2137x10_11 : Sum (page 2137) 320 32 (-105185) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x11_12 : Sum (page 2137) 352 32 195943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x10_12 : Sum (page 2137) 320 64 90758 := join (a:=320) (n:=32) (m:=32) (z:=(-105185)) (w:=195943) p2137x10_11 p2137x11_12
private theorem p2137x8_12 : Sum (page 2137) 256 128 (-51571) := join (a:=256) (n:=64) (m:=64) (z:=(-142329)) (w:=90758) p2137x8_10 p2137x10_12
private theorem p2137x12_13 : Sum (page 2137) 384 32 149794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x13_14 : Sum (page 2137) 416 32 (-4669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x12_14 : Sum (page 2137) 384 64 145125 := join (a:=384) (n:=32) (m:=32) (z:=149794) (w:=(-4669)) p2137x12_13 p2137x13_14
private theorem p2137x14_15 : Sum (page 2137) 448 32 (-104224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x15_16 : Sum (page 2137) 480 27 (-135256) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2137x14_16 : Sum (page 2137) 448 59 (-239480) := join (a:=448) (n:=32) (m:=27) (z:=(-104224)) (w:=(-135256)) p2137x14_15 p2137x15_16
private theorem p2137x12_16 : Sum (page 2137) 384 123 (-94355) := join (a:=384) (n:=64) (m:=59) (z:=145125) (w:=(-239480)) p2137x12_14 p2137x14_16
private theorem p2137x8_16 : Sum (page 2137) 256 251 (-145926) := join (a:=256) (n:=128) (m:=123) (z:=(-51571)) (w:=(-94355)) p2137x8_12 p2137x12_16
private theorem p2137x0_16 : Sum (page 2137) 0 507 (-108148) := join (a:=0) (n:=256) (m:=251) (z:=37778) (w:=(-145926)) p2137x0_8 p2137x8_16
private theorem r2137 : Mixed 2137 2138 := rect_one (certify (K:=901) (blocks:=507) (s:=(-7179)) (t:=(-108148)) (by decide +kernel) s2137x0_5 p2137x0_16 (by decide +kernel))
private theorem g2137 : Mixed 2138 2141 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s2141x0_1 : Sum (candidate 2141) 1 192 3165 := checked (by decide +kernel)
private theorem s2141x1_2 : Sum (candidate 2141) 193 192 (-7641) := checked (by decide +kernel)
private theorem s2141x0_2 : Sum (candidate 2141) 1 384 (-4476) := join (a:=1) (n:=192) (m:=192) (z:=3165) (w:=(-7641)) s2141x0_1 s2141x1_2
private theorem s2141x2_3 : Sum (candidate 2141) 385 192 (-3449) := checked (by decide +kernel)
private theorem s2141x3_4 : Sum (candidate 2141) 577 192 11527 := checked (by decide +kernel)
private theorem s2141x4_5 : Sum (candidate 2141) 769 131 (-10833) := checked (by decide +kernel)
private theorem s2141x3_5 : Sum (candidate 2141) 577 323 694 := join (a:=577) (n:=192) (m:=131) (z:=11527) (w:=(-10833)) s2141x3_4 s2141x4_5
private theorem s2141x2_5 : Sum (candidate 2141) 385 515 (-2755) := join (a:=385) (n:=192) (m:=323) (z:=(-3449)) (w:=694) s2141x2_3 s2141x3_5
private theorem s2141x0_5 : Sum (candidate 2141) 1 899 (-7231) := join (a:=1) (n:=384) (m:=515) (z:=(-4476)) (w:=(-2755)) s2141x0_2 s2141x2_5
private theorem p2141x0_1 : Sum (page 2141) 0 32 430276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x1_2 : Sum (page 2141) 32 32 (-346709) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x0_2 : Sum (page 2141) 0 64 83567 := join (a:=0) (n:=32) (m:=32) (z:=430276) (w:=(-346709)) p2141x0_1 p2141x1_2
private theorem p2141x2_3 : Sum (page 2141) 64 32 (-443084) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x3_4 : Sum (page 2141) 96 32 314188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x2_4 : Sum (page 2141) 64 64 (-128896) := join (a:=64) (n:=32) (m:=32) (z:=(-443084)) (w:=314188) p2141x2_3 p2141x3_4
private theorem p2141x0_4 : Sum (page 2141) 0 128 (-45329) := join (a:=0) (n:=64) (m:=64) (z:=83567) (w:=(-128896)) p2141x0_2 p2141x2_4
private theorem p2141x4_5 : Sum (page 2141) 128 32 46768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x5_6 : Sum (page 2141) 160 32 15166 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x4_6 : Sum (page 2141) 128 64 61934 := join (a:=128) (n:=32) (m:=32) (z:=46768) (w:=15166) p2141x4_5 p2141x5_6
private theorem p2141x6_7 : Sum (page 2141) 192 32 (-204611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x7_8 : Sum (page 2141) 224 32 225882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x6_8 : Sum (page 2141) 192 64 21271 := join (a:=192) (n:=32) (m:=32) (z:=(-204611)) (w:=225882) p2141x6_7 p2141x7_8
private theorem p2141x4_8 : Sum (page 2141) 128 128 83205 := join (a:=128) (n:=64) (m:=64) (z:=61934) (w:=21271) p2141x4_6 p2141x6_8
private theorem p2141x0_8 : Sum (page 2141) 0 256 37876 := join (a:=0) (n:=128) (m:=128) (z:=(-45329)) (w:=83205) p2141x0_4 p2141x4_8
private theorem p2141x8_9 : Sum (page 2141) 256 32 183362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x9_10 : Sum (page 2141) 288 32 (-325479) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x8_10 : Sum (page 2141) 256 64 (-142117) := join (a:=256) (n:=32) (m:=32) (z:=183362) (w:=(-325479)) p2141x8_9 p2141x9_10
private theorem p2141x10_11 : Sum (page 2141) 320 32 (-104974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x11_12 : Sum (page 2141) 352 32 195575 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x10_12 : Sum (page 2141) 320 64 90601 := join (a:=320) (n:=32) (m:=32) (z:=(-104974)) (w:=195575) p2141x10_11 p2141x11_12
private theorem p2141x8_12 : Sum (page 2141) 256 128 (-51516) := join (a:=256) (n:=64) (m:=64) (z:=(-142117)) (w:=90601) p2141x8_10 p2141x10_12
private theorem p2141x12_13 : Sum (page 2141) 384 32 149483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x13_14 : Sum (page 2141) 416 32 (-4692) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x12_14 : Sum (page 2141) 384 64 144791 := join (a:=384) (n:=32) (m:=32) (z:=149483) (w:=(-4692)) p2141x12_13 p2141x13_14
private theorem p2141x14_15 : Sum (page 2141) 448 32 (-103980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x15_16 : Sum (page 2141) 480 27 (-135011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2141x14_16 : Sum (page 2141) 448 59 (-238991) := join (a:=448) (n:=32) (m:=27) (z:=(-103980)) (w:=(-135011)) p2141x14_15 p2141x15_16
private theorem p2141x12_16 : Sum (page 2141) 384 123 (-94200) := join (a:=384) (n:=64) (m:=59) (z:=144791) (w:=(-238991)) p2141x12_14 p2141x14_16
private theorem p2141x8_16 : Sum (page 2141) 256 251 (-145716) := join (a:=256) (n:=128) (m:=123) (z:=(-51516)) (w:=(-94200)) p2141x8_12 p2141x12_16
private theorem p2141x0_16 : Sum (page 2141) 0 507 (-107840) := join (a:=0) (n:=256) (m:=251) (z:=37876) (w:=(-145716)) p2141x0_8 p2141x8_16
private theorem r2141 : Mixed 2141 2142 := rect_one (certify (K:=899) (blocks:=507) (s:=(-7231)) (t:=(-107840)) (by decide +kernel) s2141x0_5 p2141x0_16 (by decide +kernel))
private theorem g2141 : Mixed 2142 2143 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s2143x0_1 : Sum (candidate 2143) 1 192 3183 := checked (by decide +kernel)
private theorem s2143x1_2 : Sum (candidate 2143) 193 192 (-7215) := checked (by decide +kernel)
private theorem s2143x0_2 : Sum (candidate 2143) 1 384 (-4032) := join (a:=1) (n:=192) (m:=192) (z:=3183) (w:=(-7215)) s2143x0_1 s2143x1_2
private theorem s2143x2_3 : Sum (candidate 2143) 385 192 (-3510) := checked (by decide +kernel)
private theorem s2143x3_4 : Sum (candidate 2143) 577 192 11287 := checked (by decide +kernel)
private theorem s2143x4_5 : Sum (candidate 2143) 769 130 (-10722) := checked (by decide +kernel)
private theorem s2143x3_5 : Sum (candidate 2143) 577 322 565 := join (a:=577) (n:=192) (m:=130) (z:=11287) (w:=(-10722)) s2143x3_4 s2143x4_5
private theorem s2143x2_5 : Sum (candidate 2143) 385 514 (-2945) := join (a:=385) (n:=192) (m:=322) (z:=(-3510)) (w:=565) s2143x2_3 s2143x3_5
private theorem s2143x0_5 : Sum (candidate 2143) 1 898 (-6977) := join (a:=1) (n:=384) (m:=514) (z:=(-4032)) (w:=(-2945)) s2143x0_2 s2143x2_5
private theorem p2143x0_1 : Sum (page 2143) 0 32 429824 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x1_2 : Sum (page 2143) 32 32 (-346432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x0_2 : Sum (page 2143) 0 64 83392 := join (a:=0) (n:=32) (m:=32) (z:=429824) (w:=(-346432)) p2143x0_1 p2143x1_2
private theorem p2143x2_3 : Sum (page 2143) 64 32 (-442621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x3_4 : Sum (page 2143) 96 32 313889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x2_4 : Sum (page 2143) 64 64 (-128732) := join (a:=64) (n:=32) (m:=32) (z:=(-442621)) (w:=313889) p2143x2_3 p2143x3_4
private theorem p2143x0_4 : Sum (page 2143) 0 128 (-45340) := join (a:=0) (n:=64) (m:=64) (z:=83392) (w:=(-128732)) p2143x0_2 p2143x2_4
private theorem p2143x4_5 : Sum (page 2143) 128 32 46661 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x5_6 : Sum (page 2143) 160 32 15072 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x4_6 : Sum (page 2143) 128 64 61733 := join (a:=128) (n:=32) (m:=32) (z:=46661) (w:=15072) p2143x4_5 p2143x5_6
private theorem p2143x6_7 : Sum (page 2143) 192 32 (-204409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x7_8 : Sum (page 2143) 224 32 225626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x6_8 : Sum (page 2143) 192 64 21217 := join (a:=192) (n:=32) (m:=32) (z:=(-204409)) (w:=225626) p2143x6_7 p2143x7_8
private theorem p2143x4_8 : Sum (page 2143) 128 128 82950 := join (a:=128) (n:=64) (m:=64) (z:=61733) (w:=21217) p2143x4_6 p2143x6_8
private theorem p2143x0_8 : Sum (page 2143) 0 256 37610 := join (a:=0) (n:=128) (m:=128) (z:=(-45340)) (w:=82950) p2143x0_4 p2143x4_8
private theorem p2143x8_9 : Sum (page 2143) 256 32 183092 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x9_10 : Sum (page 2143) 288 32 (-325104) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x8_10 : Sum (page 2143) 256 64 (-142012) := join (a:=256) (n:=32) (m:=32) (z:=183092) (w:=(-325104)) p2143x8_9 p2143x9_10
private theorem p2143x10_11 : Sum (page 2143) 320 32 (-104894) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x11_12 : Sum (page 2143) 352 32 195427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x10_12 : Sum (page 2143) 320 64 90533 := join (a:=320) (n:=32) (m:=32) (z:=(-104894)) (w:=195427) p2143x10_11 p2143x11_12
private theorem p2143x8_12 : Sum (page 2143) 256 128 (-51479) := join (a:=256) (n:=64) (m:=64) (z:=(-142012)) (w:=90533) p2143x8_10 p2143x10_12
private theorem p2143x12_13 : Sum (page 2143) 384 32 149276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x13_14 : Sum (page 2143) 416 32 (-4647) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x12_14 : Sum (page 2143) 384 64 144629 := join (a:=384) (n:=32) (m:=32) (z:=149276) (w:=(-4647)) p2143x12_13 p2143x13_14
private theorem p2143x14_15 : Sum (page 2143) 448 32 (-103831) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x15_16 : Sum (page 2143) 480 27 (-134895) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2143x14_16 : Sum (page 2143) 448 59 (-238726) := join (a:=448) (n:=32) (m:=27) (z:=(-103831)) (w:=(-134895)) p2143x14_15 p2143x15_16
private theorem p2143x12_16 : Sum (page 2143) 384 123 (-94097) := join (a:=384) (n:=64) (m:=59) (z:=144629) (w:=(-238726)) p2143x12_14 p2143x14_16
private theorem p2143x8_16 : Sum (page 2143) 256 251 (-145576) := join (a:=256) (n:=128) (m:=123) (z:=(-51479)) (w:=(-94097)) p2143x8_12 p2143x12_16
private theorem p2143x0_16 : Sum (page 2143) 0 507 (-107966) := join (a:=0) (n:=256) (m:=251) (z:=37610) (w:=(-145576)) p2143x0_8 p2143x8_16
private theorem r2143 : Mixed 2143 2144 := rect_one (certify (K:=898) (blocks:=507) (s:=(-6977)) (t:=(-107966)) (by decide +kernel) s2143x0_5 p2143x0_16 (by decide +kernel))
private theorem g2143 : Mixed 2144 2153 := from_sparse (skip_interval (n:=9) (w:=0x8048080e04098080620) (by decide +kernel))
private theorem s2153x0_1 : Sum (candidate 2153) 1 192 2787 := checked (by decide +kernel)
private theorem s2153x1_2 : Sum (candidate 2153) 193 192 (-7217) := checked (by decide +kernel)
private theorem s2153x0_2 : Sum (candidate 2153) 1 384 (-4430) := join (a:=1) (n:=192) (m:=192) (z:=2787) (w:=(-7217)) s2153x0_1 s2153x1_2
private theorem s2153x2_3 : Sum (candidate 2153) 385 192 (-3476) := checked (by decide +kernel)
private theorem s2153x3_4 : Sum (candidate 2153) 577 192 10659 := checked (by decide +kernel)
private theorem s2153x4_5 : Sum (candidate 2153) 769 128 (-10165) := checked (by decide +kernel)
private theorem s2153x3_5 : Sum (candidate 2153) 577 320 494 := join (a:=577) (n:=192) (m:=128) (z:=10659) (w:=(-10165)) s2153x3_4 s2153x4_5
private theorem s2153x2_5 : Sum (candidate 2153) 385 512 (-2982) := join (a:=385) (n:=192) (m:=320) (z:=(-3476)) (w:=494) s2153x2_3 s2153x3_5
private theorem s2153x0_5 : Sum (candidate 2153) 1 896 (-7412) := join (a:=1) (n:=384) (m:=512) (z:=(-4430)) (w:=(-2982)) s2153x0_2 s2153x2_5
private theorem p2153x0_1 : Sum (page 2153) 0 32 427877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x1_2 : Sum (page 2153) 32 32 (-344861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x0_2 : Sum (page 2153) 0 64 83016 := join (a:=0) (n:=32) (m:=32) (z:=427877) (w:=(-344861)) p2153x0_1 p2153x1_2
private theorem p2153x2_3 : Sum (page 2153) 64 32 (-440517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x3_4 : Sum (page 2153) 96 32 312463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x2_4 : Sum (page 2153) 64 64 (-128054) := join (a:=64) (n:=32) (m:=32) (z:=(-440517)) (w:=312463) p2153x2_3 p2153x3_4
private theorem p2153x0_4 : Sum (page 2153) 0 128 (-45038) := join (a:=0) (n:=64) (m:=64) (z:=83016) (w:=(-128054)) p2153x0_2 p2153x2_4
private theorem p2153x4_5 : Sum (page 2153) 128 32 46416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x5_6 : Sum (page 2153) 160 32 15074 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x4_6 : Sum (page 2153) 128 64 61490 := join (a:=128) (n:=32) (m:=32) (z:=46416) (w:=15074) p2153x4_5 p2153x5_6
private theorem p2153x6_7 : Sum (page 2153) 192 32 (-203453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x7_8 : Sum (page 2153) 224 32 224694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x6_8 : Sum (page 2153) 192 64 21241 := join (a:=192) (n:=32) (m:=32) (z:=(-203453)) (w:=224694) p2153x6_7 p2153x7_8
private theorem p2153x4_8 : Sum (page 2153) 128 128 82731 := join (a:=128) (n:=64) (m:=64) (z:=61490) (w:=21241) p2153x4_6 p2153x6_8
private theorem p2153x0_8 : Sum (page 2153) 0 256 37693 := join (a:=0) (n:=128) (m:=128) (z:=(-45038)) (w:=82731) p2153x0_4 p2153x4_8
private theorem p2153x8_9 : Sum (page 2153) 256 32 182301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x9_10 : Sum (page 2153) 288 32 (-323646) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x8_10 : Sum (page 2153) 256 64 (-141345) := join (a:=256) (n:=32) (m:=32) (z:=182301) (w:=(-323646)) p2153x8_9 p2153x9_10
private theorem p2153x10_11 : Sum (page 2153) 320 32 (-104454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x11_12 : Sum (page 2153) 352 32 194465 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x10_12 : Sum (page 2153) 320 64 90011 := join (a:=320) (n:=32) (m:=32) (z:=(-104454)) (w:=194465) p2153x10_11 p2153x11_12
private theorem p2153x8_12 : Sum (page 2153) 256 128 (-51334) := join (a:=256) (n:=64) (m:=64) (z:=(-141345)) (w:=90011) p2153x8_10 p2153x10_12
private theorem p2153x12_13 : Sum (page 2153) 384 32 148710 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x13_14 : Sum (page 2153) 416 32 (-4691) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x12_14 : Sum (page 2153) 384 64 144019 := join (a:=384) (n:=32) (m:=32) (z:=148710) (w:=(-4691)) p2153x12_13 p2153x13_14
private theorem p2153x14_15 : Sum (page 2153) 448 32 (-103383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x15_16 : Sum (page 2153) 480 26 (-116350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2153x14_16 : Sum (page 2153) 448 58 (-219733) := join (a:=448) (n:=32) (m:=26) (z:=(-103383)) (w:=(-116350)) p2153x14_15 p2153x15_16
private theorem p2153x12_16 : Sum (page 2153) 384 122 (-75714) := join (a:=384) (n:=64) (m:=58) (z:=144019) (w:=(-219733)) p2153x12_14 p2153x14_16
private theorem p2153x8_16 : Sum (page 2153) 256 250 (-127048) := join (a:=256) (n:=128) (m:=122) (z:=(-51334)) (w:=(-75714)) p2153x8_12 p2153x12_16
private theorem p2153x0_16 : Sum (page 2153) 0 506 (-89355) := join (a:=0) (n:=256) (m:=250) (z:=37693) (w:=(-127048)) p2153x0_8 p2153x8_16
private theorem r2153 : Mixed 2153 2154 := rect_one (certify (K:=896) (blocks:=506) (s:=(-7412)) (t:=(-89355)) (by decide +kernel) s2153x0_5 p2153x0_16 (by decide +kernel))
private theorem g2153 : Mixed 2154 2161 := from_sparse (skip_interval (n:=7) (w:=0x402202018100a02) (by decide +kernel))
private theorem s2161x0_1 : Sum (candidate 2161) 1 192 3276 := checked (by decide +kernel)
private theorem s2161x1_2 : Sum (candidate 2161) 193 192 (-8087) := checked (by decide +kernel)
private theorem s2161x0_2 : Sum (candidate 2161) 1 384 (-4811) := join (a:=1) (n:=192) (m:=192) (z:=3276) (w:=(-8087)) s2161x0_1 s2161x1_2
private theorem s2161x2_3 : Sum (candidate 2161) 385 192 (-3205) := checked (by decide +kernel)
private theorem s2161x3_4 : Sum (candidate 2161) 577 192 10058 := checked (by decide +kernel)
private theorem s2161x4_5 : Sum (candidate 2161) 769 126 (-9519) := checked (by decide +kernel)
private theorem s2161x3_5 : Sum (candidate 2161) 577 318 539 := join (a:=577) (n:=192) (m:=126) (z:=10058) (w:=(-9519)) s2161x3_4 s2161x4_5
private theorem s2161x2_5 : Sum (candidate 2161) 385 510 (-2666) := join (a:=385) (n:=192) (m:=318) (z:=(-3205)) (w:=539) s2161x2_3 s2161x3_5
private theorem s2161x0_5 : Sum (candidate 2161) 1 894 (-7477) := join (a:=1) (n:=384) (m:=510) (z:=(-4811)) (w:=(-2666)) s2161x0_2 s2161x2_5
private theorem p2161x0_1 : Sum (page 2161) 0 32 426341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x1_2 : Sum (page 2161) 32 32 (-343628) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x0_2 : Sum (page 2161) 0 64 82713 := join (a:=0) (n:=32) (m:=32) (z:=426341) (w:=(-343628)) p2161x0_1 p2161x1_2
private theorem p2161x2_3 : Sum (page 2161) 64 32 (-438939) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x3_4 : Sum (page 2161) 96 32 311419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x2_4 : Sum (page 2161) 64 64 (-127520) := join (a:=64) (n:=32) (m:=32) (z:=(-438939)) (w:=311419) p2161x2_3 p2161x3_4
private theorem p2161x0_4 : Sum (page 2161) 0 128 (-44807) := join (a:=0) (n:=64) (m:=64) (z:=82713) (w:=(-127520)) p2161x0_2 p2161x2_4
private theorem p2161x4_5 : Sum (page 2161) 128 32 46223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x5_6 : Sum (page 2161) 160 32 15025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x4_6 : Sum (page 2161) 128 64 61248 := join (a:=128) (n:=32) (m:=32) (z:=46223) (w:=15025) p2161x4_5 p2161x5_6
private theorem p2161x6_7 : Sum (page 2161) 192 32 (-202803) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x7_8 : Sum (page 2161) 224 32 223756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x6_8 : Sum (page 2161) 192 64 20953 := join (a:=192) (n:=32) (m:=32) (z:=(-202803)) (w:=223756) p2161x6_7 p2161x7_8
private theorem p2161x4_8 : Sum (page 2161) 128 128 82201 := join (a:=128) (n:=64) (m:=64) (z:=61248) (w:=20953) p2161x4_6 p2161x6_8
private theorem p2161x0_8 : Sum (page 2161) 0 256 37394 := join (a:=0) (n:=128) (m:=128) (z:=(-44807)) (w:=82201) p2161x0_4 p2161x4_8
private theorem p2161x8_9 : Sum (page 2161) 256 32 181647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x9_10 : Sum (page 2161) 288 32 (-322373) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x8_10 : Sum (page 2161) 256 64 (-140726) := join (a:=256) (n:=32) (m:=32) (z:=181647) (w:=(-322373)) p2161x8_9 p2161x9_10
private theorem p2161x10_11 : Sum (page 2161) 320 32 (-104022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x11_12 : Sum (page 2161) 352 32 193778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x10_12 : Sum (page 2161) 320 64 89756 := join (a:=320) (n:=32) (m:=32) (z:=(-104022)) (w:=193778) p2161x10_11 p2161x11_12
private theorem p2161x8_12 : Sum (page 2161) 256 128 (-50970) := join (a:=256) (n:=64) (m:=64) (z:=(-140726)) (w:=89756) p2161x8_10 p2161x10_12
private theorem p2161x12_13 : Sum (page 2161) 384 32 148189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x13_14 : Sum (page 2161) 416 32 (-4673) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x12_14 : Sum (page 2161) 384 64 143516 := join (a:=384) (n:=32) (m:=32) (z:=148189) (w:=(-4673)) p2161x12_13 p2161x13_14
private theorem p2161x14_15 : Sum (page 2161) 448 32 (-103035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x15_16 : Sum (page 2161) 480 25 (-82901) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2161x14_16 : Sum (page 2161) 448 57 (-185936) := join (a:=448) (n:=32) (m:=25) (z:=(-103035)) (w:=(-82901)) p2161x14_15 p2161x15_16
private theorem p2161x12_16 : Sum (page 2161) 384 121 (-42420) := join (a:=384) (n:=64) (m:=57) (z:=143516) (w:=(-185936)) p2161x12_14 p2161x14_16
private theorem p2161x8_16 : Sum (page 2161) 256 249 (-93390) := join (a:=256) (n:=128) (m:=121) (z:=(-50970)) (w:=(-42420)) p2161x8_12 p2161x12_16
private theorem p2161x0_16 : Sum (page 2161) 0 505 (-55996) := join (a:=0) (n:=256) (m:=249) (z:=37394) (w:=(-93390)) p2161x0_8 p2161x8_16
private theorem r2161 : Mixed 2161 2162 := rect_one (certify (K:=894) (blocks:=505) (s:=(-7477)) (t:=(-55996)) (by decide +kernel) s2161x0_5 p2161x0_16 (by decide +kernel))
private theorem g2161 : Mixed 2162 2179 := from_sparse (skip_interval (n:=17) (w:=0x2038440602148101a02048201602028100602) (by decide +kernel))
private theorem s2179x0_1 : Sum (candidate 2179) 1 192 3991 := checked (by decide +kernel)
private theorem s2179x1_2 : Sum (candidate 2179) 193 192 (-8571) := checked (by decide +kernel)
private theorem s2179x0_2 : Sum (candidate 2179) 1 384 (-4580) := join (a:=1) (n:=192) (m:=192) (z:=3991) (w:=(-8571)) s2179x0_1 s2179x1_2
private theorem s2179x2_3 : Sum (candidate 2179) 385 192 (-3404) := checked (by decide +kernel)
private theorem s2179x3_4 : Sum (candidate 2179) 577 192 8529 := checked (by decide +kernel)
private theorem s2179x4_5 : Sum (candidate 2179) 769 122 (-8126) := checked (by decide +kernel)
private theorem s2179x3_5 : Sum (candidate 2179) 577 314 403 := join (a:=577) (n:=192) (m:=122) (z:=8529) (w:=(-8126)) s2179x3_4 s2179x4_5
private theorem s2179x2_5 : Sum (candidate 2179) 385 506 (-3001) := join (a:=385) (n:=192) (m:=314) (z:=(-3404)) (w:=403) s2179x2_3 s2179x3_5
private theorem s2179x0_5 : Sum (candidate 2179) 1 890 (-7581) := join (a:=1) (n:=384) (m:=506) (z:=(-4580)) (w:=(-3001)) s2179x0_2 s2179x2_5
private theorem p2179x0_1 : Sum (page 2179) 0 32 422777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x1_2 : Sum (page 2179) 32 32 (-340675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x0_2 : Sum (page 2179) 0 64 82102 := join (a:=0) (n:=32) (m:=32) (z:=422777) (w:=(-340675)) p2179x0_1 p2179x1_2
private theorem p2179x2_3 : Sum (page 2179) 64 32 (-435322) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x3_4 : Sum (page 2179) 96 32 308754 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x2_4 : Sum (page 2179) 64 64 (-126568) := join (a:=64) (n:=32) (m:=32) (z:=(-435322)) (w:=308754) p2179x2_3 p2179x3_4
private theorem p2179x0_4 : Sum (page 2179) 0 128 (-44466) := join (a:=0) (n:=64) (m:=64) (z:=82102) (w:=(-126568)) p2179x0_2 p2179x2_4
private theorem p2179x4_5 : Sum (page 2179) 128 32 45841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x5_6 : Sum (page 2179) 160 32 14862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x4_6 : Sum (page 2179) 128 64 60703 := join (a:=128) (n:=32) (m:=32) (z:=45841) (w:=14862) p2179x4_5 p2179x5_6
private theorem p2179x6_7 : Sum (page 2179) 192 32 (-201015) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x7_8 : Sum (page 2179) 224 32 221965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x6_8 : Sum (page 2179) 192 64 20950 := join (a:=192) (n:=32) (m:=32) (z:=(-201015)) (w:=221965) p2179x6_7 p2179x7_8
private theorem p2179x4_8 : Sum (page 2179) 128 128 81653 := join (a:=128) (n:=64) (m:=64) (z:=60703) (w:=20950) p2179x4_6 p2179x6_8
private theorem p2179x0_8 : Sum (page 2179) 0 256 37187 := join (a:=0) (n:=128) (m:=128) (z:=(-44466)) (w:=81653) p2179x0_4 p2179x4_8
private theorem p2179x8_9 : Sum (page 2179) 256 32 180110 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x9_10 : Sum (page 2179) 288 32 (-319795) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x8_10 : Sum (page 2179) 256 64 (-139685) := join (a:=256) (n:=32) (m:=32) (z:=180110) (w:=(-319795)) p2179x8_9 p2179x9_10
private theorem p2179x10_11 : Sum (page 2179) 320 32 (-103115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x11_12 : Sum (page 2179) 352 32 192168 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x10_12 : Sum (page 2179) 320 64 89053 := join (a:=320) (n:=32) (m:=32) (z:=(-103115)) (w:=192168) p2179x10_11 p2179x11_12
private theorem p2179x8_12 : Sum (page 2179) 256 128 (-50632) := join (a:=256) (n:=64) (m:=64) (z:=(-139685)) (w:=89053) p2179x8_10 p2179x10_12
private theorem p2179x12_13 : Sum (page 2179) 384 32 146907 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x13_14 : Sum (page 2179) 416 32 (-4526) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x12_14 : Sum (page 2179) 384 64 142381 := join (a:=384) (n:=32) (m:=32) (z:=146907) (w:=(-4526)) p2179x12_13 p2179x13_14
private theorem p2179x14_15 : Sum (page 2179) 448 32 (-102211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x15_16 : Sum (page 2179) 480 23 (-32493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2179x14_16 : Sum (page 2179) 448 55 (-134704) := join (a:=448) (n:=32) (m:=23) (z:=(-102211)) (w:=(-32493)) p2179x14_15 p2179x15_16
private theorem p2179x12_16 : Sum (page 2179) 384 119 7677 := join (a:=384) (n:=64) (m:=55) (z:=142381) (w:=(-134704)) p2179x12_14 p2179x14_16
private theorem p2179x8_16 : Sum (page 2179) 256 247 (-42955) := join (a:=256) (n:=128) (m:=119) (z:=(-50632)) (w:=7677) p2179x8_12 p2179x12_16
private theorem p2179x0_16 : Sum (page 2179) 0 503 (-5768) := join (a:=0) (n:=256) (m:=247) (z:=37187) (w:=(-42955)) p2179x0_8 p2179x8_16
private theorem r2179 : Mixed 2179 2180 := rect_one (certify (K:=890) (blocks:=503) (s:=(-7581)) (t:=(-5768)) (by decide +kernel) s2179x0_5 p2179x0_16 (by decide +kernel))
private theorem g2179 : Mixed 2180 2187 := from_sparse (skip_interval (n:=7) (w:=0x80a08128080604) (by decide +kernel))
private theorem s2187x0_1 : Sum (candidate 2187) 1 192 4121 := checked (by decide +kernel)
private theorem s2187x1_2 : Sum (candidate 2187) 193 192 (-9083) := checked (by decide +kernel)
private theorem s2187x0_2 : Sum (candidate 2187) 1 384 (-4962) := join (a:=1) (n:=192) (m:=192) (z:=4121) (w:=(-9083)) s2187x0_1 s2187x1_2
private theorem s2187x2_3 : Sum (candidate 2187) 385 192 (-3188) := checked (by decide +kernel)
private theorem s2187x3_4 : Sum (candidate 2187) 577 192 8052 := checked (by decide +kernel)
private theorem s2187x4_5 : Sum (candidate 2187) 769 121 (-7636) := checked (by decide +kernel)
private theorem s2187x3_5 : Sum (candidate 2187) 577 313 416 := join (a:=577) (n:=192) (m:=121) (z:=8052) (w:=(-7636)) s2187x3_4 s2187x4_5
private theorem s2187x2_5 : Sum (candidate 2187) 385 505 (-2772) := join (a:=385) (n:=192) (m:=313) (z:=(-3188)) (w:=416) s2187x2_3 s2187x3_5
private theorem s2187x0_5 : Sum (candidate 2187) 1 889 (-7734) := join (a:=1) (n:=384) (m:=505) (z:=(-4962)) (w:=(-2772)) s2187x0_2 s2187x2_5
private theorem p2187x0_1 : Sum (page 2187) 0 32 421239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x1_2 : Sum (page 2187) 32 32 (-339418) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x0_2 : Sum (page 2187) 0 64 81821 := join (a:=0) (n:=32) (m:=32) (z:=421239) (w:=(-339418)) p2187x0_1 p2187x1_2
private theorem p2187x2_3 : Sum (page 2187) 64 32 (-433688) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x3_4 : Sum (page 2187) 96 32 307630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x2_4 : Sum (page 2187) 64 64 (-126058) := join (a:=64) (n:=32) (m:=32) (z:=(-433688)) (w:=307630) p2187x2_3 p2187x3_4
private theorem p2187x0_4 : Sum (page 2187) 0 128 (-44237) := join (a:=0) (n:=64) (m:=64) (z:=81821) (w:=(-126058)) p2187x0_2 p2187x2_4
private theorem p2187x4_5 : Sum (page 2187) 128 32 45743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x5_6 : Sum (page 2187) 160 32 14809 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x4_6 : Sum (page 2187) 128 64 60552 := join (a:=128) (n:=32) (m:=32) (z:=45743) (w:=14809) p2187x4_5 p2187x5_6
private theorem p2187x6_7 : Sum (page 2187) 192 32 (-200393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x7_8 : Sum (page 2187) 224 32 221136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x6_8 : Sum (page 2187) 192 64 20743 := join (a:=192) (n:=32) (m:=32) (z:=(-200393)) (w:=221136) p2187x6_7 p2187x7_8
private theorem p2187x4_8 : Sum (page 2187) 128 128 81295 := join (a:=128) (n:=64) (m:=64) (z:=60552) (w:=20743) p2187x4_6 p2187x6_8
private theorem p2187x0_8 : Sum (page 2187) 0 256 37058 := join (a:=0) (n:=128) (m:=128) (z:=(-44237)) (w:=81295) p2187x0_4 p2187x4_8
private theorem p2187x8_9 : Sum (page 2187) 256 32 179458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x9_10 : Sum (page 2187) 288 32 (-318586) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x8_10 : Sum (page 2187) 256 64 (-139128) := join (a:=256) (n:=32) (m:=32) (z:=179458) (w:=(-318586)) p2187x8_9 p2187x9_10
private theorem p2187x10_11 : Sum (page 2187) 320 32 (-102751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x11_12 : Sum (page 2187) 352 32 191475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x10_12 : Sum (page 2187) 320 64 88724 := join (a:=320) (n:=32) (m:=32) (z:=(-102751)) (w:=191475) p2187x10_11 p2187x11_12
private theorem p2187x8_12 : Sum (page 2187) 256 128 (-50404) := join (a:=256) (n:=64) (m:=64) (z:=(-139128)) (w:=88724) p2187x8_10 p2187x10_12
private theorem p2187x12_13 : Sum (page 2187) 384 32 146375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x13_14 : Sum (page 2187) 416 32 (-4522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x12_14 : Sum (page 2187) 384 64 141853 := join (a:=384) (n:=32) (m:=32) (z:=146375) (w:=(-4522)) p2187x12_13 p2187x13_14
private theorem p2187x14_15 : Sum (page 2187) 448 32 (-101729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x15_16 : Sum (page 2187) 480 22 (-52825) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2187x14_16 : Sum (page 2187) 448 54 (-154554) := join (a:=448) (n:=32) (m:=22) (z:=(-101729)) (w:=(-52825)) p2187x14_15 p2187x15_16
private theorem p2187x12_16 : Sum (page 2187) 384 118 (-12701) := join (a:=384) (n:=64) (m:=54) (z:=141853) (w:=(-154554)) p2187x12_14 p2187x14_16
private theorem p2187x8_16 : Sum (page 2187) 256 246 (-63105) := join (a:=256) (n:=128) (m:=118) (z:=(-50404)) (w:=(-12701)) p2187x8_12 p2187x12_16
private theorem p2187x0_16 : Sum (page 2187) 0 502 (-26047) := join (a:=0) (n:=256) (m:=246) (z:=37058) (w:=(-63105)) p2187x0_8 p2187x8_16
private theorem r2187 : Mixed 2187 2188 := rect_one (certify (K:=889) (blocks:=502) (s:=(-7734)) (t:=(-26047)) (by decide +kernel) s2187x0_5 p2187x0_16 (by decide +kernel))
private theorem g2187 : Mixed 2188 2197 := from_sparse (skip_interval (n:=9) (w:=0x4028080610038081604) (by decide +kernel))
private theorem s2197x0_1 : Sum (candidate 2197) 1 192 4552 := checked (by decide +kernel)
private theorem s2197x1_2 : Sum (candidate 2197) 193 192 (-9520) := checked (by decide +kernel)
private theorem s2197x0_2 : Sum (candidate 2197) 1 384 (-4968) := join (a:=1) (n:=192) (m:=192) (z:=4552) (w:=(-9520)) s2197x0_1 s2197x1_2
private theorem s2197x2_3 : Sum (candidate 2197) 385 192 (-2865) := checked (by decide +kernel)
private theorem s2197x3_4 : Sum (candidate 2197) 577 192 7452 := checked (by decide +kernel)
private theorem s2197x4_5 : Sum (candidate 2197) 769 119 (-6962) := checked (by decide +kernel)
private theorem s2197x3_5 : Sum (candidate 2197) 577 311 490 := join (a:=577) (n:=192) (m:=119) (z:=7452) (w:=(-6962)) s2197x3_4 s2197x4_5
private theorem s2197x2_5 : Sum (candidate 2197) 385 503 (-2375) := join (a:=385) (n:=192) (m:=311) (z:=(-2865)) (w:=490) s2197x2_3 s2197x3_5
private theorem s2197x0_5 : Sum (candidate 2197) 1 887 (-7343) := join (a:=1) (n:=384) (m:=503) (z:=(-4968)) (w:=(-2375)) s2197x0_2 s2197x2_5
private theorem p2197x0_1 : Sum (page 2197) 0 32 419312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x1_2 : Sum (page 2197) 32 32 (-337883) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x0_2 : Sum (page 2197) 0 64 81429 := join (a:=0) (n:=32) (m:=32) (z:=419312) (w:=(-337883)) p2197x0_1 p2197x1_2
private theorem p2197x2_3 : Sum (page 2197) 64 32 (-431739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x3_4 : Sum (page 2197) 96 32 306185 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x2_4 : Sum (page 2197) 64 64 (-125554) := join (a:=64) (n:=32) (m:=32) (z:=(-431739)) (w:=306185) p2197x2_3 p2197x3_4
private theorem p2197x0_4 : Sum (page 2197) 0 128 (-44125) := join (a:=0) (n:=64) (m:=64) (z:=81429) (w:=(-125554)) p2197x0_2 p2197x2_4
private theorem p2197x4_5 : Sum (page 2197) 128 32 45489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x5_6 : Sum (page 2197) 160 32 14752 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x4_6 : Sum (page 2197) 128 64 60241 := join (a:=128) (n:=32) (m:=32) (z:=45489) (w:=14752) p2197x4_5 p2197x5_6
private theorem p2197x6_7 : Sum (page 2197) 192 32 (-199458) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x7_8 : Sum (page 2197) 224 32 220143 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x6_8 : Sum (page 2197) 192 64 20685 := join (a:=192) (n:=32) (m:=32) (z:=(-199458)) (w:=220143) p2197x6_7 p2197x7_8
private theorem p2197x4_8 : Sum (page 2197) 128 128 80926 := join (a:=128) (n:=64) (m:=64) (z:=60241) (w:=20685) p2197x4_6 p2197x6_8
private theorem p2197x0_8 : Sum (page 2197) 0 256 36801 := join (a:=0) (n:=128) (m:=128) (z:=(-44125)) (w:=80926) p2197x0_4 p2197x4_8
private theorem p2197x8_9 : Sum (page 2197) 256 32 178668 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x9_10 : Sum (page 2197) 288 32 (-317089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x8_10 : Sum (page 2197) 256 64 (-138421) := join (a:=256) (n:=32) (m:=32) (z:=178668) (w:=(-317089)) p2197x8_9 p2197x9_10
private theorem p2197x10_11 : Sum (page 2197) 320 32 (-102323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x11_12 : Sum (page 2197) 352 32 190597 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x10_12 : Sum (page 2197) 320 64 88274 := join (a:=320) (n:=32) (m:=32) (z:=(-102323)) (w:=190597) p2197x10_11 p2197x11_12
private theorem p2197x8_12 : Sum (page 2197) 256 128 (-50147) := join (a:=256) (n:=64) (m:=64) (z:=(-138421)) (w:=88274) p2197x8_10 p2197x10_12
private theorem p2197x12_13 : Sum (page 2197) 384 32 145565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x13_14 : Sum (page 2197) 416 32 (-4591) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x12_14 : Sum (page 2197) 384 64 140974 := join (a:=384) (n:=32) (m:=32) (z:=145565) (w:=(-4591)) p2197x12_13 p2197x13_14
private theorem p2197x14_15 : Sum (page 2197) 448 32 (-101383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x15_16 : Sum (page 2197) 480 21 (-25997) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2197x14_16 : Sum (page 2197) 448 53 (-127380) := join (a:=448) (n:=32) (m:=21) (z:=(-101383)) (w:=(-25997)) p2197x14_15 p2197x15_16
private theorem p2197x12_16 : Sum (page 2197) 384 117 13594 := join (a:=384) (n:=64) (m:=53) (z:=140974) (w:=(-127380)) p2197x12_14 p2197x14_16
private theorem p2197x8_16 : Sum (page 2197) 256 245 (-36553) := join (a:=256) (n:=128) (m:=117) (z:=(-50147)) (w:=13594) p2197x8_12 p2197x12_16
private theorem p2197x0_16 : Sum (page 2197) 0 501 248 := join (a:=0) (n:=256) (m:=245) (z:=36801) (w:=(-36553)) p2197x0_8 p2197x8_16
private theorem r2197 : Mixed 2197 2198 := rect_one (certify (K:=887) (blocks:=501) (s:=(-7343)) (t:=248) (by decide +kernel) s2197x0_5 p2197x0_16 (by decide +kernel))
private theorem g2197 : Mixed 2198 2203 := from_sparse (skip_interval (n:=5) (w:=0x20f8200602) (by decide +kernel))
private theorem s2203x0_1 : Sum (candidate 2203) 1 192 4441 := checked (by decide +kernel)
private theorem s2203x1_2 : Sum (candidate 2203) 193 192 (-9692) := checked (by decide +kernel)
private theorem s2203x0_2 : Sum (candidate 2203) 1 384 (-5251) := join (a:=1) (n:=192) (m:=192) (z:=4441) (w:=(-9692)) s2203x0_1 s2203x1_2
private theorem s2203x2_3 : Sum (candidate 2203) 385 192 (-2709) := checked (by decide +kernel)
private theorem s2203x3_4 : Sum (candidate 2203) 577 192 7112 := checked (by decide +kernel)
private theorem s2203x4_5 : Sum (candidate 2203) 769 118 (-6537) := checked (by decide +kernel)
private theorem s2203x3_5 : Sum (candidate 2203) 577 310 575 := join (a:=577) (n:=192) (m:=118) (z:=7112) (w:=(-6537)) s2203x3_4 s2203x4_5
private theorem s2203x2_5 : Sum (candidate 2203) 385 502 (-2134) := join (a:=385) (n:=192) (m:=310) (z:=(-2709)) (w:=575) s2203x2_3 s2203x3_5
private theorem s2203x0_5 : Sum (candidate 2203) 1 886 (-7385) := join (a:=1) (n:=384) (m:=502) (z:=(-5251)) (w:=(-2134)) s2203x0_2 s2203x2_5
private theorem p2203x0_1 : Sum (page 2203) 0 32 418162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x1_2 : Sum (page 2203) 32 32 (-336904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x0_2 : Sum (page 2203) 0 64 81258 := join (a:=0) (n:=32) (m:=32) (z:=418162) (w:=(-336904)) p2203x0_1 p2203x1_2
private theorem p2203x2_3 : Sum (page 2203) 64 32 (-430587) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x3_4 : Sum (page 2203) 96 32 305298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x2_4 : Sum (page 2203) 64 64 (-125289) := join (a:=64) (n:=32) (m:=32) (z:=(-430587)) (w:=305298) p2203x2_3 p2203x3_4
private theorem p2203x0_4 : Sum (page 2203) 0 128 (-44031) := join (a:=0) (n:=64) (m:=64) (z:=81258) (w:=(-125289)) p2203x0_2 p2203x2_4
private theorem p2203x4_5 : Sum (page 2203) 128 32 45368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x5_6 : Sum (page 2203) 160 32 14684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x4_6 : Sum (page 2203) 128 64 60052 := join (a:=128) (n:=32) (m:=32) (z:=45368) (w:=14684) p2203x4_5 p2203x5_6
private theorem p2203x6_7 : Sum (page 2203) 192 32 (-198851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x7_8 : Sum (page 2203) 224 32 219495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x6_8 : Sum (page 2203) 192 64 20644 := join (a:=192) (n:=32) (m:=32) (z:=(-198851)) (w:=219495) p2203x6_7 p2203x7_8
private theorem p2203x4_8 : Sum (page 2203) 128 128 80696 := join (a:=128) (n:=64) (m:=64) (z:=60052) (w:=20644) p2203x4_6 p2203x6_8
private theorem p2203x0_8 : Sum (page 2203) 0 256 36665 := join (a:=0) (n:=128) (m:=128) (z:=(-44031)) (w:=80696) p2203x0_4 p2203x4_8
private theorem p2203x8_9 : Sum (page 2203) 256 32 178148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x9_10 : Sum (page 2203) 288 32 (-316245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x8_10 : Sum (page 2203) 256 64 (-138097) := join (a:=256) (n:=32) (m:=32) (z:=178148) (w:=(-316245)) p2203x8_9 p2203x9_10
private theorem p2203x10_11 : Sum (page 2203) 320 32 (-102009) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x11_12 : Sum (page 2203) 352 32 190052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x10_12 : Sum (page 2203) 320 64 88043 := join (a:=320) (n:=32) (m:=32) (z:=(-102009)) (w:=190052) p2203x10_11 p2203x11_12
private theorem p2203x8_12 : Sum (page 2203) 256 128 (-50054) := join (a:=256) (n:=64) (m:=64) (z:=(-138097)) (w:=88043) p2203x8_10 p2203x10_12
private theorem p2203x12_13 : Sum (page 2203) 384 32 145189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x13_14 : Sum (page 2203) 416 32 (-4578) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x12_14 : Sum (page 2203) 384 64 140611 := join (a:=384) (n:=32) (m:=32) (z:=145189) (w:=(-4578)) p2203x12_13 p2203x13_14
private theorem p2203x14_15 : Sum (page 2203) 448 32 (-100984) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x15_16 : Sum (page 2203) 480 20 (-17966) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2203x14_16 : Sum (page 2203) 448 52 (-118950) := join (a:=448) (n:=32) (m:=20) (z:=(-100984)) (w:=(-17966)) p2203x14_15 p2203x15_16
private theorem p2203x12_16 : Sum (page 2203) 384 116 21661 := join (a:=384) (n:=64) (m:=52) (z:=140611) (w:=(-118950)) p2203x12_14 p2203x14_16
private theorem p2203x8_16 : Sum (page 2203) 256 244 (-28393) := join (a:=256) (n:=128) (m:=116) (z:=(-50054)) (w:=21661) p2203x8_12 p2203x12_16
private theorem p2203x0_16 : Sum (page 2203) 0 500 8272 := join (a:=0) (n:=256) (m:=244) (z:=36665) (w:=(-28393)) p2203x0_8 p2203x8_16
private theorem r2203 : Mixed 2203 2204 := rect_one (certify (K:=886) (blocks:=500) (s:=(-7385)) (t:=8272) (by decide +kernel) s2203x0_5 p2203x0_16 (by decide +kernel))
private theorem g2203 : Mixed 2204 2207 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s2207x0_1 : Sum (candidate 2207) 1 192 4509 := checked (by decide +kernel)
private theorem s2207x1_2 : Sum (candidate 2207) 193 192 (-9822) := checked (by decide +kernel)
private theorem s2207x0_2 : Sum (candidate 2207) 1 384 (-5313) := join (a:=1) (n:=192) (m:=192) (z:=4509) (w:=(-9822)) s2207x0_1 s2207x1_2
private theorem s2207x2_3 : Sum (candidate 2207) 385 192 (-2504) := checked (by decide +kernel)
private theorem s2207x3_4 : Sum (candidate 2207) 577 192 6700 := checked (by decide +kernel)
private theorem s2207x4_5 : Sum (candidate 2207) 769 118 (-6418) := checked (by decide +kernel)
private theorem s2207x3_5 : Sum (candidate 2207) 577 310 282 := join (a:=577) (n:=192) (m:=118) (z:=6700) (w:=(-6418)) s2207x3_4 s2207x4_5
private theorem s2207x2_5 : Sum (candidate 2207) 385 502 (-2222) := join (a:=385) (n:=192) (m:=310) (z:=(-2504)) (w:=282) s2207x2_3 s2207x3_5
private theorem s2207x0_5 : Sum (candidate 2207) 1 886 (-7535) := join (a:=1) (n:=384) (m:=502) (z:=(-5313)) (w:=(-2222)) s2207x0_2 s2207x2_5
private theorem p2207x0_1 : Sum (page 2207) 0 32 417415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x1_2 : Sum (page 2207) 32 32 (-336399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x0_2 : Sum (page 2207) 0 64 81016 := join (a:=0) (n:=32) (m:=32) (z:=417415) (w:=(-336399)) p2207x0_1 p2207x1_2
private theorem p2207x2_3 : Sum (page 2207) 64 32 (-429734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x3_4 : Sum (page 2207) 96 32 304834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x2_4 : Sum (page 2207) 64 64 (-124900) := join (a:=64) (n:=32) (m:=32) (z:=(-429734)) (w:=304834) p2207x2_3 p2207x3_4
private theorem p2207x0_4 : Sum (page 2207) 0 128 (-43884) := join (a:=0) (n:=64) (m:=64) (z:=81016) (w:=(-124900)) p2207x0_2 p2207x2_4
private theorem p2207x4_5 : Sum (page 2207) 128 32 45262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x5_6 : Sum (page 2207) 160 32 14729 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x4_6 : Sum (page 2207) 128 64 59991 := join (a:=128) (n:=32) (m:=32) (z:=45262) (w:=14729) p2207x4_5 p2207x5_6
private theorem p2207x6_7 : Sum (page 2207) 192 32 (-198531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x7_8 : Sum (page 2207) 224 32 219116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x6_8 : Sum (page 2207) 192 64 20585 := join (a:=192) (n:=32) (m:=32) (z:=(-198531)) (w:=219116) p2207x6_7 p2207x7_8
private theorem p2207x4_8 : Sum (page 2207) 128 128 80576 := join (a:=128) (n:=64) (m:=64) (z:=59991) (w:=20585) p2207x4_6 p2207x6_8
private theorem p2207x0_8 : Sum (page 2207) 0 256 36692 := join (a:=0) (n:=128) (m:=128) (z:=(-43884)) (w:=80576) p2207x0_4 p2207x4_8
private theorem p2207x8_9 : Sum (page 2207) 256 32 177818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x9_10 : Sum (page 2207) 288 32 (-315633) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x8_10 : Sum (page 2207) 256 64 (-137815) := join (a:=256) (n:=32) (m:=32) (z:=177818) (w:=(-315633)) p2207x8_9 p2207x9_10
private theorem p2207x10_11 : Sum (page 2207) 320 32 (-101822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x11_12 : Sum (page 2207) 352 32 189724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x10_12 : Sum (page 2207) 320 64 87902 := join (a:=320) (n:=32) (m:=32) (z:=(-101822)) (w:=189724) p2207x10_11 p2207x11_12
private theorem p2207x8_12 : Sum (page 2207) 256 128 (-49913) := join (a:=256) (n:=64) (m:=64) (z:=(-137815)) (w:=87902) p2207x8_10 p2207x10_12
private theorem p2207x12_13 : Sum (page 2207) 384 32 144919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x13_14 : Sum (page 2207) 416 32 (-4490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x12_14 : Sum (page 2207) 384 64 140429 := join (a:=384) (n:=32) (m:=32) (z:=144919) (w:=(-4490)) p2207x12_13 p2207x13_14
private theorem p2207x14_15 : Sum (page 2207) 448 32 (-100864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x15_16 : Sum (page 2207) 480 19 (-20580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2207x14_16 : Sum (page 2207) 448 51 (-121444) := join (a:=448) (n:=32) (m:=19) (z:=(-100864)) (w:=(-20580)) p2207x14_15 p2207x15_16
private theorem p2207x12_16 : Sum (page 2207) 384 115 18985 := join (a:=384) (n:=64) (m:=51) (z:=140429) (w:=(-121444)) p2207x12_14 p2207x14_16
private theorem p2207x8_16 : Sum (page 2207) 256 243 (-30928) := join (a:=256) (n:=128) (m:=115) (z:=(-49913)) (w:=18985) p2207x8_12 p2207x12_16
private theorem p2207x0_16 : Sum (page 2207) 0 499 5764 := join (a:=0) (n:=256) (m:=243) (z:=36692) (w:=(-30928)) p2207x0_8 p2207x8_16
private theorem r2207 : Mixed 2207 2208 := rect_one (certify (K:=886) (blocks:=499) (s:=(-7535)) (t:=5764) (by decide +kernel) s2207x0_5 p2207x0_16 (by decide +kernel))
private theorem g2207 : Mixed 2208 2209 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s2209x0_1 : Sum (candidate 2209) 1 192 4796 := checked (by decide +kernel)
private theorem s2209x1_2 : Sum (candidate 2209) 193 192 (-10092) := checked (by decide +kernel)
private theorem s2209x0_2 : Sum (candidate 2209) 1 384 (-5296) := join (a:=1) (n:=192) (m:=192) (z:=4796) (w:=(-10092)) s2209x0_1 s2209x1_2
private theorem s2209x2_3 : Sum (candidate 2209) 385 192 (-2598) := checked (by decide +kernel)
private theorem s2209x3_4 : Sum (candidate 2209) 577 192 6579 := checked (by decide +kernel)
private theorem s2209x4_5 : Sum (candidate 2209) 769 117 (-6200) := checked (by decide +kernel)
private theorem s2209x3_5 : Sum (candidate 2209) 577 309 379 := join (a:=577) (n:=192) (m:=117) (z:=6579) (w:=(-6200)) s2209x3_4 s2209x4_5
private theorem s2209x2_5 : Sum (candidate 2209) 385 501 (-2219) := join (a:=385) (n:=192) (m:=309) (z:=(-2598)) (w:=379) s2209x2_3 s2209x3_5
private theorem s2209x0_5 : Sum (candidate 2209) 1 885 (-7515) := join (a:=1) (n:=384) (m:=501) (z:=(-5296)) (w:=(-2219)) s2209x0_2 s2209x2_5
private theorem p2209x0_1 : Sum (page 2209) 0 32 417002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x1_2 : Sum (page 2209) 32 32 (-336007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x0_2 : Sum (page 2209) 0 64 80995 := join (a:=0) (n:=32) (m:=32) (z:=417002) (w:=(-336007)) p2209x0_1 p2209x1_2
private theorem p2209x2_3 : Sum (page 2209) 64 32 (-429355) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x3_4 : Sum (page 2209) 96 32 304480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x2_4 : Sum (page 2209) 64 64 (-124875) := join (a:=64) (n:=32) (m:=32) (z:=(-429355)) (w:=304480) p2209x2_3 p2209x3_4
private theorem p2209x0_4 : Sum (page 2209) 0 128 (-43880) := join (a:=0) (n:=64) (m:=64) (z:=80995) (w:=(-124875)) p2209x0_2 p2209x2_4
private theorem p2209x4_5 : Sum (page 2209) 128 32 45224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x5_6 : Sum (page 2209) 160 32 14698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x4_6 : Sum (page 2209) 128 64 59922 := join (a:=128) (n:=32) (m:=32) (z:=45224) (w:=14698) p2209x4_5 p2209x5_6
private theorem p2209x6_7 : Sum (page 2209) 192 32 (-198298) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x7_8 : Sum (page 2209) 224 32 218961 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x6_8 : Sum (page 2209) 192 64 20663 := join (a:=192) (n:=32) (m:=32) (z:=(-198298)) (w:=218961) p2209x6_7 p2209x7_8
private theorem p2209x4_8 : Sum (page 2209) 128 128 80585 := join (a:=128) (n:=64) (m:=64) (z:=59922) (w:=20663) p2209x4_6 p2209x6_8
private theorem p2209x0_8 : Sum (page 2209) 0 256 36705 := join (a:=0) (n:=128) (m:=128) (z:=(-43880)) (w:=80585) p2209x0_4 p2209x4_8
private theorem p2209x8_9 : Sum (page 2209) 256 32 177679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x9_10 : Sum (page 2209) 288 32 (-315386) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x8_10 : Sum (page 2209) 256 64 (-137707) := join (a:=256) (n:=32) (m:=32) (z:=177679) (w:=(-315386)) p2209x8_9 p2209x9_10
private theorem p2209x10_11 : Sum (page 2209) 320 32 (-101717) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x11_12 : Sum (page 2209) 352 32 189527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x10_12 : Sum (page 2209) 320 64 87810 := join (a:=320) (n:=32) (m:=32) (z:=(-101717)) (w:=189527) p2209x10_11 p2209x11_12
private theorem p2209x8_12 : Sum (page 2209) 256 128 (-49897) := join (a:=256) (n:=64) (m:=64) (z:=(-137707)) (w:=87810) p2209x8_10 p2209x10_12
private theorem p2209x12_13 : Sum (page 2209) 384 32 144773 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x13_14 : Sum (page 2209) 416 32 (-4462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x12_14 : Sum (page 2209) 384 64 140311 := join (a:=384) (n:=32) (m:=32) (z:=144773) (w:=(-4462)) p2209x12_13 p2209x13_14
private theorem p2209x14_15 : Sum (page 2209) 448 32 (-100817) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x15_16 : Sum (page 2209) 480 19 (-20556) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2209x14_16 : Sum (page 2209) 448 51 (-121373) := join (a:=448) (n:=32) (m:=19) (z:=(-100817)) (w:=(-20556)) p2209x14_15 p2209x15_16
private theorem p2209x12_16 : Sum (page 2209) 384 115 18938 := join (a:=384) (n:=64) (m:=51) (z:=140311) (w:=(-121373)) p2209x12_14 p2209x14_16
private theorem p2209x8_16 : Sum (page 2209) 256 243 (-30959) := join (a:=256) (n:=128) (m:=115) (z:=(-49897)) (w:=18938) p2209x8_12 p2209x12_16
private theorem p2209x0_16 : Sum (page 2209) 0 499 5746 := join (a:=0) (n:=256) (m:=243) (z:=36705) (w:=(-30959)) p2209x0_8 p2209x8_16
private theorem r2209 : Mixed 2209 2210 := rect_one (certify (K:=885) (blocks:=499) (s:=(-7515)) (t:=5746) (by decide +kernel) s2209x0_5 p2209x0_16 (by decide +kernel))
private theorem g2209 : Mixed 2210 2213 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s2213x0_1 : Sum (candidate 2213) 1 192 4629 := checked (by decide +kernel)
private theorem s2213x1_2 : Sum (candidate 2213) 193 192 (-9571) := checked (by decide +kernel)
private theorem s2213x0_2 : Sum (candidate 2213) 1 384 (-4942) := join (a:=1) (n:=192) (m:=192) (z:=4629) (w:=(-9571)) s2213x0_1 s2213x1_2
private theorem s2213x2_3 : Sum (candidate 2213) 385 192 (-2766) := checked (by decide +kernel)
private theorem s2213x3_4 : Sum (candidate 2213) 577 192 6267 := checked (by decide +kernel)
private theorem s2213x4_5 : Sum (candidate 2213) 769 116 (-6000) := checked (by decide +kernel)
private theorem s2213x3_5 : Sum (candidate 2213) 577 308 267 := join (a:=577) (n:=192) (m:=116) (z:=6267) (w:=(-6000)) s2213x3_4 s2213x4_5
private theorem s2213x2_5 : Sum (candidate 2213) 385 500 (-2499) := join (a:=385) (n:=192) (m:=308) (z:=(-2766)) (w:=267) s2213x2_3 s2213x3_5
private theorem s2213x0_5 : Sum (candidate 2213) 1 884 (-7441) := join (a:=1) (n:=384) (m:=500) (z:=(-4942)) (w:=(-2499)) s2213x0_2 s2213x2_5
private theorem p2213x0_1 : Sum (page 2213) 0 32 416294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x1_2 : Sum (page 2213) 32 32 (-335374) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x0_2 : Sum (page 2213) 0 64 80920 := join (a:=0) (n:=32) (m:=32) (z:=416294) (w:=(-335374)) p2213x0_1 p2213x1_2
private theorem p2213x2_3 : Sum (page 2213) 64 32 (-428661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x3_4 : Sum (page 2213) 96 32 303957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x2_4 : Sum (page 2213) 64 64 (-124704) := join (a:=64) (n:=32) (m:=32) (z:=(-428661)) (w:=303957) p2213x2_3 p2213x3_4
private theorem p2213x0_4 : Sum (page 2213) 0 128 (-43784) := join (a:=0) (n:=64) (m:=64) (z:=80920) (w:=(-124704)) p2213x0_2 p2213x2_4
private theorem p2213x4_5 : Sum (page 2213) 128 32 45181 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x5_6 : Sum (page 2213) 160 32 14553 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x4_6 : Sum (page 2213) 128 64 59734 := join (a:=128) (n:=32) (m:=32) (z:=45181) (w:=14553) p2213x4_5 p2213x5_6
private theorem p2213x6_7 : Sum (page 2213) 192 32 (-197962) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x7_8 : Sum (page 2213) 224 32 218525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x6_8 : Sum (page 2213) 192 64 20563 := join (a:=192) (n:=32) (m:=32) (z:=(-197962)) (w:=218525) p2213x6_7 p2213x7_8
private theorem p2213x4_8 : Sum (page 2213) 128 128 80297 := join (a:=128) (n:=64) (m:=64) (z:=59734) (w:=20563) p2213x4_6 p2213x6_8
private theorem p2213x0_8 : Sum (page 2213) 0 256 36513 := join (a:=0) (n:=128) (m:=128) (z:=(-43784)) (w:=80297) p2213x0_4 p2213x4_8
private theorem p2213x8_9 : Sum (page 2213) 256 32 177377 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x9_10 : Sum (page 2213) 288 32 (-314825) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x8_10 : Sum (page 2213) 256 64 (-137448) := join (a:=256) (n:=32) (m:=32) (z:=177377) (w:=(-314825)) p2213x8_9 p2213x9_10
private theorem p2213x10_11 : Sum (page 2213) 320 32 (-101551) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x11_12 : Sum (page 2213) 352 32 189308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x10_12 : Sum (page 2213) 320 64 87757 := join (a:=320) (n:=32) (m:=32) (z:=(-101551)) (w:=189308) p2213x10_11 p2213x11_12
private theorem p2213x8_12 : Sum (page 2213) 256 128 (-49691) := join (a:=256) (n:=64) (m:=64) (z:=(-137448)) (w:=87757) p2213x8_10 p2213x10_12
private theorem p2213x12_13 : Sum (page 2213) 384 32 144498 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x13_14 : Sum (page 2213) 416 32 (-4510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x12_14 : Sum (page 2213) 384 64 139988 := join (a:=384) (n:=32) (m:=32) (z:=144498) (w:=(-4510)) p2213x12_13 p2213x13_14
private theorem p2213x14_15 : Sum (page 2213) 448 32 (-100606) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x15_16 : Sum (page 2213) 480 19 (-20530) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2213x14_16 : Sum (page 2213) 448 51 (-121136) := join (a:=448) (n:=32) (m:=19) (z:=(-100606)) (w:=(-20530)) p2213x14_15 p2213x15_16
private theorem p2213x12_16 : Sum (page 2213) 384 115 18852 := join (a:=384) (n:=64) (m:=51) (z:=139988) (w:=(-121136)) p2213x12_14 p2213x14_16
private theorem p2213x8_16 : Sum (page 2213) 256 243 (-30839) := join (a:=256) (n:=128) (m:=115) (z:=(-49691)) (w:=18852) p2213x8_12 p2213x12_16
private theorem p2213x0_16 : Sum (page 2213) 0 499 5674 := join (a:=0) (n:=256) (m:=243) (z:=36513) (w:=(-30839)) p2213x0_8 p2213x8_16
private theorem r2213 : Mixed 2213 2214 := rect_one (certify (K:=884) (blocks:=499) (s:=(-7441)) (t:=5674) (by decide +kernel) s2213x0_5 p2213x0_16 (by decide +kernel))
private theorem g2213 : Mixed 2214 2221 := from_sparse (skip_interval (n:=7) (w:=0x100e02018200a02) (by decide +kernel))
private theorem s2221x0_1 : Sum (candidate 2221) 1 192 4759 := checked (by decide +kernel)
private theorem s2221x1_2 : Sum (candidate 2221) 193 192 (-10045) := checked (by decide +kernel)
private theorem s2221x0_2 : Sum (candidate 2221) 1 384 (-5286) := join (a:=1) (n:=192) (m:=192) (z:=4759) (w:=(-10045)) s2221x0_1 s2221x1_2
private theorem s2221x2_3 : Sum (candidate 2221) 385 192 (-2441) := checked (by decide +kernel)
private theorem s2221x3_4 : Sum (candidate 2221) 577 192 5992 := checked (by decide +kernel)
private theorem s2221x4_5 : Sum (candidate 2221) 769 114 (-5683) := checked (by decide +kernel)
private theorem s2221x3_5 : Sum (candidate 2221) 577 306 309 := join (a:=577) (n:=192) (m:=114) (z:=5992) (w:=(-5683)) s2221x3_4 s2221x4_5
private theorem s2221x2_5 : Sum (candidate 2221) 385 498 (-2132) := join (a:=385) (n:=192) (m:=306) (z:=(-2441)) (w:=309) s2221x2_3 s2221x3_5
private theorem s2221x0_5 : Sum (candidate 2221) 1 882 (-7418) := join (a:=1) (n:=384) (m:=498) (z:=(-5286)) (w:=(-2132)) s2221x0_2 s2221x2_5
private theorem p2221x0_1 : Sum (page 2221) 0 32 414773 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x1_2 : Sum (page 2221) 32 32 (-334236) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x0_2 : Sum (page 2221) 0 64 80537 := join (a:=0) (n:=32) (m:=32) (z:=414773) (w:=(-334236)) p2221x0_1 p2221x1_2
private theorem p2221x2_3 : Sum (page 2221) 64 32 (-427157) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x3_4 : Sum (page 2221) 96 32 302843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x2_4 : Sum (page 2221) 64 64 (-124314) := join (a:=64) (n:=32) (m:=32) (z:=(-427157)) (w:=302843) p2221x2_3 p2221x3_4
private theorem p2221x0_4 : Sum (page 2221) 0 128 (-43777) := join (a:=0) (n:=64) (m:=64) (z:=80537) (w:=(-124314)) p2221x0_2 p2221x2_4
private theorem p2221x4_5 : Sum (page 2221) 128 32 45086 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x5_6 : Sum (page 2221) 160 32 14646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x4_6 : Sum (page 2221) 128 64 59732 := join (a:=128) (n:=32) (m:=32) (z:=45086) (w:=14646) p2221x4_5 p2221x5_6
private theorem p2221x6_7 : Sum (page 2221) 192 32 (-197217) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x7_8 : Sum (page 2221) 224 32 217782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x6_8 : Sum (page 2221) 192 64 20565 := join (a:=192) (n:=32) (m:=32) (z:=(-197217)) (w:=217782) p2221x6_7 p2221x7_8
private theorem p2221x4_8 : Sum (page 2221) 128 128 80297 := join (a:=128) (n:=64) (m:=64) (z:=59732) (w:=20565) p2221x4_6 p2221x6_8
private theorem p2221x0_8 : Sum (page 2221) 0 256 36520 := join (a:=0) (n:=128) (m:=128) (z:=(-43777)) (w:=80297) p2221x0_4 p2221x4_8
private theorem p2221x8_9 : Sum (page 2221) 256 32 176704 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x9_10 : Sum (page 2221) 288 32 (-313719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x8_10 : Sum (page 2221) 256 64 (-137015) := join (a:=256) (n:=32) (m:=32) (z:=176704) (w:=(-313719)) p2221x8_9 p2221x9_10
private theorem p2221x10_11 : Sum (page 2221) 320 32 (-101230) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x11_12 : Sum (page 2221) 352 32 188527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x10_12 : Sum (page 2221) 320 64 87297 := join (a:=320) (n:=32) (m:=32) (z:=(-101230)) (w:=188527) p2221x10_11 p2221x11_12
private theorem p2221x8_12 : Sum (page 2221) 256 128 (-49718) := join (a:=256) (n:=64) (m:=64) (z:=(-137015)) (w:=87297) p2221x8_10 p2221x10_12
private theorem p2221x12_13 : Sum (page 2221) 384 32 144058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x13_14 : Sum (page 2221) 416 32 (-4482) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x12_14 : Sum (page 2221) 384 64 139576 := join (a:=384) (n:=32) (m:=32) (z:=144058) (w:=(-4482)) p2221x12_13 p2221x13_14
private theorem p2221x14_15 : Sum (page 2221) 448 32 (-100300) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x15_16 : Sum (page 2221) 480 18 (-70697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2221x14_16 : Sum (page 2221) 448 50 (-170997) := join (a:=448) (n:=32) (m:=18) (z:=(-100300)) (w:=(-70697)) p2221x14_15 p2221x15_16
private theorem p2221x12_16 : Sum (page 2221) 384 114 (-31421) := join (a:=384) (n:=64) (m:=50) (z:=139576) (w:=(-170997)) p2221x12_14 p2221x14_16
private theorem p2221x8_16 : Sum (page 2221) 256 242 (-81139) := join (a:=256) (n:=128) (m:=114) (z:=(-49718)) (w:=(-31421)) p2221x8_12 p2221x12_16
private theorem p2221x0_16 : Sum (page 2221) 0 498 (-44619) := join (a:=0) (n:=256) (m:=242) (z:=36520) (w:=(-81139)) p2221x0_8 p2221x8_16
private theorem r2221 : Mixed 2221 2222 := rect_one (certify (K:=882) (blocks:=498) (s:=(-7418)) (t:=(-44619)) (by decide +kernel) s2221x0_5 p2221x0_16 (by decide +kernel))
private theorem g2221 : Mixed 2222 2237 := from_sparse (skip_interval (n:=15) (w:=0x100602038202e020181022020c8401202) (by decide +kernel))
private theorem s2237x0_1 : Sum (candidate 2237) 1 192 4866 := checked (by decide +kernel)
private theorem s2237x1_2 : Sum (candidate 2237) 193 192 (-10201) := checked (by decide +kernel)
private theorem s2237x0_2 : Sum (candidate 2237) 1 384 (-5335) := join (a:=1) (n:=192) (m:=192) (z:=4866) (w:=(-10201)) s2237x0_1 s2237x1_2
private theorem s2237x2_3 : Sum (candidate 2237) 385 192 (-2335) := checked (by decide +kernel)
private theorem s2237x3_4 : Sum (candidate 2237) 577 192 5420 := checked (by decide +kernel)
private theorem s2237x4_5 : Sum (candidate 2237) 769 112 (-5484) := checked (by decide +kernel)
private theorem s2237x3_5 : Sum (candidate 2237) 577 304 (-64) := join (a:=577) (n:=192) (m:=112) (z:=5420) (w:=(-5484)) s2237x3_4 s2237x4_5
private theorem s2237x2_5 : Sum (candidate 2237) 385 496 (-2399) := join (a:=385) (n:=192) (m:=304) (z:=(-2335)) (w:=(-64)) s2237x2_3 s2237x3_5
private theorem s2237x0_5 : Sum (candidate 2237) 1 880 (-7734) := join (a:=1) (n:=384) (m:=496) (z:=(-5335)) (w:=(-2399)) s2237x0_2 s2237x2_5
private theorem p2237x0_1 : Sum (page 2237) 0 32 411782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x1_2 : Sum (page 2237) 32 32 (-331850) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x0_2 : Sum (page 2237) 0 64 79932 := join (a:=0) (n:=32) (m:=32) (z:=411782) (w:=(-331850)) p2237x0_1 p2237x1_2
private theorem p2237x2_3 : Sum (page 2237) 64 32 (-423979) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x3_4 : Sum (page 2237) 96 32 300710 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x2_4 : Sum (page 2237) 64 64 (-123269) := join (a:=64) (n:=32) (m:=32) (z:=(-423979)) (w:=300710) p2237x2_3 p2237x3_4
private theorem p2237x0_4 : Sum (page 2237) 0 128 (-43337) := join (a:=0) (n:=64) (m:=64) (z:=79932) (w:=(-123269)) p2237x0_2 p2237x2_4
private theorem p2237x4_5 : Sum (page 2237) 128 32 44698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x5_6 : Sum (page 2237) 160 32 14476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x4_6 : Sum (page 2237) 128 64 59174 := join (a:=128) (n:=32) (m:=32) (z:=44698) (w:=14476) p2237x4_5 p2237x5_6
private theorem p2237x6_7 : Sum (page 2237) 192 32 (-195870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x7_8 : Sum (page 2237) 224 32 216216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x6_8 : Sum (page 2237) 192 64 20346 := join (a:=192) (n:=32) (m:=32) (z:=(-195870)) (w:=216216) p2237x6_7 p2237x7_8
private theorem p2237x4_8 : Sum (page 2237) 128 128 79520 := join (a:=128) (n:=64) (m:=64) (z:=59174) (w:=20346) p2237x4_6 p2237x6_8
private theorem p2237x0_8 : Sum (page 2237) 0 256 36183 := join (a:=0) (n:=128) (m:=128) (z:=(-43337)) (w:=79520) p2237x0_4 p2237x4_8
private theorem p2237x8_9 : Sum (page 2237) 256 32 175462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x9_10 : Sum (page 2237) 288 32 (-311430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x8_10 : Sum (page 2237) 256 64 (-135968) := join (a:=256) (n:=32) (m:=32) (z:=175462) (w:=(-311430)) p2237x8_9 p2237x9_10
private theorem p2237x10_11 : Sum (page 2237) 320 32 (-100530) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x11_12 : Sum (page 2237) 352 32 187164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x10_12 : Sum (page 2237) 320 64 86634 := join (a:=320) (n:=32) (m:=32) (z:=(-100530)) (w:=187164) p2237x10_11 p2237x11_12
private theorem p2237x8_12 : Sum (page 2237) 256 128 (-49334) := join (a:=256) (n:=64) (m:=64) (z:=(-135968)) (w:=86634) p2237x8_10 p2237x10_12
private theorem p2237x12_13 : Sum (page 2237) 384 32 143148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x13_14 : Sum (page 2237) 416 32 (-4446) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x12_14 : Sum (page 2237) 384 64 138702 := join (a:=384) (n:=32) (m:=32) (z:=143148) (w:=(-4446)) p2237x12_13 p2237x13_14
private theorem p2237x14_15 : Sum (page 2237) 448 32 (-99555) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x15_16 : Sum (page 2237) 480 16 (-85141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2237x14_16 : Sum (page 2237) 448 48 (-184696) := join (a:=448) (n:=32) (m:=16) (z:=(-99555)) (w:=(-85141)) p2237x14_15 p2237x15_16
private theorem p2237x12_16 : Sum (page 2237) 384 112 (-45994) := join (a:=384) (n:=64) (m:=48) (z:=138702) (w:=(-184696)) p2237x12_14 p2237x14_16
private theorem p2237x8_16 : Sum (page 2237) 256 240 (-95328) := join (a:=256) (n:=128) (m:=112) (z:=(-49334)) (w:=(-45994)) p2237x8_12 p2237x12_16
private theorem p2237x0_16 : Sum (page 2237) 0 496 (-59145) := join (a:=0) (n:=256) (m:=240) (z:=36183) (w:=(-95328)) p2237x0_8 p2237x8_16
private theorem r2237 : Mixed 2237 2238 := rect_one (certify (K:=880) (blocks:=496) (s:=(-7734)) (t:=(-59145)) (by decide +kernel) s2237x0_5 p2237x0_16 (by decide +kernel))
private theorem g2237 : Mixed 2238 2239 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s2239x0_1 : Sum (candidate 2239) 1 192 4079 := checked (by decide +kernel)
private theorem s2239x1_2 : Sum (candidate 2239) 193 192 (-9966) := checked (by decide +kernel)
private theorem s2239x0_2 : Sum (candidate 2239) 1 384 (-5887) := join (a:=1) (n:=192) (m:=192) (z:=4079) (w:=(-9966)) s2239x0_1 s2239x1_2
private theorem s2239x2_3 : Sum (candidate 2239) 385 192 (-2147) := checked (by decide +kernel)
private theorem s2239x3_4 : Sum (candidate 2239) 577 192 5367 := checked (by decide +kernel)
private theorem s2239x4_5 : Sum (candidate 2239) 769 111 (-5176) := checked (by decide +kernel)
private theorem s2239x3_5 : Sum (candidate 2239) 577 303 191 := join (a:=577) (n:=192) (m:=111) (z:=5367) (w:=(-5176)) s2239x3_4 s2239x4_5
private theorem s2239x2_5 : Sum (candidate 2239) 385 495 (-1956) := join (a:=385) (n:=192) (m:=303) (z:=(-2147)) (w:=191) s2239x2_3 s2239x3_5
private theorem s2239x0_5 : Sum (candidate 2239) 1 879 (-7843) := join (a:=1) (n:=384) (m:=495) (z:=(-5887)) (w:=(-1956)) s2239x0_2 s2239x2_5
private theorem p2239x0_1 : Sum (page 2239) 0 32 411439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x1_2 : Sum (page 2239) 32 32 (-331541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x0_2 : Sum (page 2239) 0 64 79898 := join (a:=0) (n:=32) (m:=32) (z:=411439) (w:=(-331541)) p2239x0_1 p2239x1_2
private theorem p2239x2_3 : Sum (page 2239) 64 32 (-423710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x3_4 : Sum (page 2239) 96 32 300377 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x2_4 : Sum (page 2239) 64 64 (-123333) := join (a:=64) (n:=32) (m:=32) (z:=(-423710)) (w:=300377) p2239x2_3 p2239x3_4
private theorem p2239x0_4 : Sum (page 2239) 0 128 (-43435) := join (a:=0) (n:=64) (m:=64) (z:=79898) (w:=(-123333)) p2239x0_2 p2239x2_4
private theorem p2239x4_5 : Sum (page 2239) 128 32 44666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x5_6 : Sum (page 2239) 160 32 14495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x4_6 : Sum (page 2239) 128 64 59161 := join (a:=128) (n:=32) (m:=32) (z:=44666) (w:=14495) p2239x4_5 p2239x5_6
private theorem p2239x6_7 : Sum (page 2239) 192 32 (-195624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x7_8 : Sum (page 2239) 224 32 216068 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x6_8 : Sum (page 2239) 192 64 20444 := join (a:=192) (n:=32) (m:=32) (z:=(-195624)) (w:=216068) p2239x6_7 p2239x7_8
private theorem p2239x4_8 : Sum (page 2239) 128 128 79605 := join (a:=128) (n:=64) (m:=64) (z:=59161) (w:=20444) p2239x4_6 p2239x6_8
private theorem p2239x0_8 : Sum (page 2239) 0 256 36170 := join (a:=0) (n:=128) (m:=128) (z:=(-43435)) (w:=79605) p2239x0_4 p2239x4_8
private theorem p2239x8_9 : Sum (page 2239) 256 32 175305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x9_10 : Sum (page 2239) 288 32 (-311163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x8_10 : Sum (page 2239) 256 64 (-135858) := join (a:=256) (n:=32) (m:=32) (z:=175305) (w:=(-311163)) p2239x8_9 p2239x9_10
private theorem p2239x10_11 : Sum (page 2239) 320 32 (-100428) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x11_12 : Sum (page 2239) 352 32 186969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x10_12 : Sum (page 2239) 320 64 86541 := join (a:=320) (n:=32) (m:=32) (z:=(-100428)) (w:=186969) p2239x10_11 p2239x11_12
private theorem p2239x8_12 : Sum (page 2239) 256 128 (-49317) := join (a:=256) (n:=64) (m:=64) (z:=(-135858)) (w:=86541) p2239x8_10 p2239x10_12
private theorem p2239x12_13 : Sum (page 2239) 384 32 142996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x13_14 : Sum (page 2239) 416 32 (-4421) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x12_14 : Sum (page 2239) 384 64 138575 := join (a:=384) (n:=32) (m:=32) (z:=142996) (w:=(-4421)) p2239x12_13 p2239x13_14
private theorem p2239x14_15 : Sum (page 2239) 448 32 (-99339) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x15_16 : Sum (page 2239) 480 16 (-85049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2239x14_16 : Sum (page 2239) 448 48 (-184388) := join (a:=448) (n:=32) (m:=16) (z:=(-99339)) (w:=(-85049)) p2239x14_15 p2239x15_16
private theorem p2239x12_16 : Sum (page 2239) 384 112 (-45813) := join (a:=384) (n:=64) (m:=48) (z:=138575) (w:=(-184388)) p2239x12_14 p2239x14_16
private theorem p2239x8_16 : Sum (page 2239) 256 240 (-95130) := join (a:=256) (n:=128) (m:=112) (z:=(-49317)) (w:=(-45813)) p2239x8_12 p2239x12_16
private theorem p2239x0_16 : Sum (page 2239) 0 496 (-58960) := join (a:=0) (n:=256) (m:=240) (z:=36170) (w:=(-95130)) p2239x0_8 p2239x8_16
private theorem r2239 : Mixed 2239 2240 := rect_one (certify (K:=879) (blocks:=496) (s:=(-7843)) (t:=(-58960)) (by decide +kernel) s2239x0_5 p2239x0_16 (by decide +kernel))
private theorem g2239 : Mixed 2240 2243 := from_sparse (skip_interval (n:=3) (w:=0x83623) (by decide +kernel))
private theorem s2243x0_1 : Sum (candidate 2243) 1 192 4417 := checked (by decide +kernel)
private theorem s2243x1_2 : Sum (candidate 2243) 193 192 (-10137) := checked (by decide +kernel)
private theorem s2243x0_2 : Sum (candidate 2243) 1 384 (-5720) := join (a:=1) (n:=192) (m:=192) (z:=4417) (w:=(-10137)) s2243x0_1 s2243x1_2
private theorem s2243x2_3 : Sum (candidate 2243) 385 192 (-2152) := checked (by decide +kernel)
private theorem s2243x3_4 : Sum (candidate 2243) 577 192 5297 := checked (by decide +kernel)
private theorem s2243x4_5 : Sum (candidate 2243) 769 111 (-5549) := checked (by decide +kernel)
private theorem s2243x3_5 : Sum (candidate 2243) 577 303 (-252) := join (a:=577) (n:=192) (m:=111) (z:=5297) (w:=(-5549)) s2243x3_4 s2243x4_5
private theorem s2243x2_5 : Sum (candidate 2243) 385 495 (-2404) := join (a:=385) (n:=192) (m:=303) (z:=(-2152)) (w:=(-252)) s2243x2_3 s2243x3_5
private theorem s2243x0_5 : Sum (candidate 2243) 1 879 (-8124) := join (a:=1) (n:=384) (m:=495) (z:=(-5720)) (w:=(-2404)) s2243x0_2 s2243x2_5
private theorem p2243x0_1 : Sum (page 2243) 0 32 410734 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x1_2 : Sum (page 2243) 32 32 (-331008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x0_2 : Sum (page 2243) 0 64 79726 := join (a:=0) (n:=32) (m:=32) (z:=410734) (w:=(-331008)) p2243x0_1 p2243x1_2
private theorem p2243x2_3 : Sum (page 2243) 64 32 (-422871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x3_4 : Sum (page 2243) 96 32 299914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x2_4 : Sum (page 2243) 64 64 (-122957) := join (a:=64) (n:=32) (m:=32) (z:=(-422871)) (w:=299914) p2243x2_3 p2243x3_4
private theorem p2243x0_4 : Sum (page 2243) 0 128 (-43231) := join (a:=0) (n:=64) (m:=64) (z:=79726) (w:=(-122957)) p2243x0_2 p2243x2_4
private theorem p2243x4_5 : Sum (page 2243) 128 32 44583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x5_6 : Sum (page 2243) 160 32 14449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x4_6 : Sum (page 2243) 128 64 59032 := join (a:=128) (n:=32) (m:=32) (z:=44583) (w:=14449) p2243x4_5 p2243x5_6
private theorem p2243x6_7 : Sum (page 2243) 192 32 (-195314) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x7_8 : Sum (page 2243) 224 32 215631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x6_8 : Sum (page 2243) 192 64 20317 := join (a:=192) (n:=32) (m:=32) (z:=(-195314)) (w:=215631) p2243x6_7 p2243x7_8
private theorem p2243x4_8 : Sum (page 2243) 128 128 79349 := join (a:=128) (n:=64) (m:=64) (z:=59032) (w:=20317) p2243x4_6 p2243x6_8
private theorem p2243x0_8 : Sum (page 2243) 0 256 36118 := join (a:=0) (n:=128) (m:=128) (z:=(-43231)) (w:=79349) p2243x0_4 p2243x4_8
private theorem p2243x8_9 : Sum (page 2243) 256 32 175015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x9_10 : Sum (page 2243) 288 32 (-310605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x8_10 : Sum (page 2243) 256 64 (-135590) := join (a:=256) (n:=32) (m:=32) (z:=175015) (w:=(-310605)) p2243x8_9 p2243x9_10
private theorem p2243x10_11 : Sum (page 2243) 320 32 (-100140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x11_12 : Sum (page 2243) 352 32 186647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x10_12 : Sum (page 2243) 320 64 86507 := join (a:=320) (n:=32) (m:=32) (z:=(-100140)) (w:=186647) p2243x10_11 p2243x11_12
private theorem p2243x8_12 : Sum (page 2243) 256 128 (-49083) := join (a:=256) (n:=64) (m:=64) (z:=(-135590)) (w:=86507) p2243x8_10 p2243x10_12
private theorem p2243x12_13 : Sum (page 2243) 384 32 142732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x13_14 : Sum (page 2243) 416 32 (-4409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x12_14 : Sum (page 2243) 384 64 138323 := join (a:=384) (n:=32) (m:=32) (z:=142732) (w:=(-4409)) p2243x12_13 p2243x13_14
private theorem p2243x14_15 : Sum (page 2243) 448 32 (-99228) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x15_16 : Sum (page 2243) 480 15 (-121727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2243x14_16 : Sum (page 2243) 448 47 (-220955) := join (a:=448) (n:=32) (m:=15) (z:=(-99228)) (w:=(-121727)) p2243x14_15 p2243x15_16
private theorem p2243x12_16 : Sum (page 2243) 384 111 (-82632) := join (a:=384) (n:=64) (m:=47) (z:=138323) (w:=(-220955)) p2243x12_14 p2243x14_16
private theorem p2243x8_16 : Sum (page 2243) 256 239 (-131715) := join (a:=256) (n:=128) (m:=111) (z:=(-49083)) (w:=(-82632)) p2243x8_12 p2243x12_16
private theorem p2243x0_16 : Sum (page 2243) 0 495 (-95597) := join (a:=0) (n:=256) (m:=239) (z:=36118) (w:=(-131715)) p2243x0_8 p2243x8_16
private theorem r2243 : Mixed 2243 2244 := rect_one (certify (K:=879) (blocks:=495) (s:=(-8124)) (t:=(-95597)) (by decide +kernel) s2243x0_5 p2243x0_16 (by decide +kernel))
private theorem g2243 : Mixed 2244 2251 := from_sparse (skip_interval (n:=7) (w:=0x81a08018080a04) (by decide +kernel))
private theorem s2251x0_1 : Sum (candidate 2251) 1 192 4751 := checked (by decide +kernel)
private theorem s2251x1_2 : Sum (candidate 2251) 193 192 (-10084) := checked (by decide +kernel)
private theorem s2251x0_2 : Sum (candidate 2251) 1 384 (-5333) := join (a:=1) (n:=192) (m:=192) (z:=4751) (w:=(-10084)) s2251x0_1 s2251x1_2
private theorem s2251x2_3 : Sum (candidate 2251) 385 192 (-2517) := checked (by decide +kernel)
private theorem s2251x3_4 : Sum (candidate 2251) 577 192 5172 := checked (by decide +kernel)
private theorem s2251x4_5 : Sum (candidate 2251) 769 110 (-5528) := checked (by decide +kernel)
private theorem s2251x3_5 : Sum (candidate 2251) 577 302 (-356) := join (a:=577) (n:=192) (m:=110) (z:=5172) (w:=(-5528)) s2251x3_4 s2251x4_5
private theorem s2251x2_5 : Sum (candidate 2251) 385 494 (-2873) := join (a:=385) (n:=192) (m:=302) (z:=(-2517)) (w:=(-356)) s2251x2_3 s2251x3_5
private theorem s2251x0_5 : Sum (candidate 2251) 1 878 (-8206) := join (a:=1) (n:=384) (m:=494) (z:=(-5333)) (w:=(-2873)) s2251x0_2 s2251x2_5
private theorem p2251x0_1 : Sum (page 2251) 0 32 409205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x1_2 : Sum (page 2251) 32 32 (-329722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x0_2 : Sum (page 2251) 0 64 79483 := join (a:=0) (n:=32) (m:=32) (z:=409205) (w:=(-329722)) p2251x0_1 p2251x1_2
private theorem p2251x2_3 : Sum (page 2251) 64 32 (-421392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x3_4 : Sum (page 2251) 96 32 298859 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x2_4 : Sum (page 2251) 64 64 (-122533) := join (a:=64) (n:=32) (m:=32) (z:=(-421392)) (w:=298859) p2251x2_3 p2251x3_4
private theorem p2251x0_4 : Sum (page 2251) 0 128 (-43050) := join (a:=0) (n:=64) (m:=64) (z:=79483) (w:=(-122533)) p2251x0_2 p2251x2_4
private theorem p2251x4_5 : Sum (page 2251) 128 32 44420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x5_6 : Sum (page 2251) 160 32 14354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x4_6 : Sum (page 2251) 128 64 58774 := join (a:=128) (n:=32) (m:=32) (z:=44420) (w:=14354) p2251x4_5 p2251x5_6
private theorem p2251x6_7 : Sum (page 2251) 192 32 (-194630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x7_8 : Sum (page 2251) 224 32 214848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x6_8 : Sum (page 2251) 192 64 20218 := join (a:=192) (n:=32) (m:=32) (z:=(-194630)) (w:=214848) p2251x6_7 p2251x7_8
private theorem p2251x4_8 : Sum (page 2251) 128 128 78992 := join (a:=128) (n:=64) (m:=64) (z:=58774) (w:=20218) p2251x4_6 p2251x6_8
private theorem p2251x0_8 : Sum (page 2251) 0 256 35942 := join (a:=0) (n:=128) (m:=128) (z:=(-43050)) (w:=78992) p2251x0_4 p2251x4_8
private theorem p2251x8_9 : Sum (page 2251) 256 32 174313 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x9_10 : Sum (page 2251) 288 32 (-309434) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x8_10 : Sum (page 2251) 256 64 (-135121) := join (a:=256) (n:=32) (m:=32) (z:=174313) (w:=(-309434)) p2251x8_9 p2251x9_10
private theorem p2251x10_11 : Sum (page 2251) 320 32 (-99768) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x11_12 : Sum (page 2251) 352 32 186069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x10_12 : Sum (page 2251) 320 64 86301 := join (a:=320) (n:=32) (m:=32) (z:=(-99768)) (w:=186069) p2251x10_11 p2251x11_12
private theorem p2251x8_12 : Sum (page 2251) 256 128 (-48820) := join (a:=256) (n:=64) (m:=64) (z:=(-135121)) (w:=86301) p2251x8_10 p2251x10_12
private theorem p2251x12_13 : Sum (page 2251) 384 32 142167 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x13_14 : Sum (page 2251) 416 32 (-4447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x12_14 : Sum (page 2251) 384 64 137720 := join (a:=384) (n:=32) (m:=32) (z:=142167) (w:=(-4447)) p2251x12_13 p2251x13_14
private theorem p2251x14_15 : Sum (page 2251) 448 32 (-98841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x15_16 : Sum (page 2251) 480 14 (-85400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2251x14_16 : Sum (page 2251) 448 46 (-184241) := join (a:=448) (n:=32) (m:=14) (z:=(-98841)) (w:=(-85400)) p2251x14_15 p2251x15_16
private theorem p2251x12_16 : Sum (page 2251) 384 110 (-46521) := join (a:=384) (n:=64) (m:=46) (z:=137720) (w:=(-184241)) p2251x12_14 p2251x14_16
private theorem p2251x8_16 : Sum (page 2251) 256 238 (-95341) := join (a:=256) (n:=128) (m:=110) (z:=(-48820)) (w:=(-46521)) p2251x8_12 p2251x12_16
private theorem p2251x0_16 : Sum (page 2251) 0 494 (-59399) := join (a:=0) (n:=256) (m:=238) (z:=35942) (w:=(-95341)) p2251x0_8 p2251x8_16
private theorem r2251 : Mixed 2251 2252 := rect_one (certify (K:=878) (blocks:=494) (s:=(-8206)) (t:=(-59399)) (by decide +kernel) s2251x0_5 p2251x0_16 (by decide +kernel))
private theorem g2251 : Mixed 2252 2267 := from_sparse (skip_interval (n:=15) (w:=0x806080f8080e04048084a10028080604) (by decide +kernel))
private theorem s2267x0_1 : Sum (candidate 2267) 1 192 4218 := checked (by decide +kernel)
private theorem s2267x1_2 : Sum (candidate 2267) 193 192 (-9344) := checked (by decide +kernel)
private theorem s2267x0_2 : Sum (candidate 2267) 1 384 (-5126) := join (a:=1) (n:=192) (m:=192) (z:=4218) (w:=(-9344)) s2267x0_1 s2267x1_2
private theorem s2267x2_3 : Sum (candidate 2267) 385 192 (-2248) := checked (by decide +kernel)
private theorem s2267x3_4 : Sum (candidate 2267) 577 192 4402 := checked (by decide +kernel)
private theorem s2267x4_5 : Sum (candidate 2267) 769 105 (-5206) := checked (by decide +kernel)
private theorem s2267x3_5 : Sum (candidate 2267) 577 297 (-804) := join (a:=577) (n:=192) (m:=105) (z:=4402) (w:=(-5206)) s2267x3_4 s2267x4_5
private theorem s2267x2_5 : Sum (candidate 2267) 385 489 (-3052) := join (a:=385) (n:=192) (m:=297) (z:=(-2248)) (w:=(-804)) s2267x2_3 s2267x3_5
private theorem s2267x0_5 : Sum (candidate 2267) 1 873 (-8178) := join (a:=1) (n:=384) (m:=489) (z:=(-5126)) (w:=(-3052)) s2267x0_2 s2267x2_5
private theorem p2267x0_1 : Sum (page 2267) 0 32 406307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x1_2 : Sum (page 2267) 32 32 (-327463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x0_2 : Sum (page 2267) 0 64 78844 := join (a:=0) (n:=32) (m:=32) (z:=406307) (w:=(-327463)) p2267x0_1 p2267x1_2
private theorem p2267x2_3 : Sum (page 2267) 64 32 (-418347) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x3_4 : Sum (page 2267) 96 32 296769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x2_4 : Sum (page 2267) 64 64 (-121578) := join (a:=64) (n:=32) (m:=32) (z:=(-418347)) (w:=296769) p2267x2_3 p2267x3_4
private theorem p2267x0_4 : Sum (page 2267) 0 128 (-42734) := join (a:=0) (n:=64) (m:=64) (z:=78844) (w:=(-121578)) p2267x0_2 p2267x2_4
private theorem p2267x4_5 : Sum (page 2267) 128 32 44078 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x5_6 : Sum (page 2267) 160 32 14364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x4_6 : Sum (page 2267) 128 64 58442 := join (a:=128) (n:=32) (m:=32) (z:=44078) (w:=14364) p2267x4_5 p2267x5_6
private theorem p2267x6_7 : Sum (page 2267) 192 32 (-193267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x7_8 : Sum (page 2267) 224 32 213202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x6_8 : Sum (page 2267) 192 64 19935 := join (a:=192) (n:=32) (m:=32) (z:=(-193267)) (w:=213202) p2267x6_7 p2267x7_8
private theorem p2267x4_8 : Sum (page 2267) 128 128 78377 := join (a:=128) (n:=64) (m:=64) (z:=58442) (w:=19935) p2267x4_6 p2267x6_8
private theorem p2267x0_8 : Sum (page 2267) 0 256 35643 := join (a:=0) (n:=128) (m:=128) (z:=(-42734)) (w:=78377) p2267x0_4 p2267x4_8
private theorem p2267x8_9 : Sum (page 2267) 256 32 173059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x9_10 : Sum (page 2267) 288 32 (-307239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x8_10 : Sum (page 2267) 256 64 (-134180) := join (a:=256) (n:=32) (m:=32) (z:=173059) (w:=(-307239)) p2267x8_9 p2267x9_10
private theorem p2267x10_11 : Sum (page 2267) 320 32 (-99114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x11_12 : Sum (page 2267) 352 32 184756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x10_12 : Sum (page 2267) 320 64 85642 := join (a:=320) (n:=32) (m:=32) (z:=(-99114)) (w:=184756) p2267x10_11 p2267x11_12
private theorem p2267x8_12 : Sum (page 2267) 256 128 (-48538) := join (a:=256) (n:=64) (m:=64) (z:=(-134180)) (w:=85642) p2267x8_10 p2267x10_12
private theorem p2267x12_13 : Sum (page 2267) 384 32 141278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x13_14 : Sum (page 2267) 416 32 (-4491) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x12_14 : Sum (page 2267) 384 64 136787 := join (a:=384) (n:=32) (m:=32) (z:=141278) (w:=(-4491)) p2267x12_13 p2267x13_14
private theorem p2267x14_15 : Sum (page 2267) 448 32 (-98142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x15_16 : Sum (page 2267) 480 13 (-63840) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2267x14_16 : Sum (page 2267) 448 45 (-161982) := join (a:=448) (n:=32) (m:=13) (z:=(-98142)) (w:=(-63840)) p2267x14_15 p2267x15_16
private theorem p2267x12_16 : Sum (page 2267) 384 109 (-25195) := join (a:=384) (n:=64) (m:=45) (z:=136787) (w:=(-161982)) p2267x12_14 p2267x14_16
private theorem p2267x8_16 : Sum (page 2267) 256 237 (-73733) := join (a:=256) (n:=128) (m:=109) (z:=(-48538)) (w:=(-25195)) p2267x8_12 p2267x12_16
private theorem p2267x0_16 : Sum (page 2267) 0 493 (-38090) := join (a:=0) (n:=256) (m:=237) (z:=35643) (w:=(-73733)) p2267x0_8 p2267x8_16
private theorem r2267 : Mixed 2267 2268 := rect_one (certify (K:=873) (blocks:=493) (s:=(-8178)) (t:=(-38090)) (by decide +kernel) s2267x0_5 p2267x0_16 (by decide +kernel))
private theorem g2267 : Mixed 2268 2269 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s2269x0_1 : Sum (candidate 2269) 1 192 4343 := checked (by decide +kernel)
private theorem s2269x1_2 : Sum (candidate 2269) 193 192 (-9349) := checked (by decide +kernel)
private theorem s2269x0_2 : Sum (candidate 2269) 1 384 (-5006) := join (a:=1) (n:=192) (m:=192) (z:=4343) (w:=(-9349)) s2269x0_1 s2269x1_2
private theorem s2269x2_3 : Sum (candidate 2269) 385 192 (-2320) := checked (by decide +kernel)
private theorem s2269x3_4 : Sum (candidate 2269) 577 192 4239 := checked (by decide +kernel)
private theorem s2269x4_5 : Sum (candidate 2269) 769 105 (-5146) := checked (by decide +kernel)
private theorem s2269x3_5 : Sum (candidate 2269) 577 297 (-907) := join (a:=577) (n:=192) (m:=105) (z:=4239) (w:=(-5146)) s2269x3_4 s2269x4_5
private theorem s2269x2_5 : Sum (candidate 2269) 385 489 (-3227) := join (a:=385) (n:=192) (m:=297) (z:=(-2320)) (w:=(-907)) s2269x2_3 s2269x3_5
private theorem s2269x0_5 : Sum (candidate 2269) 1 873 (-8233) := join (a:=1) (n:=384) (m:=489) (z:=(-5006)) (w:=(-3227)) s2269x0_2 s2269x2_5
private theorem p2269x0_1 : Sum (page 2269) 0 32 406014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x1_2 : Sum (page 2269) 32 32 (-327190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x0_2 : Sum (page 2269) 0 64 78824 := join (a:=0) (n:=32) (m:=32) (z:=406014) (w:=(-327190)) p2269x0_1 p2269x1_2
private theorem p2269x2_3 : Sum (page 2269) 64 32 (-418045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x3_4 : Sum (page 2269) 96 32 296505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x2_4 : Sum (page 2269) 64 64 (-121540) := join (a:=64) (n:=32) (m:=32) (z:=(-418045)) (w:=296505) p2269x2_3 p2269x3_4
private theorem p2269x0_4 : Sum (page 2269) 0 128 (-42716) := join (a:=0) (n:=64) (m:=64) (z:=78824) (w:=(-121540)) p2269x0_2 p2269x2_4
private theorem p2269x4_5 : Sum (page 2269) 128 32 44065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x5_6 : Sum (page 2269) 160 32 14304 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x4_6 : Sum (page 2269) 128 64 58369 := join (a:=128) (n:=32) (m:=32) (z:=44065) (w:=14304) p2269x4_5 p2269x5_6
private theorem p2269x6_7 : Sum (page 2269) 192 32 (-193108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x7_8 : Sum (page 2269) 224 32 213174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x6_8 : Sum (page 2269) 192 64 20066 := join (a:=192) (n:=32) (m:=32) (z:=(-193108)) (w:=213174) p2269x6_7 p2269x7_8
private theorem p2269x4_8 : Sum (page 2269) 128 128 78435 := join (a:=128) (n:=64) (m:=64) (z:=58369) (w:=20066) p2269x4_6 p2269x6_8
private theorem p2269x0_8 : Sum (page 2269) 0 256 35719 := join (a:=0) (n:=128) (m:=128) (z:=(-42716)) (w:=78435) p2269x0_4 p2269x4_8
private theorem p2269x8_9 : Sum (page 2269) 256 32 173024 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x9_10 : Sum (page 2269) 288 32 (-307096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x8_10 : Sum (page 2269) 256 64 (-134072) := join (a:=256) (n:=32) (m:=32) (z:=173024) (w:=(-307096)) p2269x8_9 p2269x9_10
private theorem p2269x10_11 : Sum (page 2269) 320 32 (-99069) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x11_12 : Sum (page 2269) 352 32 184589 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x10_12 : Sum (page 2269) 320 64 85520 := join (a:=320) (n:=32) (m:=32) (z:=(-99069)) (w:=184589) p2269x10_11 p2269x11_12
private theorem p2269x8_12 : Sum (page 2269) 256 128 (-48552) := join (a:=256) (n:=64) (m:=64) (z:=(-134072)) (w:=85520) p2269x8_10 p2269x10_12
private theorem p2269x12_13 : Sum (page 2269) 384 32 141139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x13_14 : Sum (page 2269) 416 32 (-4442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x12_14 : Sum (page 2269) 384 64 136697 := join (a:=384) (n:=32) (m:=32) (z:=141139) (w:=(-4442)) p2269x12_13 p2269x13_14
private theorem p2269x14_15 : Sum (page 2269) 448 32 (-98127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x15_16 : Sum (page 2269) 480 13 (-63772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2269x14_16 : Sum (page 2269) 448 45 (-161899) := join (a:=448) (n:=32) (m:=13) (z:=(-98127)) (w:=(-63772)) p2269x14_15 p2269x15_16
private theorem p2269x12_16 : Sum (page 2269) 384 109 (-25202) := join (a:=384) (n:=64) (m:=45) (z:=136697) (w:=(-161899)) p2269x12_14 p2269x14_16
private theorem p2269x8_16 : Sum (page 2269) 256 237 (-73754) := join (a:=256) (n:=128) (m:=109) (z:=(-48552)) (w:=(-25202)) p2269x8_12 p2269x12_16
private theorem p2269x0_16 : Sum (page 2269) 0 493 (-38035) := join (a:=0) (n:=256) (m:=237) (z:=35719) (w:=(-73754)) p2269x0_8 p2269x8_16
private theorem r2269 : Mixed 2269 2270 := rect_one (certify (K:=873) (blocks:=493) (s:=(-8233)) (t:=(-38035)) (by decide +kernel) s2269x0_5 p2269x0_16 (by decide +kernel))
private theorem g2269 : Mixed 2270 2273 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s2273x0_1 : Sum (candidate 2273) 1 192 3795 := checked (by decide +kernel)
private theorem s2273x1_2 : Sum (candidate 2273) 193 192 (-8848) := checked (by decide +kernel)
private theorem s2273x0_2 : Sum (candidate 2273) 1 384 (-5053) := join (a:=1) (n:=192) (m:=192) (z:=3795) (w:=(-8848)) s2273x0_1 s2273x1_2
private theorem s2273x2_3 : Sum (candidate 2273) 385 192 (-2248) := checked (by decide +kernel)
private theorem s2273x3_4 : Sum (candidate 2273) 577 192 4148 := checked (by decide +kernel)
private theorem s2273x4_5 : Sum (candidate 2273) 769 105 (-5241) := checked (by decide +kernel)
private theorem s2273x3_5 : Sum (candidate 2273) 577 297 (-1093) := join (a:=577) (n:=192) (m:=105) (z:=4148) (w:=(-5241)) s2273x3_4 s2273x4_5
private theorem s2273x2_5 : Sum (candidate 2273) 385 489 (-3341) := join (a:=385) (n:=192) (m:=297) (z:=(-2248)) (w:=(-1093)) s2273x2_3 s2273x3_5
private theorem s2273x0_5 : Sum (candidate 2273) 1 873 (-8394) := join (a:=1) (n:=384) (m:=489) (z:=(-5053)) (w:=(-3341)) s2273x0_2 s2273x2_5
private theorem p2273x0_1 : Sum (page 2273) 0 32 405233 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x1_2 : Sum (page 2273) 32 32 (-326606) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x0_2 : Sum (page 2273) 0 64 78627 := join (a:=0) (n:=32) (m:=32) (z:=405233) (w:=(-326606)) p2273x0_1 p2273x1_2
private theorem p2273x2_3 : Sum (page 2273) 64 32 (-417312) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x3_4 : Sum (page 2273) 96 32 296079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x2_4 : Sum (page 2273) 64 64 (-121233) := join (a:=64) (n:=32) (m:=32) (z:=(-417312)) (w:=296079) p2273x2_3 p2273x3_4
private theorem p2273x0_4 : Sum (page 2273) 0 128 (-42606) := join (a:=0) (n:=64) (m:=64) (z:=78627) (w:=(-121233)) p2273x0_2 p2273x2_4
private theorem p2273x4_5 : Sum (page 2273) 128 32 44018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x5_6 : Sum (page 2273) 160 32 14271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x4_6 : Sum (page 2273) 128 64 58289 := join (a:=128) (n:=32) (m:=32) (z:=44018) (w:=14271) p2273x4_5 p2273x5_6
private theorem p2273x6_7 : Sum (page 2273) 192 32 (-192735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x7_8 : Sum (page 2273) 224 32 212740 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x6_8 : Sum (page 2273) 192 64 20005 := join (a:=192) (n:=32) (m:=32) (z:=(-192735)) (w:=212740) p2273x6_7 p2273x7_8
private theorem p2273x4_8 : Sum (page 2273) 128 128 78294 := join (a:=128) (n:=64) (m:=64) (z:=58289) (w:=20005) p2273x4_6 p2273x6_8
private theorem p2273x0_8 : Sum (page 2273) 0 256 35688 := join (a:=0) (n:=128) (m:=128) (z:=(-42606)) (w:=78294) p2273x0_4 p2273x4_8
private theorem p2273x8_9 : Sum (page 2273) 256 32 172754 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x9_10 : Sum (page 2273) 288 32 (-306546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x8_10 : Sum (page 2273) 256 64 (-133792) := join (a:=256) (n:=32) (m:=32) (z:=172754) (w:=(-306546)) p2273x8_9 p2273x9_10
private theorem p2273x10_11 : Sum (page 2273) 320 32 (-98851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x11_12 : Sum (page 2273) 352 32 184211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x10_12 : Sum (page 2273) 320 64 85360 := join (a:=320) (n:=32) (m:=32) (z:=(-98851)) (w:=184211) p2273x10_11 p2273x11_12
private theorem p2273x8_12 : Sum (page 2273) 256 128 (-48432) := join (a:=256) (n:=64) (m:=64) (z:=(-133792)) (w:=85360) p2273x8_10 p2273x10_12
private theorem p2273x12_13 : Sum (page 2273) 384 32 140831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x13_14 : Sum (page 2273) 416 32 (-4294) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x12_14 : Sum (page 2273) 384 64 136537 := join (a:=384) (n:=32) (m:=32) (z:=140831) (w:=(-4294)) p2273x12_13 p2273x13_14
private theorem p2273x14_15 : Sum (page 2273) 448 32 (-97927) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x15_16 : Sum (page 2273) 480 12 (-31439) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2273x14_16 : Sum (page 2273) 448 44 (-129366) := join (a:=448) (n:=32) (m:=12) (z:=(-97927)) (w:=(-31439)) p2273x14_15 p2273x15_16
private theorem p2273x12_16 : Sum (page 2273) 384 108 7171 := join (a:=384) (n:=64) (m:=44) (z:=136537) (w:=(-129366)) p2273x12_14 p2273x14_16
private theorem p2273x8_16 : Sum (page 2273) 256 236 (-41261) := join (a:=256) (n:=128) (m:=108) (z:=(-48432)) (w:=7171) p2273x8_12 p2273x12_16
private theorem p2273x0_16 : Sum (page 2273) 0 492 (-5573) := join (a:=0) (n:=256) (m:=236) (z:=35688) (w:=(-41261)) p2273x0_8 p2273x8_16
private theorem r2273 : Mixed 2273 2274 := rect_one (certify (K:=873) (blocks:=492) (s:=(-8394)) (t:=(-5573)) (by decide +kernel) s2273x0_5 p2273x0_16 (by decide +kernel))
private theorem g2273 : Mixed 2274 2281 := from_sparse (skip_interval (n:=7) (w:=0x205602048103202) (by decide +kernel))
private theorem s2281x0_1 : Sum (candidate 2281) 1 192 3701 := checked (by decide +kernel)
private theorem s2281x1_2 : Sum (candidate 2281) 193 192 (-8737) := checked (by decide +kernel)
private theorem s2281x0_2 : Sum (candidate 2281) 1 384 (-5036) := join (a:=1) (n:=192) (m:=192) (z:=3701) (w:=(-8737)) s2281x0_1 s2281x1_2
private theorem s2281x2_3 : Sum (candidate 2281) 385 192 (-2173) := checked (by decide +kernel)
private theorem s2281x3_4 : Sum (candidate 2281) 577 192 4181 := checked (by decide +kernel)
private theorem s2281x4_5 : Sum (candidate 2281) 769 103 (-5195) := checked (by decide +kernel)
private theorem s2281x3_5 : Sum (candidate 2281) 577 295 (-1014) := join (a:=577) (n:=192) (m:=103) (z:=4181) (w:=(-5195)) s2281x3_4 s2281x4_5
private theorem s2281x2_5 : Sum (candidate 2281) 385 487 (-3187) := join (a:=385) (n:=192) (m:=295) (z:=(-2173)) (w:=(-1014)) s2281x2_3 s2281x3_5
private theorem s2281x0_5 : Sum (candidate 2281) 1 871 (-8223) := join (a:=1) (n:=384) (m:=487) (z:=(-5036)) (w:=(-3187)) s2281x0_2 s2281x2_5
private theorem p2281x0_1 : Sum (page 2281) 0 32 403889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x1_2 : Sum (page 2281) 32 32 (-325420) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x0_2 : Sum (page 2281) 0 64 78469 := join (a:=0) (n:=32) (m:=32) (z:=403889) (w:=(-325420)) p2281x0_1 p2281x1_2
private theorem p2281x2_3 : Sum (page 2281) 64 32 (-415820) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x3_4 : Sum (page 2281) 96 32 294908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x2_4 : Sum (page 2281) 64 64 (-120912) := join (a:=64) (n:=32) (m:=32) (z:=(-415820)) (w:=294908) p2281x2_3 p2281x3_4
private theorem p2281x0_4 : Sum (page 2281) 0 128 (-42443) := join (a:=0) (n:=64) (m:=64) (z:=78469) (w:=(-120912)) p2281x0_2 p2281x2_4
private theorem p2281x4_5 : Sum (page 2281) 128 32 43875 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x5_6 : Sum (page 2281) 160 32 14165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x4_6 : Sum (page 2281) 128 64 58040 := join (a:=128) (n:=32) (m:=32) (z:=43875) (w:=14165) p2281x4_5 p2281x5_6
private theorem p2281x6_7 : Sum (page 2281) 192 32 (-192103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x7_8 : Sum (page 2281) 224 32 212043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x6_8 : Sum (page 2281) 192 64 19940 := join (a:=192) (n:=32) (m:=32) (z:=(-192103)) (w:=212043) p2281x6_7 p2281x7_8
private theorem p2281x4_8 : Sum (page 2281) 128 128 77980 := join (a:=128) (n:=64) (m:=64) (z:=58040) (w:=19940) p2281x4_6 p2281x6_8
private theorem p2281x0_8 : Sum (page 2281) 0 256 35537 := join (a:=0) (n:=128) (m:=128) (z:=(-42443)) (w:=77980) p2281x0_4 p2281x4_8
private theorem p2281x8_9 : Sum (page 2281) 256 32 172058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x9_10 : Sum (page 2281) 288 32 (-305405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x8_10 : Sum (page 2281) 256 64 (-133347) := join (a:=256) (n:=32) (m:=32) (z:=172058) (w:=(-305405)) p2281x8_9 p2281x9_10
private theorem p2281x10_11 : Sum (page 2281) 320 32 (-98525) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x11_12 : Sum (page 2281) 352 32 183608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x10_12 : Sum (page 2281) 320 64 85083 := join (a:=320) (n:=32) (m:=32) (z:=(-98525)) (w:=183608) p2281x10_11 p2281x11_12
private theorem p2281x8_12 : Sum (page 2281) 256 128 (-48264) := join (a:=256) (n:=64) (m:=64) (z:=(-133347)) (w:=85083) p2281x8_10 p2281x10_12
private theorem p2281x12_13 : Sum (page 2281) 384 32 140341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x13_14 : Sum (page 2281) 416 32 (-4403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x12_14 : Sum (page 2281) 384 64 135938 := join (a:=384) (n:=32) (m:=32) (z:=140341) (w:=(-4403)) p2281x12_13 p2281x13_14
private theorem p2281x14_15 : Sum (page 2281) 448 32 (-97601) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x15_16 : Sum (page 2281) 480 11 (-37419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2281x14_16 : Sum (page 2281) 448 43 (-135020) := join (a:=448) (n:=32) (m:=11) (z:=(-97601)) (w:=(-37419)) p2281x14_15 p2281x15_16
private theorem p2281x12_16 : Sum (page 2281) 384 107 918 := join (a:=384) (n:=64) (m:=43) (z:=135938) (w:=(-135020)) p2281x12_14 p2281x14_16
private theorem p2281x8_16 : Sum (page 2281) 256 235 (-47346) := join (a:=256) (n:=128) (m:=107) (z:=(-48264)) (w:=918) p2281x8_12 p2281x12_16
private theorem p2281x0_16 : Sum (page 2281) 0 491 (-11809) := join (a:=0) (n:=256) (m:=235) (z:=35537) (w:=(-47346)) p2281x0_8 p2281x8_16
private theorem r2281 : Mixed 2281 2282 := rect_one (certify (K:=871) (blocks:=491) (s:=(-8223)) (t:=(-11809)) (by decide +kernel) s2281x0_5 p2281x0_16 (by decide +kernel))
private theorem g2281 : Mixed 2282 2287 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s2287x0_1 : Sum (candidate 2287) 1 192 4015 := checked (by decide +kernel)
private theorem s2287x1_2 : Sum (candidate 2287) 193 192 (-8963) := checked (by decide +kernel)
private theorem s2287x0_2 : Sum (candidate 2287) 1 384 (-4948) := join (a:=1) (n:=192) (m:=192) (z:=4015) (w:=(-8963)) s2287x0_1 s2287x1_2
private theorem s2287x2_3 : Sum (candidate 2287) 385 192 (-1983) := checked (by decide +kernel)
private theorem s2287x3_4 : Sum (candidate 2287) 577 192 3802 := checked (by decide +kernel)
private theorem s2287x4_5 : Sum (candidate 2287) 769 101 (-5150) := checked (by decide +kernel)
private theorem s2287x3_5 : Sum (candidate 2287) 577 293 (-1348) := join (a:=577) (n:=192) (m:=101) (z:=3802) (w:=(-5150)) s2287x3_4 s2287x4_5
private theorem s2287x2_5 : Sum (candidate 2287) 385 485 (-3331) := join (a:=385) (n:=192) (m:=293) (z:=(-1983)) (w:=(-1348)) s2287x2_3 s2287x3_5
private theorem s2287x0_5 : Sum (candidate 2287) 1 869 (-8279) := join (a:=1) (n:=384) (m:=485) (z:=(-4948)) (w:=(-3331)) s2287x0_2 s2287x2_5
private theorem p2287x0_1 : Sum (page 2287) 0 32 402810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x1_2 : Sum (page 2287) 32 32 (-324549) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x0_2 : Sum (page 2287) 0 64 78261 := join (a:=0) (n:=32) (m:=32) (z:=402810) (w:=(-324549)) p2287x0_1 p2287x1_2
private theorem p2287x2_3 : Sum (page 2287) 64 32 (-414806) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x3_4 : Sum (page 2287) 96 32 294111 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x2_4 : Sum (page 2287) 64 64 (-120695) := join (a:=64) (n:=32) (m:=32) (z:=(-414806)) (w:=294111) p2287x2_3 p2287x3_4
private theorem p2287x0_4 : Sum (page 2287) 0 128 (-42434) := join (a:=0) (n:=64) (m:=64) (z:=78261) (w:=(-120695)) p2287x0_2 p2287x2_4
private theorem p2287x4_5 : Sum (page 2287) 128 32 43717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x5_6 : Sum (page 2287) 160 32 14243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x4_6 : Sum (page 2287) 128 64 57960 := join (a:=128) (n:=32) (m:=32) (z:=43717) (w:=14243) p2287x4_5 p2287x5_6
private theorem p2287x6_7 : Sum (page 2287) 192 32 (-191540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x7_8 : Sum (page 2287) 224 32 211492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x6_8 : Sum (page 2287) 192 64 19952 := join (a:=192) (n:=32) (m:=32) (z:=(-191540)) (w:=211492) p2287x6_7 p2287x7_8
private theorem p2287x4_8 : Sum (page 2287) 128 128 77912 := join (a:=128) (n:=64) (m:=64) (z:=57960) (w:=19952) p2287x4_6 p2287x6_8
private theorem p2287x0_8 : Sum (page 2287) 0 256 35478 := join (a:=0) (n:=128) (m:=128) (z:=(-42434)) (w:=77912) p2287x0_4 p2287x4_8
private theorem p2287x8_9 : Sum (page 2287) 256 32 171619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x9_10 : Sum (page 2287) 288 32 (-304581) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x8_10 : Sum (page 2287) 256 64 (-132962) := join (a:=256) (n:=32) (m:=32) (z:=171619) (w:=(-304581)) p2287x8_9 p2287x9_10
private theorem p2287x10_11 : Sum (page 2287) 320 32 (-98220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x11_12 : Sum (page 2287) 352 32 183075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x10_12 : Sum (page 2287) 320 64 84855 := join (a:=320) (n:=32) (m:=32) (z:=(-98220)) (w:=183075) p2287x10_11 p2287x11_12
private theorem p2287x8_12 : Sum (page 2287) 256 128 (-48107) := join (a:=256) (n:=64) (m:=64) (z:=(-132962)) (w:=84855) p2287x8_10 p2287x10_12
private theorem p2287x12_13 : Sum (page 2287) 384 32 139899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x13_14 : Sum (page 2287) 416 32 (-4369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x12_14 : Sum (page 2287) 384 64 135530 := join (a:=384) (n:=32) (m:=32) (z:=139899) (w:=(-4369)) p2287x12_13 p2287x13_14
private theorem p2287x14_15 : Sum (page 2287) 448 32 (-97303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x15_16 : Sum (page 2287) 480 11 (-37305) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2287x14_16 : Sum (page 2287) 448 43 (-134608) := join (a:=448) (n:=32) (m:=11) (z:=(-97303)) (w:=(-37305)) p2287x14_15 p2287x15_16
private theorem p2287x12_16 : Sum (page 2287) 384 107 922 := join (a:=384) (n:=64) (m:=43) (z:=135530) (w:=(-134608)) p2287x12_14 p2287x14_16
private theorem p2287x8_16 : Sum (page 2287) 256 235 (-47185) := join (a:=256) (n:=128) (m:=107) (z:=(-48107)) (w:=922) p2287x8_12 p2287x12_16
private theorem p2287x0_16 : Sum (page 2287) 0 491 (-11707) := join (a:=0) (n:=256) (m:=235) (z:=35478) (w:=(-47185)) p2287x0_8 p2287x8_16
private theorem r2287 : Mixed 2287 2288 := rect_one (certify (K:=869) (blocks:=491) (s:=(-8279)) (t:=(-11707)) (by decide +kernel) s2287x0_5 p2287x0_16 (by decide +kernel))
private theorem g2287 : Mixed 2288 2293 := from_sparse (skip_interval (n:=5) (w:=0x40e8080610) (by decide +kernel))
private theorem s2293x0_1 : Sum (candidate 2293) 1 192 3709 := checked (by decide +kernel)
private theorem s2293x1_2 : Sum (candidate 2293) 193 192 (-8536) := checked (by decide +kernel)
private theorem s2293x0_2 : Sum (candidate 2293) 1 384 (-4827) := join (a:=1) (n:=192) (m:=192) (z:=3709) (w:=(-8536)) s2293x0_1 s2293x1_2
private theorem s2293x2_3 : Sum (candidate 2293) 385 192 (-1725) := checked (by decide +kernel)
private theorem s2293x3_4 : Sum (candidate 2293) 577 192 3731 := checked (by decide +kernel)
private theorem s2293x4_5 : Sum (candidate 2293) 769 101 (-5303) := checked (by decide +kernel)
private theorem s2293x3_5 : Sum (candidate 2293) 577 293 (-1572) := join (a:=577) (n:=192) (m:=101) (z:=3731) (w:=(-5303)) s2293x3_4 s2293x4_5
private theorem s2293x2_5 : Sum (candidate 2293) 385 485 (-3297) := join (a:=385) (n:=192) (m:=293) (z:=(-1725)) (w:=(-1572)) s2293x2_3 s2293x3_5
private theorem s2293x0_5 : Sum (candidate 2293) 1 869 (-8124) := join (a:=1) (n:=384) (m:=485) (z:=(-4827)) (w:=(-3297)) s2293x0_2 s2293x2_5
private theorem p2293x0_1 : Sum (page 2293) 0 32 401754 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x1_2 : Sum (page 2293) 32 32 (-323681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x0_2 : Sum (page 2293) 0 64 78073 := join (a:=0) (n:=32) (m:=32) (z:=401754) (w:=(-323681)) p2293x0_1 p2293x1_2
private theorem p2293x2_3 : Sum (page 2293) 64 32 (-413688) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x3_4 : Sum (page 2293) 96 32 293402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x2_4 : Sum (page 2293) 64 64 (-120286) := join (a:=64) (n:=32) (m:=32) (z:=(-413688)) (w:=293402) p2293x2_3 p2293x3_4
private theorem p2293x0_4 : Sum (page 2293) 0 128 (-42213) := join (a:=0) (n:=64) (m:=64) (z:=78073) (w:=(-120286)) p2293x0_2 p2293x2_4
private theorem p2293x4_5 : Sum (page 2293) 128 32 43523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x5_6 : Sum (page 2293) 160 32 14187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x4_6 : Sum (page 2293) 128 64 57710 := join (a:=128) (n:=32) (m:=32) (z:=43523) (w:=14187) p2293x4_5 p2293x5_6
private theorem p2293x6_7 : Sum (page 2293) 192 32 (-191120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x7_8 : Sum (page 2293) 224 32 210871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x6_8 : Sum (page 2293) 192 64 19751 := join (a:=192) (n:=32) (m:=32) (z:=(-191120)) (w:=210871) p2293x6_7 p2293x7_8
private theorem p2293x4_8 : Sum (page 2293) 128 128 77461 := join (a:=128) (n:=64) (m:=64) (z:=57710) (w:=19751) p2293x4_6 p2293x6_8
private theorem p2293x0_8 : Sum (page 2293) 0 256 35248 := join (a:=0) (n:=128) (m:=128) (z:=(-42213)) (w:=77461) p2293x0_4 p2293x4_8
private theorem p2293x8_9 : Sum (page 2293) 256 32 171182 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x9_10 : Sum (page 2293) 288 32 (-303893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x8_10 : Sum (page 2293) 256 64 (-132711) := join (a:=256) (n:=32) (m:=32) (z:=171182) (w:=(-303893)) p2293x8_9 p2293x9_10
private theorem p2293x10_11 : Sum (page 2293) 320 32 (-98108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x11_12 : Sum (page 2293) 352 32 182610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x10_12 : Sum (page 2293) 320 64 84502 := join (a:=320) (n:=32) (m:=32) (z:=(-98108)) (w:=182610) p2293x10_11 p2293x11_12
private theorem p2293x8_12 : Sum (page 2293) 256 128 (-48209) := join (a:=256) (n:=64) (m:=64) (z:=(-132711)) (w:=84502) p2293x8_10 p2293x10_12
private theorem p2293x12_13 : Sum (page 2293) 384 32 139608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x13_14 : Sum (page 2293) 416 32 (-4282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x12_14 : Sum (page 2293) 384 64 135326 := join (a:=384) (n:=32) (m:=32) (z:=139608) (w:=(-4282)) p2293x12_13 p2293x13_14
private theorem p2293x14_15 : Sum (page 2293) 448 32 (-97109) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x15_16 : Sum (page 2293) 480 10 (-77092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2293x14_16 : Sum (page 2293) 448 42 (-174201) := join (a:=448) (n:=32) (m:=10) (z:=(-97109)) (w:=(-77092)) p2293x14_15 p2293x15_16
private theorem p2293x12_16 : Sum (page 2293) 384 106 (-38875) := join (a:=384) (n:=64) (m:=42) (z:=135326) (w:=(-174201)) p2293x12_14 p2293x14_16
private theorem p2293x8_16 : Sum (page 2293) 256 234 (-87084) := join (a:=256) (n:=128) (m:=106) (z:=(-48209)) (w:=(-38875)) p2293x8_12 p2293x12_16
private theorem p2293x0_16 : Sum (page 2293) 0 490 (-51836) := join (a:=0) (n:=256) (m:=234) (z:=35248) (w:=(-87084)) p2293x0_8 p2293x8_16
private theorem r2293 : Mixed 2293 2294 := rect_one (certify (K:=869) (blocks:=490) (s:=(-8124)) (t:=(-51836)) (by decide +kernel) s2293x0_5 p2293x0_16 (by decide +kernel))
private theorem g2293 : Mixed 2294 2297 := from_sparse (skip_interval (n:=3) (w:=0x203602) (by decide +kernel))
private theorem s2297x0_1 : Sum (candidate 2297) 1 192 3709 := checked (by decide +kernel)
private theorem s2297x1_2 : Sum (candidate 2297) 193 192 (-8806) := checked (by decide +kernel)
private theorem s2297x0_2 : Sum (candidate 2297) 1 384 (-5097) := join (a:=1) (n:=192) (m:=192) (z:=3709) (w:=(-8806)) s2297x0_1 s2297x1_2
private theorem s2297x2_3 : Sum (candidate 2297) 385 192 (-1615) := checked (by decide +kernel)
private theorem s2297x3_4 : Sum (candidate 2297) 577 192 3745 := checked (by decide +kernel)
private theorem s2297x4_5 : Sum (candidate 2297) 769 99 (-5348) := checked (by decide +kernel)
private theorem s2297x3_5 : Sum (candidate 2297) 577 291 (-1603) := join (a:=577) (n:=192) (m:=99) (z:=3745) (w:=(-5348)) s2297x3_4 s2297x4_5
private theorem s2297x2_5 : Sum (candidate 2297) 385 483 (-3218) := join (a:=385) (n:=192) (m:=291) (z:=(-1615)) (w:=(-1603)) s2297x2_3 s2297x3_5
private theorem s2297x0_5 : Sum (candidate 2297) 1 867 (-8315) := join (a:=1) (n:=384) (m:=483) (z:=(-5097)) (w:=(-3218)) s2297x0_2 s2297x2_5
private theorem p2297x0_1 : Sum (page 2297) 0 32 401033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x1_2 : Sum (page 2297) 32 32 (-323213) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x0_2 : Sum (page 2297) 0 64 77820 := join (a:=0) (n:=32) (m:=32) (z:=401033) (w:=(-323213)) p2297x0_1 p2297x1_2
private theorem p2297x2_3 : Sum (page 2297) 64 32 (-412902) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x3_4 : Sum (page 2297) 96 32 292862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x2_4 : Sum (page 2297) 64 64 (-120040) := join (a:=64) (n:=32) (m:=32) (z:=(-412902)) (w:=292862) p2297x2_3 p2297x3_4
private theorem p2297x0_4 : Sum (page 2297) 0 128 (-42220) := join (a:=0) (n:=64) (m:=64) (z:=77820) (w:=(-120040)) p2297x0_2 p2297x2_4
private theorem p2297x4_5 : Sum (page 2297) 128 32 43546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x5_6 : Sum (page 2297) 160 32 14216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x4_6 : Sum (page 2297) 128 64 57762 := join (a:=128) (n:=32) (m:=32) (z:=43546) (w:=14216) p2297x4_5 p2297x5_6
private theorem p2297x6_7 : Sum (page 2297) 192 32 (-190778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x7_8 : Sum (page 2297) 224 32 210540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x6_8 : Sum (page 2297) 192 64 19762 := join (a:=192) (n:=32) (m:=32) (z:=(-190778)) (w:=210540) p2297x6_7 p2297x7_8
private theorem p2297x4_8 : Sum (page 2297) 128 128 77524 := join (a:=128) (n:=64) (m:=64) (z:=57762) (w:=19762) p2297x4_6 p2297x6_8
private theorem p2297x0_8 : Sum (page 2297) 0 256 35304 := join (a:=0) (n:=128) (m:=128) (z:=(-42220)) (w:=77524) p2297x0_4 p2297x4_8
private theorem p2297x8_9 : Sum (page 2297) 256 32 170811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x9_10 : Sum (page 2297) 288 32 (-303249) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x8_10 : Sum (page 2297) 256 64 (-132438) := join (a:=256) (n:=32) (m:=32) (z:=170811) (w:=(-303249)) p2297x8_9 p2297x9_10
private theorem p2297x10_11 : Sum (page 2297) 320 32 (-97815) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x11_12 : Sum (page 2297) 352 32 182272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x10_12 : Sum (page 2297) 320 64 84457 := join (a:=320) (n:=32) (m:=32) (z:=(-97815)) (w:=182272) p2297x10_11 p2297x11_12
private theorem p2297x8_12 : Sum (page 2297) 256 128 (-47981) := join (a:=256) (n:=64) (m:=64) (z:=(-132438)) (w:=84457) p2297x8_10 p2297x10_12
private theorem p2297x12_13 : Sum (page 2297) 384 32 139329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x13_14 : Sum (page 2297) 416 32 (-4355) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x12_14 : Sum (page 2297) 384 64 134974 := join (a:=384) (n:=32) (m:=32) (z:=139329) (w:=(-4355)) p2297x12_13 p2297x13_14
private theorem p2297x14_15 : Sum (page 2297) 448 32 (-96845) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x15_16 : Sum (page 2297) 480 10 (-76959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2297x14_16 : Sum (page 2297) 448 42 (-173804) := join (a:=448) (n:=32) (m:=10) (z:=(-96845)) (w:=(-76959)) p2297x14_15 p2297x15_16
private theorem p2297x12_16 : Sum (page 2297) 384 106 (-38830) := join (a:=384) (n:=64) (m:=42) (z:=134974) (w:=(-173804)) p2297x12_14 p2297x14_16
private theorem p2297x8_16 : Sum (page 2297) 256 234 (-86811) := join (a:=256) (n:=128) (m:=106) (z:=(-47981)) (w:=(-38830)) p2297x8_12 p2297x12_16
private theorem p2297x0_16 : Sum (page 2297) 0 490 (-51507) := join (a:=0) (n:=256) (m:=234) (z:=35304) (w:=(-86811)) p2297x0_8 p2297x8_16
private theorem r2297 : Mixed 2297 2298 := rect_one (certify (K:=867) (blocks:=490) (s:=(-8315)) (t:=(-51507)) (by decide +kernel) s2297x0_5 p2297x0_16 (by decide +kernel))
private theorem g2297 : Mixed 2298 2309 := from_sparse (skip_interval (n:=11) (w:=0x100602028245e02018102602) (by decide +kernel))
private theorem s2309x0_1 : Sum (candidate 2309) 1 192 3212 := checked (by decide +kernel)
private theorem s2309x1_2 : Sum (candidate 2309) 193 192 (-7977) := checked (by decide +kernel)
private theorem s2309x0_2 : Sum (candidate 2309) 1 384 (-4765) := join (a:=1) (n:=192) (m:=192) (z:=3212) (w:=(-7977)) s2309x0_1 s2309x1_2
private theorem s2309x2_3 : Sum (candidate 2309) 385 192 (-1284) := checked (by decide +kernel)
private theorem s2309x3_4 : Sum (candidate 2309) 577 192 3282 := checked (by decide +kernel)
private theorem s2309x4_5 : Sum (candidate 2309) 769 98 (-5473) := checked (by decide +kernel)
private theorem s2309x3_5 : Sum (candidate 2309) 577 290 (-2191) := join (a:=577) (n:=192) (m:=98) (z:=3282) (w:=(-5473)) s2309x3_4 s2309x4_5
private theorem s2309x2_5 : Sum (candidate 2309) 385 482 (-3475) := join (a:=385) (n:=192) (m:=290) (z:=(-1284)) (w:=(-2191)) s2309x2_3 s2309x3_5
private theorem s2309x0_5 : Sum (candidate 2309) 1 866 (-8240) := join (a:=1) (n:=384) (m:=482) (z:=(-4765)) (w:=(-3475)) s2309x0_2 s2309x2_5
private theorem p2309x0_1 : Sum (page 2309) 0 32 398969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x1_2 : Sum (page 2309) 32 32 (-321535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x0_2 : Sum (page 2309) 0 64 77434 := join (a:=0) (n:=32) (m:=32) (z:=398969) (w:=(-321535)) p2309x0_1 p2309x1_2
private theorem p2309x2_3 : Sum (page 2309) 64 32 (-410766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x3_4 : Sum (page 2309) 96 32 291435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x2_4 : Sum (page 2309) 64 64 (-119331) := join (a:=64) (n:=32) (m:=32) (z:=(-410766)) (w:=291435) p2309x2_3 p2309x3_4
private theorem p2309x0_4 : Sum (page 2309) 0 128 (-41897) := join (a:=0) (n:=64) (m:=64) (z:=77434) (w:=(-119331)) p2309x0_2 p2309x2_4
private theorem p2309x4_5 : Sum (page 2309) 128 32 43234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x5_6 : Sum (page 2309) 160 32 13985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x4_6 : Sum (page 2309) 128 64 57219 := join (a:=128) (n:=32) (m:=32) (z:=43234) (w:=13985) p2309x4_5 p2309x5_6
private theorem p2309x6_7 : Sum (page 2309) 192 32 (-189742) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x7_8 : Sum (page 2309) 224 32 209483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x6_8 : Sum (page 2309) 192 64 19741 := join (a:=192) (n:=32) (m:=32) (z:=(-189742)) (w:=209483) p2309x6_7 p2309x7_8
private theorem p2309x4_8 : Sum (page 2309) 128 128 76960 := join (a:=128) (n:=64) (m:=64) (z:=57219) (w:=19741) p2309x4_6 p2309x6_8
private theorem p2309x0_8 : Sum (page 2309) 0 256 35063 := join (a:=0) (n:=128) (m:=128) (z:=(-41897)) (w:=76960) p2309x0_4 p2309x4_8
private theorem p2309x8_9 : Sum (page 2309) 256 32 169960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x9_10 : Sum (page 2309) 288 32 (-301738) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x8_10 : Sum (page 2309) 256 64 (-131778) := join (a:=256) (n:=32) (m:=32) (z:=169960) (w:=(-301738)) p2309x8_9 p2309x9_10
private theorem p2309x10_11 : Sum (page 2309) 320 32 (-97375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x11_12 : Sum (page 2309) 352 32 181360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x10_12 : Sum (page 2309) 320 64 83985 := join (a:=320) (n:=32) (m:=32) (z:=(-97375)) (w:=181360) p2309x10_11 p2309x11_12
private theorem p2309x8_12 : Sum (page 2309) 256 128 (-47793) := join (a:=256) (n:=64) (m:=64) (z:=(-131778)) (w:=83985) p2309x8_10 p2309x10_12
private theorem p2309x12_13 : Sum (page 2309) 384 32 138623 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x13_14 : Sum (page 2309) 416 32 (-4325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x12_14 : Sum (page 2309) 384 64 134298 := join (a:=384) (n:=32) (m:=32) (z:=138623) (w:=(-4325)) p2309x12_13 p2309x13_14
private theorem p2309x14_15 : Sum (page 2309) 448 32 (-96403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x15_16 : Sum (page 2309) 480 8 (-35110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2309x14_16 : Sum (page 2309) 448 40 (-131513) := join (a:=448) (n:=32) (m:=8) (z:=(-96403)) (w:=(-35110)) p2309x14_15 p2309x15_16
private theorem p2309x12_16 : Sum (page 2309) 384 104 2785 := join (a:=384) (n:=64) (m:=40) (z:=134298) (w:=(-131513)) p2309x12_14 p2309x14_16
private theorem p2309x8_16 : Sum (page 2309) 256 232 (-45008) := join (a:=256) (n:=128) (m:=104) (z:=(-47793)) (w:=2785) p2309x8_12 p2309x12_16
private theorem p2309x0_16 : Sum (page 2309) 0 488 (-9945) := join (a:=0) (n:=256) (m:=232) (z:=35063) (w:=(-45008)) p2309x0_8 p2309x8_16
private theorem r2309 : Mixed 2309 2310 := rect_one (certify (K:=866) (blocks:=488) (s:=(-8240)) (t:=(-9945)) (by decide +kernel) s2309x0_5 p2309x0_16 (by decide +kernel))
private theorem g2309 : Mixed 2310 2311 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s2311x0_1 : Sum (candidate 2311) 1 192 3679 := checked (by decide +kernel)
private theorem s2311x1_2 : Sum (candidate 2311) 193 192 (-8514) := checked (by decide +kernel)
private theorem s2311x0_2 : Sum (candidate 2311) 1 384 (-4835) := join (a:=1) (n:=192) (m:=192) (z:=3679) (w:=(-8514)) s2311x0_1 s2311x1_2
private theorem s2311x2_3 : Sum (candidate 2311) 385 192 (-1205) := checked (by decide +kernel)
private theorem s2311x3_4 : Sum (candidate 2311) 577 192 3365 := checked (by decide +kernel)
private theorem s2311x4_5 : Sum (candidate 2311) 769 97 (-5481) := checked (by decide +kernel)
private theorem s2311x3_5 : Sum (candidate 2311) 577 289 (-2116) := join (a:=577) (n:=192) (m:=97) (z:=3365) (w:=(-5481)) s2311x3_4 s2311x4_5
private theorem s2311x2_5 : Sum (candidate 2311) 385 481 (-3321) := join (a:=385) (n:=192) (m:=289) (z:=(-1205)) (w:=(-2116)) s2311x2_3 s2311x3_5
private theorem s2311x0_5 : Sum (candidate 2311) 1 865 (-8156) := join (a:=1) (n:=384) (m:=481) (z:=(-4835)) (w:=(-3321)) s2311x0_2 s2311x2_5
private theorem p2311x0_1 : Sum (page 2311) 0 32 398602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x1_2 : Sum (page 2311) 32 32 (-321197) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x0_2 : Sum (page 2311) 0 64 77405 := join (a:=0) (n:=32) (m:=32) (z:=398602) (w:=(-321197)) p2311x0_1 p2311x1_2
private theorem p2311x2_3 : Sum (page 2311) 64 32 (-410541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x3_4 : Sum (page 2311) 96 32 291161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x2_4 : Sum (page 2311) 64 64 (-119380) := join (a:=64) (n:=32) (m:=32) (z:=(-410541)) (w:=291161) p2311x2_3 p2311x3_4
private theorem p2311x0_4 : Sum (page 2311) 0 128 (-41975) := join (a:=0) (n:=64) (m:=64) (z:=77405) (w:=(-119380)) p2311x0_2 p2311x2_4
private theorem p2311x4_5 : Sum (page 2311) 128 32 43314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x5_6 : Sum (page 2311) 160 32 13978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x4_6 : Sum (page 2311) 128 64 57292 := join (a:=128) (n:=32) (m:=32) (z:=43314) (w:=13978) p2311x4_5 p2311x5_6
private theorem p2311x6_7 : Sum (page 2311) 192 32 (-189660) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x7_8 : Sum (page 2311) 224 32 209207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x6_8 : Sum (page 2311) 192 64 19547 := join (a:=192) (n:=32) (m:=32) (z:=(-189660)) (w:=209207) p2311x6_7 p2311x7_8
private theorem p2311x4_8 : Sum (page 2311) 128 128 76839 := join (a:=128) (n:=64) (m:=64) (z:=57292) (w:=19547) p2311x4_6 p2311x6_8
private theorem p2311x0_8 : Sum (page 2311) 0 256 34864 := join (a:=0) (n:=128) (m:=128) (z:=(-41975)) (w:=76839) p2311x0_4 p2311x4_8
private theorem p2311x8_9 : Sum (page 2311) 256 32 169818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x9_10 : Sum (page 2311) 288 32 (-301411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x8_10 : Sum (page 2311) 256 64 (-131593) := join (a:=256) (n:=32) (m:=32) (z:=169818) (w:=(-301411)) p2311x8_9 p2311x9_10
private theorem p2311x10_11 : Sum (page 2311) 320 32 (-97251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x11_12 : Sum (page 2311) 352 32 181195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x10_12 : Sum (page 2311) 320 64 83944 := join (a:=320) (n:=32) (m:=32) (z:=(-97251)) (w:=181195) p2311x10_11 p2311x11_12
private theorem p2311x8_12 : Sum (page 2311) 256 128 (-47649) := join (a:=256) (n:=64) (m:=64) (z:=(-131593)) (w:=83944) p2311x8_10 p2311x10_12
private theorem p2311x12_13 : Sum (page 2311) 384 32 138495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x13_14 : Sum (page 2311) 416 32 (-4310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x12_14 : Sum (page 2311) 384 64 134185 := join (a:=384) (n:=32) (m:=32) (z:=138495) (w:=(-4310)) p2311x12_13 p2311x13_14
private theorem p2311x14_15 : Sum (page 2311) 448 32 (-96340) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x15_16 : Sum (page 2311) 480 8 (-35068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2311x14_16 : Sum (page 2311) 448 40 (-131408) := join (a:=448) (n:=32) (m:=8) (z:=(-96340)) (w:=(-35068)) p2311x14_15 p2311x15_16
private theorem p2311x12_16 : Sum (page 2311) 384 104 2777 := join (a:=384) (n:=64) (m:=40) (z:=134185) (w:=(-131408)) p2311x12_14 p2311x14_16
private theorem p2311x8_16 : Sum (page 2311) 256 232 (-44872) := join (a:=256) (n:=128) (m:=104) (z:=(-47649)) (w:=2777) p2311x8_12 p2311x12_16
private theorem p2311x0_16 : Sum (page 2311) 0 488 (-10008) := join (a:=0) (n:=256) (m:=232) (z:=34864) (w:=(-44872)) p2311x0_8 p2311x8_16
private theorem r2311 : Mixed 2311 2312 := rect_one (certify (K:=865) (blocks:=488) (s:=(-8156)) (t:=(-10008)) (by decide +kernel) s2311x0_5 p2311x0_16 (by decide +kernel))
private theorem g2311 : Mixed 2312 2333 := from_sparse (skip_interval (n:=21) (w:=0x40480822080680806040b8081610018080e04028081208) (by decide +kernel))
private theorem s2333x0_1 : Sum (candidate 2333) 1 192 2692 := checked (by decide +kernel)
private theorem s2333x1_2 : Sum (candidate 2333) 193 192 (-7554) := checked (by decide +kernel)
private theorem s2333x0_2 : Sum (candidate 2333) 1 384 (-4862) := join (a:=1) (n:=192) (m:=192) (z:=2692) (w:=(-7554)) s2333x0_1 s2333x1_2
private theorem s2333x2_3 : Sum (candidate 2333) 385 192 (-550) := checked (by decide +kernel)
private theorem s2333x3_4 : Sum (candidate 2333) 577 192 2711 := checked (by decide +kernel)
private theorem s2333x4_5 : Sum (candidate 2333) 769 93 (-5501) := checked (by decide +kernel)
private theorem s2333x3_5 : Sum (candidate 2333) 577 285 (-2790) := join (a:=577) (n:=192) (m:=93) (z:=2711) (w:=(-5501)) s2333x3_4 s2333x4_5
private theorem s2333x2_5 : Sum (candidate 2333) 385 477 (-3340) := join (a:=385) (n:=192) (m:=285) (z:=(-550)) (w:=(-2790)) s2333x2_3 s2333x3_5
private theorem s2333x0_5 : Sum (candidate 2333) 1 861 (-8202) := join (a:=1) (n:=384) (m:=477) (z:=(-4862)) (w:=(-3340)) s2333x0_2 s2333x2_5
private theorem p2333x0_1 : Sum (page 2333) 0 32 394855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x1_2 : Sum (page 2333) 32 32 (-318208) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x0_2 : Sum (page 2333) 0 64 76647 := join (a:=0) (n:=32) (m:=32) (z:=394855) (w:=(-318208)) p2333x0_1 p2333x1_2
private theorem p2333x2_3 : Sum (page 2333) 64 32 (-406594) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x3_4 : Sum (page 2333) 96 32 288402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x2_4 : Sum (page 2333) 64 64 (-118192) := join (a:=64) (n:=32) (m:=32) (z:=(-406594)) (w:=288402) p2333x2_3 p2333x3_4
private theorem p2333x0_4 : Sum (page 2333) 0 128 (-41545) := join (a:=0) (n:=64) (m:=64) (z:=76647) (w:=(-118192)) p2333x0_2 p2333x2_4
private theorem p2333x4_5 : Sum (page 2333) 128 32 42892 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x5_6 : Sum (page 2333) 160 32 13799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x4_6 : Sum (page 2333) 128 64 56691 := join (a:=128) (n:=32) (m:=32) (z:=42892) (w:=13799) p2333x4_5 p2333x5_6
private theorem p2333x6_7 : Sum (page 2333) 192 32 (-187817) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x7_8 : Sum (page 2333) 224 32 207318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x6_8 : Sum (page 2333) 192 64 19501 := join (a:=192) (n:=32) (m:=32) (z:=(-187817)) (w:=207318) p2333x6_7 p2333x7_8
private theorem p2333x4_8 : Sum (page 2333) 128 128 76192 := join (a:=128) (n:=64) (m:=64) (z:=56691) (w:=19501) p2333x4_6 p2333x6_8
private theorem p2333x0_8 : Sum (page 2333) 0 256 34647 := join (a:=0) (n:=128) (m:=128) (z:=(-41545)) (w:=76192) p2333x0_4 p2333x4_8
private theorem p2333x8_9 : Sum (page 2333) 256 32 168245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x9_10 : Sum (page 2333) 288 32 (-298680) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x8_10 : Sum (page 2333) 256 64 (-130435) := join (a:=256) (n:=32) (m:=32) (z:=168245) (w:=(-298680)) p2333x8_9 p2333x9_10
private theorem p2333x10_11 : Sum (page 2333) 320 32 (-96394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x11_12 : Sum (page 2333) 352 32 179490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x10_12 : Sum (page 2333) 320 64 83096 := join (a:=320) (n:=32) (m:=32) (z:=(-96394)) (w:=179490) p2333x10_11 p2333x11_12
private theorem p2333x8_12 : Sum (page 2333) 256 128 (-47339) := join (a:=256) (n:=64) (m:=64) (z:=(-130435)) (w:=83096) p2333x8_10 p2333x10_12
private theorem p2333x12_13 : Sum (page 2333) 384 32 137227 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x13_14 : Sum (page 2333) 416 32 (-4264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x12_14 : Sum (page 2333) 384 64 132963 := join (a:=384) (n:=32) (m:=32) (z:=137227) (w:=(-4264)) p2333x12_13 p2333x13_14
private theorem p2333x14_15 : Sum (page 2333) 448 32 (-95352) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x15_16 : Sum (page 2333) 480 6 (-36519) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2333x14_16 : Sum (page 2333) 448 38 (-131871) := join (a:=448) (n:=32) (m:=6) (z:=(-95352)) (w:=(-36519)) p2333x14_15 p2333x15_16
private theorem p2333x12_16 : Sum (page 2333) 384 102 1092 := join (a:=384) (n:=64) (m:=38) (z:=132963) (w:=(-131871)) p2333x12_14 p2333x14_16
private theorem p2333x8_16 : Sum (page 2333) 256 230 (-46247) := join (a:=256) (n:=128) (m:=102) (z:=(-47339)) (w:=1092) p2333x8_12 p2333x12_16
private theorem p2333x0_16 : Sum (page 2333) 0 486 (-11600) := join (a:=0) (n:=256) (m:=230) (z:=34647) (w:=(-46247)) p2333x0_8 p2333x8_16
private theorem r2333 : Mixed 2333 2334 := rect_one (certify (K:=861) (blocks:=486) (s:=(-8202)) (t:=(-11600)) (by decide +kernel) s2333x0_5 p2333x0_16 (by decide +kernel))
private theorem g2333 : Mixed 2334 2339 := from_sparse (skip_interval (n:=5) (w:=0x2018800a02) (by decide +kernel))
private theorem s2339x0_1 : Sum (candidate 2339) 1 192 2933 := checked (by decide +kernel)
private theorem s2339x1_2 : Sum (candidate 2339) 193 192 (-7941) := checked (by decide +kernel)
private theorem s2339x0_2 : Sum (candidate 2339) 1 384 (-5008) := join (a:=1) (n:=192) (m:=192) (z:=2933) (w:=(-7941)) s2339x0_1 s2339x1_2
private theorem s2339x2_3 : Sum (candidate 2339) 385 192 (-508) := checked (by decide +kernel)
private theorem s2339x3_4 : Sum (candidate 2339) 577 192 2829 := checked (by decide +kernel)
private theorem s2339x4_5 : Sum (candidate 2339) 769 92 (-5580) := checked (by decide +kernel)
private theorem s2339x3_5 : Sum (candidate 2339) 577 284 (-2751) := join (a:=577) (n:=192) (m:=92) (z:=2829) (w:=(-5580)) s2339x3_4 s2339x4_5
private theorem s2339x2_5 : Sum (candidate 2339) 385 476 (-3259) := join (a:=385) (n:=192) (m:=284) (z:=(-508)) (w:=(-2751)) s2339x2_3 s2339x3_5
private theorem s2339x0_5 : Sum (candidate 2339) 1 860 (-8267) := join (a:=1) (n:=384) (m:=476) (z:=(-5008)) (w:=(-3259)) s2339x0_2 s2339x2_5
private theorem p2339x0_1 : Sum (page 2339) 0 32 393850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x1_2 : Sum (page 2339) 32 32 (-317317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x0_2 : Sum (page 2339) 0 64 76533 := join (a:=0) (n:=32) (m:=32) (z:=393850) (w:=(-317317)) p2339x0_1 p2339x1_2
private theorem p2339x2_3 : Sum (page 2339) 64 32 (-405588) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x3_4 : Sum (page 2339) 96 32 287656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x2_4 : Sum (page 2339) 64 64 (-117932) := join (a:=64) (n:=32) (m:=32) (z:=(-405588)) (w:=287656) p2339x2_3 p2339x3_4
private theorem p2339x0_4 : Sum (page 2339) 0 128 (-41399) := join (a:=0) (n:=64) (m:=64) (z:=76533) (w:=(-117932)) p2339x0_2 p2339x2_4
private theorem p2339x4_5 : Sum (page 2339) 128 32 42741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x5_6 : Sum (page 2339) 160 32 13780 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x4_6 : Sum (page 2339) 128 64 56521 := join (a:=128) (n:=32) (m:=32) (z:=42741) (w:=13780) p2339x4_5 p2339x5_6
private theorem p2339x6_7 : Sum (page 2339) 192 32 (-187316) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x7_8 : Sum (page 2339) 224 32 206772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x6_8 : Sum (page 2339) 192 64 19456 := join (a:=192) (n:=32) (m:=32) (z:=(-187316)) (w:=206772) p2339x6_7 p2339x7_8
private theorem p2339x4_8 : Sum (page 2339) 128 128 75977 := join (a:=128) (n:=64) (m:=64) (z:=56521) (w:=19456) p2339x4_6 p2339x6_8
private theorem p2339x0_8 : Sum (page 2339) 0 256 34578 := join (a:=0) (n:=128) (m:=128) (z:=(-41399)) (w:=75977) p2339x0_4 p2339x4_8
private theorem p2339x8_9 : Sum (page 2339) 256 32 167833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x9_10 : Sum (page 2339) 288 32 (-297914) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x8_10 : Sum (page 2339) 256 64 (-130081) := join (a:=256) (n:=32) (m:=32) (z:=167833) (w:=(-297914)) p2339x8_9 p2339x9_10
private theorem p2339x10_11 : Sum (page 2339) 320 32 (-96082) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x11_12 : Sum (page 2339) 352 32 179052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x10_12 : Sum (page 2339) 320 64 82970 := join (a:=320) (n:=32) (m:=32) (z:=(-96082)) (w:=179052) p2339x10_11 p2339x11_12
private theorem p2339x8_12 : Sum (page 2339) 256 128 (-47111) := join (a:=256) (n:=64) (m:=64) (z:=(-130081)) (w:=82970) p2339x8_10 p2339x10_12
private theorem p2339x12_13 : Sum (page 2339) 384 32 136841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x13_14 : Sum (page 2339) 416 32 (-4233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x12_14 : Sum (page 2339) 384 64 132608 := join (a:=384) (n:=32) (m:=32) (z:=136841) (w:=(-4233)) p2339x12_13 p2339x13_14
private theorem p2339x14_15 : Sum (page 2339) 448 32 (-95179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x15_16 : Sum (page 2339) 480 5 (-34688) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2339x14_16 : Sum (page 2339) 448 37 (-129867) := join (a:=448) (n:=32) (m:=5) (z:=(-95179)) (w:=(-34688)) p2339x14_15 p2339x15_16
private theorem p2339x12_16 : Sum (page 2339) 384 101 2741 := join (a:=384) (n:=64) (m:=37) (z:=132608) (w:=(-129867)) p2339x12_14 p2339x14_16
private theorem p2339x8_16 : Sum (page 2339) 256 229 (-44370) := join (a:=256) (n:=128) (m:=101) (z:=(-47111)) (w:=2741) p2339x8_12 p2339x12_16
private theorem p2339x0_16 : Sum (page 2339) 0 485 (-9792) := join (a:=0) (n:=256) (m:=229) (z:=34578) (w:=(-44370)) p2339x0_8 p2339x8_16
private theorem r2339 : Mixed 2339 2340 := rect_one (certify (K:=860) (blocks:=485) (s:=(-8267)) (t:=(-9792)) (by decide +kernel) s2339x0_5 p2339x0_16 (by decide +kernel))
private theorem g2339 : Mixed 2340 2341 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s2341x0_1 : Sum (candidate 2341) 1 192 3035 := checked (by decide +kernel)
private theorem s2341x1_2 : Sum (candidate 2341) 193 192 (-7931) := checked (by decide +kernel)
private theorem s2341x0_2 : Sum (candidate 2341) 1 384 (-4896) := join (a:=1) (n:=192) (m:=192) (z:=3035) (w:=(-7931)) s2341x0_1 s2341x1_2
private theorem s2341x2_3 : Sum (candidate 2341) 385 192 (-619) := checked (by decide +kernel)
private theorem s2341x3_4 : Sum (candidate 2341) 577 192 3121 := checked (by decide +kernel)
private theorem s2341x4_5 : Sum (candidate 2341) 769 92 (-5564) := checked (by decide +kernel)
private theorem s2341x3_5 : Sum (candidate 2341) 577 284 (-2443) := join (a:=577) (n:=192) (m:=92) (z:=3121) (w:=(-5564)) s2341x3_4 s2341x4_5
private theorem s2341x2_5 : Sum (candidate 2341) 385 476 (-3062) := join (a:=385) (n:=192) (m:=284) (z:=(-619)) (w:=(-2443)) s2341x2_3 s2341x3_5
private theorem s2341x0_5 : Sum (candidate 2341) 1 860 (-7958) := join (a:=1) (n:=384) (m:=476) (z:=(-4896)) (w:=(-3062)) s2341x0_2 s2341x2_5
private theorem p2341x0_1 : Sum (page 2341) 0 32 393522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x1_2 : Sum (page 2341) 32 32 (-317052) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x0_2 : Sum (page 2341) 0 64 76470 := join (a:=0) (n:=32) (m:=32) (z:=393522) (w:=(-317052)) p2341x0_1 p2341x1_2
private theorem p2341x2_3 : Sum (page 2341) 64 32 (-405265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x3_4 : Sum (page 2341) 96 32 287337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x2_4 : Sum (page 2341) 64 64 (-117928) := join (a:=64) (n:=32) (m:=32) (z:=(-405265)) (w:=287337) p2341x2_3 p2341x3_4
private theorem p2341x0_4 : Sum (page 2341) 0 128 (-41458) := join (a:=0) (n:=64) (m:=64) (z:=76470) (w:=(-117928)) p2341x0_2 p2341x2_4
private theorem p2341x4_5 : Sum (page 2341) 128 32 42717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x5_6 : Sum (page 2341) 160 32 13799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x4_6 : Sum (page 2341) 128 64 56516 := join (a:=128) (n:=32) (m:=32) (z:=42717) (w:=13799) p2341x4_5 p2341x5_6
private theorem p2341x6_7 : Sum (page 2341) 192 32 (-187231) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x7_8 : Sum (page 2341) 224 32 206573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x6_8 : Sum (page 2341) 192 64 19342 := join (a:=192) (n:=32) (m:=32) (z:=(-187231)) (w:=206573) p2341x6_7 p2341x7_8
private theorem p2341x4_8 : Sum (page 2341) 128 128 75858 := join (a:=128) (n:=64) (m:=64) (z:=56516) (w:=19342) p2341x4_6 p2341x6_8
private theorem p2341x0_8 : Sum (page 2341) 0 256 34400 := join (a:=0) (n:=128) (m:=128) (z:=(-41458)) (w:=75858) p2341x0_4 p2341x4_8
private theorem p2341x8_9 : Sum (page 2341) 256 32 167622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x9_10 : Sum (page 2341) 288 32 (-297674) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x8_10 : Sum (page 2341) 256 64 (-130052) := join (a:=256) (n:=32) (m:=32) (z:=167622) (w:=(-297674)) p2341x8_9 p2341x9_10
private theorem p2341x10_11 : Sum (page 2341) 320 32 (-96009) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x11_12 : Sum (page 2341) 352 32 178873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x10_12 : Sum (page 2341) 320 64 82864 := join (a:=320) (n:=32) (m:=32) (z:=(-96009)) (w:=178873) p2341x10_11 p2341x11_12
private theorem p2341x8_12 : Sum (page 2341) 256 128 (-47188) := join (a:=256) (n:=64) (m:=64) (z:=(-130052)) (w:=82864) p2341x8_10 p2341x10_12
private theorem p2341x12_13 : Sum (page 2341) 384 32 136772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x13_14 : Sum (page 2341) 416 32 (-4305) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x12_14 : Sum (page 2341) 384 64 132467 := join (a:=384) (n:=32) (m:=32) (z:=136772) (w:=(-4305)) p2341x12_13 p2341x13_14
private theorem p2341x14_15 : Sum (page 2341) 448 32 (-95082) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x15_16 : Sum (page 2341) 480 5 (-34698) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2341x14_16 : Sum (page 2341) 448 37 (-129780) := join (a:=448) (n:=32) (m:=5) (z:=(-95082)) (w:=(-34698)) p2341x14_15 p2341x15_16
private theorem p2341x12_16 : Sum (page 2341) 384 101 2687 := join (a:=384) (n:=64) (m:=37) (z:=132467) (w:=(-129780)) p2341x12_14 p2341x14_16
private theorem p2341x8_16 : Sum (page 2341) 256 229 (-44501) := join (a:=256) (n:=128) (m:=101) (z:=(-47188)) (w:=2687) p2341x8_12 p2341x12_16
private theorem p2341x0_16 : Sum (page 2341) 0 485 (-10101) := join (a:=0) (n:=256) (m:=229) (z:=34400) (w:=(-44501)) p2341x0_8 p2341x8_16
private theorem r2341 : Mixed 2341 2342 := rect_one (certify (K:=860) (blocks:=485) (s:=(-7958)) (t:=(-10101)) (by decide +kernel) s2341x0_5 p2341x0_16 (by decide +kernel))
private theorem g2341 : Mixed 2342 2347 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s2347x0_1 : Sum (candidate 2347) 1 192 2955 := checked (by decide +kernel)
private theorem s2347x1_2 : Sum (candidate 2347) 193 192 (-7332) := checked (by decide +kernel)
private theorem s2347x0_2 : Sum (candidate 2347) 1 384 (-4377) := join (a:=1) (n:=192) (m:=192) (z:=2955) (w:=(-7332)) s2347x0_1 s2347x1_2
private theorem s2347x2_3 : Sum (candidate 2347) 385 192 (-1027) := checked (by decide +kernel)
private theorem s2347x3_4 : Sum (candidate 2347) 577 192 2867 := checked (by decide +kernel)
private theorem s2347x4_5 : Sum (candidate 2347) 769 91 (-5750) := checked (by decide +kernel)
private theorem s2347x3_5 : Sum (candidate 2347) 577 283 (-2883) := join (a:=577) (n:=192) (m:=91) (z:=2867) (w:=(-5750)) s2347x3_4 s2347x4_5
private theorem s2347x2_5 : Sum (candidate 2347) 385 475 (-3910) := join (a:=385) (n:=192) (m:=283) (z:=(-1027)) (w:=(-2883)) s2347x2_3 s2347x3_5
private theorem s2347x0_5 : Sum (candidate 2347) 1 859 (-8287) := join (a:=1) (n:=384) (m:=475) (z:=(-4377)) (w:=(-3910)) s2347x0_2 s2347x2_5
private theorem p2347x0_1 : Sum (page 2347) 0 32 392512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x1_2 : Sum (page 2347) 32 32 (-316362) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x0_2 : Sum (page 2347) 0 64 76150 := join (a:=0) (n:=32) (m:=32) (z:=392512) (w:=(-316362)) p2347x0_1 p2347x1_2
private theorem p2347x2_3 : Sum (page 2347) 64 32 (-404100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x3_4 : Sum (page 2347) 96 32 286607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x2_4 : Sum (page 2347) 64 64 (-117493) := join (a:=64) (n:=32) (m:=32) (z:=(-404100)) (w:=286607) p2347x2_3 p2347x3_4
private theorem p2347x0_4 : Sum (page 2347) 0 128 (-41343) := join (a:=0) (n:=64) (m:=64) (z:=76150) (w:=(-117493)) p2347x0_2 p2347x2_4
private theorem p2347x4_5 : Sum (page 2347) 128 32 42640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x5_6 : Sum (page 2347) 160 32 13715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x4_6 : Sum (page 2347) 128 64 56355 := join (a:=128) (n:=32) (m:=32) (z:=42640) (w:=13715) p2347x4_5 p2347x5_6
private theorem p2347x6_7 : Sum (page 2347) 192 32 (-186690) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x7_8 : Sum (page 2347) 224 32 206053 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x6_8 : Sum (page 2347) 192 64 19363 := join (a:=192) (n:=32) (m:=32) (z:=(-186690)) (w:=206053) p2347x6_7 p2347x7_8
private theorem p2347x4_8 : Sum (page 2347) 128 128 75718 := join (a:=128) (n:=64) (m:=64) (z:=56355) (w:=19363) p2347x4_6 p2347x6_8
private theorem p2347x0_8 : Sum (page 2347) 0 256 34375 := join (a:=0) (n:=128) (m:=128) (z:=(-41343)) (w:=75718) p2347x0_4 p2347x4_8
private theorem p2347x8_9 : Sum (page 2347) 256 32 167113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x9_10 : Sum (page 2347) 288 32 (-296808) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x8_10 : Sum (page 2347) 256 64 (-129695) := join (a:=256) (n:=32) (m:=32) (z:=167113) (w:=(-296808)) p2347x8_9 p2347x9_10
private theorem p2347x10_11 : Sum (page 2347) 320 32 (-95703) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x11_12 : Sum (page 2347) 352 32 178472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x10_12 : Sum (page 2347) 320 64 82769 := join (a:=320) (n:=32) (m:=32) (z:=(-95703)) (w:=178472) p2347x10_11 p2347x11_12
private theorem p2347x8_12 : Sum (page 2347) 256 128 (-46926) := join (a:=256) (n:=64) (m:=64) (z:=(-129695)) (w:=82769) p2347x8_10 p2347x10_12
private theorem p2347x12_13 : Sum (page 2347) 384 32 136353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x13_14 : Sum (page 2347) 416 32 (-4177) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x12_14 : Sum (page 2347) 384 64 132176 := join (a:=384) (n:=32) (m:=32) (z:=136353) (w:=(-4177)) p2347x12_13 p2347x13_14
private theorem p2347x14_15 : Sum (page 2347) 448 32 (-94850) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x15_16 : Sum (page 2347) 480 4 (-73181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2347x14_16 : Sum (page 2347) 448 36 (-168031) := join (a:=448) (n:=32) (m:=4) (z:=(-94850)) (w:=(-73181)) p2347x14_15 p2347x15_16
private theorem p2347x12_16 : Sum (page 2347) 384 100 (-35855) := join (a:=384) (n:=64) (m:=36) (z:=132176) (w:=(-168031)) p2347x12_14 p2347x14_16
private theorem p2347x8_16 : Sum (page 2347) 256 228 (-82781) := join (a:=256) (n:=128) (m:=100) (z:=(-46926)) (w:=(-35855)) p2347x8_12 p2347x12_16
private theorem p2347x0_16 : Sum (page 2347) 0 484 (-48406) := join (a:=0) (n:=256) (m:=228) (z:=34375) (w:=(-82781)) p2347x0_8 p2347x8_16
private theorem r2347 : Mixed 2347 2348 := rect_one (certify (K:=859) (blocks:=484) (s:=(-8287)) (t:=(-48406)) (by decide +kernel) s2347x0_5 p2347x0_16 (by decide +kernel))
private theorem g2347 : Mixed 2348 2351 := from_sparse (skip_interval (n:=3) (w:=0x83a04) (by decide +kernel))
private theorem s2351x0_1 : Sum (candidate 2351) 1 192 2899 := checked (by decide +kernel)
private theorem s2351x1_2 : Sum (candidate 2351) 193 192 (-7519) := checked (by decide +kernel)
private theorem s2351x0_2 : Sum (candidate 2351) 1 384 (-4620) := join (a:=1) (n:=192) (m:=192) (z:=2899) (w:=(-7519)) s2351x0_1 s2351x1_2
private theorem s2351x2_3 : Sum (candidate 2351) 385 192 (-968) := checked (by decide +kernel)
private theorem s2351x3_4 : Sum (candidate 2351) 577 192 2913 := checked (by decide +kernel)
private theorem s2351x4_5 : Sum (candidate 2351) 769 90 (-5723) := checked (by decide +kernel)
private theorem s2351x3_5 : Sum (candidate 2351) 577 282 (-2810) := join (a:=577) (n:=192) (m:=90) (z:=2913) (w:=(-5723)) s2351x3_4 s2351x4_5
private theorem s2351x2_5 : Sum (candidate 2351) 385 474 (-3778) := join (a:=385) (n:=192) (m:=282) (z:=(-968)) (w:=(-2810)) s2351x2_3 s2351x3_5
private theorem s2351x0_5 : Sum (candidate 2351) 1 858 (-8398) := join (a:=1) (n:=384) (m:=474) (z:=(-4620)) (w:=(-3778)) s2351x0_2 s2351x2_5
private theorem p2351x0_1 : Sum (page 2351) 0 32 391884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x1_2 : Sum (page 2351) 32 32 (-315781) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x0_2 : Sum (page 2351) 0 64 76103 := join (a:=0) (n:=32) (m:=32) (z:=391884) (w:=(-315781)) p2351x0_1 p2351x1_2
private theorem p2351x2_3 : Sum (page 2351) 64 32 (-403546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x3_4 : Sum (page 2351) 96 32 286160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x2_4 : Sum (page 2351) 64 64 (-117386) := join (a:=64) (n:=32) (m:=32) (z:=(-403546)) (w:=286160) p2351x2_3 p2351x3_4
private theorem p2351x0_4 : Sum (page 2351) 0 128 (-41283) := join (a:=0) (n:=64) (m:=64) (z:=76103) (w:=(-117386)) p2351x0_2 p2351x2_4
private theorem p2351x4_5 : Sum (page 2351) 128 32 42515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x5_6 : Sum (page 2351) 160 32 13805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x4_6 : Sum (page 2351) 128 64 56320 := join (a:=128) (n:=32) (m:=32) (z:=42515) (w:=13805) p2351x4_5 p2351x5_6
private theorem p2351x6_7 : Sum (page 2351) 192 32 (-186329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x7_8 : Sum (page 2351) 224 32 205680 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x6_8 : Sum (page 2351) 192 64 19351 := join (a:=192) (n:=32) (m:=32) (z:=(-186329)) (w:=205680) p2351x6_7 p2351x7_8
private theorem p2351x4_8 : Sum (page 2351) 128 128 75671 := join (a:=128) (n:=64) (m:=64) (z:=56320) (w:=19351) p2351x4_6 p2351x6_8
private theorem p2351x0_8 : Sum (page 2351) 0 256 34388 := join (a:=0) (n:=128) (m:=128) (z:=(-41283)) (w:=75671) p2351x0_4 p2351x4_8
private theorem p2351x8_9 : Sum (page 2351) 256 32 166953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x9_10 : Sum (page 2351) 288 32 (-296336) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x8_10 : Sum (page 2351) 256 64 (-129383) := join (a:=256) (n:=32) (m:=32) (z:=166953) (w:=(-296336)) p2351x8_9 p2351x9_10
private theorem p2351x10_11 : Sum (page 2351) 320 32 (-95561) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x11_12 : Sum (page 2351) 352 32 178167 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x10_12 : Sum (page 2351) 320 64 82606 := join (a:=320) (n:=32) (m:=32) (z:=(-95561)) (w:=178167) p2351x10_11 p2351x11_12
private theorem p2351x8_12 : Sum (page 2351) 256 128 (-46777) := join (a:=256) (n:=64) (m:=64) (z:=(-129383)) (w:=82606) p2351x8_10 p2351x10_12
private theorem p2351x12_13 : Sum (page 2351) 384 32 136185 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x13_14 : Sum (page 2351) 416 32 (-4265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x12_14 : Sum (page 2351) 384 64 131920 := join (a:=384) (n:=32) (m:=32) (z:=136185) (w:=(-4265)) p2351x12_13 p2351x13_14
private theorem p2351x14_15 : Sum (page 2351) 448 32 (-94686) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x15_16 : Sum (page 2351) 480 4 (-73074) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2351x14_16 : Sum (page 2351) 448 36 (-167760) := join (a:=448) (n:=32) (m:=4) (z:=(-94686)) (w:=(-73074)) p2351x14_15 p2351x15_16
private theorem p2351x12_16 : Sum (page 2351) 384 100 (-35840) := join (a:=384) (n:=64) (m:=36) (z:=131920) (w:=(-167760)) p2351x12_14 p2351x14_16
private theorem p2351x8_16 : Sum (page 2351) 256 228 (-82617) := join (a:=256) (n:=128) (m:=100) (z:=(-46777)) (w:=(-35840)) p2351x8_12 p2351x12_16
private theorem p2351x0_16 : Sum (page 2351) 0 484 (-48229) := join (a:=0) (n:=256) (m:=228) (z:=34388) (w:=(-82617)) p2351x0_8 p2351x8_16
private theorem r2351 : Mixed 2351 2352 := rect_one (certify (K:=858) (blocks:=484) (s:=(-8398)) (t:=(-48229)) (by decide +kernel) s2351x0_5 p2351x0_16 (by decide +kernel))
private theorem g2351 : Mixed 2352 2357 := from_sparse (skip_interval (n:=5) (w:=0x4018081a10) (by decide +kernel))
private theorem s2357x0_1 : Sum (candidate 2357) 1 192 2671 := checked (by decide +kernel)
private theorem s2357x1_2 : Sum (candidate 2357) 193 192 (-6992) := checked (by decide +kernel)
private theorem s2357x0_2 : Sum (candidate 2357) 1 384 (-4321) := join (a:=1) (n:=192) (m:=192) (z:=2671) (w:=(-6992)) s2357x0_1 s2357x1_2
private theorem s2357x2_3 : Sum (candidate 2357) 385 192 (-1025) := checked (by decide +kernel)
private theorem s2357x3_4 : Sum (candidate 2357) 577 192 2861 := checked (by decide +kernel)
private theorem s2357x4_5 : Sum (candidate 2357) 769 89 (-5771) := checked (by decide +kernel)
private theorem s2357x3_5 : Sum (candidate 2357) 577 281 (-2910) := join (a:=577) (n:=192) (m:=89) (z:=2861) (w:=(-5771)) s2357x3_4 s2357x4_5
private theorem s2357x2_5 : Sum (candidate 2357) 385 473 (-3935) := join (a:=385) (n:=192) (m:=281) (z:=(-1025)) (w:=(-2910)) s2357x2_3 s2357x3_5
private theorem s2357x0_5 : Sum (candidate 2357) 1 857 (-8256) := join (a:=1) (n:=384) (m:=473) (z:=(-4321)) (w:=(-3935)) s2357x0_2 s2357x2_5
private theorem p2357x0_1 : Sum (page 2357) 0 32 390814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x1_2 : Sum (page 2357) 32 32 (-315068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x0_2 : Sum (page 2357) 0 64 75746 := join (a:=0) (n:=32) (m:=32) (z:=390814) (w:=(-315068)) p2357x0_1 p2357x1_2
private theorem p2357x2_3 : Sum (page 2357) 64 32 (-402360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x3_4 : Sum (page 2357) 96 32 285442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x2_4 : Sum (page 2357) 64 64 (-116918) := join (a:=64) (n:=32) (m:=32) (z:=(-402360)) (w:=285442) p2357x2_3 p2357x3_4
private theorem p2357x0_4 : Sum (page 2357) 0 128 (-41172) := join (a:=0) (n:=64) (m:=64) (z:=75746) (w:=(-116918)) p2357x0_2 p2357x2_4
private theorem p2357x4_5 : Sum (page 2357) 128 32 42418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x5_6 : Sum (page 2357) 160 32 13761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x4_6 : Sum (page 2357) 128 64 56179 := join (a:=128) (n:=32) (m:=32) (z:=42418) (w:=13761) p2357x4_5 p2357x5_6
private theorem p2357x6_7 : Sum (page 2357) 192 32 (-185939) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x7_8 : Sum (page 2357) 224 32 205189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x6_8 : Sum (page 2357) 192 64 19250 := join (a:=192) (n:=32) (m:=32) (z:=(-185939)) (w:=205189) p2357x6_7 p2357x7_8
private theorem p2357x4_8 : Sum (page 2357) 128 128 75429 := join (a:=128) (n:=64) (m:=64) (z:=56179) (w:=19250) p2357x4_6 p2357x6_8
private theorem p2357x0_8 : Sum (page 2357) 0 256 34257 := join (a:=0) (n:=128) (m:=128) (z:=(-41172)) (w:=75429) p2357x0_4 p2357x4_8
private theorem p2357x8_9 : Sum (page 2357) 256 32 166540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x9_10 : Sum (page 2357) 288 32 (-295660) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x8_10 : Sum (page 2357) 256 64 (-129120) := join (a:=256) (n:=32) (m:=32) (z:=166540) (w:=(-295660)) p2357x8_9 p2357x9_10
private theorem p2357x10_11 : Sum (page 2357) 320 32 (-95344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x11_12 : Sum (page 2357) 352 32 177678 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x10_12 : Sum (page 2357) 320 64 82334 := join (a:=320) (n:=32) (m:=32) (z:=(-95344)) (w:=177678) p2357x10_11 p2357x11_12
private theorem p2357x8_12 : Sum (page 2357) 256 128 (-46786) := join (a:=256) (n:=64) (m:=64) (z:=(-129120)) (w:=82334) p2357x8_10 p2357x10_12
private theorem p2357x12_13 : Sum (page 2357) 384 32 135803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x13_14 : Sum (page 2357) 416 32 (-4152) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x12_14 : Sum (page 2357) 384 64 131651 := join (a:=384) (n:=32) (m:=32) (z:=135803) (w:=(-4152)) p2357x12_13 p2357x13_14
private theorem p2357x14_15 : Sum (page 2357) 448 32 (-94491) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x15_16 : Sum (page 2357) 480 3 (-23230) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p2357x14_16 : Sum (page 2357) 448 35 (-117721) := join (a:=448) (n:=32) (m:=3) (z:=(-94491)) (w:=(-23230)) p2357x14_15 p2357x15_16
private theorem p2357x12_16 : Sum (page 2357) 384 99 13930 := join (a:=384) (n:=64) (m:=35) (z:=131651) (w:=(-117721)) p2357x12_14 p2357x14_16
private theorem p2357x8_16 : Sum (page 2357) 256 227 (-32856) := join (a:=256) (n:=128) (m:=99) (z:=(-46786)) (w:=13930) p2357x8_12 p2357x12_16
private theorem p2357x0_16 : Sum (page 2357) 0 483 1401 := join (a:=0) (n:=256) (m:=227) (z:=34257) (w:=(-32856)) p2357x0_8 p2357x8_16
private theorem r2357 : Mixed 2357 2358 := rect_one (certify (K:=857) (blocks:=483) (s:=(-8256)) (t:=1401) (by decide +kernel) s2357x0_5 p2357x0_16 (by decide +kernel))
private theorem g2357 : Mixed 2358 2371 := from_sparse (skip_interval (n:=13) (w:=0x20b8941202028102202018200e02) (by decide +kernel))
private theorem h0_1 : Mixed 2027 2028 := r2027
private theorem h1_2 : Mixed 2028 2029 := g2027
private theorem h2_3 : Mixed 2029 2030 := r2029
private theorem h1_3 : Mixed 2028 2030 := mixed_join (b:=2029) h1_2 h2_3
private theorem h0_3 : Mixed 2027 2030 := mixed_join (b:=2028) h0_1 h1_3
private theorem h3_4 : Mixed 2030 2039 := g2029
private theorem h4_5 : Mixed 2039 2040 := r2039
private theorem h5_6 : Mixed 2040 2048 := g2039
private theorem h4_6 : Mixed 2039 2048 := mixed_join (b:=2040) h4_5 h5_6
private theorem h3_6 : Mixed 2030 2048 := mixed_join (b:=2039) h3_4 h4_6
private theorem h0_6 : Mixed 2027 2048 := mixed_join (b:=2030) h0_3 h3_6
private theorem h6_7 : Mixed 2048 2049 := r2048
private theorem h7_8 : Mixed 2049 2053 := g2048
private theorem h8_9 : Mixed 2053 2054 := r2053
private theorem h7_9 : Mixed 2049 2054 := mixed_join (b:=2053) h7_8 h8_9
private theorem h6_9 : Mixed 2048 2054 := mixed_join (b:=2049) h6_7 h7_9
private theorem h9_10 : Mixed 2054 2063 := g2053
private theorem h10_11 : Mixed 2063 2064 := r2063
private theorem h11_12 : Mixed 2064 2069 := g2063
private theorem h10_12 : Mixed 2063 2069 := mixed_join (b:=2064) h10_11 h11_12
private theorem h9_12 : Mixed 2054 2069 := mixed_join (b:=2063) h9_10 h10_12
private theorem h6_12 : Mixed 2048 2069 := mixed_join (b:=2054) h6_9 h9_12
private theorem h0_12 : Mixed 2027 2069 := mixed_join (b:=2048) h0_6 h6_12
private theorem h12_13 : Mixed 2069 2070 := r2069
private theorem h13_14 : Mixed 2070 2081 := g2069
private theorem h14_15 : Mixed 2081 2082 := r2081
private theorem h13_15 : Mixed 2070 2082 := mixed_join (b:=2081) h13_14 h14_15
private theorem h12_15 : Mixed 2069 2082 := mixed_join (b:=2070) h12_13 h13_15
private theorem h15_16 : Mixed 2082 2083 := g2081
private theorem h16_17 : Mixed 2083 2084 := r2083
private theorem h17_18 : Mixed 2084 2087 := g2083
private theorem h16_18 : Mixed 2083 2087 := mixed_join (b:=2084) h16_17 h17_18
private theorem h15_18 : Mixed 2082 2087 := mixed_join (b:=2083) h15_16 h16_18
private theorem h12_18 : Mixed 2069 2087 := mixed_join (b:=2082) h12_15 h15_18
private theorem h18_19 : Mixed 2087 2088 := r2087
private theorem h19_20 : Mixed 2088 2089 := g2087
private theorem h20_21 : Mixed 2089 2090 := r2089
private theorem h19_21 : Mixed 2088 2090 := mixed_join (b:=2089) h19_20 h20_21
private theorem h18_21 : Mixed 2087 2090 := mixed_join (b:=2088) h18_19 h19_21
private theorem h21_22 : Mixed 2090 2099 := g2089
private theorem h22_23 : Mixed 2099 2100 := r2099
private theorem h23_24 : Mixed 2100 2111 := g2099
private theorem h22_24 : Mixed 2099 2111 := mixed_join (b:=2100) h22_23 h23_24
private theorem h21_24 : Mixed 2090 2111 := mixed_join (b:=2099) h21_22 h22_24
private theorem h18_24 : Mixed 2087 2111 := mixed_join (b:=2090) h18_21 h21_24
private theorem h12_24 : Mixed 2069 2111 := mixed_join (b:=2087) h12_18 h18_24
private theorem h0_24 : Mixed 2027 2111 := mixed_join (b:=2069) h0_12 h12_24
private theorem h24_25 : Mixed 2111 2112 := r2111
private theorem h25_26 : Mixed 2112 2113 := g2111
private theorem h26_27 : Mixed 2113 2114 := r2113
private theorem h25_27 : Mixed 2112 2114 := mixed_join (b:=2113) h25_26 h26_27
private theorem h24_27 : Mixed 2111 2114 := mixed_join (b:=2112) h24_25 h25_27
private theorem h27_28 : Mixed 2114 2129 := g2113
private theorem h28_29 : Mixed 2129 2130 := r2129
private theorem h29_30 : Mixed 2130 2131 := g2129
private theorem h28_30 : Mixed 2129 2131 := mixed_join (b:=2130) h28_29 h29_30
private theorem h27_30 : Mixed 2114 2131 := mixed_join (b:=2129) h27_28 h28_30
private theorem h24_30 : Mixed 2111 2131 := mixed_join (b:=2114) h24_27 h27_30
private theorem h30_31 : Mixed 2131 2132 := r2131
private theorem h31_32 : Mixed 2132 2137 := g2131
private theorem h32_33 : Mixed 2137 2138 := r2137
private theorem h31_33 : Mixed 2132 2138 := mixed_join (b:=2137) h31_32 h32_33
private theorem h30_33 : Mixed 2131 2138 := mixed_join (b:=2132) h30_31 h31_33
private theorem h33_34 : Mixed 2138 2141 := g2137
private theorem h34_35 : Mixed 2141 2142 := r2141
private theorem h35_36 : Mixed 2142 2143 := g2141
private theorem h34_36 : Mixed 2141 2143 := mixed_join (b:=2142) h34_35 h35_36
private theorem h33_36 : Mixed 2138 2143 := mixed_join (b:=2141) h33_34 h34_36
private theorem h30_36 : Mixed 2131 2143 := mixed_join (b:=2138) h30_33 h33_36
private theorem h24_36 : Mixed 2111 2143 := mixed_join (b:=2131) h24_30 h30_36
private theorem h36_37 : Mixed 2143 2144 := r2143
private theorem h37_38 : Mixed 2144 2153 := g2143
private theorem h38_39 : Mixed 2153 2154 := r2153
private theorem h37_39 : Mixed 2144 2154 := mixed_join (b:=2153) h37_38 h38_39
private theorem h36_39 : Mixed 2143 2154 := mixed_join (b:=2144) h36_37 h37_39
private theorem h39_40 : Mixed 2154 2161 := g2153
private theorem h40_41 : Mixed 2161 2162 := r2161
private theorem h41_42 : Mixed 2162 2179 := g2161
private theorem h40_42 : Mixed 2161 2179 := mixed_join (b:=2162) h40_41 h41_42
private theorem h39_42 : Mixed 2154 2179 := mixed_join (b:=2161) h39_40 h40_42
private theorem h36_42 : Mixed 2143 2179 := mixed_join (b:=2154) h36_39 h39_42
private theorem h42_43 : Mixed 2179 2180 := r2179
private theorem h43_44 : Mixed 2180 2187 := g2179
private theorem h44_45 : Mixed 2187 2188 := r2187
private theorem h43_45 : Mixed 2180 2188 := mixed_join (b:=2187) h43_44 h44_45
private theorem h42_45 : Mixed 2179 2188 := mixed_join (b:=2180) h42_43 h43_45
private theorem h45_46 : Mixed 2188 2197 := g2187
private theorem h46_47 : Mixed 2197 2198 := r2197
private theorem h47_48 : Mixed 2198 2203 := g2197
private theorem h46_48 : Mixed 2197 2203 := mixed_join (b:=2198) h46_47 h47_48
private theorem h45_48 : Mixed 2188 2203 := mixed_join (b:=2197) h45_46 h46_48
private theorem h42_48 : Mixed 2179 2203 := mixed_join (b:=2188) h42_45 h45_48
private theorem h36_48 : Mixed 2143 2203 := mixed_join (b:=2179) h36_42 h42_48
private theorem h24_48 : Mixed 2111 2203 := mixed_join (b:=2143) h24_36 h36_48
private theorem h0_48 : Mixed 2027 2203 := mixed_join (b:=2111) h0_24 h24_48
private theorem h48_49 : Mixed 2203 2204 := r2203
private theorem h49_50 : Mixed 2204 2207 := g2203
private theorem h50_51 : Mixed 2207 2208 := r2207
private theorem h49_51 : Mixed 2204 2208 := mixed_join (b:=2207) h49_50 h50_51
private theorem h48_51 : Mixed 2203 2208 := mixed_join (b:=2204) h48_49 h49_51
private theorem h51_52 : Mixed 2208 2209 := g2207
private theorem h52_53 : Mixed 2209 2210 := r2209
private theorem h53_54 : Mixed 2210 2213 := g2209
private theorem h52_54 : Mixed 2209 2213 := mixed_join (b:=2210) h52_53 h53_54
private theorem h51_54 : Mixed 2208 2213 := mixed_join (b:=2209) h51_52 h52_54
private theorem h48_54 : Mixed 2203 2213 := mixed_join (b:=2208) h48_51 h51_54
private theorem h54_55 : Mixed 2213 2214 := r2213
private theorem h55_56 : Mixed 2214 2221 := g2213
private theorem h56_57 : Mixed 2221 2222 := r2221
private theorem h55_57 : Mixed 2214 2222 := mixed_join (b:=2221) h55_56 h56_57
private theorem h54_57 : Mixed 2213 2222 := mixed_join (b:=2214) h54_55 h55_57
private theorem h57_58 : Mixed 2222 2237 := g2221
private theorem h58_59 : Mixed 2237 2238 := r2237
private theorem h59_60 : Mixed 2238 2239 := g2237
private theorem h58_60 : Mixed 2237 2239 := mixed_join (b:=2238) h58_59 h59_60
private theorem h57_60 : Mixed 2222 2239 := mixed_join (b:=2237) h57_58 h58_60
private theorem h54_60 : Mixed 2213 2239 := mixed_join (b:=2222) h54_57 h57_60
private theorem h48_60 : Mixed 2203 2239 := mixed_join (b:=2213) h48_54 h54_60
private theorem h60_61 : Mixed 2239 2240 := r2239
private theorem h61_62 : Mixed 2240 2243 := g2239
private theorem h62_63 : Mixed 2243 2244 := r2243
private theorem h61_63 : Mixed 2240 2244 := mixed_join (b:=2243) h61_62 h62_63
private theorem h60_63 : Mixed 2239 2244 := mixed_join (b:=2240) h60_61 h61_63
private theorem h63_64 : Mixed 2244 2251 := g2243
private theorem h64_65 : Mixed 2251 2252 := r2251
private theorem h65_66 : Mixed 2252 2267 := g2251
private theorem h64_66 : Mixed 2251 2267 := mixed_join (b:=2252) h64_65 h65_66
private theorem h63_66 : Mixed 2244 2267 := mixed_join (b:=2251) h63_64 h64_66
private theorem h60_66 : Mixed 2239 2267 := mixed_join (b:=2244) h60_63 h63_66
private theorem h66_67 : Mixed 2267 2268 := r2267
private theorem h67_68 : Mixed 2268 2269 := g2267
private theorem h68_69 : Mixed 2269 2270 := r2269
private theorem h67_69 : Mixed 2268 2270 := mixed_join (b:=2269) h67_68 h68_69
private theorem h66_69 : Mixed 2267 2270 := mixed_join (b:=2268) h66_67 h67_69
private theorem h69_70 : Mixed 2270 2273 := g2269
private theorem h70_71 : Mixed 2273 2274 := r2273
private theorem h71_72 : Mixed 2274 2281 := g2273
private theorem h70_72 : Mixed 2273 2281 := mixed_join (b:=2274) h70_71 h71_72
private theorem h69_72 : Mixed 2270 2281 := mixed_join (b:=2273) h69_70 h70_72
private theorem h66_72 : Mixed 2267 2281 := mixed_join (b:=2270) h66_69 h69_72
private theorem h60_72 : Mixed 2239 2281 := mixed_join (b:=2267) h60_66 h66_72
private theorem h48_72 : Mixed 2203 2281 := mixed_join (b:=2239) h48_60 h60_72
private theorem h72_73 : Mixed 2281 2282 := r2281
private theorem h73_74 : Mixed 2282 2287 := g2281
private theorem h74_75 : Mixed 2287 2288 := r2287
private theorem h73_75 : Mixed 2282 2288 := mixed_join (b:=2287) h73_74 h74_75
private theorem h72_75 : Mixed 2281 2288 := mixed_join (b:=2282) h72_73 h73_75
private theorem h75_76 : Mixed 2288 2293 := g2287
private theorem h76_77 : Mixed 2293 2294 := r2293
private theorem h77_78 : Mixed 2294 2297 := g2293
private theorem h76_78 : Mixed 2293 2297 := mixed_join (b:=2294) h76_77 h77_78
private theorem h75_78 : Mixed 2288 2297 := mixed_join (b:=2293) h75_76 h76_78
private theorem h72_78 : Mixed 2281 2297 := mixed_join (b:=2288) h72_75 h75_78
private theorem h78_79 : Mixed 2297 2298 := r2297
private theorem h79_80 : Mixed 2298 2309 := g2297
private theorem h80_81 : Mixed 2309 2310 := r2309
private theorem h79_81 : Mixed 2298 2310 := mixed_join (b:=2309) h79_80 h80_81
private theorem h78_81 : Mixed 2297 2310 := mixed_join (b:=2298) h78_79 h79_81
private theorem h81_82 : Mixed 2310 2311 := g2309
private theorem h82_83 : Mixed 2311 2312 := r2311
private theorem h83_84 : Mixed 2312 2333 := g2311
private theorem h82_84 : Mixed 2311 2333 := mixed_join (b:=2312) h82_83 h83_84
private theorem h81_84 : Mixed 2310 2333 := mixed_join (b:=2311) h81_82 h82_84
private theorem h78_84 : Mixed 2297 2333 := mixed_join (b:=2310) h78_81 h81_84
private theorem h72_84 : Mixed 2281 2333 := mixed_join (b:=2297) h72_78 h78_84
private theorem h84_85 : Mixed 2333 2334 := r2333
private theorem h85_86 : Mixed 2334 2339 := g2333
private theorem h86_87 : Mixed 2339 2340 := r2339
private theorem h85_87 : Mixed 2334 2340 := mixed_join (b:=2339) h85_86 h86_87
private theorem h84_87 : Mixed 2333 2340 := mixed_join (b:=2334) h84_85 h85_87
private theorem h87_88 : Mixed 2340 2341 := g2339
private theorem h88_89 : Mixed 2341 2342 := r2341
private theorem h89_90 : Mixed 2342 2347 := g2341
private theorem h88_90 : Mixed 2341 2347 := mixed_join (b:=2342) h88_89 h89_90
private theorem h87_90 : Mixed 2340 2347 := mixed_join (b:=2341) h87_88 h88_90
private theorem h84_90 : Mixed 2333 2347 := mixed_join (b:=2340) h84_87 h87_90
private theorem h90_91 : Mixed 2347 2348 := r2347
private theorem h91_92 : Mixed 2348 2351 := g2347
private theorem h92_93 : Mixed 2351 2352 := r2351
private theorem h91_93 : Mixed 2348 2352 := mixed_join (b:=2351) h91_92 h92_93
private theorem h90_93 : Mixed 2347 2352 := mixed_join (b:=2348) h90_91 h91_93
private theorem h93_94 : Mixed 2352 2357 := g2351
private theorem h94_95 : Mixed 2357 2358 := r2357
private theorem h95_96 : Mixed 2358 2371 := g2357
private theorem h94_96 : Mixed 2357 2371 := mixed_join (b:=2358) h94_95 h95_96
private theorem h93_96 : Mixed 2352 2371 := mixed_join (b:=2357) h93_94 h94_96
private theorem h90_96 : Mixed 2347 2371 := mixed_join (b:=2352) h90_93 h93_96
private theorem h84_96 : Mixed 2333 2371 := mixed_join (b:=2347) h84_90 h90_96
private theorem h72_96 : Mixed 2281 2371 := mixed_join (b:=2333) h72_84 h84_96
private theorem h48_96 : Mixed 2203 2371 := mixed_join (b:=2281) h48_72 h72_96
private theorem h0_96 : Mixed 2027 2371 := mixed_join (b:=2203) h0_48 h48_96
public theorem rows : Mixed 2027 2371 := h0_96
end ButheNumeric.Rect.RectGroup007
