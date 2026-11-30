module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup003
private theorem s677x0_1 : Sum (candidate 677) 1 192 (-615) := checked (by decide +kernel)
private theorem s677x1_2 : Sum (candidate 677) 193 192 6624 := checked (by decide +kernel)
private theorem s677x0_2 : Sum (candidate 677) 1 384 6009 := join (a:=1) (n:=192) (m:=192) (z:=(-615)) (w:=6624) s677x0_1 s677x1_2
private theorem s677x2_3 : Sum (candidate 677) 385 192 (-7380) := checked (by decide +kernel)
private theorem s677x3_4 : Sum (candidate 677) 577 192 (-20465) := checked (by decide +kernel)
private theorem s677x2_4 : Sum (candidate 677) 385 384 (-27845) := join (a:=385) (n:=192) (m:=192) (z:=(-7380)) (w:=(-20465)) s677x2_3 s677x3_4
private theorem s677x0_4 : Sum (candidate 677) 1 768 (-21836) := join (a:=1) (n:=384) (m:=384) (z:=6009) (w:=(-27845)) s677x0_2 s677x2_4
private theorem s677x4_5 : Sum (candidate 677) 769 192 34239 := checked (by decide +kernel)
private theorem s677x5_6 : Sum (candidate 677) 961 192 (-21522) := checked (by decide +kernel)
private theorem s677x4_6 : Sum (candidate 677) 769 384 12717 := join (a:=769) (n:=192) (m:=192) (z:=34239) (w:=(-21522)) s677x4_5 s677x5_6
private theorem s677x6_7 : Sum (candidate 677) 1153 192 (-5105) := checked (by decide +kernel)
private theorem s677x7_8 : Sum (candidate 677) 1345 192 37819 := checked (by decide +kernel)
private theorem s677x8_9 : Sum (candidate 677) 1537 64 (-12585) := checked (by decide +kernel)
private theorem s677x7_9 : Sum (candidate 677) 1345 256 25234 := join (a:=1345) (n:=192) (m:=64) (z:=37819) (w:=(-12585)) s677x7_8 s677x8_9
private theorem s677x6_9 : Sum (candidate 677) 1153 448 20129 := join (a:=1153) (n:=192) (m:=256) (z:=(-5105)) (w:=25234) s677x6_7 s677x7_9
private theorem s677x4_9 : Sum (candidate 677) 769 832 32846 := join (a:=769) (n:=384) (m:=448) (z:=12717) (w:=20129) s677x4_6 s677x6_9
private theorem s677x0_9 : Sum (candidate 677) 1 1600 11010 := join (a:=1) (n:=768) (m:=832) (z:=(-21836)) (w:=32846) s677x0_4 s677x4_9
private theorem p677x0_1 : Sum (page 677) 0 32 1360718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x1_2 : Sum (page 677) 32 32 (-1096512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x2_3 : Sum (page 677) 64 32 (-1401059) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x1_3 : Sum (page 677) 32 64 (-2497571) := join (a:=32) (n:=32) (m:=32) (z:=(-1096512)) (w:=(-1401059)) p677x1_2 p677x2_3
private theorem p677x0_3 : Sum (page 677) 0 96 (-1136853) := join (a:=0) (n:=32) (m:=64) (z:=1360718) (w:=(-2497571)) p677x0_1 p677x1_3
private theorem p677x3_4 : Sum (page 677) 96 32 993767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x4_5 : Sum (page 677) 128 32 147667 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x3_5 : Sum (page 677) 96 64 1141434 := join (a:=96) (n:=32) (m:=32) (z:=993767) (w:=147667) p677x3_4 p677x4_5
private theorem p677x5_6 : Sum (page 677) 160 32 47881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x6_7 : Sum (page 677) 192 32 (-647239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x5_7 : Sum (page 677) 160 64 (-599358) := join (a:=160) (n:=32) (m:=32) (z:=47881) (w:=(-647239)) p677x5_6 p677x6_7
private theorem p677x3_7 : Sum (page 677) 96 128 542076 := join (a:=96) (n:=64) (m:=64) (z:=1141434) (w:=(-599358)) p677x3_5 p677x5_7
private theorem p677x0_7 : Sum (page 677) 0 224 (-594777) := join (a:=0) (n:=96) (m:=128) (z:=(-1136853)) (w:=542076) p677x0_3 p677x3_7
private theorem p677x7_8 : Sum (page 677) 224 32 714569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x8_9 : Sum (page 677) 256 32 579747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x9_10 : Sum (page 677) 288 32 (-1029404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x8_10 : Sum (page 677) 256 64 (-449657) := join (a:=256) (n:=32) (m:=32) (z:=579747) (w:=(-1029404)) p677x8_9 p677x9_10
private theorem p677x7_10 : Sum (page 677) 224 96 264912 := join (a:=224) (n:=32) (m:=64) (z:=714569) (w:=(-449657)) p677x7_8 p677x8_10
private theorem p677x10_11 : Sum (page 677) 320 32 (-332045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x11_12 : Sum (page 677) 352 32 618723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x10_12 : Sum (page 677) 320 64 286678 := join (a:=320) (n:=32) (m:=32) (z:=(-332045)) (w:=618723) p677x10_11 p677x11_12
private theorem p677x12_13 : Sum (page 677) 384 32 473016 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x13_14 : Sum (page 677) 416 32 (-14700) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x12_14 : Sum (page 677) 384 64 458316 := join (a:=384) (n:=32) (m:=32) (z:=473016) (w:=(-14700)) p677x12_13 p677x13_14
private theorem p677x10_14 : Sum (page 677) 320 128 744994 := join (a:=320) (n:=64) (m:=64) (z:=286678) (w:=458316) p677x10_12 p677x12_14
private theorem p677x7_14 : Sum (page 677) 224 224 1009906 := join (a:=224) (n:=96) (m:=128) (z:=264912) (w:=744994) p677x7_10 p677x10_14
private theorem p677x0_14 : Sum (page 677) 0 448 415129 := join (a:=0) (n:=224) (m:=224) (z:=(-594777)) (w:=1009906) p677x0_7 p677x7_14
private theorem p677x14_15 : Sum (page 677) 448 32 (-328827) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x15_16 : Sum (page 677) 480 32 (-418974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x16_17 : Sum (page 677) 512 32 358171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x15_17 : Sum (page 677) 480 64 (-60803) := join (a:=480) (n:=32) (m:=32) (z:=(-418974)) (w:=358171) p677x15_16 p677x16_17
private theorem p677x14_17 : Sum (page 677) 448 96 (-389630) := join (a:=448) (n:=32) (m:=64) (z:=(-328827)) (w:=(-60803)) p677x14_15 p677x15_17
private theorem p677x17_18 : Sum (page 677) 544 32 (-429497) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x18_19 : Sum (page 677) 576 32 (-8489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x17_19 : Sum (page 677) 544 64 (-437986) := join (a:=544) (n:=32) (m:=32) (z:=(-429497)) (w:=(-8489)) p677x17_18 p677x18_19
private theorem p677x19_20 : Sum (page 677) 608 32 717705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x20_21 : Sum (page 677) 640 32 62604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x19_21 : Sum (page 677) 608 64 780309 := join (a:=608) (n:=32) (m:=32) (z:=717705) (w:=62604) p677x19_20 p677x20_21
private theorem p677x17_21 : Sum (page 677) 544 128 342323 := join (a:=544) (n:=64) (m:=64) (z:=(-437986)) (w:=780309) p677x17_19 p677x19_21
private theorem p677x14_21 : Sum (page 677) 448 224 (-47307) := join (a:=448) (n:=96) (m:=128) (z:=(-389630)) (w:=342323) p677x14_17 p677x17_21
private theorem p677x21_22 : Sum (page 677) 672 32 (-89546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x22_23 : Sum (page 677) 704 32 (-48284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x21_23 : Sum (page 677) 672 64 (-137830) := join (a:=672) (n:=32) (m:=32) (z:=(-89546)) (w:=(-48284)) p677x21_22 p677x22_23
private theorem p677x23_24 : Sum (page 677) 736 32 (-147358) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x24_25 : Sum (page 677) 768 32 (-209141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x23_25 : Sum (page 677) 736 64 (-356499) := join (a:=736) (n:=32) (m:=32) (z:=(-147358)) (w:=(-209141)) p677x23_24 p677x24_25
private theorem p677x21_25 : Sum (page 677) 672 128 (-494329) := join (a:=672) (n:=64) (m:=64) (z:=(-137830)) (w:=(-356499)) p677x21_23 p677x23_25
private theorem p677x25_26 : Sum (page 677) 800 32 (-150177) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x26_27 : Sum (page 677) 832 32 82517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x25_27 : Sum (page 677) 800 64 (-67660) := join (a:=800) (n:=32) (m:=32) (z:=(-150177)) (w:=82517) p677x25_26 p677x26_27
private theorem p677x27_28 : Sum (page 677) 864 32 (-125382) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x28_29 : Sum (page 677) 896 5 (-112260) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p677x27_29 : Sum (page 677) 864 37 (-237642) := join (a:=864) (n:=32) (m:=5) (z:=(-125382)) (w:=(-112260)) p677x27_28 p677x28_29
private theorem p677x25_29 : Sum (page 677) 800 101 (-305302) := join (a:=800) (n:=64) (m:=37) (z:=(-67660)) (w:=(-237642)) p677x25_27 p677x27_29
private theorem p677x21_29 : Sum (page 677) 672 229 (-799631) := join (a:=672) (n:=128) (m:=101) (z:=(-494329)) (w:=(-305302)) p677x21_25 p677x25_29
private theorem p677x14_29 : Sum (page 677) 448 453 (-846938) := join (a:=448) (n:=224) (m:=229) (z:=(-47307)) (w:=(-799631)) p677x14_21 p677x21_29
private theorem p677x0_29 : Sum (page 677) 0 901 (-431809) := join (a:=0) (n:=448) (m:=453) (z:=415129) (w:=(-846938)) p677x0_14 p677x14_29
private theorem r677 : Mixed 677 678 := rect_one (certify (K:=1600) (blocks:=901) (s:=11010) (t:=(-431809)) (by decide +kernel) s677x0_9 p677x0_29 (by decide +kernel))
private theorem g677 : Mixed 678 683 := from_sparse (skip_interval (n:=5) (w:=0x2018200e02) (by decide +kernel))
private theorem s683x0_1 : Sum (candidate 683) 1 192 (-2243) := checked (by decide +kernel)
private theorem s683x1_2 : Sum (candidate 683) 193 192 8203 := checked (by decide +kernel)
private theorem s683x0_2 : Sum (candidate 683) 1 384 5960 := join (a:=1) (n:=192) (m:=192) (z:=(-2243)) (w:=8203) s683x0_1 s683x1_2
private theorem s683x2_3 : Sum (candidate 683) 385 192 (-5788) := checked (by decide +kernel)
private theorem s683x3_4 : Sum (candidate 683) 577 192 (-22243) := checked (by decide +kernel)
private theorem s683x2_4 : Sum (candidate 683) 385 384 (-28031) := join (a:=385) (n:=192) (m:=192) (z:=(-5788)) (w:=(-22243)) s683x2_3 s683x3_4
private theorem s683x0_4 : Sum (candidate 683) 1 768 (-22071) := join (a:=1) (n:=384) (m:=384) (z:=5960) (w:=(-28031)) s683x0_2 s683x2_4
private theorem s683x4_5 : Sum (candidate 683) 769 192 32651 := checked (by decide +kernel)
private theorem s683x5_6 : Sum (candidate 683) 961 192 (-20942) := checked (by decide +kernel)
private theorem s683x4_6 : Sum (candidate 683) 769 384 11709 := join (a:=769) (n:=192) (m:=192) (z:=32651) (w:=(-20942)) s683x4_5 s683x5_6
private theorem s683x6_7 : Sum (candidate 683) 1153 192 (-1321) := checked (by decide +kernel)
private theorem s683x7_8 : Sum (candidate 683) 1345 192 34587 := checked (by decide +kernel)
private theorem s683x8_9 : Sum (candidate 683) 1537 57 (-13433) := checked (by decide +kernel)
private theorem s683x7_9 : Sum (candidate 683) 1345 249 21154 := join (a:=1345) (n:=192) (m:=57) (z:=34587) (w:=(-13433)) s683x7_8 s683x8_9
private theorem s683x6_9 : Sum (candidate 683) 1153 441 19833 := join (a:=1153) (n:=192) (m:=249) (z:=(-1321)) (w:=21154) s683x6_7 s683x7_9
private theorem s683x4_9 : Sum (candidate 683) 769 825 31542 := join (a:=769) (n:=384) (m:=441) (z:=11709) (w:=19833) s683x4_6 s683x6_9
private theorem s683x0_9 : Sum (candidate 683) 1 1593 9471 := join (a:=1) (n:=768) (m:=825) (z:=(-22071)) (w:=31542) s683x0_4 s683x4_9
private theorem p683x0_1 : Sum (page 683) 0 32 1348782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x1_2 : Sum (page 683) 32 32 (-1086926) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x2_3 : Sum (page 683) 64 32 (-1388766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x1_3 : Sum (page 683) 32 64 (-2475692) := join (a:=32) (n:=32) (m:=32) (z:=(-1086926)) (w:=(-1388766)) p683x1_2 p683x2_3
private theorem p683x0_3 : Sum (page 683) 0 96 (-1126910) := join (a:=0) (n:=32) (m:=64) (z:=1348782) (w:=(-2475692)) p683x0_1 p683x1_3
private theorem p683x3_4 : Sum (page 683) 96 32 984987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x4_5 : Sum (page 683) 128 32 146291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x3_5 : Sum (page 683) 96 64 1131278 := join (a:=96) (n:=32) (m:=32) (z:=984987) (w:=146291) p683x3_4 p683x4_5
private theorem p683x5_6 : Sum (page 683) 160 32 47482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x6_7 : Sum (page 683) 192 32 (-641494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x5_7 : Sum (page 683) 160 64 (-594012) := join (a:=160) (n:=32) (m:=32) (z:=47482) (w:=(-641494)) p683x5_6 p683x6_7
private theorem p683x3_7 : Sum (page 683) 96 128 537266 := join (a:=96) (n:=64) (m:=64) (z:=1131278) (w:=(-594012)) p683x3_5 p683x5_7
private theorem p683x0_7 : Sum (page 683) 0 224 (-589644) := join (a:=0) (n:=96) (m:=128) (z:=(-1126910)) (w:=537266) p683x0_3 p683x3_7
private theorem p683x7_8 : Sum (page 683) 224 32 708226 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x8_9 : Sum (page 683) 256 32 574761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x9_10 : Sum (page 683) 288 32 (-1020288) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x8_10 : Sum (page 683) 256 64 (-445527) := join (a:=256) (n:=32) (m:=32) (z:=574761) (w:=(-1020288)) p683x8_9 p683x9_10
private theorem p683x7_10 : Sum (page 683) 224 96 262699 := join (a:=224) (n:=32) (m:=64) (z:=708226) (w:=(-445527)) p683x7_8 p683x8_10
private theorem p683x10_11 : Sum (page 683) 320 32 (-329187) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x11_12 : Sum (page 683) 352 32 613208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x10_12 : Sum (page 683) 320 64 284021 := join (a:=320) (n:=32) (m:=32) (z:=(-329187)) (w:=613208) p683x10_11 p683x11_12
private theorem p683x12_13 : Sum (page 683) 384 32 468791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x13_14 : Sum (page 683) 416 32 (-14553) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x12_14 : Sum (page 683) 384 64 454238 := join (a:=384) (n:=32) (m:=32) (z:=468791) (w:=(-14553)) p683x12_13 p683x13_14
private theorem p683x10_14 : Sum (page 683) 320 128 738259 := join (a:=320) (n:=64) (m:=64) (z:=284021) (w:=454238) p683x10_12 p683x12_14
private theorem p683x7_14 : Sum (page 683) 224 224 1000958 := join (a:=224) (n:=96) (m:=128) (z:=262699) (w:=738259) p683x7_10 p683x10_14
private theorem p683x0_14 : Sum (page 683) 0 448 411314 := join (a:=0) (n:=224) (m:=224) (z:=(-589644)) (w:=1000958) p683x0_7 p683x7_14
private theorem p683x14_15 : Sum (page 683) 448 32 (-326008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x15_16 : Sum (page 683) 480 32 (-415350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x16_17 : Sum (page 683) 512 32 354985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x15_17 : Sum (page 683) 480 64 (-60365) := join (a:=480) (n:=32) (m:=32) (z:=(-415350)) (w:=354985) p683x15_16 p683x16_17
private theorem p683x14_17 : Sum (page 683) 448 96 (-386373) := join (a:=448) (n:=32) (m:=64) (z:=(-326008)) (w:=(-60365)) p683x14_15 p683x15_17
private theorem p683x17_18 : Sum (page 683) 544 32 (-425695) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x18_19 : Sum (page 683) 576 32 (-8408) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x17_19 : Sum (page 683) 544 64 (-434103) := join (a:=544) (n:=32) (m:=32) (z:=(-425695)) (w:=(-8408)) p683x17_18 p683x18_19
private theorem p683x19_20 : Sum (page 683) 608 32 711319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x20_21 : Sum (page 683) 640 32 62149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x19_21 : Sum (page 683) 608 64 773468 := join (a:=608) (n:=32) (m:=32) (z:=711319) (w:=62149) p683x19_20 p683x20_21
private theorem p683x17_21 : Sum (page 683) 544 128 339365 := join (a:=544) (n:=64) (m:=64) (z:=(-434103)) (w:=773468) p683x17_19 p683x19_21
private theorem p683x14_21 : Sum (page 683) 448 224 (-47008) := join (a:=448) (n:=96) (m:=128) (z:=(-386373)) (w:=339365) p683x14_17 p683x17_21
private theorem p683x21_22 : Sum (page 683) 672 32 (-88720) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x22_23 : Sum (page 683) 704 32 (-47886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x21_23 : Sum (page 683) 672 64 (-136606) := join (a:=672) (n:=32) (m:=32) (z:=(-88720)) (w:=(-47886)) p683x21_22 p683x22_23
private theorem p683x23_24 : Sum (page 683) 736 32 (-146062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x24_25 : Sum (page 683) 768 32 (-207287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x23_25 : Sum (page 683) 736 64 (-353349) := join (a:=736) (n:=32) (m:=32) (z:=(-146062)) (w:=(-207287)) p683x23_24 p683x24_25
private theorem p683x21_25 : Sum (page 683) 672 128 (-489955) := join (a:=672) (n:=64) (m:=64) (z:=(-136606)) (w:=(-353349)) p683x21_23 p683x23_25
private theorem p683x25_26 : Sum (page 683) 800 32 (-148818) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x26_27 : Sum (page 683) 832 32 81826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x25_27 : Sum (page 683) 800 64 (-66992) := join (a:=800) (n:=32) (m:=32) (z:=(-148818)) (w:=81826) p683x25_26 p683x26_27
private theorem p683x27_28 : Sum (page 683) 864 32 (-124284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x28_29 : Sum (page 683) 896 1 (-15924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p683x27_29 : Sum (page 683) 864 33 (-140208) := join (a:=864) (n:=32) (m:=1) (z:=(-124284)) (w:=(-15924)) p683x27_28 p683x28_29
private theorem p683x25_29 : Sum (page 683) 800 97 (-207200) := join (a:=800) (n:=64) (m:=33) (z:=(-66992)) (w:=(-140208)) p683x25_27 p683x27_29
private theorem p683x21_29 : Sum (page 683) 672 225 (-697155) := join (a:=672) (n:=128) (m:=97) (z:=(-489955)) (w:=(-207200)) p683x21_25 p683x25_29
private theorem p683x14_29 : Sum (page 683) 448 449 (-744163) := join (a:=448) (n:=224) (m:=225) (z:=(-47008)) (w:=(-697155)) p683x14_21 p683x21_29
private theorem p683x0_29 : Sum (page 683) 0 897 (-332849) := join (a:=0) (n:=448) (m:=449) (z:=411314) (w:=(-744163)) p683x0_14 p683x14_29
private theorem r683 : Mixed 683 684 := rect_one (certify (K:=1593) (blocks:=897) (s:=9471) (t:=(-332849)) (by decide +kernel) s683x0_9 p683x0_29 (by decide +kernel))
private theorem g683 : Mixed 684 691 := from_sparse (skip_interval (n:=7) (w:=0x81a10018080a04) (by decide +kernel))
private theorem s691x0_1 : Sum (candidate 691) 1 192 (-874) := checked (by decide +kernel)
private theorem s691x1_2 : Sum (candidate 691) 193 192 7706 := checked (by decide +kernel)
private theorem s691x0_2 : Sum (candidate 691) 1 384 6832 := join (a:=1) (n:=192) (m:=192) (z:=(-874)) (w:=7706) s691x0_1 s691x1_2
private theorem s691x2_3 : Sum (candidate 691) 385 192 (-3371) := checked (by decide +kernel)
private theorem s691x3_4 : Sum (candidate 691) 577 192 (-24060) := checked (by decide +kernel)
private theorem s691x2_4 : Sum (candidate 691) 385 384 (-27431) := join (a:=385) (n:=192) (m:=192) (z:=(-3371)) (w:=(-24060)) s691x2_3 s691x3_4
private theorem s691x0_4 : Sum (candidate 691) 1 768 (-20599) := join (a:=1) (n:=384) (m:=384) (z:=6832) (w:=(-27431)) s691x0_2 s691x2_4
private theorem s691x4_5 : Sum (candidate 691) 769 192 28071 := checked (by decide +kernel)
private theorem s691x5_6 : Sum (candidate 691) 961 192 (-19345) := checked (by decide +kernel)
private theorem s691x4_6 : Sum (candidate 691) 769 384 8726 := join (a:=769) (n:=192) (m:=192) (z:=28071) (w:=(-19345)) s691x4_5 s691x5_6
private theorem s691x6_7 : Sum (candidate 691) 1153 192 5160 := checked (by decide +kernel)
private theorem s691x7_8 : Sum (candidate 691) 1345 192 26349 := checked (by decide +kernel)
private theorem s691x8_9 : Sum (candidate 691) 1537 48 (-11952) := checked (by decide +kernel)
private theorem s691x7_9 : Sum (candidate 691) 1345 240 14397 := join (a:=1345) (n:=192) (m:=48) (z:=26349) (w:=(-11952)) s691x7_8 s691x8_9
private theorem s691x6_9 : Sum (candidate 691) 1153 432 19557 := join (a:=1153) (n:=192) (m:=240) (z:=5160) (w:=14397) s691x6_7 s691x7_9
private theorem s691x4_9 : Sum (candidate 691) 769 816 28283 := join (a:=769) (n:=384) (m:=432) (z:=8726) (w:=19557) s691x4_6 s691x6_9
private theorem s691x0_9 : Sum (candidate 691) 1 1584 7684 := join (a:=1) (n:=768) (m:=816) (z:=(-20599)) (w:=28283) s691x0_4 s691x4_9
private theorem p691x0_1 : Sum (page 691) 0 32 1333189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x1_2 : Sum (page 691) 32 32 (-1074340) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x2_3 : Sum (page 691) 64 32 (-1372737) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x1_3 : Sum (page 691) 32 64 (-2447077) := join (a:=32) (n:=32) (m:=32) (z:=(-1074340)) (w:=(-1372737)) p691x1_2 p691x2_3
private theorem p691x0_3 : Sum (page 691) 0 96 (-1113888) := join (a:=0) (n:=32) (m:=64) (z:=1333189) (w:=(-2447077)) p691x0_1 p691x1_3
private theorem p691x3_4 : Sum (page 691) 96 32 973624 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x4_5 : Sum (page 691) 128 32 144639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x3_5 : Sum (page 691) 96 64 1118263 := join (a:=96) (n:=32) (m:=32) (z:=973624) (w:=144639) p691x3_4 p691x4_5
private theorem p691x5_6 : Sum (page 691) 160 32 46882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x6_7 : Sum (page 691) 192 32 (-634147) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x5_7 : Sum (page 691) 160 64 (-587265) := join (a:=160) (n:=32) (m:=32) (z:=46882) (w:=(-634147)) p691x5_6 p691x6_7
private theorem p691x3_7 : Sum (page 691) 96 128 530998 := join (a:=96) (n:=64) (m:=64) (z:=1118263) (w:=(-587265)) p691x3_5 p691x5_7
private theorem p691x0_7 : Sum (page 691) 0 224 (-582890) := join (a:=0) (n:=96) (m:=128) (z:=(-1113888)) (w:=530998) p691x0_3 p691x3_7
private theorem p691x7_8 : Sum (page 691) 224 32 700065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x8_9 : Sum (page 691) 256 32 568128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x9_10 : Sum (page 691) 288 32 (-1008496) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x8_10 : Sum (page 691) 256 64 (-440368) := join (a:=256) (n:=32) (m:=32) (z:=568128) (w:=(-1008496)) p691x8_9 p691x9_10
private theorem p691x7_10 : Sum (page 691) 224 96 259697 := join (a:=224) (n:=32) (m:=64) (z:=700065) (w:=(-440368)) p691x7_8 p691x8_10
private theorem p691x10_11 : Sum (page 691) 320 32 (-325320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x11_12 : Sum (page 691) 352 32 606207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x10_12 : Sum (page 691) 320 64 280887 := join (a:=320) (n:=32) (m:=32) (z:=(-325320)) (w:=606207) p691x10_11 p691x11_12
private theorem p691x12_13 : Sum (page 691) 384 32 463337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x13_14 : Sum (page 691) 416 32 (-14491) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x12_14 : Sum (page 691) 384 64 448846 := join (a:=384) (n:=32) (m:=32) (z:=463337) (w:=(-14491)) p691x12_13 p691x13_14
private theorem p691x10_14 : Sum (page 691) 320 128 729733 := join (a:=320) (n:=64) (m:=64) (z:=280887) (w:=448846) p691x10_12 p691x12_14
private theorem p691x7_14 : Sum (page 691) 224 224 989430 := join (a:=224) (n:=96) (m:=128) (z:=259697) (w:=729733) p691x7_10 p691x10_14
private theorem p691x0_14 : Sum (page 691) 0 448 406540 := join (a:=0) (n:=224) (m:=224) (z:=(-582890)) (w:=989430) p691x0_7 p691x7_14
private theorem p691x14_15 : Sum (page 691) 448 32 (-322304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x15_16 : Sum (page 691) 480 32 (-410480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x16_17 : Sum (page 691) 512 32 350858 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x15_17 : Sum (page 691) 480 64 (-59622) := join (a:=480) (n:=32) (m:=32) (z:=(-410480)) (w:=350858) p691x15_16 p691x16_17
private theorem p691x14_17 : Sum (page 691) 448 96 (-381926) := join (a:=448) (n:=32) (m:=64) (z:=(-322304)) (w:=(-59622)) p691x14_15 p691x15_17
private theorem p691x17_18 : Sum (page 691) 544 32 (-420789) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x18_19 : Sum (page 691) 576 32 (-8276) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x17_19 : Sum (page 691) 544 64 (-429065) := join (a:=544) (n:=32) (m:=32) (z:=(-420789)) (w:=(-8276)) p691x17_18 p691x18_19
private theorem p691x19_20 : Sum (page 691) 608 32 703118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x20_21 : Sum (page 691) 640 32 61404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x19_21 : Sum (page 691) 608 64 764522 := join (a:=608) (n:=32) (m:=32) (z:=703118) (w:=61404) p691x19_20 p691x20_21
private theorem p691x17_21 : Sum (page 691) 544 128 335457 := join (a:=544) (n:=64) (m:=64) (z:=(-429065)) (w:=764522) p691x17_19 p691x19_21
private theorem p691x14_21 : Sum (page 691) 448 224 (-46469) := join (a:=448) (n:=96) (m:=128) (z:=(-381926)) (w:=335457) p691x14_17 p691x17_21
private theorem p691x21_22 : Sum (page 691) 672 32 (-87805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x22_23 : Sum (page 691) 704 32 (-47375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x23_24 : Sum (page 691) 736 32 (-144369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x22_24 : Sum (page 691) 704 64 (-191744) := join (a:=704) (n:=32) (m:=32) (z:=(-47375)) (w:=(-144369)) p691x22_23 p691x23_24
private theorem p691x21_24 : Sum (page 691) 672 96 (-279549) := join (a:=672) (n:=32) (m:=64) (z:=(-87805)) (w:=(-191744)) p691x21_22 p691x22_24
private theorem p691x24_25 : Sum (page 691) 768 32 (-204931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x25_26 : Sum (page 691) 800 32 (-147062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x24_26 : Sum (page 691) 768 64 (-351993) := join (a:=768) (n:=32) (m:=32) (z:=(-204931)) (w:=(-147062)) p691x24_25 p691x25_26
private theorem p691x26_27 : Sum (page 691) 832 32 80862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x27_28 : Sum (page 691) 864 28 (-121202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p691x26_28 : Sum (page 691) 832 60 (-40340) := join (a:=832) (n:=32) (m:=28) (z:=80862) (w:=(-121202)) p691x26_27 p691x27_28
private theorem p691x24_28 : Sum (page 691) 768 124 (-392333) := join (a:=768) (n:=64) (m:=60) (z:=(-351993)) (w:=(-40340)) p691x24_26 p691x26_28
private theorem p691x21_28 : Sum (page 691) 672 220 (-671882) := join (a:=672) (n:=96) (m:=124) (z:=(-279549)) (w:=(-392333)) p691x21_24 p691x24_28
private theorem p691x14_28 : Sum (page 691) 448 444 (-718351) := join (a:=448) (n:=224) (m:=220) (z:=(-46469)) (w:=(-671882)) p691x14_21 p691x21_28
private theorem p691x0_28 : Sum (page 691) 0 892 (-311811) := join (a:=0) (n:=448) (m:=444) (z:=406540) (w:=(-718351)) p691x0_14 p691x14_28
private theorem r691 : Mixed 691 692 := rect_one (certify (K:=1584) (blocks:=892) (s:=7684) (t:=(-311811)) (by decide +kernel) s691x0_9 p691x0_28 (by decide +kernel))
private theorem g691 : Mixed 692 701 := from_sparse (skip_interval (n:=9) (w:=0x4018082208028081204) (by decide +kernel))
private theorem s701x0_1 : Sum (candidate 701) 1 192 (-2088) := checked (by decide +kernel)
private theorem s701x1_2 : Sum (candidate 701) 193 192 7757 := checked (by decide +kernel)
private theorem s701x0_2 : Sum (candidate 701) 1 384 5669 := join (a:=1) (n:=192) (m:=192) (z:=(-2088)) (w:=7757) s701x0_1 s701x1_2
private theorem s701x2_3 : Sum (candidate 701) 385 192 (-52) := checked (by decide +kernel)
private theorem s701x3_4 : Sum (candidate 701) 577 192 (-24786) := checked (by decide +kernel)
private theorem s701x2_4 : Sum (candidate 701) 385 384 (-24838) := join (a:=385) (n:=192) (m:=192) (z:=(-52)) (w:=(-24786)) s701x2_3 s701x3_4
private theorem s701x0_4 : Sum (candidate 701) 1 768 (-19169) := join (a:=1) (n:=384) (m:=384) (z:=5669) (w:=(-24838)) s701x0_2 s701x2_4
private theorem s701x4_5 : Sum (candidate 701) 769 192 22352 := checked (by decide +kernel)
private theorem s701x5_6 : Sum (candidate 701) 961 192 (-14984) := checked (by decide +kernel)
private theorem s701x4_6 : Sum (candidate 701) 769 384 7368 := join (a:=769) (n:=192) (m:=192) (z:=22352) (w:=(-14984)) s701x4_5 s701x5_6
private theorem s701x6_7 : Sum (candidate 701) 1153 192 12084 := checked (by decide +kernel)
private theorem s701x7_8 : Sum (candidate 701) 1345 192 13405 := checked (by decide +kernel)
private theorem s701x8_9 : Sum (candidate 701) 1537 36 (-8754) := checked (by decide +kernel)
private theorem s701x7_9 : Sum (candidate 701) 1345 228 4651 := join (a:=1345) (n:=192) (m:=36) (z:=13405) (w:=(-8754)) s701x7_8 s701x8_9
private theorem s701x6_9 : Sum (candidate 701) 1153 420 16735 := join (a:=1153) (n:=192) (m:=228) (z:=12084) (w:=4651) s701x6_7 s701x7_9
private theorem s701x4_9 : Sum (candidate 701) 769 804 24103 := join (a:=769) (n:=384) (m:=420) (z:=7368) (w:=16735) s701x4_6 s701x6_9
private theorem s701x0_9 : Sum (candidate 701) 1 1572 4934 := join (a:=1) (n:=768) (m:=804) (z:=(-19169)) (w:=24103) s701x0_4 s701x4_9
private theorem p701x0_1 : Sum (page 701) 0 32 1314141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x1_2 : Sum (page 701) 32 32 (-1058930) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x2_3 : Sum (page 701) 64 32 (-1353207) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x1_3 : Sum (page 701) 32 64 (-2412137) := join (a:=32) (n:=32) (m:=32) (z:=(-1058930)) (w:=(-1353207)) p701x1_2 p701x2_3
private theorem p701x0_3 : Sum (page 701) 0 96 (-1097996) := join (a:=0) (n:=32) (m:=64) (z:=1314141) (w:=(-2412137)) p701x0_1 p701x1_3
private theorem p701x3_4 : Sum (page 701) 96 32 959808 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x4_5 : Sum (page 701) 128 32 142549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x3_5 : Sum (page 701) 96 64 1102357 := join (a:=96) (n:=32) (m:=32) (z:=959808) (w:=142549) p701x3_4 p701x4_5
private theorem p701x5_6 : Sum (page 701) 160 32 46202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x6_7 : Sum (page 701) 192 32 (-625199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x5_7 : Sum (page 701) 160 64 (-578997) := join (a:=160) (n:=32) (m:=32) (z:=46202) (w:=(-625199)) p701x5_6 p701x6_7
private theorem p701x3_7 : Sum (page 701) 96 128 523360 := join (a:=96) (n:=64) (m:=64) (z:=1102357) (w:=(-578997)) p701x3_5 p701x5_7
private theorem p701x0_7 : Sum (page 701) 0 224 (-574636) := join (a:=0) (n:=96) (m:=128) (z:=(-1097996)) (w:=523360) p701x0_3 p701x3_7
private theorem p701x7_8 : Sum (page 701) 224 32 690011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x8_9 : Sum (page 701) 256 32 560004 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x9_10 : Sum (page 701) 288 32 (-994166) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x8_10 : Sum (page 701) 256 64 (-434162) := join (a:=256) (n:=32) (m:=32) (z:=560004) (w:=(-994166)) p701x8_9 p701x9_10
private theorem p701x7_10 : Sum (page 701) 224 96 255849 := join (a:=224) (n:=32) (m:=64) (z:=690011) (w:=(-434162)) p701x7_8 p701x8_10
private theorem p701x10_11 : Sum (page 701) 320 32 (-320652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x11_12 : Sum (page 701) 352 32 597500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x10_12 : Sum (page 701) 320 64 276848 := join (a:=320) (n:=32) (m:=32) (z:=(-320652)) (w:=597500) p701x10_11 p701x11_12
private theorem p701x12_13 : Sum (page 701) 384 32 456795 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x13_14 : Sum (page 701) 416 32 (-14239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x12_14 : Sum (page 701) 384 64 442556 := join (a:=384) (n:=32) (m:=32) (z:=456795) (w:=(-14239)) p701x12_13 p701x13_14
private theorem p701x10_14 : Sum (page 701) 320 128 719404 := join (a:=320) (n:=64) (m:=64) (z:=276848) (w:=442556) p701x10_12 p701x12_14
private theorem p701x7_14 : Sum (page 701) 224 224 975253 := join (a:=224) (n:=96) (m:=128) (z:=255849) (w:=719404) p701x7_10 p701x10_14
private theorem p701x0_14 : Sum (page 701) 0 448 400617 := join (a:=0) (n:=224) (m:=224) (z:=(-574636)) (w:=975253) p701x0_7 p701x7_14
private theorem p701x14_15 : Sum (page 701) 448 32 (-317588) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x15_16 : Sum (page 701) 480 32 (-404658) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x16_17 : Sum (page 701) 512 32 345855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x15_17 : Sum (page 701) 480 64 (-58803) := join (a:=480) (n:=32) (m:=32) (z:=(-404658)) (w:=345855) p701x15_16 p701x16_17
private theorem p701x14_17 : Sum (page 701) 448 96 (-376391) := join (a:=448) (n:=32) (m:=64) (z:=(-317588)) (w:=(-58803)) p701x14_15 p701x15_17
private theorem p701x17_18 : Sum (page 701) 544 32 (-414763) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x18_19 : Sum (page 701) 576 32 (-8180) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x17_19 : Sum (page 701) 544 64 (-422943) := join (a:=544) (n:=32) (m:=32) (z:=(-414763)) (w:=(-8180)) p701x17_18 p701x18_19
private theorem p701x19_20 : Sum (page 701) 608 32 693142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x20_21 : Sum (page 701) 640 32 60569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x19_21 : Sum (page 701) 608 64 753711 := join (a:=608) (n:=32) (m:=32) (z:=693142) (w:=60569) p701x19_20 p701x20_21
private theorem p701x17_21 : Sum (page 701) 544 128 330768 := join (a:=544) (n:=64) (m:=64) (z:=(-422943)) (w:=753711) p701x17_19 p701x19_21
private theorem p701x14_21 : Sum (page 701) 448 224 (-45623) := join (a:=448) (n:=96) (m:=128) (z:=(-376391)) (w:=330768) p701x14_17 p701x17_21
private theorem p701x21_22 : Sum (page 701) 672 32 (-86451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x22_23 : Sum (page 701) 704 32 (-46647) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x23_24 : Sum (page 701) 736 32 (-142334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x22_24 : Sum (page 701) 704 64 (-188981) := join (a:=704) (n:=32) (m:=32) (z:=(-46647)) (w:=(-142334)) p701x22_23 p701x23_24
private theorem p701x21_24 : Sum (page 701) 672 96 (-275432) := join (a:=672) (n:=32) (m:=64) (z:=(-86451)) (w:=(-188981)) p701x21_22 p701x22_24
private theorem p701x24_25 : Sum (page 701) 768 32 (-201991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x25_26 : Sum (page 701) 800 32 (-144951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x24_26 : Sum (page 701) 768 64 (-346942) := join (a:=768) (n:=32) (m:=32) (z:=(-201991)) (w:=(-144951)) p701x24_25 p701x25_26
private theorem p701x26_27 : Sum (page 701) 832 32 79693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x27_28 : Sum (page 701) 864 22 (-141078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p701x26_28 : Sum (page 701) 832 54 (-61385) := join (a:=832) (n:=32) (m:=22) (z:=79693) (w:=(-141078)) p701x26_27 p701x27_28
private theorem p701x24_28 : Sum (page 701) 768 118 (-408327) := join (a:=768) (n:=64) (m:=54) (z:=(-346942)) (w:=(-61385)) p701x24_26 p701x26_28
private theorem p701x21_28 : Sum (page 701) 672 214 (-683759) := join (a:=672) (n:=96) (m:=118) (z:=(-275432)) (w:=(-408327)) p701x21_24 p701x24_28
private theorem p701x14_28 : Sum (page 701) 448 438 (-729382) := join (a:=448) (n:=224) (m:=214) (z:=(-45623)) (w:=(-683759)) p701x14_21 p701x21_28
private theorem p701x0_28 : Sum (page 701) 0 886 (-328765) := join (a:=0) (n:=448) (m:=438) (z:=400617) (w:=(-729382)) p701x0_14 p701x14_28
private theorem r701 : Mixed 701 702 := rect_one (certify (K:=1572) (blocks:=886) (s:=4934) (t:=(-328765)) (by decide +kernel) s701x0_9 p701x0_28 (by decide +kernel))
private theorem g701 : Mixed 702 709 := from_sparse (skip_interval (n:=7) (w:=0x100e020182c2602) (by decide +kernel))
private theorem s709x0_1 : Sum (candidate 709) 1 192 (-4185) := checked (by decide +kernel)
private theorem s709x1_2 : Sum (candidate 709) 193 192 10091 := checked (by decide +kernel)
private theorem s709x0_2 : Sum (candidate 709) 1 384 5906 := join (a:=1) (n:=192) (m:=192) (z:=(-4185)) (w:=10091) s709x0_1 s709x1_2
private theorem s709x2_3 : Sum (candidate 709) 385 192 1887 := checked (by decide +kernel)
private theorem s709x3_4 : Sum (candidate 709) 577 192 (-23619) := checked (by decide +kernel)
private theorem s709x2_4 : Sum (candidate 709) 385 384 (-21732) := join (a:=385) (n:=192) (m:=192) (z:=1887) (w:=(-23619)) s709x2_3 s709x3_4
private theorem s709x0_4 : Sum (candidate 709) 1 768 (-15826) := join (a:=1) (n:=384) (m:=384) (z:=5906) (w:=(-21732)) s709x0_2 s709x2_4
private theorem s709x4_5 : Sum (candidate 709) 769 192 18743 := checked (by decide +kernel)
private theorem s709x5_6 : Sum (candidate 709) 961 192 (-14749) := checked (by decide +kernel)
private theorem s709x4_6 : Sum (candidate 709) 769 384 3994 := join (a:=769) (n:=192) (m:=192) (z:=18743) (w:=(-14749)) s709x4_5 s709x5_6
private theorem s709x6_7 : Sum (candidate 709) 1153 192 17557 := checked (by decide +kernel)
private theorem s709x7_8 : Sum (candidate 709) 1345 192 3248 := checked (by decide +kernel)
private theorem s709x8_9 : Sum (candidate 709) 1537 27 (-5501) := checked (by decide +kernel)
private theorem s709x7_9 : Sum (candidate 709) 1345 219 (-2253) := join (a:=1345) (n:=192) (m:=27) (z:=3248) (w:=(-5501)) s709x7_8 s709x8_9
private theorem s709x6_9 : Sum (candidate 709) 1153 411 15304 := join (a:=1153) (n:=192) (m:=219) (z:=17557) (w:=(-2253)) s709x6_7 s709x7_9
private theorem s709x4_9 : Sum (candidate 709) 769 795 19298 := join (a:=769) (n:=384) (m:=411) (z:=3994) (w:=15304) s709x4_6 s709x6_9
private theorem s709x0_9 : Sum (candidate 709) 1 1563 3472 := join (a:=1) (n:=768) (m:=795) (z:=(-15826)) (w:=19298) s709x0_4 s709x4_9
private theorem p709x0_1 : Sum (page 709) 0 32 1299321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x1_2 : Sum (page 709) 32 32 (-1047060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x2_3 : Sum (page 709) 64 32 (-1337921) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x1_3 : Sum (page 709) 32 64 (-2384981) := join (a:=32) (n:=32) (m:=32) (z:=(-1047060)) (w:=(-1337921)) p709x1_2 p709x2_3
private theorem p709x0_3 : Sum (page 709) 0 96 (-1085660) := join (a:=0) (n:=32) (m:=64) (z:=1299321) (w:=(-2384981)) p709x0_1 p709x1_3
private theorem p709x3_4 : Sum (page 709) 96 32 948940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x4_5 : Sum (page 709) 128 32 140974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x3_5 : Sum (page 709) 96 64 1089914 := join (a:=96) (n:=32) (m:=32) (z:=948940) (w:=140974) p709x3_4 p709x4_5
private theorem p709x5_6 : Sum (page 709) 160 32 45753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x6_7 : Sum (page 709) 192 32 (-618052) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x5_7 : Sum (page 709) 160 64 (-572299) := join (a:=160) (n:=32) (m:=32) (z:=45753) (w:=(-618052)) p709x5_6 p709x6_7
private theorem p709x3_7 : Sum (page 709) 96 128 517615 := join (a:=96) (n:=64) (m:=64) (z:=1089914) (w:=(-572299)) p709x3_5 p709x5_7
private theorem p709x0_7 : Sum (page 709) 0 224 (-568045) := join (a:=0) (n:=96) (m:=128) (z:=(-1085660)) (w:=517615) p709x0_3 p709x3_7
private theorem p709x7_8 : Sum (page 709) 224 32 682248 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x8_9 : Sum (page 709) 256 32 553735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x9_10 : Sum (page 709) 288 32 (-982938) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x8_10 : Sum (page 709) 256 64 (-429203) := join (a:=256) (n:=32) (m:=32) (z:=553735) (w:=(-982938)) p709x8_9 p709x9_10
private theorem p709x7_10 : Sum (page 709) 224 96 253045 := join (a:=224) (n:=32) (m:=64) (z:=682248) (w:=(-429203)) p709x7_8 p709x8_10
private theorem p709x10_11 : Sum (page 709) 320 32 (-317048) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x11_12 : Sum (page 709) 352 32 590740 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x10_12 : Sum (page 709) 320 64 273692 := join (a:=320) (n:=32) (m:=32) (z:=(-317048)) (w:=590740) p709x10_11 p709x11_12
private theorem p709x12_13 : Sum (page 709) 384 32 451573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x13_14 : Sum (page 709) 416 32 (-13963) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x12_14 : Sum (page 709) 384 64 437610 := join (a:=384) (n:=32) (m:=32) (z:=451573) (w:=(-13963)) p709x12_13 p709x13_14
private theorem p709x10_14 : Sum (page 709) 320 128 711302 := join (a:=320) (n:=64) (m:=64) (z:=273692) (w:=437610) p709x10_12 p709x12_14
private theorem p709x7_14 : Sum (page 709) 224 224 964347 := join (a:=224) (n:=96) (m:=128) (z:=253045) (w:=711302) p709x7_10 p709x10_14
private theorem p709x0_14 : Sum (page 709) 0 448 396302 := join (a:=0) (n:=224) (m:=224) (z:=(-568045)) (w:=964347) p709x0_7 p709x7_14
private theorem p709x14_15 : Sum (page 709) 448 32 (-314133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x15_16 : Sum (page 709) 480 32 (-400095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x16_17 : Sum (page 709) 512 32 341897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x15_17 : Sum (page 709) 480 64 (-58198) := join (a:=480) (n:=32) (m:=32) (z:=(-400095)) (w:=341897) p709x15_16 p709x16_17
private theorem p709x14_17 : Sum (page 709) 448 96 (-372331) := join (a:=448) (n:=32) (m:=64) (z:=(-314133)) (w:=(-58198)) p709x14_15 p709x15_17
private theorem p709x17_18 : Sum (page 709) 544 32 (-410009) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x18_19 : Sum (page 709) 576 32 (-8110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x17_19 : Sum (page 709) 544 64 (-418119) := join (a:=544) (n:=32) (m:=32) (z:=(-410009)) (w:=(-8110)) p709x17_18 p709x18_19
private theorem p709x19_20 : Sum (page 709) 608 32 685247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x20_21 : Sum (page 709) 640 32 59835 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x19_21 : Sum (page 709) 608 64 745082 := join (a:=608) (n:=32) (m:=32) (z:=685247) (w:=59835) p709x19_20 p709x20_21
private theorem p709x17_21 : Sum (page 709) 544 128 326963 := join (a:=544) (n:=64) (m:=64) (z:=(-418119)) (w:=745082) p709x17_19 p709x19_21
private theorem p709x14_21 : Sum (page 709) 448 224 (-45368) := join (a:=448) (n:=96) (m:=128) (z:=(-372331)) (w:=326963) p709x14_17 p709x17_21
private theorem p709x21_22 : Sum (page 709) 672 32 (-85466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x22_23 : Sum (page 709) 704 32 (-46173) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x23_24 : Sum (page 709) 736 32 (-140680) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x22_24 : Sum (page 709) 704 64 (-186853) := join (a:=704) (n:=32) (m:=32) (z:=(-46173)) (w:=(-140680)) p709x22_23 p709x23_24
private theorem p709x21_24 : Sum (page 709) 672 96 (-272319) := join (a:=672) (n:=32) (m:=64) (z:=(-85466)) (w:=(-186853)) p709x21_22 p709x22_24
private theorem p709x24_25 : Sum (page 709) 768 32 (-199736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x25_26 : Sum (page 709) 800 32 (-143392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x24_26 : Sum (page 709) 768 64 (-343128) := join (a:=768) (n:=32) (m:=32) (z:=(-199736)) (w:=(-143392)) p709x24_25 p709x25_26
private theorem p709x26_27 : Sum (page 709) 832 32 78833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x27_28 : Sum (page 709) 864 17 (-152273) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p709x26_28 : Sum (page 709) 832 49 (-73440) := join (a:=832) (n:=32) (m:=17) (z:=78833) (w:=(-152273)) p709x26_27 p709x27_28
private theorem p709x24_28 : Sum (page 709) 768 113 (-416568) := join (a:=768) (n:=64) (m:=49) (z:=(-343128)) (w:=(-73440)) p709x24_26 p709x26_28
private theorem p709x21_28 : Sum (page 709) 672 209 (-688887) := join (a:=672) (n:=96) (m:=113) (z:=(-272319)) (w:=(-416568)) p709x21_24 p709x24_28
private theorem p709x14_28 : Sum (page 709) 448 433 (-734255) := join (a:=448) (n:=224) (m:=209) (z:=(-45368)) (w:=(-688887)) p709x14_21 p709x21_28
private theorem p709x0_28 : Sum (page 709) 0 881 (-337953) := join (a:=0) (n:=448) (m:=433) (z:=396302) (w:=(-734255)) p709x0_14 p709x14_28
private theorem r709 : Mixed 709 710 := rect_one (certify (K:=1563) (blocks:=881) (s:=3472) (t:=(-337953)) (by decide +kernel) s709x0_9 p709x0_28 (by decide +kernel))
private theorem g709 : Mixed 710 719 := from_sparse (skip_interval (n:=9) (w:=0x2018100a020b8201202) (by decide +kernel))
private theorem s719x0_1 : Sum (candidate 719) 1 192 (-5007) := checked (by decide +kernel)
private theorem s719x1_2 : Sum (candidate 719) 193 192 11793 := checked (by decide +kernel)
private theorem s719x0_2 : Sum (candidate 719) 1 384 6786 := join (a:=1) (n:=192) (m:=192) (z:=(-5007)) (w:=11793) s719x0_1 s719x1_2
private theorem s719x2_3 : Sum (candidate 719) 385 192 3445 := checked (by decide +kernel)
private theorem s719x3_4 : Sum (candidate 719) 577 192 (-22063) := checked (by decide +kernel)
private theorem s719x2_4 : Sum (candidate 719) 385 384 (-18618) := join (a:=385) (n:=192) (m:=192) (z:=3445) (w:=(-22063)) s719x2_3 s719x3_4
private theorem s719x0_4 : Sum (candidate 719) 1 768 (-11832) := join (a:=1) (n:=384) (m:=384) (z:=6786) (w:=(-18618)) s719x0_2 s719x2_4
private theorem s719x4_5 : Sum (candidate 719) 769 192 13586 := checked (by decide +kernel)
private theorem s719x5_6 : Sum (candidate 719) 961 192 (-14563) := checked (by decide +kernel)
private theorem s719x4_6 : Sum (candidate 719) 769 384 (-977) := join (a:=769) (n:=192) (m:=192) (z:=13586) (w:=(-14563)) s719x4_5 s719x5_6
private theorem s719x6_7 : Sum (candidate 719) 1153 192 22744 := checked (by decide +kernel)
private theorem s719x7_8 : Sum (candidate 719) 1345 192 (-5592) := checked (by decide +kernel)
private theorem s719x8_9 : Sum (candidate 719) 1537 16 (-3564) := checked (by decide +kernel)
private theorem s719x7_9 : Sum (candidate 719) 1345 208 (-9156) := join (a:=1345) (n:=192) (m:=16) (z:=(-5592)) (w:=(-3564)) s719x7_8 s719x8_9
private theorem s719x6_9 : Sum (candidate 719) 1153 400 13588 := join (a:=1153) (n:=192) (m:=208) (z:=22744) (w:=(-9156)) s719x6_7 s719x7_9
private theorem s719x4_9 : Sum (candidate 719) 769 784 12611 := join (a:=769) (n:=384) (m:=400) (z:=(-977)) (w:=13588) s719x4_6 s719x6_9
private theorem s719x0_9 : Sum (candidate 719) 1 1552 779 := join (a:=1) (n:=768) (m:=784) (z:=(-11832)) (w:=12611) s719x0_4 s719x4_9
private theorem p719x0_1 : Sum (page 719) 0 32 1281276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x1_2 : Sum (page 719) 32 32 (-1032565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x2_3 : Sum (page 719) 64 32 (-1319308) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x1_3 : Sum (page 719) 32 64 (-2351873) := join (a:=32) (n:=32) (m:=32) (z:=(-1032565)) (w:=(-1319308)) p719x1_2 p719x2_3
private theorem p719x0_3 : Sum (page 719) 0 96 (-1070597) := join (a:=0) (n:=32) (m:=64) (z:=1281276) (w:=(-2351873)) p719x0_1 p719x1_3
private theorem p719x3_4 : Sum (page 719) 96 32 935755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x4_5 : Sum (page 719) 128 32 139009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x3_5 : Sum (page 719) 96 64 1074764 := join (a:=96) (n:=32) (m:=32) (z:=935755) (w:=139009) p719x3_4 p719x4_5
private theorem p719x5_6 : Sum (page 719) 160 32 45106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x6_7 : Sum (page 719) 192 32 (-609425) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x5_7 : Sum (page 719) 160 64 (-564319) := join (a:=160) (n:=32) (m:=32) (z:=45106) (w:=(-609425)) p719x5_6 p719x6_7
private theorem p719x3_7 : Sum (page 719) 96 128 510445 := join (a:=96) (n:=64) (m:=64) (z:=1074764) (w:=(-564319)) p719x3_5 p719x5_7
private theorem p719x0_7 : Sum (page 719) 0 224 (-560152) := join (a:=0) (n:=96) (m:=128) (z:=(-1070597)) (w:=510445) p719x0_3 p719x3_7
private theorem p719x7_8 : Sum (page 719) 224 32 672756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x8_9 : Sum (page 719) 256 32 545983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x9_10 : Sum (page 719) 288 32 (-969163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x8_10 : Sum (page 719) 256 64 (-423180) := join (a:=256) (n:=32) (m:=32) (z:=545983) (w:=(-969163)) p719x8_9 p719x9_10
private theorem p719x7_10 : Sum (page 719) 224 96 249576 := join (a:=224) (n:=32) (m:=64) (z:=672756) (w:=(-423180)) p719x7_8 p719x8_10
private theorem p719x10_11 : Sum (page 719) 320 32 (-312633) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x11_12 : Sum (page 719) 352 32 582508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x10_12 : Sum (page 719) 320 64 269875 := join (a:=320) (n:=32) (m:=32) (z:=(-312633)) (w:=582508) p719x10_11 p719x11_12
private theorem p719x12_13 : Sum (page 719) 384 32 445330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x13_14 : Sum (page 719) 416 32 (-13924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x12_14 : Sum (page 719) 384 64 431406 := join (a:=384) (n:=32) (m:=32) (z:=445330) (w:=(-13924)) p719x12_13 p719x13_14
private theorem p719x10_14 : Sum (page 719) 320 128 701281 := join (a:=320) (n:=64) (m:=64) (z:=269875) (w:=431406) p719x10_12 p719x12_14
private theorem p719x7_14 : Sum (page 719) 224 224 950857 := join (a:=224) (n:=96) (m:=128) (z:=249576) (w:=701281) p719x7_10 p719x10_14
private theorem p719x0_14 : Sum (page 719) 0 448 390705 := join (a:=0) (n:=224) (m:=224) (z:=(-560152)) (w:=950857) p719x0_7 p719x7_14
private theorem p719x14_15 : Sum (page 719) 448 32 (-309760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x15_16 : Sum (page 719) 480 32 (-394509) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x16_17 : Sum (page 719) 512 32 337202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x15_17 : Sum (page 719) 480 64 (-57307) := join (a:=480) (n:=32) (m:=32) (z:=(-394509)) (w:=337202) p719x15_16 p719x16_17
private theorem p719x14_17 : Sum (page 719) 448 96 (-367067) := join (a:=448) (n:=32) (m:=64) (z:=(-309760)) (w:=(-57307)) p719x14_15 p719x15_17
private theorem p719x17_18 : Sum (page 719) 544 32 (-404387) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x18_19 : Sum (page 719) 576 32 (-8025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x17_19 : Sum (page 719) 544 64 (-412412) := join (a:=544) (n:=32) (m:=32) (z:=(-404387)) (w:=(-8025)) p719x17_18 p719x18_19
private theorem p719x19_20 : Sum (page 719) 608 32 675660 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x20_21 : Sum (page 719) 640 32 58986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x19_21 : Sum (page 719) 608 64 734646 := join (a:=608) (n:=32) (m:=32) (z:=675660) (w:=58986) p719x19_20 p719x20_21
private theorem p719x17_21 : Sum (page 719) 544 128 322234 := join (a:=544) (n:=64) (m:=64) (z:=(-412412)) (w:=734646) p719x17_19 p719x19_21
private theorem p719x14_21 : Sum (page 719) 448 224 (-44833) := join (a:=448) (n:=96) (m:=128) (z:=(-367067)) (w:=322234) p719x14_17 p719x17_21
private theorem p719x21_22 : Sum (page 719) 672 32 (-84222) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x22_23 : Sum (page 719) 704 32 (-45463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x23_24 : Sum (page 719) 736 32 (-138742) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x22_24 : Sum (page 719) 704 64 (-184205) := join (a:=704) (n:=32) (m:=32) (z:=(-45463)) (w:=(-138742)) p719x22_23 p719x23_24
private theorem p719x21_24 : Sum (page 719) 672 96 (-268427) := join (a:=672) (n:=32) (m:=64) (z:=(-84222)) (w:=(-184205)) p719x21_22 p719x22_24
private theorem p719x24_25 : Sum (page 719) 768 32 (-196932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x25_26 : Sum (page 719) 800 32 (-141362) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x24_26 : Sum (page 719) 768 64 (-338294) := join (a:=768) (n:=32) (m:=32) (z:=(-196932)) (w:=(-141362)) p719x24_25 p719x25_26
private theorem p719x26_27 : Sum (page 719) 832 32 77763 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x27_28 : Sum (page 719) 864 11 (-197932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p719x26_28 : Sum (page 719) 832 43 (-120169) := join (a:=832) (n:=32) (m:=11) (z:=77763) (w:=(-197932)) p719x26_27 p719x27_28
private theorem p719x24_28 : Sum (page 719) 768 107 (-458463) := join (a:=768) (n:=64) (m:=43) (z:=(-338294)) (w:=(-120169)) p719x24_26 p719x26_28
private theorem p719x21_28 : Sum (page 719) 672 203 (-726890) := join (a:=672) (n:=96) (m:=107) (z:=(-268427)) (w:=(-458463)) p719x21_24 p719x24_28
private theorem p719x14_28 : Sum (page 719) 448 427 (-771723) := join (a:=448) (n:=224) (m:=203) (z:=(-44833)) (w:=(-726890)) p719x14_21 p719x21_28
private theorem p719x0_28 : Sum (page 719) 0 875 (-381018) := join (a:=0) (n:=448) (m:=427) (z:=390705) (w:=(-771723)) p719x0_14 p719x14_28
private theorem r719 : Mixed 719 720 := rect_one (certify (K:=1552) (blocks:=875) (s:=779) (t:=(-381018)) (by decide +kernel) s719x0_9 p719x0_28 (by decide +kernel))
private theorem g719 : Mixed 720 727 := from_sparse (skip_interval (n:=7) (w:=0x83204018080e10) (by decide +kernel))
private theorem s727x0_1 : Sum (candidate 727) 1 192 (-7037) := checked (by decide +kernel)
private theorem s727x1_2 : Sum (candidate 727) 193 192 14198 := checked (by decide +kernel)
private theorem s727x0_2 : Sum (candidate 727) 1 384 7161 := join (a:=1) (n:=192) (m:=192) (z:=(-7037)) (w:=14198) s727x0_1 s727x1_2
private theorem s727x2_3 : Sum (candidate 727) 385 192 4613 := checked (by decide +kernel)
private theorem s727x3_4 : Sum (candidate 727) 577 192 (-20049) := checked (by decide +kernel)
private theorem s727x2_4 : Sum (candidate 727) 385 384 (-15436) := join (a:=385) (n:=192) (m:=192) (z:=4613) (w:=(-20049)) s727x2_3 s727x3_4
private theorem s727x0_4 : Sum (candidate 727) 1 768 (-8275) := join (a:=1) (n:=384) (m:=384) (z:=7161) (w:=(-15436)) s727x0_2 s727x2_4
private theorem s727x4_5 : Sum (candidate 727) 769 192 9094 := checked (by decide +kernel)
private theorem s727x5_6 : Sum (candidate 727) 961 192 (-15369) := checked (by decide +kernel)
private theorem s727x4_6 : Sum (candidate 727) 769 384 (-6275) := join (a:=769) (n:=192) (m:=192) (z:=9094) (w:=(-15369)) s727x4_5 s727x5_6
private theorem s727x6_7 : Sum (candidate 727) 1153 192 25352 := checked (by decide +kernel)
private theorem s727x7_8 : Sum (candidate 727) 1345 192 (-10364) := checked (by decide +kernel)
private theorem s727x8_9 : Sum (candidate 727) 1537 7 (-1348) := checked (by decide +kernel)
private theorem s727x7_9 : Sum (candidate 727) 1345 199 (-11712) := join (a:=1345) (n:=192) (m:=7) (z:=(-10364)) (w:=(-1348)) s727x7_8 s727x8_9
private theorem s727x6_9 : Sum (candidate 727) 1153 391 13640 := join (a:=1153) (n:=192) (m:=199) (z:=25352) (w:=(-11712)) s727x6_7 s727x7_9
private theorem s727x4_9 : Sum (candidate 727) 769 775 7365 := join (a:=769) (n:=384) (m:=391) (z:=(-6275)) (w:=13640) s727x4_6 s727x6_9
private theorem s727x0_9 : Sum (candidate 727) 1 1543 (-910) := join (a:=1) (n:=768) (m:=775) (z:=(-8275)) (w:=7365) s727x0_4 s727x4_9
private theorem p727x0_1 : Sum (page 727) 0 32 1267169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x1_2 : Sum (page 727) 32 32 (-1021065) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x2_3 : Sum (page 727) 64 32 (-1304828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x1_3 : Sum (page 727) 32 64 (-2325893) := join (a:=32) (n:=32) (m:=32) (z:=(-1021065)) (w:=(-1304828)) p727x1_2 p727x2_3
private theorem p727x0_3 : Sum (page 727) 0 96 (-1058724) := join (a:=0) (n:=32) (m:=64) (z:=1267169) (w:=(-2325893)) p727x0_1 p727x1_3
private theorem p727x3_4 : Sum (page 727) 96 32 925415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x4_5 : Sum (page 727) 128 32 137426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x3_5 : Sum (page 727) 96 64 1062841 := join (a:=96) (n:=32) (m:=32) (z:=925415) (w:=137426) p727x3_4 p727x4_5
private theorem p727x5_6 : Sum (page 727) 160 32 44580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x6_7 : Sum (page 727) 192 32 (-602815) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x5_7 : Sum (page 727) 160 64 (-558235) := join (a:=160) (n:=32) (m:=32) (z:=44580) (w:=(-602815)) p727x5_6 p727x6_7
private theorem p727x3_7 : Sum (page 727) 96 128 504606 := join (a:=96) (n:=64) (m:=64) (z:=1062841) (w:=(-558235)) p727x3_5 p727x5_7
private theorem p727x0_7 : Sum (page 727) 0 224 (-554118) := join (a:=0) (n:=96) (m:=128) (z:=(-1058724)) (w:=504606) p727x0_3 p727x3_7
private theorem p727x7_8 : Sum (page 727) 224 32 665371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x8_9 : Sum (page 727) 256 32 540007 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x9_10 : Sum (page 727) 288 32 (-958560) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x8_10 : Sum (page 727) 256 64 (-418553) := join (a:=256) (n:=32) (m:=32) (z:=540007) (w:=(-958560)) p727x8_9 p727x9_10
private theorem p727x7_10 : Sum (page 727) 224 96 246818 := join (a:=224) (n:=32) (m:=64) (z:=665371) (w:=(-418553)) p727x7_8 p727x8_10
private theorem p727x10_11 : Sum (page 727) 320 32 (-309294) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x11_12 : Sum (page 727) 352 32 576220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x10_12 : Sum (page 727) 320 64 266926 := join (a:=320) (n:=32) (m:=32) (z:=(-309294)) (w:=576220) p727x10_11 p727x11_12
private theorem p727x12_13 : Sum (page 727) 384 32 440557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x13_14 : Sum (page 727) 416 32 (-13757) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x12_14 : Sum (page 727) 384 64 426800 := join (a:=384) (n:=32) (m:=32) (z:=440557) (w:=(-13757)) p727x12_13 p727x13_14
private theorem p727x10_14 : Sum (page 727) 320 128 693726 := join (a:=320) (n:=64) (m:=64) (z:=266926) (w:=426800) p727x10_12 p727x12_14
private theorem p727x7_14 : Sum (page 727) 224 224 940544 := join (a:=224) (n:=96) (m:=128) (z:=246818) (w:=693726) p727x7_10 p727x10_14
private theorem p727x0_14 : Sum (page 727) 0 448 386426 := join (a:=0) (n:=224) (m:=224) (z:=(-554118)) (w:=940544) p727x0_7 p727x7_14
private theorem p727x14_15 : Sum (page 727) 448 32 (-306209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x15_16 : Sum (page 727) 480 32 (-390170) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x16_17 : Sum (page 727) 512 32 333429 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x15_17 : Sum (page 727) 480 64 (-56741) := join (a:=480) (n:=32) (m:=32) (z:=(-390170)) (w:=333429) p727x15_16 p727x16_17
private theorem p727x14_17 : Sum (page 727) 448 96 (-362950) := join (a:=448) (n:=32) (m:=64) (z:=(-306209)) (w:=(-56741)) p727x14_15 p727x15_17
private theorem p727x17_18 : Sum (page 727) 544 32 (-399961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x18_19 : Sum (page 727) 576 32 (-7941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x17_19 : Sum (page 727) 544 64 (-407902) := join (a:=544) (n:=32) (m:=32) (z:=(-399961)) (w:=(-7941)) p727x17_18 p727x18_19
private theorem p727x19_20 : Sum (page 727) 608 32 668331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x20_21 : Sum (page 727) 640 32 58415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x19_21 : Sum (page 727) 608 64 726746 := join (a:=608) (n:=32) (m:=32) (z:=668331) (w:=58415) p727x19_20 p727x20_21
private theorem p727x17_21 : Sum (page 727) 544 128 318844 := join (a:=544) (n:=64) (m:=64) (z:=(-407902)) (w:=726746) p727x17_19 p727x19_21
private theorem p727x14_21 : Sum (page 727) 448 224 (-44106) := join (a:=448) (n:=96) (m:=128) (z:=(-362950)) (w:=318844) p727x14_17 p727x17_21
private theorem p727x21_22 : Sum (page 727) 672 32 (-83334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x22_23 : Sum (page 727) 704 32 (-44992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x23_24 : Sum (page 727) 736 32 (-137248) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x22_24 : Sum (page 727) 704 64 (-182240) := join (a:=704) (n:=32) (m:=32) (z:=(-44992)) (w:=(-137248)) p727x22_23 p727x23_24
private theorem p727x21_24 : Sum (page 727) 672 96 (-265574) := join (a:=672) (n:=32) (m:=64) (z:=(-83334)) (w:=(-182240)) p727x21_22 p727x22_24
private theorem p727x24_25 : Sum (page 727) 768 32 (-194766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x25_26 : Sum (page 727) 800 32 (-139844) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x24_26 : Sum (page 727) 768 64 (-334610) := join (a:=768) (n:=32) (m:=32) (z:=(-194766)) (w:=(-139844)) p727x24_25 p727x25_26
private theorem p727x26_27 : Sum (page 727) 832 32 76892 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x27_28 : Sum (page 727) 864 6 (-34137) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p727x26_28 : Sum (page 727) 832 38 42755 := join (a:=832) (n:=32) (m:=6) (z:=76892) (w:=(-34137)) p727x26_27 p727x27_28
private theorem p727x24_28 : Sum (page 727) 768 102 (-291855) := join (a:=768) (n:=64) (m:=38) (z:=(-334610)) (w:=42755) p727x24_26 p727x26_28
private theorem p727x21_28 : Sum (page 727) 672 198 (-557429) := join (a:=672) (n:=96) (m:=102) (z:=(-265574)) (w:=(-291855)) p727x21_24 p727x24_28
private theorem p727x14_28 : Sum (page 727) 448 422 (-601535) := join (a:=448) (n:=224) (m:=198) (z:=(-44106)) (w:=(-557429)) p727x14_21 p727x21_28
private theorem p727x0_28 : Sum (page 727) 0 870 (-215109) := join (a:=0) (n:=448) (m:=422) (z:=386426) (w:=(-601535)) p727x0_14 p727x14_28
private theorem r727 : Mixed 727 728 := rect_one (certify (K:=1543) (blocks:=870) (s:=(-910)) (t:=(-215109)) (by decide +kernel) s727x0_9 p727x0_28 (by decide +kernel))
private theorem g727 : Mixed 728 729 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s729x0_1 : Sum (candidate 729) 1 192 (-6836) := checked (by decide +kernel)
private theorem s729x1_2 : Sum (candidate 729) 193 192 14212 := checked (by decide +kernel)
private theorem s729x0_2 : Sum (candidate 729) 1 384 7376 := join (a:=1) (n:=192) (m:=192) (z:=(-6836)) (w:=14212) s729x0_1 s729x1_2
private theorem s729x2_3 : Sum (candidate 729) 385 192 5186 := checked (by decide +kernel)
private theorem s729x3_4 : Sum (candidate 729) 577 192 (-19498) := checked (by decide +kernel)
private theorem s729x2_4 : Sum (candidate 729) 385 384 (-14312) := join (a:=385) (n:=192) (m:=192) (z:=5186) (w:=(-19498)) s729x2_3 s729x3_4
private theorem s729x0_4 : Sum (candidate 729) 1 768 (-6936) := join (a:=1) (n:=384) (m:=384) (z:=7376) (w:=(-14312)) s729x0_2 s729x2_4
private theorem s729x4_5 : Sum (candidate 729) 769 192 8237 := checked (by decide +kernel)
private theorem s729x5_6 : Sum (candidate 729) 961 192 (-16015) := checked (by decide +kernel)
private theorem s729x4_6 : Sum (candidate 729) 769 384 (-7778) := join (a:=769) (n:=192) (m:=192) (z:=8237) (w:=(-16015)) s729x4_5 s729x5_6
private theorem s729x6_7 : Sum (candidate 729) 1153 192 25859 := checked (by decide +kernel)
private theorem s729x7_8 : Sum (candidate 729) 1345 192 (-11599) := checked (by decide +kernel)
private theorem s729x8_9 : Sum (candidate 729) 1537 5 (-733) := checked (by decide +kernel)
private theorem s729x7_9 : Sum (candidate 729) 1345 197 (-12332) := join (a:=1345) (n:=192) (m:=5) (z:=(-11599)) (w:=(-733)) s729x7_8 s729x8_9
private theorem s729x6_9 : Sum (candidate 729) 1153 389 13527 := join (a:=1153) (n:=192) (m:=197) (z:=25859) (w:=(-12332)) s729x6_7 s729x7_9
private theorem s729x4_9 : Sum (candidate 729) 769 773 5749 := join (a:=769) (n:=384) (m:=389) (z:=(-7778)) (w:=13527) s729x4_6 s729x6_9
private theorem s729x0_9 : Sum (candidate 729) 1 1541 (-1187) := join (a:=1) (n:=768) (m:=773) (z:=(-6936)) (w:=5749) s729x0_4 s729x4_9
private theorem p729x0_1 : Sum (page 729) 0 32 1263638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x1_2 : Sum (page 729) 32 32 (-1018302) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x2_3 : Sum (page 729) 64 32 (-1301198) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x1_3 : Sum (page 729) 32 64 (-2319500) := join (a:=32) (n:=32) (m:=32) (z:=(-1018302)) (w:=(-1301198)) p729x1_2 p729x2_3
private theorem p729x0_3 : Sum (page 729) 0 96 (-1055862) := join (a:=0) (n:=32) (m:=64) (z:=1263638) (w:=(-2319500)) p729x0_1 p729x1_3
private theorem p729x3_4 : Sum (page 729) 96 32 922946 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x4_5 : Sum (page 729) 128 32 137156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x3_5 : Sum (page 729) 96 64 1060102 := join (a:=96) (n:=32) (m:=32) (z:=922946) (w:=137156) p729x3_4 p729x4_5
private theorem p729x5_6 : Sum (page 729) 160 32 44493 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x6_7 : Sum (page 729) 192 32 (-601215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x5_7 : Sum (page 729) 160 64 (-556722) := join (a:=160) (n:=32) (m:=32) (z:=44493) (w:=(-601215)) p729x5_6 p729x6_7
private theorem p729x3_7 : Sum (page 729) 96 128 503380 := join (a:=96) (n:=64) (m:=64) (z:=1060102) (w:=(-556722)) p729x3_5 p729x5_7
private theorem p729x0_7 : Sum (page 729) 0 224 (-552482) := join (a:=0) (n:=96) (m:=128) (z:=(-1055862)) (w:=503380) p729x0_3 p729x3_7
private theorem p729x7_8 : Sum (page 729) 224 32 663512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x8_9 : Sum (page 729) 256 32 538416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x9_10 : Sum (page 729) 288 32 (-955984) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x8_10 : Sum (page 729) 256 64 (-417568) := join (a:=256) (n:=32) (m:=32) (z:=538416) (w:=(-955984)) p729x8_9 p729x9_10
private theorem p729x7_10 : Sum (page 729) 224 96 245944 := join (a:=224) (n:=32) (m:=64) (z:=663512) (w:=(-417568)) p729x7_8 p729x8_10
private theorem p729x10_11 : Sum (page 729) 320 32 (-308388) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x11_12 : Sum (page 729) 352 32 574583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x10_12 : Sum (page 729) 320 64 266195 := join (a:=320) (n:=32) (m:=32) (z:=(-308388)) (w:=574583) p729x10_11 p729x11_12
private theorem p729x12_13 : Sum (page 729) 384 32 439270 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x13_14 : Sum (page 729) 416 32 (-13629) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x12_14 : Sum (page 729) 384 64 425641 := join (a:=384) (n:=32) (m:=32) (z:=439270) (w:=(-13629)) p729x12_13 p729x13_14
private theorem p729x10_14 : Sum (page 729) 320 128 691836 := join (a:=320) (n:=64) (m:=64) (z:=266195) (w:=425641) p729x10_12 p729x12_14
private theorem p729x7_14 : Sum (page 729) 224 224 937780 := join (a:=224) (n:=96) (m:=128) (z:=245944) (w:=691836) p729x7_10 p729x10_14
private theorem p729x0_14 : Sum (page 729) 0 448 385298 := join (a:=0) (n:=224) (m:=224) (z:=(-552482)) (w:=937780) p729x0_7 p729x7_14
private theorem p729x14_15 : Sum (page 729) 448 32 (-305443) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x15_16 : Sum (page 729) 480 32 (-389107) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x16_17 : Sum (page 729) 512 32 332530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x15_17 : Sum (page 729) 480 64 (-56577) := join (a:=480) (n:=32) (m:=32) (z:=(-389107)) (w:=332530) p729x15_16 p729x16_17
private theorem p729x14_17 : Sum (page 729) 448 96 (-362020) := join (a:=448) (n:=32) (m:=64) (z:=(-305443)) (w:=(-56577)) p729x14_15 p729x15_17
private theorem p729x17_18 : Sum (page 729) 544 32 (-398784) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x18_19 : Sum (page 729) 576 32 (-7856) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x17_19 : Sum (page 729) 544 64 (-406640) := join (a:=544) (n:=32) (m:=32) (z:=(-398784)) (w:=(-7856)) p729x17_18 p729x18_19
private theorem p729x19_20 : Sum (page 729) 608 32 666525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x20_21 : Sum (page 729) 640 32 58207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x19_21 : Sum (page 729) 608 64 724732 := join (a:=608) (n:=32) (m:=32) (z:=666525) (w:=58207) p729x19_20 p729x20_21
private theorem p729x17_21 : Sum (page 729) 544 128 318092 := join (a:=544) (n:=64) (m:=64) (z:=(-406640)) (w:=724732) p729x17_19 p729x19_21
private theorem p729x14_21 : Sum (page 729) 448 224 (-43928) := join (a:=448) (n:=96) (m:=128) (z:=(-362020)) (w:=318092) p729x14_17 p729x17_21
private theorem p729x21_22 : Sum (page 729) 672 32 (-83181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x22_23 : Sum (page 729) 704 32 (-44816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x23_24 : Sum (page 729) 736 32 (-136869) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x22_24 : Sum (page 729) 704 64 (-181685) := join (a:=704) (n:=32) (m:=32) (z:=(-44816)) (w:=(-136869)) p729x22_23 p729x23_24
private theorem p729x21_24 : Sum (page 729) 672 96 (-264866) := join (a:=672) (n:=32) (m:=64) (z:=(-83181)) (w:=(-181685)) p729x21_22 p729x22_24
private theorem p729x24_25 : Sum (page 729) 768 32 (-194282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x25_26 : Sum (page 729) 800 32 (-139411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x24_26 : Sum (page 729) 768 64 (-333693) := join (a:=768) (n:=32) (m:=32) (z:=(-194282)) (w:=(-139411)) p729x24_25 p729x25_26
private theorem p729x26_27 : Sum (page 729) 832 32 76698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x27_28 : Sum (page 729) 864 5 (-32520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p729x26_28 : Sum (page 729) 832 37 44178 := join (a:=832) (n:=32) (m:=5) (z:=76698) (w:=(-32520)) p729x26_27 p729x27_28
private theorem p729x24_28 : Sum (page 729) 768 101 (-289515) := join (a:=768) (n:=64) (m:=37) (z:=(-333693)) (w:=44178) p729x24_26 p729x26_28
private theorem p729x21_28 : Sum (page 729) 672 197 (-554381) := join (a:=672) (n:=96) (m:=101) (z:=(-264866)) (w:=(-289515)) p729x21_24 p729x24_28
private theorem p729x14_28 : Sum (page 729) 448 421 (-598309) := join (a:=448) (n:=224) (m:=197) (z:=(-43928)) (w:=(-554381)) p729x14_21 p729x21_28
private theorem p729x0_28 : Sum (page 729) 0 869 (-213011) := join (a:=0) (n:=448) (m:=421) (z:=385298) (w:=(-598309)) p729x0_14 p729x14_28
private theorem r729 : Mixed 729 730 := rect_one (certify (K:=1541) (blocks:=869) (s:=(-1187)) (t:=(-213011)) (by decide +kernel) s729x0_9 p729x0_28 (by decide +kernel))
private theorem g729 : Mixed 730 733 := from_sparse (skip_interval (n:=3) (w:=0x102202) (by decide +kernel))
private theorem s733x0_1 : Sum (candidate 733) 1 192 (-8033) := checked (by decide +kernel)
private theorem s733x1_2 : Sum (candidate 733) 193 192 15693 := checked (by decide +kernel)
private theorem s733x0_2 : Sum (candidate 733) 1 384 7660 := join (a:=1) (n:=192) (m:=192) (z:=(-8033)) (w:=15693) s733x0_1 s733x1_2
private theorem s733x2_3 : Sum (candidate 733) 385 192 5478 := checked (by decide +kernel)
private theorem s733x3_4 : Sum (candidate 733) 577 192 (-18484) := checked (by decide +kernel)
private theorem s733x2_4 : Sum (candidate 733) 385 384 (-13006) := join (a:=385) (n:=192) (m:=192) (z:=5478) (w:=(-18484)) s733x2_3 s733x3_4
private theorem s733x0_4 : Sum (candidate 733) 1 768 (-5346) := join (a:=1) (n:=384) (m:=384) (z:=7660) (w:=(-13006)) s733x0_2 s733x2_4
private theorem s733x4_5 : Sum (candidate 733) 769 192 6305 := checked (by decide +kernel)
private theorem s733x5_6 : Sum (candidate 733) 961 192 (-16998) := checked (by decide +kernel)
private theorem s733x4_6 : Sum (candidate 733) 769 384 (-10693) := join (a:=769) (n:=192) (m:=192) (z:=6305) (w:=(-16998)) s733x4_5 s733x5_6
private theorem s733x6_7 : Sum (candidate 733) 1153 192 27801 := checked (by decide +kernel)
private theorem s733x7_8 : Sum (candidate 733) 1345 192 (-13692) := checked (by decide +kernel)
private theorem s733x8_9 : Sum (candidate 733) 1537 2 (-284) := checked (by decide +kernel)
private theorem s733x7_9 : Sum (candidate 733) 1345 194 (-13976) := join (a:=1345) (n:=192) (m:=2) (z:=(-13692)) (w:=(-284)) s733x7_8 s733x8_9
private theorem s733x6_9 : Sum (candidate 733) 1153 386 13825 := join (a:=1153) (n:=192) (m:=194) (z:=27801) (w:=(-13976)) s733x6_7 s733x7_9
private theorem s733x4_9 : Sum (candidate 733) 769 770 3132 := join (a:=769) (n:=384) (m:=386) (z:=(-10693)) (w:=13825) s733x4_6 s733x6_9
private theorem s733x0_9 : Sum (candidate 733) 1 1538 (-2214) := join (a:=1) (n:=768) (m:=770) (z:=(-5346)) (w:=3132) s733x0_4 s733x4_9
private theorem p733x0_1 : Sum (page 733) 0 32 1256744 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x1_2 : Sum (page 733) 32 32 (-1012749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x2_3 : Sum (page 733) 64 32 (-1293993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x1_3 : Sum (page 733) 32 64 (-2306742) := join (a:=32) (n:=32) (m:=32) (z:=(-1012749)) (w:=(-1293993)) p733x1_2 p733x2_3
private theorem p733x0_3 : Sum (page 733) 0 96 (-1049998) := join (a:=0) (n:=32) (m:=64) (z:=1256744) (w:=(-2306742)) p733x0_1 p733x1_3
private theorem p733x3_4 : Sum (page 733) 96 32 917847 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x4_5 : Sum (page 733) 128 32 136383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x3_5 : Sum (page 733) 96 64 1054230 := join (a:=96) (n:=32) (m:=32) (z:=917847) (w:=136383) p733x3_4 p733x4_5
private theorem p733x5_6 : Sum (page 733) 160 32 44224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x6_7 : Sum (page 733) 192 32 (-597814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x5_7 : Sum (page 733) 160 64 (-553590) := join (a:=160) (n:=32) (m:=32) (z:=44224) (w:=(-597814)) p733x5_6 p733x6_7
private theorem p733x3_7 : Sum (page 733) 96 128 500640 := join (a:=96) (n:=64) (m:=64) (z:=1054230) (w:=(-553590)) p733x3_5 p733x5_7
private theorem p733x0_7 : Sum (page 733) 0 224 (-549358) := join (a:=0) (n:=96) (m:=128) (z:=(-1049998)) (w:=500640) p733x0_3 p733x3_7
private theorem p733x7_8 : Sum (page 733) 224 32 659886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x8_9 : Sum (page 733) 256 32 535547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x9_10 : Sum (page 733) 288 32 (-950679) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x8_10 : Sum (page 733) 256 64 (-415132) := join (a:=256) (n:=32) (m:=32) (z:=535547) (w:=(-950679)) p733x8_9 p733x9_10
private theorem p733x7_10 : Sum (page 733) 224 96 244754 := join (a:=224) (n:=32) (m:=64) (z:=659886) (w:=(-415132)) p733x7_8 p733x8_10
private theorem p733x10_11 : Sum (page 733) 320 32 (-306655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x11_12 : Sum (page 733) 352 32 571393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x10_12 : Sum (page 733) 320 64 264738 := join (a:=320) (n:=32) (m:=32) (z:=(-306655)) (w:=571393) p733x10_11 p733x11_12
private theorem p733x12_13 : Sum (page 733) 384 32 436746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x13_14 : Sum (page 733) 416 32 (-13570) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x12_14 : Sum (page 733) 384 64 423176 := join (a:=384) (n:=32) (m:=32) (z:=436746) (w:=(-13570)) p733x12_13 p733x13_14
private theorem p733x10_14 : Sum (page 733) 320 128 687914 := join (a:=320) (n:=64) (m:=64) (z:=264738) (w:=423176) p733x10_12 p733x12_14
private theorem p733x7_14 : Sum (page 733) 224 224 932668 := join (a:=224) (n:=96) (m:=128) (z:=244754) (w:=687914) p733x7_10 p733x10_14
private theorem p733x0_14 : Sum (page 733) 0 448 383310 := join (a:=0) (n:=224) (m:=224) (z:=(-549358)) (w:=932668) p733x0_7 p733x7_14
private theorem p733x14_15 : Sum (page 733) 448 32 (-303857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x15_16 : Sum (page 733) 480 32 (-386974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x16_17 : Sum (page 733) 512 32 330748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x15_17 : Sum (page 733) 480 64 (-56226) := join (a:=480) (n:=32) (m:=32) (z:=(-386974)) (w:=330748) p733x15_16 p733x16_17
private theorem p733x14_17 : Sum (page 733) 448 96 (-360083) := join (a:=448) (n:=32) (m:=64) (z:=(-303857)) (w:=(-56226)) p733x14_15 p733x15_17
private theorem p733x17_18 : Sum (page 733) 544 32 (-396606) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x18_19 : Sum (page 733) 576 32 (-7808) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x17_19 : Sum (page 733) 544 64 (-404414) := join (a:=544) (n:=32) (m:=32) (z:=(-396606)) (w:=(-7808)) p733x17_18 p733x18_19
private theorem p733x19_20 : Sum (page 733) 608 32 662888 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x20_21 : Sum (page 733) 640 32 57850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x19_21 : Sum (page 733) 608 64 720738 := join (a:=608) (n:=32) (m:=32) (z:=662888) (w:=57850) p733x19_20 p733x20_21
private theorem p733x17_21 : Sum (page 733) 544 128 316324 := join (a:=544) (n:=64) (m:=64) (z:=(-404414)) (w:=720738) p733x17_19 p733x19_21
private theorem p733x14_21 : Sum (page 733) 448 224 (-43759) := join (a:=448) (n:=96) (m:=128) (z:=(-360083)) (w:=316324) p733x14_17 p733x17_21
private theorem p733x21_22 : Sum (page 733) 672 32 (-82649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x22_23 : Sum (page 733) 704 32 (-44504) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x23_24 : Sum (page 733) 736 32 (-136096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x22_24 : Sum (page 733) 704 64 (-180600) := join (a:=704) (n:=32) (m:=32) (z:=(-44504)) (w:=(-136096)) p733x22_23 p733x23_24
private theorem p733x21_24 : Sum (page 733) 672 96 (-263249) := join (a:=672) (n:=32) (m:=64) (z:=(-82649)) (w:=(-180600)) p733x21_22 p733x22_24
private theorem p733x24_25 : Sum (page 733) 768 32 (-193134) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x25_26 : Sum (page 733) 800 32 (-138609) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x24_26 : Sum (page 733) 768 64 (-331743) := join (a:=768) (n:=32) (m:=32) (z:=(-193134)) (w:=(-138609)) p733x24_25 p733x25_26
private theorem p733x26_27 : Sum (page 733) 832 32 76219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x27_28 : Sum (page 733) 864 2 (-41573) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p733x26_28 : Sum (page 733) 832 34 34646 := join (a:=832) (n:=32) (m:=2) (z:=76219) (w:=(-41573)) p733x26_27 p733x27_28
private theorem p733x24_28 : Sum (page 733) 768 98 (-297097) := join (a:=768) (n:=64) (m:=34) (z:=(-331743)) (w:=34646) p733x24_26 p733x26_28
private theorem p733x21_28 : Sum (page 733) 672 194 (-560346) := join (a:=672) (n:=96) (m:=98) (z:=(-263249)) (w:=(-297097)) p733x21_24 p733x24_28
private theorem p733x14_28 : Sum (page 733) 448 418 (-604105) := join (a:=448) (n:=224) (m:=194) (z:=(-43759)) (w:=(-560346)) p733x14_21 p733x21_28
private theorem p733x0_28 : Sum (page 733) 0 866 (-220795) := join (a:=0) (n:=448) (m:=418) (z:=383310) (w:=(-604105)) p733x0_14 p733x14_28
private theorem r733 : Mixed 733 734 := rect_one (certify (K:=1538) (blocks:=866) (s:=(-2214)) (t:=(-220795)) (by decide +kernel) s733x0_9 p733x0_28 (by decide +kernel))
private theorem g733 : Mixed 734 739 := from_sparse (skip_interval (n:=5) (w:=0x20585c0602) (by decide +kernel))
private theorem s739x0_1 : Sum (candidate 739) 1 192 (-8799) := checked (by decide +kernel)
private theorem s739x1_2 : Sum (candidate 739) 193 192 16094 := checked (by decide +kernel)
private theorem s739x0_2 : Sum (candidate 739) 1 384 7295 := join (a:=1) (n:=192) (m:=192) (z:=(-8799)) (w:=16094) s739x0_1 s739x1_2
private theorem s739x2_3 : Sum (candidate 739) 385 192 6297 := checked (by decide +kernel)
private theorem s739x3_4 : Sum (candidate 739) 577 192 (-15774) := checked (by decide +kernel)
private theorem s739x2_4 : Sum (candidate 739) 385 384 (-9477) := join (a:=385) (n:=192) (m:=192) (z:=6297) (w:=(-15774)) s739x2_3 s739x3_4
private theorem s739x0_4 : Sum (candidate 739) 1 768 (-2182) := join (a:=1) (n:=384) (m:=384) (z:=7295) (w:=(-9477)) s739x0_2 s739x2_4
private theorem s739x4_5 : Sum (candidate 739) 769 192 2869 := checked (by decide +kernel)
private theorem s739x5_6 : Sum (candidate 739) 961 192 (-16796) := checked (by decide +kernel)
private theorem s739x4_6 : Sum (candidate 739) 769 384 (-13927) := join (a:=769) (n:=192) (m:=192) (z:=2869) (w:=(-16796)) s739x4_5 s739x5_6
private theorem s739x6_7 : Sum (candidate 739) 1153 192 29758 := checked (by decide +kernel)
private theorem s739x7_8 : Sum (candidate 739) 1345 187 (-16248) := checked (by decide +kernel)
private theorem s739x6_8 : Sum (candidate 739) 1153 379 13510 := join (a:=1153) (n:=192) (m:=187) (z:=29758) (w:=(-16248)) s739x6_7 s739x7_8
private theorem s739x4_8 : Sum (candidate 739) 769 763 (-417) := join (a:=769) (n:=384) (m:=379) (z:=(-13927)) (w:=13510) s739x4_6 s739x6_8
private theorem s739x0_8 : Sum (candidate 739) 1 1531 (-2599) := join (a:=1) (n:=768) (m:=763) (z:=(-2182)) (w:=(-417)) s739x0_4 s739x4_8
private theorem p739x0_1 : Sum (page 739) 0 32 1246566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x1_2 : Sum (page 739) 32 32 (-1004521) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x2_3 : Sum (page 739) 64 32 (-1283595) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x1_3 : Sum (page 739) 32 64 (-2288116) := join (a:=32) (n:=32) (m:=32) (z:=(-1004521)) (w:=(-1283595)) p739x1_2 p739x2_3
private theorem p739x0_3 : Sum (page 739) 0 96 (-1041550) := join (a:=0) (n:=32) (m:=64) (z:=1246566) (w:=(-2288116)) p739x0_1 p739x1_3
private theorem p739x3_4 : Sum (page 739) 96 32 910408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x4_5 : Sum (page 739) 128 32 135231 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x5_6 : Sum (page 739) 160 32 43878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x4_6 : Sum (page 739) 128 64 179109 := join (a:=128) (n:=32) (m:=32) (z:=135231) (w:=43878) p739x4_5 p739x5_6
private theorem p739x3_6 : Sum (page 739) 96 96 1089517 := join (a:=96) (n:=32) (m:=64) (z:=910408) (w:=179109) p739x3_4 p739x4_6
private theorem p739x0_6 : Sum (page 739) 0 192 47967 := join (a:=0) (n:=96) (m:=96) (z:=(-1041550)) (w:=1089517) p739x0_3 p739x3_6
private theorem p739x6_7 : Sum (page 739) 192 32 (-592992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x7_8 : Sum (page 739) 224 32 654565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x8_9 : Sum (page 739) 256 32 531253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x7_9 : Sum (page 739) 224 64 1185818 := join (a:=224) (n:=32) (m:=32) (z:=654565) (w:=531253) p739x7_8 p739x8_9
private theorem p739x6_9 : Sum (page 739) 192 96 592826 := join (a:=192) (n:=32) (m:=64) (z:=(-592992)) (w:=1185818) p739x6_7 p739x7_9
private theorem p739x9_10 : Sum (page 739) 288 32 (-943055) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x10_11 : Sum (page 739) 320 32 (-304198) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x9_11 : Sum (page 739) 288 64 (-1247253) := join (a:=288) (n:=32) (m:=32) (z:=(-943055)) (w:=(-304198)) p739x9_10 p739x10_11
private theorem p739x11_12 : Sum (page 739) 352 32 566692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x12_13 : Sum (page 739) 384 32 433239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x11_13 : Sum (page 739) 352 64 999931 := join (a:=352) (n:=32) (m:=32) (z:=566692) (w:=433239) p739x11_12 p739x12_13
private theorem p739x9_13 : Sum (page 739) 288 128 (-247322) := join (a:=288) (n:=64) (m:=64) (z:=(-1247253)) (w:=999931) p739x9_11 p739x11_13
private theorem p739x6_13 : Sum (page 739) 192 224 345504 := join (a:=192) (n:=96) (m:=128) (z:=592826) (w:=(-247322)) p739x6_9 p739x9_13
private theorem p739x0_13 : Sum (page 739) 0 416 393471 := join (a:=0) (n:=192) (m:=224) (z:=47967) (w:=345504) p739x0_6 p739x6_13
private theorem p739x13_14 : Sum (page 739) 416 32 (-13413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x14_15 : Sum (page 739) 448 32 (-301335) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x15_16 : Sum (page 739) 480 32 (-383849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x14_16 : Sum (page 739) 448 64 (-685184) := join (a:=448) (n:=32) (m:=32) (z:=(-301335)) (w:=(-383849)) p739x14_15 p739x15_16
private theorem p739x13_16 : Sum (page 739) 416 96 (-698597) := join (a:=416) (n:=32) (m:=64) (z:=(-13413)) (w:=(-685184)) p739x13_14 p739x14_16
private theorem p739x16_17 : Sum (page 739) 512 32 328069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x17_18 : Sum (page 739) 544 32 (-393373) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x16_18 : Sum (page 739) 512 64 (-65304) := join (a:=512) (n:=32) (m:=32) (z:=328069) (w:=(-393373)) p739x16_17 p739x17_18
private theorem p739x18_19 : Sum (page 739) 576 32 (-7827) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x19_20 : Sum (page 739) 608 32 657455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x18_20 : Sum (page 739) 576 64 649628 := join (a:=576) (n:=32) (m:=32) (z:=(-7827)) (w:=657455) p739x18_19 p739x19_20
private theorem p739x16_20 : Sum (page 739) 512 128 584324 := join (a:=512) (n:=64) (m:=64) (z:=(-65304)) (w:=649628) p739x16_18 p739x18_20
private theorem p739x13_20 : Sum (page 739) 416 224 (-114273) := join (a:=416) (n:=96) (m:=128) (z:=(-698597)) (w:=584324) p739x13_16 p739x16_20
private theorem p739x20_21 : Sum (page 739) 640 32 57452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x21_22 : Sum (page 739) 672 32 (-82044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x22_23 : Sum (page 739) 704 32 (-44214) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x21_23 : Sum (page 739) 672 64 (-126258) := join (a:=672) (n:=32) (m:=32) (z:=(-82044)) (w:=(-44214)) p739x21_22 p739x22_23
private theorem p739x20_23 : Sum (page 739) 640 96 (-68806) := join (a:=640) (n:=32) (m:=64) (z:=57452) (w:=(-126258)) p739x20_21 p739x21_23
private theorem p739x23_24 : Sum (page 739) 736 32 (-134975) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x24_25 : Sum (page 739) 768 32 (-191597) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x23_25 : Sum (page 739) 736 64 (-326572) := join (a:=736) (n:=32) (m:=32) (z:=(-134975)) (w:=(-191597)) p739x23_24 p739x24_25
private theorem p739x25_26 : Sum (page 739) 800 32 (-137511) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x26_27 : Sum (page 739) 832 31 66447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p739x25_27 : Sum (page 739) 800 63 (-71064) := join (a:=800) (n:=32) (m:=31) (z:=(-137511)) (w:=66447) p739x25_26 p739x26_27
private theorem p739x23_27 : Sum (page 739) 736 127 (-397636) := join (a:=736) (n:=64) (m:=63) (z:=(-326572)) (w:=(-71064)) p739x23_25 p739x25_27
private theorem p739x20_27 : Sum (page 739) 640 223 (-466442) := join (a:=640) (n:=96) (m:=127) (z:=(-68806)) (w:=(-397636)) p739x20_23 p739x23_27
private theorem p739x13_27 : Sum (page 739) 416 447 (-580715) := join (a:=416) (n:=224) (m:=223) (z:=(-114273)) (w:=(-466442)) p739x13_20 p739x20_27
private theorem p739x0_27 : Sum (page 739) 0 863 (-187244) := join (a:=0) (n:=416) (m:=447) (z:=393471) (w:=(-580715)) p739x0_13 p739x13_27
private theorem r739 : Mixed 739 740 := rect_one (certify (K:=1531) (blocks:=863) (s:=(-2599)) (t:=(-187244)) (by decide +kernel) s739x0_8 p739x0_27 (by decide +kernel))
private theorem g739 : Mixed 740 743 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s743x0_1 : Sum (candidate 743) 1 192 (-7741) := checked (by decide +kernel)
private theorem s743x1_2 : Sum (candidate 743) 193 192 15265 := checked (by decide +kernel)
private theorem s743x0_2 : Sum (candidate 743) 1 384 7524 := join (a:=1) (n:=192) (m:=192) (z:=(-7741)) (w:=15265) s743x0_1 s743x1_2
private theorem s743x2_3 : Sum (candidate 743) 385 192 6636 := checked (by decide +kernel)
private theorem s743x3_4 : Sum (candidate 743) 577 192 (-15306) := checked (by decide +kernel)
private theorem s743x2_4 : Sum (candidate 743) 385 384 (-8670) := join (a:=385) (n:=192) (m:=192) (z:=6636) (w:=(-15306)) s743x2_3 s743x3_4
private theorem s743x0_4 : Sum (candidate 743) 1 768 (-1146) := join (a:=1) (n:=384) (m:=384) (z:=7524) (w:=(-8670)) s743x0_2 s743x2_4
private theorem s743x4_5 : Sum (candidate 743) 769 192 816 := checked (by decide +kernel)
private theorem s743x5_6 : Sum (candidate 743) 961 192 (-15747) := checked (by decide +kernel)
private theorem s743x4_6 : Sum (candidate 743) 769 384 (-14931) := join (a:=769) (n:=192) (m:=192) (z:=816) (w:=(-15747)) s743x4_5 s743x5_6
private theorem s743x6_7 : Sum (candidate 743) 1153 192 31174 := checked (by decide +kernel)
private theorem s743x7_8 : Sum (candidate 743) 1345 184 (-18371) := checked (by decide +kernel)
private theorem s743x6_8 : Sum (candidate 743) 1153 376 12803 := join (a:=1153) (n:=192) (m:=184) (z:=31174) (w:=(-18371)) s743x6_7 s743x7_8
private theorem s743x4_8 : Sum (candidate 743) 769 760 (-2128) := join (a:=769) (n:=384) (m:=376) (z:=(-14931)) (w:=12803) s743x4_6 s743x6_8
private theorem s743x0_8 : Sum (candidate 743) 1 1528 (-3274) := join (a:=1) (n:=768) (m:=760) (z:=(-1146)) (w:=(-2128)) s743x0_4 s743x4_8
private theorem p743x0_1 : Sum (page 743) 0 32 1239872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x1_2 : Sum (page 743) 32 32 (-999086) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x2_3 : Sum (page 743) 64 32 (-1276636) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x1_3 : Sum (page 743) 32 64 (-2275722) := join (a:=32) (n:=32) (m:=32) (z:=(-999086)) (w:=(-1276636)) p743x1_2 p743x2_3
private theorem p743x0_3 : Sum (page 743) 0 96 (-1035850) := join (a:=0) (n:=32) (m:=64) (z:=1239872) (w:=(-2275722)) p743x0_1 p743x1_3
private theorem p743x3_4 : Sum (page 743) 96 32 905481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x4_5 : Sum (page 743) 128 32 134515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x5_6 : Sum (page 743) 160 32 43605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x4_6 : Sum (page 743) 128 64 178120 := join (a:=128) (n:=32) (m:=32) (z:=134515) (w:=43605) p743x4_5 p743x5_6
private theorem p743x3_6 : Sum (page 743) 96 96 1083601 := join (a:=96) (n:=32) (m:=64) (z:=905481) (w:=178120) p743x3_4 p743x4_6
private theorem p743x0_6 : Sum (page 743) 0 192 47751 := join (a:=0) (n:=96) (m:=96) (z:=(-1035850)) (w:=1083601) p743x0_3 p743x3_6
private theorem p743x6_7 : Sum (page 743) 192 32 (-589803) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x7_8 : Sum (page 743) 224 32 651085 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x8_9 : Sum (page 743) 256 32 528353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x7_9 : Sum (page 743) 224 64 1179438 := join (a:=224) (n:=32) (m:=32) (z:=651085) (w:=528353) p743x7_8 p743x8_9
private theorem p743x6_9 : Sum (page 743) 192 96 589635 := join (a:=192) (n:=32) (m:=64) (z:=(-589803)) (w:=1179438) p743x6_7 p743x7_9
private theorem p743x9_10 : Sum (page 743) 288 32 (-937951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x10_11 : Sum (page 743) 320 32 (-302603) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x9_11 : Sum (page 743) 288 64 (-1240554) := join (a:=288) (n:=32) (m:=32) (z:=(-937951)) (w:=(-302603)) p743x9_10 p743x10_11
private theorem p743x11_12 : Sum (page 743) 352 32 563630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x12_13 : Sum (page 743) 384 32 431044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x11_13 : Sum (page 743) 352 64 994674 := join (a:=352) (n:=32) (m:=32) (z:=563630) (w:=431044) p743x11_12 p743x12_13
private theorem p743x9_13 : Sum (page 743) 288 128 (-245880) := join (a:=288) (n:=64) (m:=64) (z:=(-1240554)) (w:=994674) p743x9_11 p743x11_13
private theorem p743x6_13 : Sum (page 743) 192 224 343755 := join (a:=192) (n:=96) (m:=128) (z:=589635) (w:=(-245880)) p743x6_9 p743x9_13
private theorem p743x0_13 : Sum (page 743) 0 416 391506 := join (a:=0) (n:=192) (m:=224) (z:=47751) (w:=343755) p743x0_6 p743x6_13
private theorem p743x13_14 : Sum (page 743) 416 32 (-13414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x14_15 : Sum (page 743) 448 32 (-299802) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x15_16 : Sum (page 743) 480 32 (-381793) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x14_16 : Sum (page 743) 448 64 (-681595) := join (a:=448) (n:=32) (m:=32) (z:=(-299802)) (w:=(-381793)) p743x14_15 p743x15_16
private theorem p743x13_16 : Sum (page 743) 416 96 (-695009) := join (a:=416) (n:=32) (m:=64) (z:=(-13414)) (w:=(-681595)) p743x13_14 p743x14_16
private theorem p743x16_17 : Sum (page 743) 512 32 326270 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x17_18 : Sum (page 743) 544 32 (-391348) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x16_18 : Sum (page 743) 512 64 (-65078) := join (a:=512) (n:=32) (m:=32) (z:=326270) (w:=(-391348)) p743x16_17 p743x17_18
private theorem p743x18_19 : Sum (page 743) 576 32 (-7748) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x19_20 : Sum (page 743) 608 32 653925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x18_20 : Sum (page 743) 576 64 646177 := join (a:=576) (n:=32) (m:=32) (z:=(-7748)) (w:=653925) p743x18_19 p743x19_20
private theorem p743x16_20 : Sum (page 743) 512 128 581099 := join (a:=512) (n:=64) (m:=64) (z:=(-65078)) (w:=646177) p743x16_18 p743x18_20
private theorem p743x13_20 : Sum (page 743) 416 224 (-113910) := join (a:=416) (n:=96) (m:=128) (z:=(-695009)) (w:=581099) p743x13_16 p743x16_20
private theorem p743x20_21 : Sum (page 743) 640 32 57069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x21_22 : Sum (page 743) 672 32 (-81558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x22_23 : Sum (page 743) 704 32 (-43994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x21_23 : Sum (page 743) 672 64 (-125552) := join (a:=672) (n:=32) (m:=32) (z:=(-81558)) (w:=(-43994)) p743x21_22 p743x22_23
private theorem p743x20_23 : Sum (page 743) 640 96 (-68483) := join (a:=640) (n:=32) (m:=64) (z:=57069) (w:=(-125552)) p743x20_21 p743x21_23
private theorem p743x23_24 : Sum (page 743) 736 32 (-134255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x24_25 : Sum (page 743) 768 32 (-190568) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x23_25 : Sum (page 743) 736 64 (-324823) := join (a:=736) (n:=32) (m:=32) (z:=(-134255)) (w:=(-190568)) p743x23_24 p743x24_25
private theorem p743x25_26 : Sum (page 743) 800 32 (-136763) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x26_27 : Sum (page 743) 832 28 17380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p743x25_27 : Sum (page 743) 800 60 (-119383) := join (a:=800) (n:=32) (m:=28) (z:=(-136763)) (w:=17380) p743x25_26 p743x26_27
private theorem p743x23_27 : Sum (page 743) 736 124 (-444206) := join (a:=736) (n:=64) (m:=60) (z:=(-324823)) (w:=(-119383)) p743x23_25 p743x25_27
private theorem p743x20_27 : Sum (page 743) 640 220 (-512689) := join (a:=640) (n:=96) (m:=124) (z:=(-68483)) (w:=(-444206)) p743x20_23 p743x23_27
private theorem p743x13_27 : Sum (page 743) 416 444 (-626599) := join (a:=416) (n:=224) (m:=220) (z:=(-113910)) (w:=(-512689)) p743x13_20 p743x20_27
private theorem p743x0_27 : Sum (page 743) 0 860 (-235093) := join (a:=0) (n:=416) (m:=444) (z:=391506) (w:=(-626599)) p743x0_13 p743x13_27
private theorem r743 : Mixed 743 744 := rect_one (certify (K:=1528) (blocks:=860) (s:=(-3274)) (t:=(-235093)) (by decide +kernel) s743x0_8 p743x0_27 (by decide +kernel))
private theorem g743 : Mixed 744 751 := from_sparse (skip_interval (n:=7) (w:=0x80e04048080a08) (by decide +kernel))
private theorem s751x0_1 : Sum (candidate 751) 1 192 (-9001) := checked (by decide +kernel)
private theorem s751x1_2 : Sum (candidate 751) 193 192 15437 := checked (by decide +kernel)
private theorem s751x0_2 : Sum (candidate 751) 1 384 6436 := join (a:=1) (n:=192) (m:=192) (z:=(-9001)) (w:=15437) s751x0_1 s751x1_2
private theorem s751x2_3 : Sum (candidate 751) 385 192 7178 := checked (by decide +kernel)
private theorem s751x3_4 : Sum (candidate 751) 577 192 (-11677) := checked (by decide +kernel)
private theorem s751x2_4 : Sum (candidate 751) 385 384 (-4499) := join (a:=385) (n:=192) (m:=192) (z:=7178) (w:=(-11677)) s751x2_3 s751x3_4
private theorem s751x0_4 : Sum (candidate 751) 1 768 1937 := join (a:=1) (n:=384) (m:=384) (z:=6436) (w:=(-4499)) s751x0_2 s751x2_4
private theorem s751x4_5 : Sum (candidate 751) 769 192 (-3200) := checked (by decide +kernel)
private theorem s751x5_6 : Sum (candidate 751) 961 192 (-14402) := checked (by decide +kernel)
private theorem s751x4_6 : Sum (candidate 751) 769 384 (-17602) := join (a:=769) (n:=192) (m:=192) (z:=(-3200)) (w:=(-14402)) s751x4_5 s751x5_6
private theorem s751x6_7 : Sum (candidate 751) 1153 192 34389 := checked (by decide +kernel)
private theorem s751x7_8 : Sum (candidate 751) 1345 175 (-22914) := checked (by decide +kernel)
private theorem s751x6_8 : Sum (candidate 751) 1153 367 11475 := join (a:=1153) (n:=192) (m:=175) (z:=34389) (w:=(-22914)) s751x6_7 s751x7_8
private theorem s751x4_8 : Sum (candidate 751) 769 751 (-6127) := join (a:=769) (n:=384) (m:=367) (z:=(-17602)) (w:=11475) s751x4_6 s751x6_8
private theorem s751x0_8 : Sum (candidate 751) 1 1519 (-4190) := join (a:=1) (n:=768) (m:=751) (z:=1937) (w:=(-6127)) s751x0_4 s751x4_8
private theorem p751x0_1 : Sum (page 751) 0 32 1226619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x1_2 : Sum (page 751) 32 32 (-988476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x2_3 : Sum (page 751) 64 32 (-1263049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x1_3 : Sum (page 751) 32 64 (-2251525) := join (a:=32) (n:=32) (m:=32) (z:=(-988476)) (w:=(-1263049)) p751x1_2 p751x2_3
private theorem p751x0_3 : Sum (page 751) 0 96 (-1024906) := join (a:=0) (n:=32) (m:=64) (z:=1226619) (w:=(-2251525)) p751x0_1 p751x1_3
private theorem p751x3_4 : Sum (page 751) 96 32 895917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x4_5 : Sum (page 751) 128 32 133102 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x5_6 : Sum (page 751) 160 32 43124 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x4_6 : Sum (page 751) 128 64 176226 := join (a:=128) (n:=32) (m:=32) (z:=133102) (w:=43124) p751x4_5 p751x5_6
private theorem p751x3_6 : Sum (page 751) 96 96 1072143 := join (a:=96) (n:=32) (m:=64) (z:=895917) (w:=176226) p751x3_4 p751x4_6
private theorem p751x0_6 : Sum (page 751) 0 192 47237 := join (a:=0) (n:=96) (m:=96) (z:=(-1024906)) (w:=1072143) p751x0_3 p751x3_6
private theorem p751x6_7 : Sum (page 751) 192 32 (-583559) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x7_8 : Sum (page 751) 224 32 644079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x8_9 : Sum (page 751) 256 32 522707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x7_9 : Sum (page 751) 224 64 1166786 := join (a:=224) (n:=32) (m:=32) (z:=644079) (w:=522707) p751x7_8 p751x8_9
private theorem p751x6_9 : Sum (page 751) 192 96 583227 := join (a:=192) (n:=32) (m:=64) (z:=(-583559)) (w:=1166786) p751x6_7 p751x7_9
private theorem p751x9_10 : Sum (page 751) 288 32 (-927997) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x10_11 : Sum (page 751) 320 32 (-299351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x9_11 : Sum (page 751) 288 64 (-1227348) := join (a:=288) (n:=32) (m:=32) (z:=(-927997)) (w:=(-299351)) p751x9_10 p751x10_11
private theorem p751x11_12 : Sum (page 751) 352 32 557726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x12_13 : Sum (page 751) 384 32 426295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x11_13 : Sum (page 751) 352 64 984021 := join (a:=352) (n:=32) (m:=32) (z:=557726) (w:=426295) p751x11_12 p751x12_13
private theorem p751x9_13 : Sum (page 751) 288 128 (-243327) := join (a:=288) (n:=64) (m:=64) (z:=(-1227348)) (w:=984021) p751x9_11 p751x11_13
private theorem p751x6_13 : Sum (page 751) 192 224 339900 := join (a:=192) (n:=96) (m:=128) (z:=583227) (w:=(-243327)) p751x6_9 p751x9_13
private theorem p751x0_13 : Sum (page 751) 0 416 387137 := join (a:=0) (n:=192) (m:=224) (z:=47237) (w:=339900) p751x0_6 p751x6_13
private theorem p751x13_14 : Sum (page 751) 416 32 (-13288) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x14_15 : Sum (page 751) 448 32 (-296487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x15_16 : Sum (page 751) 480 32 (-377695) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x14_16 : Sum (page 751) 448 64 (-674182) := join (a:=448) (n:=32) (m:=32) (z:=(-296487)) (w:=(-377695)) p751x14_15 p751x15_16
private theorem p751x13_16 : Sum (page 751) 416 96 (-687470) := join (a:=416) (n:=32) (m:=64) (z:=(-13288)) (w:=(-674182)) p751x13_14 p751x14_16
private theorem p751x16_17 : Sum (page 751) 512 32 322792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x17_18 : Sum (page 751) 544 32 (-387060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x16_18 : Sum (page 751) 512 64 (-64268) := join (a:=512) (n:=32) (m:=32) (z:=322792) (w:=(-387060)) p751x16_17 p751x17_18
private theorem p751x18_19 : Sum (page 751) 576 32 (-7631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x19_20 : Sum (page 751) 608 32 646953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x18_20 : Sum (page 751) 576 64 639322 := join (a:=576) (n:=32) (m:=32) (z:=(-7631)) (w:=646953) p751x18_19 p751x19_20
private theorem p751x16_20 : Sum (page 751) 512 128 575054 := join (a:=512) (n:=64) (m:=64) (z:=(-64268)) (w:=639322) p751x16_18 p751x18_20
private theorem p751x13_20 : Sum (page 751) 416 224 (-112416) := join (a:=416) (n:=96) (m:=128) (z:=(-687470)) (w:=575054) p751x13_16 p751x16_20
private theorem p751x20_21 : Sum (page 751) 640 32 56459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x21_22 : Sum (page 751) 672 32 (-80686) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x22_23 : Sum (page 751) 704 32 (-43511) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x21_23 : Sum (page 751) 672 64 (-124197) := join (a:=672) (n:=32) (m:=32) (z:=(-80686)) (w:=(-43511)) p751x21_22 p751x22_23
private theorem p751x20_23 : Sum (page 751) 640 96 (-67738) := join (a:=640) (n:=32) (m:=64) (z:=56459) (w:=(-124197)) p751x20_21 p751x21_23
private theorem p751x23_24 : Sum (page 751) 736 32 (-132866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x24_25 : Sum (page 751) 768 32 (-188624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x23_25 : Sum (page 751) 736 64 (-321490) := join (a:=736) (n:=32) (m:=32) (z:=(-132866)) (w:=(-188624)) p751x23_24 p751x24_25
private theorem p751x25_26 : Sum (page 751) 800 32 (-135370) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x26_27 : Sum (page 751) 832 24 12547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p751x25_27 : Sum (page 751) 800 56 (-122823) := join (a:=800) (n:=32) (m:=24) (z:=(-135370)) (w:=12547) p751x25_26 p751x26_27
private theorem p751x23_27 : Sum (page 751) 736 120 (-444313) := join (a:=736) (n:=64) (m:=56) (z:=(-321490)) (w:=(-122823)) p751x23_25 p751x25_27
private theorem p751x20_27 : Sum (page 751) 640 216 (-512051) := join (a:=640) (n:=96) (m:=120) (z:=(-67738)) (w:=(-444313)) p751x20_23 p751x23_27
private theorem p751x13_27 : Sum (page 751) 416 440 (-624467) := join (a:=416) (n:=224) (m:=216) (z:=(-112416)) (w:=(-512051)) p751x13_20 p751x20_27
private theorem p751x0_27 : Sum (page 751) 0 856 (-237330) := join (a:=0) (n:=416) (m:=440) (z:=387137) (w:=(-624467)) p751x0_13 p751x13_27
private theorem r751 : Mixed 751 752 := rect_one (certify (K:=1519) (blocks:=856) (s:=(-4190)) (t:=(-237330)) (by decide +kernel) s751x0_8 p751x0_27 (by decide +kernel))
private theorem g751 : Mixed 752 757 := from_sparse (skip_interval (n:=5) (w:=0x4028080610) (by decide +kernel))
private theorem s757x0_1 : Sum (candidate 757) 1 192 (-7936) := checked (by decide +kernel)
private theorem s757x1_2 : Sum (candidate 757) 193 192 12093 := checked (by decide +kernel)
private theorem s757x0_2 : Sum (candidate 757) 1 384 4157 := join (a:=1) (n:=192) (m:=192) (z:=(-7936)) (w:=12093) s757x0_1 s757x1_2
private theorem s757x2_3 : Sum (candidate 757) 385 192 8144 := checked (by decide +kernel)
private theorem s757x3_4 : Sum (candidate 757) 577 192 (-9380) := checked (by decide +kernel)
private theorem s757x2_4 : Sum (candidate 757) 385 384 (-1236) := join (a:=385) (n:=192) (m:=192) (z:=8144) (w:=(-9380)) s757x2_3 s757x3_4
private theorem s757x0_4 : Sum (candidate 757) 1 768 2921 := join (a:=1) (n:=384) (m:=384) (z:=4157) (w:=(-1236)) s757x0_2 s757x2_4
private theorem s757x4_5 : Sum (candidate 757) 769 192 (-5018) := checked (by decide +kernel)
private theorem s757x5_6 : Sum (candidate 757) 961 192 (-13287) := checked (by decide +kernel)
private theorem s757x4_6 : Sum (candidate 757) 769 384 (-18305) := join (a:=769) (n:=192) (m:=192) (z:=(-5018)) (w:=(-13287)) s757x4_5 s757x5_6
private theorem s757x6_7 : Sum (candidate 757) 1153 192 35464 := checked (by decide +kernel)
private theorem s757x7_8 : Sum (candidate 757) 1345 170 (-25248) := checked (by decide +kernel)
private theorem s757x6_8 : Sum (candidate 757) 1153 362 10216 := join (a:=1153) (n:=192) (m:=170) (z:=35464) (w:=(-25248)) s757x6_7 s757x7_8
private theorem s757x4_8 : Sum (candidate 757) 769 746 (-8089) := join (a:=769) (n:=384) (m:=362) (z:=(-18305)) (w:=10216) s757x4_6 s757x6_8
private theorem s757x0_8 : Sum (candidate 757) 1 1514 (-5168) := join (a:=1) (n:=768) (m:=746) (z:=2921) (w:=(-8089)) s757x0_4 s757x4_8
private theorem p757x0_1 : Sum (page 757) 0 32 1216927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x1_2 : Sum (page 757) 32 32 (-980645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x2_3 : Sum (page 757) 64 32 (-1253159) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x1_3 : Sum (page 757) 32 64 (-2233804) := join (a:=32) (n:=32) (m:=32) (z:=(-980645)) (w:=(-1253159)) p757x1_2 p757x2_3
private theorem p757x0_3 : Sum (page 757) 0 96 (-1016877) := join (a:=0) (n:=32) (m:=64) (z:=1216927) (w:=(-2233804)) p757x0_1 p757x1_3
private theorem p757x3_4 : Sum (page 757) 96 32 888751 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x4_5 : Sum (page 757) 128 32 132018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x5_6 : Sum (page 757) 160 32 42803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x4_6 : Sum (page 757) 128 64 174821 := join (a:=128) (n:=32) (m:=32) (z:=132018) (w:=42803) p757x4_5 p757x5_6
private theorem p757x3_6 : Sum (page 757) 96 96 1063572 := join (a:=96) (n:=32) (m:=64) (z:=888751) (w:=174821) p757x3_4 p757x4_6
private theorem p757x0_6 : Sum (page 757) 0 192 46695 := join (a:=0) (n:=96) (m:=96) (z:=(-1016877)) (w:=1063572) p757x0_3 p757x3_6
private theorem p757x6_7 : Sum (page 757) 192 32 (-578936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x7_8 : Sum (page 757) 224 32 639052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x8_9 : Sum (page 757) 256 32 518596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x7_9 : Sum (page 757) 224 64 1157648 := join (a:=224) (n:=32) (m:=32) (z:=639052) (w:=518596) p757x7_8 p757x8_9
private theorem p757x6_9 : Sum (page 757) 192 96 578712 := join (a:=192) (n:=32) (m:=64) (z:=(-578936)) (w:=1157648) p757x6_7 p757x7_9
private theorem p757x9_10 : Sum (page 757) 288 32 (-920594) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x10_11 : Sum (page 757) 320 32 (-296949) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x9_11 : Sum (page 757) 288 64 (-1217543) := join (a:=288) (n:=32) (m:=32) (z:=(-920594)) (w:=(-296949)) p757x9_10 p757x10_11
private theorem p757x11_12 : Sum (page 757) 352 32 553376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x12_13 : Sum (page 757) 384 32 422963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x11_13 : Sum (page 757) 352 64 976339 := join (a:=352) (n:=32) (m:=32) (z:=553376) (w:=422963) p757x11_12 p757x12_13
private theorem p757x9_13 : Sum (page 757) 288 128 (-241204) := join (a:=288) (n:=64) (m:=64) (z:=(-1217543)) (w:=976339) p757x9_11 p757x11_13
private theorem p757x6_13 : Sum (page 757) 192 224 337508 := join (a:=192) (n:=96) (m:=128) (z:=578712) (w:=(-241204)) p757x6_9 p757x9_13
private theorem p757x0_13 : Sum (page 757) 0 416 384203 := join (a:=0) (n:=192) (m:=224) (z:=46695) (w:=337508) p757x0_6 p757x6_13
private theorem p757x13_14 : Sum (page 757) 416 32 (-13209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x14_15 : Sum (page 757) 448 32 (-294171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x15_16 : Sum (page 757) 480 32 (-374652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x14_16 : Sum (page 757) 448 64 (-668823) := join (a:=448) (n:=32) (m:=32) (z:=(-294171)) (w:=(-374652)) p757x14_15 p757x15_16
private theorem p757x13_16 : Sum (page 757) 416 96 (-682032) := join (a:=416) (n:=32) (m:=64) (z:=(-13209)) (w:=(-668823)) p757x13_14 p757x14_16
private theorem p757x16_17 : Sum (page 757) 512 32 320298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x17_18 : Sum (page 757) 544 32 (-384063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x16_18 : Sum (page 757) 512 64 (-63765) := join (a:=512) (n:=32) (m:=32) (z:=320298) (w:=(-384063)) p757x16_17 p757x17_18
private theorem p757x18_19 : Sum (page 757) 576 32 (-7635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x19_20 : Sum (page 757) 608 32 641813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x18_20 : Sum (page 757) 576 64 634178 := join (a:=576) (n:=32) (m:=32) (z:=(-7635)) (w:=641813) p757x18_19 p757x19_20
private theorem p757x16_20 : Sum (page 757) 512 128 570413 := join (a:=512) (n:=64) (m:=64) (z:=(-63765)) (w:=634178) p757x16_18 p757x18_20
private theorem p757x13_20 : Sum (page 757) 416 224 (-111619) := join (a:=416) (n:=96) (m:=128) (z:=(-682032)) (w:=570413) p757x13_16 p757x16_20
private theorem p757x20_21 : Sum (page 757) 640 32 56123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x21_22 : Sum (page 757) 672 32 (-80014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x22_23 : Sum (page 757) 704 32 (-43186) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x21_23 : Sum (page 757) 672 64 (-123200) := join (a:=672) (n:=32) (m:=32) (z:=(-80014)) (w:=(-43186)) p757x21_22 p757x22_23
private theorem p757x20_23 : Sum (page 757) 640 96 (-67077) := join (a:=640) (n:=32) (m:=64) (z:=56123) (w:=(-123200)) p757x20_21 p757x21_23
private theorem p757x23_24 : Sum (page 757) 736 32 (-131822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x24_25 : Sum (page 757) 768 32 (-187056) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x23_25 : Sum (page 757) 736 64 (-318878) := join (a:=736) (n:=32) (m:=32) (z:=(-131822)) (w:=(-187056)) p757x23_24 p757x24_25
private theorem p757x25_26 : Sum (page 757) 800 32 (-134243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x26_27 : Sum (page 757) 832 20 90785 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p757x25_27 : Sum (page 757) 800 52 (-43458) := join (a:=800) (n:=32) (m:=20) (z:=(-134243)) (w:=90785) p757x25_26 p757x26_27
private theorem p757x23_27 : Sum (page 757) 736 116 (-362336) := join (a:=736) (n:=64) (m:=52) (z:=(-318878)) (w:=(-43458)) p757x23_25 p757x25_27
private theorem p757x20_27 : Sum (page 757) 640 212 (-429413) := join (a:=640) (n:=96) (m:=116) (z:=(-67077)) (w:=(-362336)) p757x20_23 p757x23_27
private theorem p757x13_27 : Sum (page 757) 416 436 (-541032) := join (a:=416) (n:=224) (m:=212) (z:=(-111619)) (w:=(-429413)) p757x13_20 p757x20_27
private theorem p757x0_27 : Sum (page 757) 0 852 (-156829) := join (a:=0) (n:=416) (m:=436) (z:=384203) (w:=(-541032)) p757x0_13 p757x13_27
private theorem r757 : Mixed 757 758 := rect_one (certify (K:=1514) (blocks:=852) (s:=(-5168)) (t:=(-156829)) (by decide +kernel) s757x0_8 p757x0_27 (by decide +kernel))
private theorem g757 : Mixed 758 761 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s761x0_1 : Sum (candidate 761) 1 192 (-8513) := checked (by decide +kernel)
private theorem s761x1_2 : Sum (candidate 761) 193 192 12053 := checked (by decide +kernel)
private theorem s761x0_2 : Sum (candidate 761) 1 384 3540 := join (a:=1) (n:=192) (m:=192) (z:=(-8513)) (w:=12053) s761x0_1 s761x1_2
private theorem s761x2_3 : Sum (candidate 761) 385 192 7874 := checked (by decide +kernel)
private theorem s761x3_4 : Sum (candidate 761) 577 192 (-8439) := checked (by decide +kernel)
private theorem s761x2_4 : Sum (candidate 761) 385 384 (-565) := join (a:=385) (n:=192) (m:=192) (z:=7874) (w:=(-8439)) s761x2_3 s761x3_4
private theorem s761x0_4 : Sum (candidate 761) 1 768 2975 := join (a:=1) (n:=384) (m:=384) (z:=3540) (w:=(-565)) s761x0_2 s761x2_4
private theorem s761x4_5 : Sum (candidate 761) 769 192 (-5534) := checked (by decide +kernel)
private theorem s761x5_6 : Sum (candidate 761) 961 192 (-12792) := checked (by decide +kernel)
private theorem s761x4_6 : Sum (candidate 761) 769 384 (-18326) := join (a:=769) (n:=192) (m:=192) (z:=(-5534)) (w:=(-12792)) s761x4_5 s761x5_6
private theorem s761x6_7 : Sum (candidate 761) 1153 192 36040 := checked (by decide +kernel)
private theorem s761x7_8 : Sum (candidate 761) 1345 165 (-26210) := checked (by decide +kernel)
private theorem s761x6_8 : Sum (candidate 761) 1153 357 9830 := join (a:=1153) (n:=192) (m:=165) (z:=36040) (w:=(-26210)) s761x6_7 s761x7_8
private theorem s761x4_8 : Sum (candidate 761) 769 741 (-8496) := join (a:=769) (n:=384) (m:=357) (z:=(-18326)) (w:=9830) s761x4_6 s761x6_8
private theorem s761x0_8 : Sum (candidate 761) 1 1509 (-5521) := join (a:=1) (n:=768) (m:=741) (z:=2975) (w:=(-8496)) s761x0_4 s761x4_8
private theorem p761x0_1 : Sum (page 761) 0 32 1210560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x1_2 : Sum (page 761) 32 32 (-975498) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x2_3 : Sum (page 761) 64 32 (-1246458) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x1_3 : Sum (page 761) 32 64 (-2221956) := join (a:=32) (n:=32) (m:=32) (z:=(-975498)) (w:=(-1246458)) p761x1_2 p761x2_3
private theorem p761x0_3 : Sum (page 761) 0 96 (-1011396) := join (a:=0) (n:=32) (m:=64) (z:=1210560) (w:=(-2221956)) p761x0_1 p761x1_3
private theorem p761x3_4 : Sum (page 761) 96 32 884108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x4_5 : Sum (page 761) 128 32 131330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x5_6 : Sum (page 761) 160 32 42603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x4_6 : Sum (page 761) 128 64 173933 := join (a:=128) (n:=32) (m:=32) (z:=131330) (w:=42603) p761x4_5 p761x5_6
private theorem p761x3_6 : Sum (page 761) 96 96 1058041 := join (a:=96) (n:=32) (m:=64) (z:=884108) (w:=173933) p761x3_4 p761x4_6
private theorem p761x0_6 : Sum (page 761) 0 192 46645 := join (a:=0) (n:=96) (m:=96) (z:=(-1011396)) (w:=1058041) p761x0_3 p761x3_6
private theorem p761x6_7 : Sum (page 761) 192 32 (-575889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x7_8 : Sum (page 761) 224 32 635651 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x8_9 : Sum (page 761) 256 32 515824 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x7_9 : Sum (page 761) 224 64 1151475 := join (a:=224) (n:=32) (m:=32) (z:=635651) (w:=515824) p761x7_8 p761x8_9
private theorem p761x6_9 : Sum (page 761) 192 96 575586 := join (a:=192) (n:=32) (m:=64) (z:=(-575889)) (w:=1151475) p761x6_7 p761x7_9
private theorem p761x9_10 : Sum (page 761) 288 32 (-915727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x10_11 : Sum (page 761) 320 32 (-295414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x9_11 : Sum (page 761) 288 64 (-1211141) := join (a:=288) (n:=32) (m:=32) (z:=(-915727)) (w:=(-295414)) p761x9_10 p761x10_11
private theorem p761x11_12 : Sum (page 761) 352 32 550448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x12_13 : Sum (page 761) 384 32 420727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x11_13 : Sum (page 761) 352 64 971175 := join (a:=352) (n:=32) (m:=32) (z:=550448) (w:=420727) p761x11_12 p761x12_13
private theorem p761x9_13 : Sum (page 761) 288 128 (-239966) := join (a:=288) (n:=64) (m:=64) (z:=(-1211141)) (w:=971175) p761x9_11 p761x11_13
private theorem p761x6_13 : Sum (page 761) 192 224 335620 := join (a:=192) (n:=96) (m:=128) (z:=575586) (w:=(-239966)) p761x6_9 p761x9_13
private theorem p761x0_13 : Sum (page 761) 0 416 382265 := join (a:=0) (n:=192) (m:=224) (z:=46645) (w:=335620) p761x0_6 p761x6_13
private theorem p761x13_14 : Sum (page 761) 416 32 (-13030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x14_15 : Sum (page 761) 448 32 (-292653) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x15_16 : Sum (page 761) 480 32 (-372757) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x14_16 : Sum (page 761) 448 64 (-665410) := join (a:=448) (n:=32) (m:=32) (z:=(-292653)) (w:=(-372757)) p761x14_15 p761x15_16
private theorem p761x13_16 : Sum (page 761) 416 96 (-678440) := join (a:=416) (n:=32) (m:=64) (z:=(-13030)) (w:=(-665410)) p761x13_14 p761x14_16
private theorem p761x16_17 : Sum (page 761) 512 32 318587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x17_18 : Sum (page 761) 544 32 (-382077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x16_18 : Sum (page 761) 512 64 (-63490) := join (a:=512) (n:=32) (m:=32) (z:=318587) (w:=(-382077)) p761x16_17 p761x17_18
private theorem p761x18_19 : Sum (page 761) 576 32 (-7460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x19_20 : Sum (page 761) 608 32 638417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x18_20 : Sum (page 761) 576 64 630957 := join (a:=576) (n:=32) (m:=32) (z:=(-7460)) (w:=638417) p761x18_19 p761x19_20
private theorem p761x16_20 : Sum (page 761) 512 128 567467 := join (a:=512) (n:=64) (m:=64) (z:=(-63490)) (w:=630957) p761x16_18 p761x18_20
private theorem p761x13_20 : Sum (page 761) 416 224 (-110973) := join (a:=416) (n:=96) (m:=128) (z:=(-678440)) (w:=567467) p761x13_16 p761x16_20
private theorem p761x20_21 : Sum (page 761) 640 32 55799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x21_22 : Sum (page 761) 672 32 (-79587) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x22_23 : Sum (page 761) 704 32 (-43013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x21_23 : Sum (page 761) 672 64 (-122600) := join (a:=672) (n:=32) (m:=32) (z:=(-79587)) (w:=(-43013)) p761x21_22 p761x22_23
private theorem p761x20_23 : Sum (page 761) 640 96 (-66801) := join (a:=640) (n:=32) (m:=64) (z:=55799) (w:=(-122600)) p761x20_21 p761x21_23
private theorem p761x23_24 : Sum (page 761) 736 32 (-131111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x24_25 : Sum (page 761) 768 32 (-186011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x23_25 : Sum (page 761) 736 64 (-317122) := join (a:=736) (n:=32) (m:=32) (z:=(-131111)) (w:=(-186011)) p761x23_24 p761x24_25
private theorem p761x25_26 : Sum (page 761) 800 32 (-133579) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x26_27 : Sum (page 761) 832 18 69143 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p761x25_27 : Sum (page 761) 800 50 (-64436) := join (a:=800) (n:=32) (m:=18) (z:=(-133579)) (w:=69143) p761x25_26 p761x26_27
private theorem p761x23_27 : Sum (page 761) 736 114 (-381558) := join (a:=736) (n:=64) (m:=50) (z:=(-317122)) (w:=(-64436)) p761x23_25 p761x25_27
private theorem p761x20_27 : Sum (page 761) 640 210 (-448359) := join (a:=640) (n:=96) (m:=114) (z:=(-66801)) (w:=(-381558)) p761x20_23 p761x23_27
private theorem p761x13_27 : Sum (page 761) 416 434 (-559332) := join (a:=416) (n:=224) (m:=210) (z:=(-110973)) (w:=(-448359)) p761x13_20 p761x20_27
private theorem p761x0_27 : Sum (page 761) 0 850 (-177067) := join (a:=0) (n:=416) (m:=434) (z:=382265) (w:=(-559332)) p761x0_13 p761x13_27
private theorem r761 : Mixed 761 762 := rect_one (certify (K:=1509) (blocks:=850) (s:=(-5521)) (t:=(-177067)) (by decide +kernel) s761x0_8 p761x0_27 (by decide +kernel))
private theorem g761 : Mixed 762 769 := from_sparse (skip_interval (n:=7) (w:=0xc1a02048100e02) (by decide +kernel))
private theorem s769x0_1 : Sum (candidate 769) 1 192 (-6818) := checked (by decide +kernel)
private theorem s769x1_2 : Sum (candidate 769) 193 192 9230 := checked (by decide +kernel)
private theorem s769x0_2 : Sum (candidate 769) 1 384 2412 := join (a:=1) (n:=192) (m:=192) (z:=(-6818)) (w:=9230) s769x0_1 s769x1_2
private theorem s769x2_3 : Sum (candidate 769) 385 192 7860 := checked (by decide +kernel)
private theorem s769x3_4 : Sum (candidate 769) 577 192 (-6197) := checked (by decide +kernel)
private theorem s769x2_4 : Sum (candidate 769) 385 384 1663 := join (a:=385) (n:=192) (m:=192) (z:=7860) (w:=(-6197)) s769x2_3 s769x3_4
private theorem s769x0_4 : Sum (candidate 769) 1 768 4075 := join (a:=1) (n:=384) (m:=384) (z:=2412) (w:=1663) s769x0_2 s769x2_4
private theorem s769x4_5 : Sum (candidate 769) 769 192 (-6297) := checked (by decide +kernel)
private theorem s769x5_6 : Sum (candidate 769) 961 192 (-12815) := checked (by decide +kernel)
private theorem s769x4_6 : Sum (candidate 769) 769 384 (-19112) := join (a:=769) (n:=192) (m:=192) (z:=(-6297)) (w:=(-12815)) s769x4_5 s769x5_6
private theorem s769x6_7 : Sum (candidate 769) 1153 192 35958 := checked (by decide +kernel)
private theorem s769x7_8 : Sum (candidate 769) 1345 157 (-27193) := checked (by decide +kernel)
private theorem s769x6_8 : Sum (candidate 769) 1153 349 8765 := join (a:=1153) (n:=192) (m:=157) (z:=35958) (w:=(-27193)) s769x6_7 s769x7_8
private theorem s769x4_8 : Sum (candidate 769) 769 733 (-10347) := join (a:=769) (n:=384) (m:=349) (z:=(-19112)) (w:=8765) s769x4_6 s769x6_8
private theorem s769x0_8 : Sum (candidate 769) 1 1501 (-6272) := join (a:=1) (n:=768) (m:=733) (z:=4075) (w:=(-10347)) s769x0_4 s769x4_8
private theorem p769x0_1 : Sum (page 769) 0 32 1197956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x1_2 : Sum (page 769) 32 32 (-965325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x2_3 : Sum (page 769) 64 32 (-1233535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x1_3 : Sum (page 769) 32 64 (-2198860) := join (a:=32) (n:=32) (m:=32) (z:=(-965325)) (w:=(-1233535)) p769x1_2 p769x2_3
private theorem p769x0_3 : Sum (page 769) 0 96 (-1000904) := join (a:=0) (n:=32) (m:=64) (z:=1197956) (w:=(-2198860)) p769x0_1 p769x1_3
private theorem p769x3_4 : Sum (page 769) 96 32 874905 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x4_5 : Sum (page 769) 128 32 130028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x5_6 : Sum (page 769) 160 32 42071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x4_6 : Sum (page 769) 128 64 172099 := join (a:=128) (n:=32) (m:=32) (z:=130028) (w:=42071) p769x4_5 p769x5_6
private theorem p769x3_6 : Sum (page 769) 96 96 1047004 := join (a:=96) (n:=32) (m:=64) (z:=874905) (w:=172099) p769x3_4 p769x4_6
private theorem p769x0_6 : Sum (page 769) 0 192 46100 := join (a:=0) (n:=96) (m:=96) (z:=(-1000904)) (w:=1047004) p769x0_3 p769x3_6
private theorem p769x6_7 : Sum (page 769) 192 32 (-569878) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x7_8 : Sum (page 769) 224 32 629028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x8_9 : Sum (page 769) 256 32 510408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x7_9 : Sum (page 769) 224 64 1139436 := join (a:=224) (n:=32) (m:=32) (z:=629028) (w:=510408) p769x7_8 p769x8_9
private theorem p769x6_9 : Sum (page 769) 192 96 569558 := join (a:=192) (n:=32) (m:=64) (z:=(-569878)) (w:=1139436) p769x6_7 p769x7_9
private theorem p769x9_10 : Sum (page 769) 288 32 (-906198) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x10_11 : Sum (page 769) 320 32 (-292265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x9_11 : Sum (page 769) 288 64 (-1198463) := join (a:=288) (n:=32) (m:=32) (z:=(-906198)) (w:=(-292265)) p769x9_10 p769x10_11
private theorem p769x11_12 : Sum (page 769) 352 32 544640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x12_13 : Sum (page 769) 384 32 416372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x11_13 : Sum (page 769) 352 64 961012 := join (a:=352) (n:=32) (m:=32) (z:=544640) (w:=416372) p769x11_12 p769x12_13
private theorem p769x9_13 : Sum (page 769) 288 128 (-237451) := join (a:=288) (n:=64) (m:=64) (z:=(-1198463)) (w:=961012) p769x9_11 p769x11_13
private theorem p769x6_13 : Sum (page 769) 192 224 332107 := join (a:=192) (n:=96) (m:=128) (z:=569558) (w:=(-237451)) p769x6_9 p769x9_13
private theorem p769x0_13 : Sum (page 769) 0 416 378207 := join (a:=0) (n:=192) (m:=224) (z:=46100) (w:=332107) p769x0_6 p769x6_13
private theorem p769x13_14 : Sum (page 769) 416 32 (-13023) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x14_15 : Sum (page 769) 448 32 (-289674) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x15_16 : Sum (page 769) 480 32 (-368935) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x14_16 : Sum (page 769) 448 64 (-658609) := join (a:=448) (n:=32) (m:=32) (z:=(-289674)) (w:=(-368935)) p769x14_15 p769x15_16
private theorem p769x13_16 : Sum (page 769) 416 96 (-671632) := join (a:=416) (n:=32) (m:=64) (z:=(-13023)) (w:=(-658609)) p769x13_14 p769x14_16
private theorem p769x16_17 : Sum (page 769) 512 32 315303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x17_18 : Sum (page 769) 544 32 (-378004) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x16_18 : Sum (page 769) 512 64 (-62701) := join (a:=512) (n:=32) (m:=32) (z:=315303) (w:=(-378004)) p769x16_17 p769x17_18
private theorem p769x18_19 : Sum (page 769) 576 32 (-7427) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x19_20 : Sum (page 769) 608 32 631788 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x18_20 : Sum (page 769) 576 64 624361 := join (a:=576) (n:=32) (m:=32) (z:=(-7427)) (w:=631788) p769x18_19 p769x19_20
private theorem p769x16_20 : Sum (page 769) 512 128 561660 := join (a:=512) (n:=64) (m:=64) (z:=(-62701)) (w:=624361) p769x16_18 p769x18_20
private theorem p769x13_20 : Sum (page 769) 416 224 (-109972) := join (a:=416) (n:=96) (m:=128) (z:=(-671632)) (w:=561660) p769x13_16 p769x16_20
private theorem p769x20_21 : Sum (page 769) 640 32 55194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x21_22 : Sum (page 769) 672 32 (-78861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x22_23 : Sum (page 769) 704 32 (-42447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x21_23 : Sum (page 769) 672 64 (-121308) := join (a:=672) (n:=32) (m:=32) (z:=(-78861)) (w:=(-42447)) p769x21_22 p769x22_23
private theorem p769x20_23 : Sum (page 769) 640 96 (-66114) := join (a:=640) (n:=32) (m:=64) (z:=55194) (w:=(-121308)) p769x20_21 p769x21_23
private theorem p769x23_24 : Sum (page 769) 736 32 (-129686) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x24_25 : Sum (page 769) 768 32 (-184141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x23_25 : Sum (page 769) 736 64 (-313827) := join (a:=736) (n:=32) (m:=32) (z:=(-129686)) (w:=(-184141)) p769x23_24 p769x24_25
private theorem p769x25_26 : Sum (page 769) 800 32 (-132208) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x26_27 : Sum (page 769) 832 14 38546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p769x25_27 : Sum (page 769) 800 46 (-93662) := join (a:=800) (n:=32) (m:=14) (z:=(-132208)) (w:=38546) p769x25_26 p769x26_27
private theorem p769x23_27 : Sum (page 769) 736 110 (-407489) := join (a:=736) (n:=64) (m:=46) (z:=(-313827)) (w:=(-93662)) p769x23_25 p769x25_27
private theorem p769x20_27 : Sum (page 769) 640 206 (-473603) := join (a:=640) (n:=96) (m:=110) (z:=(-66114)) (w:=(-407489)) p769x20_23 p769x23_27
private theorem p769x13_27 : Sum (page 769) 416 430 (-583575) := join (a:=416) (n:=224) (m:=206) (z:=(-109972)) (w:=(-473603)) p769x13_20 p769x20_27
private theorem p769x0_27 : Sum (page 769) 0 846 (-205368) := join (a:=0) (n:=416) (m:=430) (z:=378207) (w:=(-583575)) p769x0_13 p769x13_27
private theorem r769 : Mixed 769 770 := rect_one (certify (K:=1501) (blocks:=846) (s:=(-6272)) (t:=(-205368)) (by decide +kernel) s769x0_8 p769x0_27 (by decide +kernel))
private theorem g769 : Mixed 770 773 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s773x0_1 : Sum (candidate 773) 1 192 (-6793) := checked (by decide +kernel)
private theorem s773x1_2 : Sum (candidate 773) 193 192 8706 := checked (by decide +kernel)
private theorem s773x0_2 : Sum (candidate 773) 1 384 1913 := join (a:=1) (n:=192) (m:=192) (z:=(-6793)) (w:=8706) s773x0_1 s773x1_2
private theorem s773x2_3 : Sum (candidate 773) 385 192 7745 := checked (by decide +kernel)
private theorem s773x3_4 : Sum (candidate 773) 577 192 (-4795) := checked (by decide +kernel)
private theorem s773x2_4 : Sum (candidate 773) 385 384 2950 := join (a:=385) (n:=192) (m:=192) (z:=7745) (w:=(-4795)) s773x2_3 s773x3_4
private theorem s773x0_4 : Sum (candidate 773) 1 768 4863 := join (a:=1) (n:=384) (m:=384) (z:=1913) (w:=2950) s773x0_2 s773x2_4
private theorem s773x4_5 : Sum (candidate 773) 769 192 (-7370) := checked (by decide +kernel)
private theorem s773x5_6 : Sum (candidate 773) 961 192 (-12175) := checked (by decide +kernel)
private theorem s773x4_6 : Sum (candidate 773) 769 384 (-19545) := join (a:=769) (n:=192) (m:=192) (z:=(-7370)) (w:=(-12175)) s773x4_5 s773x5_6
private theorem s773x6_7 : Sum (candidate 773) 1153 192 35609 := checked (by decide +kernel)
private theorem s773x7_8 : Sum (candidate 773) 1345 154 (-27942) := checked (by decide +kernel)
private theorem s773x6_8 : Sum (candidate 773) 1153 346 7667 := join (a:=1153) (n:=192) (m:=154) (z:=35609) (w:=(-27942)) s773x6_7 s773x7_8
private theorem s773x4_8 : Sum (candidate 773) 769 730 (-11878) := join (a:=769) (n:=384) (m:=346) (z:=(-19545)) (w:=7667) s773x4_6 s773x6_8
private theorem s773x0_8 : Sum (candidate 773) 1 1498 (-7015) := join (a:=1) (n:=768) (m:=730) (z:=4863) (w:=(-11878)) s773x0_4 s773x4_8
private theorem p773x0_1 : Sum (page 773) 0 32 1191772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x1_2 : Sum (page 773) 32 32 (-960331) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x2_3 : Sum (page 773) 64 32 (-1227159) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x1_3 : Sum (page 773) 32 64 (-2187490) := join (a:=32) (n:=32) (m:=32) (z:=(-960331)) (w:=(-1227159)) p773x1_2 p773x2_3
private theorem p773x0_3 : Sum (page 773) 0 96 (-995718) := join (a:=0) (n:=32) (m:=64) (z:=1191772) (w:=(-2187490)) p773x0_1 p773x1_3
private theorem p773x3_4 : Sum (page 773) 96 32 870328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x4_5 : Sum (page 773) 128 32 129358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x5_6 : Sum (page 773) 160 32 41914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x4_6 : Sum (page 773) 128 64 171272 := join (a:=128) (n:=32) (m:=32) (z:=129358) (w:=41914) p773x4_5 p773x5_6
private theorem p773x3_6 : Sum (page 773) 96 96 1041600 := join (a:=96) (n:=32) (m:=64) (z:=870328) (w:=171272) p773x3_4 p773x4_6
private theorem p773x0_6 : Sum (page 773) 0 192 45882 := join (a:=0) (n:=96) (m:=96) (z:=(-995718)) (w:=1041600) p773x0_3 p773x3_6
private theorem p773x6_7 : Sum (page 773) 192 32 (-566949) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x7_8 : Sum (page 773) 224 32 625770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x8_9 : Sum (page 773) 256 32 507834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x7_9 : Sum (page 773) 224 64 1133604 := join (a:=224) (n:=32) (m:=32) (z:=625770) (w:=507834) p773x7_8 p773x8_9
private theorem p773x6_9 : Sum (page 773) 192 96 566655 := join (a:=192) (n:=32) (m:=64) (z:=(-566949)) (w:=1133604) p773x6_7 p773x7_9
private theorem p773x9_10 : Sum (page 773) 288 32 (-901571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x10_11 : Sum (page 773) 320 32 (-290791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x9_11 : Sum (page 773) 288 64 (-1192362) := join (a:=288) (n:=32) (m:=32) (z:=(-901571)) (w:=(-290791)) p773x9_10 p773x10_11
private theorem p773x11_12 : Sum (page 773) 352 32 541820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x12_13 : Sum (page 773) 384 32 414173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x11_13 : Sum (page 773) 352 64 955993 := join (a:=352) (n:=32) (m:=32) (z:=541820) (w:=414173) p773x11_12 p773x12_13
private theorem p773x9_13 : Sum (page 773) 288 128 (-236369) := join (a:=288) (n:=64) (m:=64) (z:=(-1192362)) (w:=955993) p773x9_11 p773x11_13
private theorem p773x6_13 : Sum (page 773) 192 224 330286 := join (a:=192) (n:=96) (m:=128) (z:=566655) (w:=(-236369)) p773x6_9 p773x9_13
private theorem p773x0_13 : Sum (page 773) 0 416 376168 := join (a:=0) (n:=192) (m:=224) (z:=45882) (w:=330286) p773x0_6 p773x6_13
private theorem p773x13_14 : Sum (page 773) 416 32 (-12864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x14_15 : Sum (page 773) 448 32 (-288111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x15_16 : Sum (page 773) 480 32 (-366927) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x14_16 : Sum (page 773) 448 64 (-655038) := join (a:=448) (n:=32) (m:=32) (z:=(-288111)) (w:=(-366927)) p773x14_15 p773x15_16
private theorem p773x13_16 : Sum (page 773) 416 96 (-667902) := join (a:=416) (n:=32) (m:=64) (z:=(-12864)) (w:=(-655038)) p773x13_14 p773x14_16
private theorem p773x16_17 : Sum (page 773) 512 32 313585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x17_18 : Sum (page 773) 544 32 (-376120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x16_18 : Sum (page 773) 512 64 (-62535) := join (a:=512) (n:=32) (m:=32) (z:=313585) (w:=(-376120)) p773x16_17 p773x17_18
private theorem p773x18_19 : Sum (page 773) 576 32 (-7377) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x19_20 : Sum (page 773) 608 32 628553 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x18_20 : Sum (page 773) 576 64 621176 := join (a:=576) (n:=32) (m:=32) (z:=(-7377)) (w:=628553) p773x18_19 p773x19_20
private theorem p773x16_20 : Sum (page 773) 512 128 558641 := join (a:=512) (n:=64) (m:=64) (z:=(-62535)) (w:=621176) p773x16_18 p773x18_20
private theorem p773x13_20 : Sum (page 773) 416 224 (-109261) := join (a:=416) (n:=96) (m:=128) (z:=(-667902)) (w:=558641) p773x13_16 p773x16_20
private theorem p773x20_21 : Sum (page 773) 640 32 54897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x21_22 : Sum (page 773) 672 32 (-78343) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x22_23 : Sum (page 773) 704 32 (-42211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x21_23 : Sum (page 773) 672 64 (-120554) := join (a:=672) (n:=32) (m:=32) (z:=(-78343)) (w:=(-42211)) p773x21_22 p773x22_23
private theorem p773x20_23 : Sum (page 773) 640 96 (-65657) := join (a:=640) (n:=32) (m:=64) (z:=54897) (w:=(-120554)) p773x20_21 p773x21_23
private theorem p773x23_24 : Sum (page 773) 736 32 (-129019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x24_25 : Sum (page 773) 768 32 (-183175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x23_25 : Sum (page 773) 736 64 (-312194) := join (a:=736) (n:=32) (m:=32) (z:=(-129019)) (w:=(-183175)) p773x23_24 p773x24_25
private theorem p773x25_26 : Sum (page 773) 800 32 (-131479) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x26_27 : Sum (page 773) 832 11 27735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p773x25_27 : Sum (page 773) 800 43 (-103744) := join (a:=800) (n:=32) (m:=11) (z:=(-131479)) (w:=27735) p773x25_26 p773x26_27
private theorem p773x23_27 : Sum (page 773) 736 107 (-415938) := join (a:=736) (n:=64) (m:=43) (z:=(-312194)) (w:=(-103744)) p773x23_25 p773x25_27
private theorem p773x20_27 : Sum (page 773) 640 203 (-481595) := join (a:=640) (n:=96) (m:=107) (z:=(-65657)) (w:=(-415938)) p773x20_23 p773x23_27
private theorem p773x13_27 : Sum (page 773) 416 427 (-590856) := join (a:=416) (n:=224) (m:=203) (z:=(-109261)) (w:=(-481595)) p773x13_20 p773x20_27
private theorem p773x0_27 : Sum (page 773) 0 843 (-214688) := join (a:=0) (n:=416) (m:=427) (z:=376168) (w:=(-590856)) p773x0_13 p773x13_27
private theorem r773 : Mixed 773 774 := rect_one (certify (K:=1498) (blocks:=843) (s:=(-7015)) (t:=(-214688)) (by decide +kernel) s773x0_8 p773x0_27 (by decide +kernel))
private theorem g773 : Mixed 774 787 := from_sparse (skip_interval (n:=13) (w:=0x2028403602058102602018203202) (by decide +kernel))
private theorem s787x0_1 : Sum (candidate 787) 1 192 (-4499) := checked (by decide +kernel)
private theorem s787x1_2 : Sum (candidate 787) 193 192 3199 := checked (by decide +kernel)
private theorem s787x0_2 : Sum (candidate 787) 1 384 (-1300) := join (a:=1) (n:=192) (m:=192) (z:=(-4499)) (w:=3199) s787x0_1 s787x1_2
private theorem s787x2_3 : Sum (candidate 787) 385 192 9376 := checked (by decide +kernel)
private theorem s787x3_4 : Sum (candidate 787) 577 192 (-1031) := checked (by decide +kernel)
private theorem s787x2_4 : Sum (candidate 787) 385 384 8345 := join (a:=385) (n:=192) (m:=192) (z:=9376) (w:=(-1031)) s787x2_3 s787x3_4
private theorem s787x0_4 : Sum (candidate 787) 1 768 7045 := join (a:=1) (n:=384) (m:=384) (z:=(-1300)) (w:=8345) s787x0_2 s787x2_4
private theorem s787x4_5 : Sum (candidate 787) 769 192 (-10599) := checked (by decide +kernel)
private theorem s787x5_6 : Sum (candidate 787) 961 192 (-9027) := checked (by decide +kernel)
private theorem s787x4_6 : Sum (candidate 787) 769 384 (-19626) := join (a:=769) (n:=192) (m:=192) (z:=(-10599)) (w:=(-9027)) s787x4_5 s787x5_6
private theorem s787x6_7 : Sum (candidate 787) 1153 192 31040 := checked (by decide +kernel)
private theorem s787x7_8 : Sum (candidate 787) 1345 140 (-26333) := checked (by decide +kernel)
private theorem s787x6_8 : Sum (candidate 787) 1153 332 4707 := join (a:=1153) (n:=192) (m:=140) (z:=31040) (w:=(-26333)) s787x6_7 s787x7_8
private theorem s787x4_8 : Sum (candidate 787) 769 716 (-14919) := join (a:=769) (n:=384) (m:=332) (z:=(-19626)) (w:=4707) s787x4_6 s787x6_8
private theorem s787x0_8 : Sum (candidate 787) 1 1484 (-7874) := join (a:=1) (n:=768) (m:=716) (z:=7045) (w:=(-14919)) s787x0_4 s787x4_8
private theorem p787x0_1 : Sum (page 787) 0 32 1170564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x1_2 : Sum (page 787) 32 32 (-943312) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x2_3 : Sum (page 787) 64 32 (-1205287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x1_3 : Sum (page 787) 32 64 (-2148599) := join (a:=32) (n:=32) (m:=32) (z:=(-943312)) (w:=(-1205287)) p787x1_2 p787x2_3
private theorem p787x0_3 : Sum (page 787) 0 96 (-978035) := join (a:=0) (n:=32) (m:=64) (z:=1170564) (w:=(-2148599)) p787x0_1 p787x1_3
private theorem p787x3_4 : Sum (page 787) 96 32 854837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x4_5 : Sum (page 787) 128 32 127022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x5_6 : Sum (page 787) 160 32 41162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x4_6 : Sum (page 787) 128 64 168184 := join (a:=128) (n:=32) (m:=32) (z:=127022) (w:=41162) p787x4_5 p787x5_6
private theorem p787x3_6 : Sum (page 787) 96 96 1023021 := join (a:=96) (n:=32) (m:=64) (z:=854837) (w:=168184) p787x3_4 p787x4_6
private theorem p787x0_6 : Sum (page 787) 0 192 44986 := join (a:=0) (n:=96) (m:=96) (z:=(-978035)) (w:=1023021) p787x0_3 p787x3_6
private theorem p787x6_7 : Sum (page 787) 192 32 (-556890) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x7_8 : Sum (page 787) 224 32 614640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x8_9 : Sum (page 787) 256 32 498809 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x7_9 : Sum (page 787) 224 64 1113449 := join (a:=224) (n:=32) (m:=32) (z:=614640) (w:=498809) p787x7_8 p787x8_9
private theorem p787x6_9 : Sum (page 787) 192 96 556559 := join (a:=192) (n:=32) (m:=64) (z:=(-556890)) (w:=1113449) p787x6_7 p787x7_9
private theorem p787x9_10 : Sum (page 787) 288 32 (-885559) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x10_11 : Sum (page 787) 320 32 (-285612) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x9_11 : Sum (page 787) 288 64 (-1171171) := join (a:=288) (n:=32) (m:=32) (z:=(-885559)) (w:=(-285612)) p787x9_10 p787x10_11
private theorem p787x11_12 : Sum (page 787) 352 32 532204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x12_13 : Sum (page 787) 384 32 406828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x11_13 : Sum (page 787) 352 64 939032 := join (a:=352) (n:=32) (m:=32) (z:=532204) (w:=406828) p787x11_12 p787x12_13
private theorem p787x9_13 : Sum (page 787) 288 128 (-232139) := join (a:=288) (n:=64) (m:=64) (z:=(-1171171)) (w:=939032) p787x9_11 p787x11_13
private theorem p787x6_13 : Sum (page 787) 192 224 324420 := join (a:=192) (n:=96) (m:=128) (z:=556559) (w:=(-232139)) p787x6_9 p787x9_13
private theorem p787x0_13 : Sum (page 787) 0 416 369406 := join (a:=0) (n:=192) (m:=224) (z:=44986) (w:=324420) p787x0_6 p787x6_13
private theorem p787x13_14 : Sum (page 787) 416 32 (-12692) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x14_15 : Sum (page 787) 448 32 (-283008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x15_16 : Sum (page 787) 480 32 (-360407) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x14_16 : Sum (page 787) 448 64 (-643415) := join (a:=448) (n:=32) (m:=32) (z:=(-283008)) (w:=(-360407)) p787x14_15 p787x15_16
private theorem p787x13_16 : Sum (page 787) 416 96 (-656107) := join (a:=416) (n:=32) (m:=64) (z:=(-12692)) (w:=(-643415)) p787x13_14 p787x14_16
private theorem p787x16_17 : Sum (page 787) 512 32 308067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x17_18 : Sum (page 787) 544 32 (-369466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x16_18 : Sum (page 787) 512 64 (-61399) := join (a:=512) (n:=32) (m:=32) (z:=308067) (w:=(-369466)) p787x16_17 p787x17_18
private theorem p787x18_19 : Sum (page 787) 576 32 (-7318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x19_20 : Sum (page 787) 608 32 617336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x18_20 : Sum (page 787) 576 64 610018 := join (a:=576) (n:=32) (m:=32) (z:=(-7318)) (w:=617336) p787x18_19 p787x19_20
private theorem p787x16_20 : Sum (page 787) 512 128 548619 := join (a:=512) (n:=64) (m:=64) (z:=(-61399)) (w:=610018) p787x16_18 p787x18_20
private theorem p787x13_20 : Sum (page 787) 416 224 (-107488) := join (a:=416) (n:=96) (m:=128) (z:=(-656107)) (w:=548619) p787x13_16 p787x16_20
private theorem p787x20_21 : Sum (page 787) 640 32 53873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x21_22 : Sum (page 787) 672 32 (-77007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x22_23 : Sum (page 787) 704 32 (-41542) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x21_23 : Sum (page 787) 672 64 (-118549) := join (a:=672) (n:=32) (m:=32) (z:=(-77007)) (w:=(-41542)) p787x21_22 p787x22_23
private theorem p787x20_23 : Sum (page 787) 640 96 (-64676) := join (a:=640) (n:=32) (m:=64) (z:=53873) (w:=(-118549)) p787x20_21 p787x21_23
private theorem p787x23_24 : Sum (page 787) 736 32 (-126800) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x24_25 : Sum (page 787) 768 32 (-179910) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x23_25 : Sum (page 787) 736 64 (-306710) := join (a:=736) (n:=32) (m:=32) (z:=(-126800)) (w:=(-179910)) p787x23_24 p787x24_25
private theorem p787x25_26 : Sum (page 787) 800 32 (-129196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x26_27 : Sum (page 787) 832 4 84783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p787x25_27 : Sum (page 787) 800 36 (-44413) := join (a:=800) (n:=32) (m:=4) (z:=(-129196)) (w:=84783) p787x25_26 p787x26_27
private theorem p787x23_27 : Sum (page 787) 736 100 (-351123) := join (a:=736) (n:=64) (m:=36) (z:=(-306710)) (w:=(-44413)) p787x23_25 p787x25_27
private theorem p787x20_27 : Sum (page 787) 640 196 (-415799) := join (a:=640) (n:=96) (m:=100) (z:=(-64676)) (w:=(-351123)) p787x20_23 p787x23_27
private theorem p787x13_27 : Sum (page 787) 416 420 (-523287) := join (a:=416) (n:=224) (m:=196) (z:=(-107488)) (w:=(-415799)) p787x13_20 p787x20_27
private theorem p787x0_27 : Sum (page 787) 0 836 (-153881) := join (a:=0) (n:=416) (m:=420) (z:=369406) (w:=(-523287)) p787x0_13 p787x13_27
private theorem r787 : Mixed 787 788 := rect_one (certify (K:=1484) (blocks:=836) (s:=(-7874)) (t:=(-153881)) (by decide +kernel) s787x0_8 p787x0_27 (by decide +kernel))
private theorem g787 : Mixed 788 797 := from_sparse (skip_interval (n:=9) (w:=0x4018081a08038080604) (by decide +kernel))
private theorem s797x0_1 : Sum (candidate 797) 1 192 (-1897) := checked (by decide +kernel)
private theorem s797x1_2 : Sum (candidate 797) 193 192 (-2109) := checked (by decide +kernel)
private theorem s797x0_2 : Sum (candidate 797) 1 384 (-4006) := join (a:=1) (n:=192) (m:=192) (z:=(-1897)) (w:=(-2109)) s797x0_1 s797x1_2
private theorem s797x2_3 : Sum (candidate 797) 385 192 9429 := checked (by decide +kernel)
private theorem s797x3_4 : Sum (candidate 797) 577 192 2346 := checked (by decide +kernel)
private theorem s797x2_4 : Sum (candidate 797) 385 384 11775 := join (a:=385) (n:=192) (m:=192) (z:=9429) (w:=2346) s797x2_3 s797x3_4
private theorem s797x0_4 : Sum (candidate 797) 1 768 7769 := join (a:=1) (n:=384) (m:=384) (z:=(-4006)) (w:=11775) s797x0_2 s797x2_4
private theorem s797x4_5 : Sum (candidate 797) 769 192 (-12637) := checked (by decide +kernel)
private theorem s797x5_6 : Sum (candidate 797) 961 192 (-5070) := checked (by decide +kernel)
private theorem s797x4_6 : Sum (candidate 797) 769 384 (-17707) := join (a:=769) (n:=192) (m:=192) (z:=(-12637)) (w:=(-5070)) s797x4_5 s797x5_6
private theorem s797x6_7 : Sum (candidate 797) 1153 192 23499 := checked (by decide +kernel)
private theorem s797x7_8 : Sum (candidate 797) 1345 130 (-23228) := checked (by decide +kernel)
private theorem s797x6_8 : Sum (candidate 797) 1153 322 271 := join (a:=1153) (n:=192) (m:=130) (z:=23499) (w:=(-23228)) s797x6_7 s797x7_8
private theorem s797x4_8 : Sum (candidate 797) 769 706 (-17436) := join (a:=769) (n:=384) (m:=322) (z:=(-17707)) (w:=271) s797x4_6 s797x6_8
private theorem s797x0_8 : Sum (candidate 797) 1 1474 (-9667) := join (a:=1) (n:=768) (m:=706) (z:=7769) (w:=(-17436)) s797x0_4 s797x4_8
private theorem p797x0_1 : Sum (page 797) 0 32 1155855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x1_2 : Sum (page 797) 32 32 (-931412) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x2_3 : Sum (page 797) 64 32 (-1190210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x1_3 : Sum (page 797) 32 64 (-2121622) := join (a:=32) (n:=32) (m:=32) (z:=(-931412)) (w:=(-1190210)) p797x1_2 p797x2_3
private theorem p797x0_3 : Sum (page 797) 0 96 (-965767) := join (a:=0) (n:=32) (m:=64) (z:=1155855) (w:=(-2121622)) p797x0_1 p797x1_3
private theorem p797x3_4 : Sum (page 797) 96 32 844123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x4_5 : Sum (page 797) 128 32 125492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x5_6 : Sum (page 797) 160 32 40687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x4_6 : Sum (page 797) 128 64 166179 := join (a:=128) (n:=32) (m:=32) (z:=125492) (w:=40687) p797x4_5 p797x5_6
private theorem p797x3_6 : Sum (page 797) 96 96 1010302 := join (a:=96) (n:=32) (m:=64) (z:=844123) (w:=166179) p797x3_4 p797x4_6
private theorem p797x0_6 : Sum (page 797) 0 192 44535 := join (a:=0) (n:=96) (m:=96) (z:=(-965767)) (w:=1010302) p797x0_3 p797x3_6
private theorem p797x6_7 : Sum (page 797) 192 32 (-549819) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x7_8 : Sum (page 797) 224 32 606908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x8_9 : Sum (page 797) 256 32 492544 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x7_9 : Sum (page 797) 224 64 1099452 := join (a:=224) (n:=32) (m:=32) (z:=606908) (w:=492544) p797x7_8 p797x8_9
private theorem p797x6_9 : Sum (page 797) 192 96 549633 := join (a:=192) (n:=32) (m:=64) (z:=(-549819)) (w:=1099452) p797x6_7 p797x7_9
private theorem p797x9_10 : Sum (page 797) 288 32 (-874441) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x10_11 : Sum (page 797) 320 32 (-281991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x9_11 : Sum (page 797) 288 64 (-1156432) := join (a:=288) (n:=32) (m:=32) (z:=(-874441)) (w:=(-281991)) p797x9_10 p797x10_11
private theorem p797x11_12 : Sum (page 797) 352 32 525546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x12_13 : Sum (page 797) 384 32 401780 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x11_13 : Sum (page 797) 352 64 927326 := join (a:=352) (n:=32) (m:=32) (z:=525546) (w:=401780) p797x11_12 p797x12_13
private theorem p797x9_13 : Sum (page 797) 288 128 (-229106) := join (a:=288) (n:=64) (m:=64) (z:=(-1156432)) (w:=927326) p797x9_11 p797x11_13
private theorem p797x6_13 : Sum (page 797) 192 224 320527 := join (a:=192) (n:=96) (m:=128) (z:=549633) (w:=(-229106)) p797x6_9 p797x9_13
private theorem p797x0_13 : Sum (page 797) 0 416 365062 := join (a:=0) (n:=192) (m:=224) (z:=44535) (w:=320527) p797x0_6 p797x6_13
private theorem p797x13_14 : Sum (page 797) 416 32 (-12515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x14_15 : Sum (page 797) 448 32 (-279343) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x15_16 : Sum (page 797) 480 32 (-355907) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x14_16 : Sum (page 797) 448 64 (-635250) := join (a:=448) (n:=32) (m:=32) (z:=(-279343)) (w:=(-355907)) p797x14_15 p797x15_16
private theorem p797x13_16 : Sum (page 797) 416 96 (-647765) := join (a:=416) (n:=32) (m:=64) (z:=(-12515)) (w:=(-635250)) p797x13_14 p797x14_16
private theorem p797x16_17 : Sum (page 797) 512 32 304204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x17_18 : Sum (page 797) 544 32 (-364794) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x18_19 : Sum (page 797) 576 32 (-7204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x17_19 : Sum (page 797) 544 64 (-371998) := join (a:=544) (n:=32) (m:=32) (z:=(-364794)) (w:=(-7204)) p797x17_18 p797x18_19
private theorem p797x16_19 : Sum (page 797) 512 96 (-67794) := join (a:=512) (n:=32) (m:=64) (z:=304204) (w:=(-371998)) p797x16_17 p797x17_19
private theorem p797x13_19 : Sum (page 797) 416 192 (-715559) := join (a:=416) (n:=96) (m:=96) (z:=(-647765)) (w:=(-67794)) p797x13_16 p797x16_19
private theorem p797x19_20 : Sum (page 797) 608 32 609634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x20_21 : Sum (page 797) 640 32 53217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x21_22 : Sum (page 797) 672 32 (-76054) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x20_22 : Sum (page 797) 640 64 (-22837) := join (a:=640) (n:=32) (m:=32) (z:=53217) (w:=(-76054)) p797x20_21 p797x21_22
private theorem p797x19_22 : Sum (page 797) 608 96 586797 := join (a:=608) (n:=32) (m:=64) (z:=609634) (w:=(-22837)) p797x19_20 p797x20_22
private theorem p797x22_23 : Sum (page 797) 704 32 (-40979) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x23_24 : Sum (page 797) 736 32 (-125165) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x22_24 : Sum (page 797) 704 64 (-166144) := join (a:=704) (n:=32) (m:=32) (z:=(-40979)) (w:=(-125165)) p797x22_23 p797x23_24
private theorem p797x24_25 : Sum (page 797) 768 32 (-177628) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x25_26 : Sum (page 797) 800 31 (-105434) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p797x24_26 : Sum (page 797) 768 63 (-283062) := join (a:=768) (n:=32) (m:=31) (z:=(-177628)) (w:=(-105434)) p797x24_25 p797x25_26
private theorem p797x22_26 : Sum (page 797) 704 127 (-449206) := join (a:=704) (n:=64) (m:=63) (z:=(-166144)) (w:=(-283062)) p797x22_24 p797x24_26
private theorem p797x19_26 : Sum (page 797) 608 223 137591 := join (a:=608) (n:=96) (m:=127) (z:=586797) (w:=(-449206)) p797x19_22 p797x22_26
private theorem p797x13_26 : Sum (page 797) 416 415 (-577968) := join (a:=416) (n:=192) (m:=223) (z:=(-715559)) (w:=137591) p797x13_19 p797x19_26
private theorem p797x0_26 : Sum (page 797) 0 831 (-212906) := join (a:=0) (n:=416) (m:=415) (z:=365062) (w:=(-577968)) p797x0_13 p797x13_26
private theorem r797 : Mixed 797 798 := rect_one (certify (K:=1474) (blocks:=831) (s:=(-9667)) (t:=(-212906)) (by decide +kernel) s797x0_8 p797x0_26 (by decide +kernel))
private theorem g797 : Mixed 798 809 := from_sparse (skip_interval (n:=11) (w:=0x200602028101602048642202) (by decide +kernel))
private theorem s809x0_1 : Sum (candidate 809) 1 192 590 := checked (by decide +kernel)
private theorem s809x1_2 : Sum (candidate 809) 193 192 (-8312) := checked (by decide +kernel)
private theorem s809x0_2 : Sum (candidate 809) 1 384 (-7722) := join (a:=1) (n:=192) (m:=192) (z:=590) (w:=(-8312)) s809x0_1 s809x1_2
private theorem s809x2_3 : Sum (candidate 809) 385 192 9705 := checked (by decide +kernel)
private theorem s809x3_4 : Sum (candidate 809) 577 192 8105 := checked (by decide +kernel)
private theorem s809x2_4 : Sum (candidate 809) 385 384 17810 := join (a:=385) (n:=192) (m:=192) (z:=9705) (w:=8105) s809x2_3 s809x3_4
private theorem s809x0_4 : Sum (candidate 809) 1 768 10088 := join (a:=1) (n:=384) (m:=384) (z:=(-7722)) (w:=17810) s809x0_2 s809x2_4
private theorem s809x4_5 : Sum (candidate 809) 769 192 (-16688) := checked (by decide +kernel)
private theorem s809x5_6 : Sum (candidate 809) 961 192 2279 := checked (by decide +kernel)
private theorem s809x4_6 : Sum (candidate 809) 769 384 (-14409) := join (a:=769) (n:=192) (m:=192) (z:=(-16688)) (w:=2279) s809x4_5 s809x5_6
private theorem s809x6_7 : Sum (candidate 809) 1153 192 12585 := checked (by decide +kernel)
private theorem s809x7_8 : Sum (candidate 809) 1345 119 (-19494) := checked (by decide +kernel)
private theorem s809x6_8 : Sum (candidate 809) 1153 311 (-6909) := join (a:=1153) (n:=192) (m:=119) (z:=12585) (w:=(-19494)) s809x6_7 s809x7_8
private theorem s809x4_8 : Sum (candidate 809) 769 695 (-21318) := join (a:=769) (n:=384) (m:=311) (z:=(-14409)) (w:=(-6909)) s809x4_6 s809x6_8
private theorem s809x0_8 : Sum (candidate 809) 1 1463 (-11230) := join (a:=1) (n:=768) (m:=695) (z:=10088) (w:=(-21318)) s809x0_4 s809x4_8
private theorem p809x0_1 : Sum (page 809) 0 32 1138715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x1_2 : Sum (page 809) 32 32 (-917647) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x2_3 : Sum (page 809) 64 32 (-1172495) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x1_3 : Sum (page 809) 32 64 (-2090142) := join (a:=32) (n:=32) (m:=32) (z:=(-917647)) (w:=(-1172495)) p809x1_2 p809x2_3
private theorem p809x0_3 : Sum (page 809) 0 96 (-951427) := join (a:=0) (n:=32) (m:=64) (z:=1138715) (w:=(-2090142)) p809x0_1 p809x1_3
private theorem p809x3_4 : Sum (page 809) 96 32 831663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x4_5 : Sum (page 809) 128 32 123521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x5_6 : Sum (page 809) 160 32 40052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x4_6 : Sum (page 809) 128 64 163573 := join (a:=128) (n:=32) (m:=32) (z:=123521) (w:=40052) p809x4_5 p809x5_6
private theorem p809x3_6 : Sum (page 809) 96 96 995236 := join (a:=96) (n:=32) (m:=64) (z:=831663) (w:=163573) p809x3_4 p809x4_6
private theorem p809x0_6 : Sum (page 809) 0 192 43809 := join (a:=0) (n:=96) (m:=96) (z:=(-951427)) (w:=995236) p809x0_3 p809x3_6
private theorem p809x6_7 : Sum (page 809) 192 32 (-541677) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x7_8 : Sum (page 809) 224 32 597840 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x8_9 : Sum (page 809) 256 32 485277 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x7_9 : Sum (page 809) 224 64 1083117 := join (a:=224) (n:=32) (m:=32) (z:=597840) (w:=485277) p809x7_8 p809x8_9
private theorem p809x6_9 : Sum (page 809) 192 96 541440 := join (a:=192) (n:=32) (m:=64) (z:=(-541677)) (w:=1083117) p809x6_7 p809x7_9
private theorem p809x9_10 : Sum (page 809) 288 32 (-861428) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x10_11 : Sum (page 809) 320 32 (-277873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x9_11 : Sum (page 809) 288 64 (-1139301) := join (a:=288) (n:=32) (m:=32) (z:=(-861428)) (w:=(-277873)) p809x9_10 p809x10_11
private theorem p809x11_12 : Sum (page 809) 352 32 517731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x12_13 : Sum (page 809) 384 32 395769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x11_13 : Sum (page 809) 352 64 913500 := join (a:=352) (n:=32) (m:=32) (z:=517731) (w:=395769) p809x11_12 p809x12_13
private theorem p809x9_13 : Sum (page 809) 288 128 (-225801) := join (a:=288) (n:=64) (m:=64) (z:=(-1139301)) (w:=913500) p809x9_11 p809x11_13
private theorem p809x6_13 : Sum (page 809) 192 224 315639 := join (a:=192) (n:=96) (m:=128) (z:=541440) (w:=(-225801)) p809x6_9 p809x9_13
private theorem p809x0_13 : Sum (page 809) 0 416 359448 := join (a:=0) (n:=192) (m:=224) (z:=43809) (w:=315639) p809x0_6 p809x6_13
private theorem p809x13_14 : Sum (page 809) 416 32 (-12214) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x14_15 : Sum (page 809) 448 32 (-275216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x15_16 : Sum (page 809) 480 32 (-350647) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x14_16 : Sum (page 809) 448 64 (-625863) := join (a:=448) (n:=32) (m:=32) (z:=(-275216)) (w:=(-350647)) p809x14_15 p809x15_16
private theorem p809x13_16 : Sum (page 809) 416 96 (-638077) := join (a:=416) (n:=32) (m:=64) (z:=(-12214)) (w:=(-625863)) p809x13_14 p809x14_16
private theorem p809x16_17 : Sum (page 809) 512 32 299640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x17_18 : Sum (page 809) 544 32 (-359338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x18_19 : Sum (page 809) 576 32 (-7106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x17_19 : Sum (page 809) 544 64 (-366444) := join (a:=544) (n:=32) (m:=32) (z:=(-359338)) (w:=(-7106)) p809x17_18 p809x18_19
private theorem p809x16_19 : Sum (page 809) 512 96 (-66804) := join (a:=512) (n:=32) (m:=64) (z:=299640) (w:=(-366444)) p809x16_17 p809x17_19
private theorem p809x13_19 : Sum (page 809) 416 192 (-704881) := join (a:=416) (n:=96) (m:=96) (z:=(-638077)) (w:=(-66804)) p809x13_16 p809x16_19
private theorem p809x19_20 : Sum (page 809) 608 32 600533 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x20_21 : Sum (page 809) 640 32 52501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x21_22 : Sum (page 809) 672 32 (-74906) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x20_22 : Sum (page 809) 640 64 (-22405) := join (a:=640) (n:=32) (m:=32) (z:=52501) (w:=(-74906)) p809x20_21 p809x21_22
private theorem p809x19_22 : Sum (page 809) 608 96 578128 := join (a:=608) (n:=32) (m:=64) (z:=600533) (w:=(-22405)) p809x19_20 p809x20_22
private theorem p809x22_23 : Sum (page 809) 704 32 (-40434) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x23_24 : Sum (page 809) 736 32 (-123337) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x22_24 : Sum (page 809) 704 64 (-163771) := join (a:=704) (n:=32) (m:=32) (z:=(-40434)) (w:=(-123337)) p809x22_23 p809x23_24
private theorem p809x24_25 : Sum (page 809) 768 32 (-174988) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x25_26 : Sum (page 809) 800 25 (-261622) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p809x24_26 : Sum (page 809) 768 57 (-436610) := join (a:=768) (n:=32) (m:=25) (z:=(-174988)) (w:=(-261622)) p809x24_25 p809x25_26
private theorem p809x22_26 : Sum (page 809) 704 121 (-600381) := join (a:=704) (n:=64) (m:=57) (z:=(-163771)) (w:=(-436610)) p809x22_24 p809x24_26
private theorem p809x19_26 : Sum (page 809) 608 217 (-22253) := join (a:=608) (n:=96) (m:=121) (z:=578128) (w:=(-600381)) p809x19_22 p809x22_26
private theorem p809x13_26 : Sum (page 809) 416 409 (-727134) := join (a:=416) (n:=192) (m:=217) (z:=(-704881)) (w:=(-22253)) p809x13_19 p809x19_26
private theorem p809x0_26 : Sum (page 809) 0 825 (-367686) := join (a:=0) (n:=416) (m:=409) (z:=359448) (w:=(-727134)) p809x0_13 p809x13_26
private theorem r809 : Mixed 809 810 := rect_one (certify (K:=1463) (blocks:=825) (s:=(-11230)) (t:=(-367686)) (by decide +kernel) s809x0_8 p809x0_26 (by decide +kernel))
private theorem g809 : Mixed 810 811 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s811x0_1 : Sum (candidate 811) 1 192 723 := checked (by decide +kernel)
private theorem s811x1_2 : Sum (candidate 811) 193 192 (-8295) := checked (by decide +kernel)
private theorem s811x0_2 : Sum (candidate 811) 1 384 (-7572) := join (a:=1) (n:=192) (m:=192) (z:=723) (w:=(-8295)) s811x0_1 s811x1_2
private theorem s811x2_3 : Sum (candidate 811) 385 192 9831 := checked (by decide +kernel)
private theorem s811x3_4 : Sum (candidate 811) 577 192 8123 := checked (by decide +kernel)
private theorem s811x2_4 : Sum (candidate 811) 385 384 17954 := join (a:=385) (n:=192) (m:=192) (z:=9831) (w:=8123) s811x2_3 s811x3_4
private theorem s811x0_4 : Sum (candidate 811) 1 768 10382 := join (a:=1) (n:=384) (m:=384) (z:=(-7572)) (w:=17954) s811x0_2 s811x2_4
private theorem s811x4_5 : Sum (candidate 811) 769 192 (-17351) := checked (by decide +kernel)
private theorem s811x5_6 : Sum (candidate 811) 961 192 3727 := checked (by decide +kernel)
private theorem s811x4_6 : Sum (candidate 811) 769 384 (-13624) := join (a:=769) (n:=192) (m:=192) (z:=(-17351)) (w:=3727) s811x4_5 s811x5_6
private theorem s811x6_7 : Sum (candidate 811) 1153 192 10873 := checked (by decide +kernel)
private theorem s811x7_8 : Sum (candidate 811) 1345 119 (-19458) := checked (by decide +kernel)
private theorem s811x6_8 : Sum (candidate 811) 1153 311 (-8585) := join (a:=1153) (n:=192) (m:=119) (z:=10873) (w:=(-19458)) s811x6_7 s811x7_8
private theorem s811x4_8 : Sum (candidate 811) 769 695 (-22209) := join (a:=769) (n:=384) (m:=311) (z:=(-13624)) (w:=(-8585)) s811x4_6 s811x6_8
private theorem s811x0_8 : Sum (candidate 811) 1 1463 (-11827) := join (a:=1) (n:=768) (m:=695) (z:=10382) (w:=(-22209)) s811x0_4 s811x4_8
private theorem p811x0_1 : Sum (page 811) 0 32 1135906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x1_2 : Sum (page 811) 32 32 (-915372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x2_3 : Sum (page 811) 64 32 (-1169619) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x1_3 : Sum (page 811) 32 64 (-2084991) := join (a:=32) (n:=32) (m:=32) (z:=(-915372)) (w:=(-1169619)) p811x1_2 p811x2_3
private theorem p811x0_3 : Sum (page 811) 0 96 (-949085) := join (a:=0) (n:=32) (m:=64) (z:=1135906) (w:=(-2084991)) p811x0_1 p811x1_3
private theorem p811x3_4 : Sum (page 811) 96 32 829627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x4_5 : Sum (page 811) 128 32 123312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x5_6 : Sum (page 811) 160 32 39982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x4_6 : Sum (page 811) 128 64 163294 := join (a:=128) (n:=32) (m:=32) (z:=123312) (w:=39982) p811x4_5 p811x5_6
private theorem p811x3_6 : Sum (page 811) 96 96 992921 := join (a:=96) (n:=32) (m:=64) (z:=829627) (w:=163294) p811x3_4 p811x4_6
private theorem p811x0_6 : Sum (page 811) 0 192 43836 := join (a:=0) (n:=96) (m:=96) (z:=(-949085)) (w:=992921) p811x0_3 p811x3_6
private theorem p811x6_7 : Sum (page 811) 192 32 (-540355) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x7_8 : Sum (page 811) 224 32 596427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x8_9 : Sum (page 811) 256 32 484084 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x7_9 : Sum (page 811) 224 64 1080511 := join (a:=224) (n:=32) (m:=32) (z:=596427) (w:=484084) p811x7_8 p811x8_9
private theorem p811x6_9 : Sum (page 811) 192 96 540156 := join (a:=192) (n:=32) (m:=64) (z:=(-540355)) (w:=1080511) p811x6_7 p811x7_9
private theorem p811x9_10 : Sum (page 811) 288 32 (-859368) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x10_11 : Sum (page 811) 320 32 (-277262) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x9_11 : Sum (page 811) 288 64 (-1136630) := join (a:=288) (n:=32) (m:=32) (z:=(-859368)) (w:=(-277262)) p811x9_10 p811x10_11
private theorem p811x11_12 : Sum (page 811) 352 32 516459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x12_13 : Sum (page 811) 384 32 394825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x11_13 : Sum (page 811) 352 64 911284 := join (a:=352) (n:=32) (m:=32) (z:=516459) (w:=394825) p811x11_12 p811x12_13
private theorem p811x9_13 : Sum (page 811) 288 128 (-225346) := join (a:=288) (n:=64) (m:=64) (z:=(-1136630)) (w:=911284) p811x9_11 p811x11_13
private theorem p811x6_13 : Sum (page 811) 192 224 314810 := join (a:=192) (n:=96) (m:=128) (z:=540156) (w:=(-225346)) p811x6_9 p811x9_13
private theorem p811x0_13 : Sum (page 811) 0 416 358646 := join (a:=0) (n:=192) (m:=224) (z:=43836) (w:=314810) p811x0_6 p811x6_13
private theorem p811x13_14 : Sum (page 811) 416 32 (-12222) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x14_15 : Sum (page 811) 448 32 (-274633) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x15_16 : Sum (page 811) 480 32 (-349735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x14_16 : Sum (page 811) 448 64 (-624368) := join (a:=448) (n:=32) (m:=32) (z:=(-274633)) (w:=(-349735)) p811x14_15 p811x15_16
private theorem p811x13_16 : Sum (page 811) 416 96 (-636590) := join (a:=416) (n:=32) (m:=64) (z:=(-12222)) (w:=(-624368)) p811x13_14 p811x14_16
private theorem p811x16_17 : Sum (page 811) 512 32 298992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x17_18 : Sum (page 811) 544 32 (-358506) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x18_19 : Sum (page 811) 576 32 (-7109) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x17_19 : Sum (page 811) 544 64 (-365615) := join (a:=544) (n:=32) (m:=32) (z:=(-358506)) (w:=(-7109)) p811x17_18 p811x18_19
private theorem p811x16_19 : Sum (page 811) 512 96 (-66623) := join (a:=512) (n:=32) (m:=64) (z:=298992) (w:=(-365615)) p811x16_17 p811x17_19
private theorem p811x13_19 : Sum (page 811) 416 192 (-703213) := join (a:=416) (n:=96) (m:=96) (z:=(-636590)) (w:=(-66623)) p811x13_16 p811x16_19
private theorem p811x19_20 : Sum (page 811) 608 32 599075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x20_21 : Sum (page 811) 640 32 52263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x21_22 : Sum (page 811) 672 32 (-74670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x20_22 : Sum (page 811) 640 64 (-22407) := join (a:=640) (n:=32) (m:=32) (z:=52263) (w:=(-74670)) p811x20_21 p811x21_22
private theorem p811x19_22 : Sum (page 811) 608 96 576668 := join (a:=608) (n:=32) (m:=64) (z:=599075) (w:=(-22407)) p811x19_20 p811x20_22
private theorem p811x22_23 : Sum (page 811) 704 32 (-40390) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x23_24 : Sum (page 811) 736 32 (-123061) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x22_24 : Sum (page 811) 704 64 (-163451) := join (a:=704) (n:=32) (m:=32) (z:=(-40390)) (w:=(-123061)) p811x22_23 p811x23_24
private theorem p811x24_25 : Sum (page 811) 768 32 (-174623) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x25_26 : Sum (page 811) 800 23 (-148465) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p811x24_26 : Sum (page 811) 768 55 (-323088) := join (a:=768) (n:=32) (m:=23) (z:=(-174623)) (w:=(-148465)) p811x24_25 p811x25_26
private theorem p811x22_26 : Sum (page 811) 704 119 (-486539) := join (a:=704) (n:=64) (m:=55) (z:=(-163451)) (w:=(-323088)) p811x22_24 p811x24_26
private theorem p811x19_26 : Sum (page 811) 608 215 90129 := join (a:=608) (n:=96) (m:=119) (z:=576668) (w:=(-486539)) p811x19_22 p811x22_26
private theorem p811x13_26 : Sum (page 811) 416 407 (-613084) := join (a:=416) (n:=192) (m:=215) (z:=(-703213)) (w:=90129) p811x13_19 p811x19_26
private theorem p811x0_26 : Sum (page 811) 0 823 (-254438) := join (a:=0) (n:=416) (m:=407) (z:=358646) (w:=(-613084)) p811x0_13 p811x13_26
private theorem r811 : Mixed 811 812 := rect_one (certify (K:=1463) (blocks:=823) (s:=(-11827)) (t:=(-254438)) (by decide +kernel) s811x0_8 p811x0_26 (by decide +kernel))
private theorem g811 : Mixed 812 821 := from_sparse (skip_interval (n:=9) (w:=0x4048082610028080604) (by decide +kernel))
private theorem s821x0_1 : Sum (candidate 821) 1 192 1715 := checked (by decide +kernel)
private theorem s821x1_2 : Sum (candidate 821) 193 192 (-11080) := checked (by decide +kernel)
private theorem s821x0_2 : Sum (candidate 821) 1 384 (-9365) := join (a:=1) (n:=192) (m:=192) (z:=1715) (w:=(-11080)) s821x0_1 s821x1_2
private theorem s821x2_3 : Sum (candidate 821) 385 192 7898 := checked (by decide +kernel)
private theorem s821x3_4 : Sum (candidate 821) 577 192 13060 := checked (by decide +kernel)
private theorem s821x2_4 : Sum (candidate 821) 385 384 20958 := join (a:=385) (n:=192) (m:=192) (z:=7898) (w:=13060) s821x2_3 s821x3_4
private theorem s821x0_4 : Sum (candidate 821) 1 768 11593 := join (a:=1) (n:=384) (m:=384) (z:=(-9365)) (w:=20958) s821x0_2 s821x2_4
private theorem s821x4_5 : Sum (candidate 821) 769 192 (-20258) := checked (by decide +kernel)
private theorem s821x5_6 : Sum (candidate 821) 961 192 10586 := checked (by decide +kernel)
private theorem s821x4_6 : Sum (candidate 821) 769 384 (-9672) := join (a:=769) (n:=192) (m:=192) (z:=(-20258)) (w:=10586) s821x4_5 s821x5_6
private theorem s821x6_7 : Sum (candidate 821) 1153 192 2047 := checked (by decide +kernel)
private theorem s821x7_8 : Sum (candidate 821) 1345 110 (-17131) := checked (by decide +kernel)
private theorem s821x6_8 : Sum (candidate 821) 1153 302 (-15084) := join (a:=1153) (n:=192) (m:=110) (z:=2047) (w:=(-17131)) s821x6_7 s821x7_8
private theorem s821x4_8 : Sum (candidate 821) 769 686 (-24756) := join (a:=769) (n:=384) (m:=302) (z:=(-9672)) (w:=(-15084)) s821x4_6 s821x6_8
private theorem s821x0_8 : Sum (candidate 821) 1 1454 (-13163) := join (a:=1) (n:=768) (m:=686) (z:=11593) (w:=(-24756)) s821x0_4 s821x4_8
private theorem p821x0_1 : Sum (page 821) 0 32 1122027 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x1_2 : Sum (page 821) 32 32 (-904177) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x2_3 : Sum (page 821) 64 32 (-1155406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x1_3 : Sum (page 821) 32 64 (-2059583) := join (a:=32) (n:=32) (m:=32) (z:=(-904177)) (w:=(-1155406)) p821x1_2 p821x2_3
private theorem p821x0_3 : Sum (page 821) 0 96 (-937556) := join (a:=0) (n:=32) (m:=64) (z:=1122027) (w:=(-2059583)) p821x0_1 p821x1_3
private theorem p821x3_4 : Sum (page 821) 96 32 819465 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x4_5 : Sum (page 821) 128 32 121688 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x5_6 : Sum (page 821) 160 32 39474 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x4_6 : Sum (page 821) 128 64 161162 := join (a:=128) (n:=32) (m:=32) (z:=121688) (w:=39474) p821x4_5 p821x5_6
private theorem p821x3_6 : Sum (page 821) 96 96 980627 := join (a:=96) (n:=32) (m:=64) (z:=819465) (w:=161162) p821x3_4 p821x4_6
private theorem p821x0_6 : Sum (page 821) 0 192 43071 := join (a:=0) (n:=96) (m:=96) (z:=(-937556)) (w:=980627) p821x0_3 p821x3_6
private theorem p821x6_7 : Sum (page 821) 192 32 (-533749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x7_8 : Sum (page 821) 224 32 589234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x8_9 : Sum (page 821) 256 32 478211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x7_9 : Sum (page 821) 224 64 1067445 := join (a:=224) (n:=32) (m:=32) (z:=589234) (w:=478211) p821x7_8 p821x8_9
private theorem p821x6_9 : Sum (page 821) 192 96 533696 := join (a:=192) (n:=32) (m:=64) (z:=(-533749)) (w:=1067445) p821x6_7 p821x7_9
private theorem p821x9_10 : Sum (page 821) 288 32 (-848773) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x10_11 : Sum (page 821) 320 32 (-273815) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x9_11 : Sum (page 821) 288 64 (-1122588) := join (a:=288) (n:=32) (m:=32) (z:=(-848773)) (w:=(-273815)) p821x9_10 p821x10_11
private theorem p821x11_12 : Sum (page 821) 352 32 510154 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x12_13 : Sum (page 821) 384 32 390009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x11_13 : Sum (page 821) 352 64 900163 := join (a:=352) (n:=32) (m:=32) (z:=510154) (w:=390009) p821x11_12 p821x12_13
private theorem p821x9_13 : Sum (page 821) 288 128 (-222425) := join (a:=288) (n:=64) (m:=64) (z:=(-1122588)) (w:=900163) p821x9_11 p821x11_13
private theorem p821x6_13 : Sum (page 821) 192 224 311271 := join (a:=192) (n:=96) (m:=128) (z:=533696) (w:=(-222425)) p821x6_9 p821x9_13
private theorem p821x0_13 : Sum (page 821) 0 416 354342 := join (a:=0) (n:=192) (m:=224) (z:=43071) (w:=311271) p821x0_6 p821x6_13
private theorem p821x13_14 : Sum (page 821) 416 32 (-12125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x14_15 : Sum (page 821) 448 32 (-271265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x15_16 : Sum (page 821) 480 32 (-345525) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x14_16 : Sum (page 821) 448 64 (-616790) := join (a:=448) (n:=32) (m:=32) (z:=(-271265)) (w:=(-345525)) p821x14_15 p821x15_16
private theorem p821x13_16 : Sum (page 821) 416 96 (-628915) := join (a:=416) (n:=32) (m:=64) (z:=(-12125)) (w:=(-616790)) p821x13_14 p821x14_16
private theorem p821x16_17 : Sum (page 821) 512 32 295326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x17_18 : Sum (page 821) 544 32 (-354118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x18_19 : Sum (page 821) 576 32 (-6986) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x17_19 : Sum (page 821) 544 64 (-361104) := join (a:=544) (n:=32) (m:=32) (z:=(-354118)) (w:=(-6986)) p821x17_18 p821x18_19
private theorem p821x16_19 : Sum (page 821) 512 96 (-65778) := join (a:=512) (n:=32) (m:=64) (z:=295326) (w:=(-361104)) p821x16_17 p821x17_19
private theorem p821x13_19 : Sum (page 821) 416 192 (-694693) := join (a:=416) (n:=96) (m:=96) (z:=(-628915)) (w:=(-65778)) p821x13_16 p821x16_19
private theorem p821x19_20 : Sum (page 821) 608 32 591853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x20_21 : Sum (page 821) 640 32 51698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x21_22 : Sum (page 821) 672 32 (-73853) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x20_22 : Sum (page 821) 640 64 (-22155) := join (a:=640) (n:=32) (m:=32) (z:=51698) (w:=(-73853)) p821x20_21 p821x21_22
private theorem p821x19_22 : Sum (page 821) 608 96 569698 := join (a:=608) (n:=32) (m:=64) (z:=591853) (w:=(-22155)) p821x19_20 p821x20_22
private theorem p821x22_23 : Sum (page 821) 704 32 (-39814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x23_24 : Sum (page 821) 736 32 (-121561) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x22_24 : Sum (page 821) 704 64 (-161375) := join (a:=704) (n:=32) (m:=32) (z:=(-39814)) (w:=(-121561)) p821x22_23 p821x23_24
private theorem p821x24_25 : Sum (page 821) 768 32 (-172528) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x25_26 : Sum (page 821) 800 18 (-109104) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p821x24_26 : Sum (page 821) 768 50 (-281632) := join (a:=768) (n:=32) (m:=18) (z:=(-172528)) (w:=(-109104)) p821x24_25 p821x25_26
private theorem p821x22_26 : Sum (page 821) 704 114 (-443007) := join (a:=704) (n:=64) (m:=50) (z:=(-161375)) (w:=(-281632)) p821x22_24 p821x24_26
private theorem p821x19_26 : Sum (page 821) 608 210 126691 := join (a:=608) (n:=96) (m:=114) (z:=569698) (w:=(-443007)) p821x19_22 p821x22_26
private theorem p821x13_26 : Sum (page 821) 416 402 (-568002) := join (a:=416) (n:=192) (m:=210) (z:=(-694693)) (w:=126691) p821x13_19 p821x19_26
private theorem p821x0_26 : Sum (page 821) 0 818 (-213660) := join (a:=0) (n:=416) (m:=402) (z:=354342) (w:=(-568002)) p821x0_13 p821x13_26
private theorem r821 : Mixed 821 822 := rect_one (certify (K:=1454) (blocks:=818) (s:=(-13163)) (t:=(-213660)) (by decide +kernel) s821x0_8 p821x0_26 (by decide +kernel))
private theorem g821 : Mixed 822 823 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s823x0_1 : Sum (candidate 823) 1 192 1980 := checked (by decide +kernel)
private theorem s823x1_2 : Sum (candidate 823) 193 192 (-11134) := checked (by decide +kernel)
private theorem s823x0_2 : Sum (candidate 823) 1 384 (-9154) := join (a:=1) (n:=192) (m:=192) (z:=1980) (w:=(-11134)) s823x0_1 s823x1_2
private theorem s823x2_3 : Sum (candidate 823) 385 192 7478 := checked (by decide +kernel)
private theorem s823x3_4 : Sum (candidate 823) 577 192 13192 := checked (by decide +kernel)
private theorem s823x2_4 : Sum (candidate 823) 385 384 20670 := join (a:=385) (n:=192) (m:=192) (z:=7478) (w:=13192) s823x2_3 s823x3_4
private theorem s823x0_4 : Sum (candidate 823) 1 768 11516 := join (a:=1) (n:=384) (m:=384) (z:=(-9154)) (w:=20670) s823x0_2 s823x2_4
private theorem s823x4_5 : Sum (candidate 823) 769 192 (-20887) := checked (by decide +kernel)
private theorem s823x5_6 : Sum (candidate 823) 961 192 12326 := checked (by decide +kernel)
private theorem s823x4_6 : Sum (candidate 823) 769 384 (-8561) := join (a:=769) (n:=192) (m:=192) (z:=(-20887)) (w:=12326) s823x4_5 s823x5_6
private theorem s823x6_7 : Sum (candidate 823) 1153 192 509 := checked (by decide +kernel)
private theorem s823x7_8 : Sum (candidate 823) 1345 108 (-16899) := checked (by decide +kernel)
private theorem s823x6_8 : Sum (candidate 823) 1153 300 (-16390) := join (a:=1153) (n:=192) (m:=108) (z:=509) (w:=(-16899)) s823x6_7 s823x7_8
private theorem s823x4_8 : Sum (candidate 823) 769 684 (-24951) := join (a:=769) (n:=384) (m:=300) (z:=(-8561)) (w:=(-16390)) s823x4_6 s823x6_8
private theorem s823x0_8 : Sum (candidate 823) 1 1452 (-13435) := join (a:=1) (n:=768) (m:=684) (z:=11516) (w:=(-24951)) s823x0_4 s823x4_8
private theorem p823x0_1 : Sum (page 823) 0 32 1119364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x1_2 : Sum (page 823) 32 32 (-902007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x2_3 : Sum (page 823) 64 32 (-1152601) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x1_3 : Sum (page 823) 32 64 (-2054608) := join (a:=32) (n:=32) (m:=32) (z:=(-902007)) (w:=(-1152601)) p823x1_2 p823x2_3
private theorem p823x0_3 : Sum (page 823) 0 96 (-935244) := join (a:=0) (n:=32) (m:=64) (z:=1119364) (w:=(-2054608)) p823x0_1 p823x1_3
private theorem p823x3_4 : Sum (page 823) 96 32 817466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x4_5 : Sum (page 823) 128 32 121483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x5_6 : Sum (page 823) 160 32 39332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x4_6 : Sum (page 823) 128 64 160815 := join (a:=128) (n:=32) (m:=32) (z:=121483) (w:=39332) p823x4_5 p823x5_6
private theorem p823x3_6 : Sum (page 823) 96 96 978281 := join (a:=96) (n:=32) (m:=64) (z:=817466) (w:=160815) p823x3_4 p823x4_6
private theorem p823x0_6 : Sum (page 823) 0 192 43037 := join (a:=0) (n:=96) (m:=96) (z:=(-935244)) (w:=978281) p823x0_3 p823x3_6
private theorem p823x6_7 : Sum (page 823) 192 32 (-532453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x7_8 : Sum (page 823) 224 32 587726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x8_9 : Sum (page 823) 256 32 476997 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x7_9 : Sum (page 823) 224 64 1064723 := join (a:=224) (n:=32) (m:=32) (z:=587726) (w:=476997) p823x7_8 p823x8_9
private theorem p823x6_9 : Sum (page 823) 192 96 532270 := join (a:=192) (n:=32) (m:=64) (z:=(-532453)) (w:=1064723) p823x6_7 p823x7_9
private theorem p823x9_10 : Sum (page 823) 288 32 (-846759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x10_11 : Sum (page 823) 320 32 (-273141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x9_11 : Sum (page 823) 288 64 (-1119900) := join (a:=288) (n:=32) (m:=32) (z:=(-846759)) (w:=(-273141)) p823x9_10 p823x10_11
private theorem p823x11_12 : Sum (page 823) 352 32 508991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x12_13 : Sum (page 823) 384 32 389063 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x11_13 : Sum (page 823) 352 64 898054 := join (a:=352) (n:=32) (m:=32) (z:=508991) (w:=389063) p823x11_12 p823x12_13
private theorem p823x9_13 : Sum (page 823) 288 128 (-221846) := join (a:=288) (n:=64) (m:=64) (z:=(-1119900)) (w:=898054) p823x9_11 p823x11_13
private theorem p823x6_13 : Sum (page 823) 192 224 310424 := join (a:=192) (n:=96) (m:=128) (z:=532270) (w:=(-221846)) p823x6_9 p823x9_13
private theorem p823x0_13 : Sum (page 823) 0 416 353461 := join (a:=0) (n:=192) (m:=224) (z:=43037) (w:=310424) p823x0_6 p823x6_13
private theorem p823x13_14 : Sum (page 823) 416 32 (-12088) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x14_15 : Sum (page 823) 448 32 (-270555) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x15_16 : Sum (page 823) 480 32 (-344668) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x14_16 : Sum (page 823) 448 64 (-615223) := join (a:=448) (n:=32) (m:=32) (z:=(-270555)) (w:=(-344668)) p823x14_15 p823x15_16
private theorem p823x13_16 : Sum (page 823) 416 96 (-627311) := join (a:=416) (n:=32) (m:=64) (z:=(-12088)) (w:=(-615223)) p823x13_14 p823x14_16
private theorem p823x16_17 : Sum (page 823) 512 32 294566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x17_18 : Sum (page 823) 544 32 (-353302) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x18_19 : Sum (page 823) 576 32 (-6944) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x17_19 : Sum (page 823) 544 64 (-360246) := join (a:=544) (n:=32) (m:=32) (z:=(-353302)) (w:=(-6944)) p823x17_18 p823x18_19
private theorem p823x16_19 : Sum (page 823) 512 96 (-65680) := join (a:=512) (n:=32) (m:=64) (z:=294566) (w:=(-360246)) p823x16_17 p823x17_19
private theorem p823x13_19 : Sum (page 823) 416 192 (-692991) := join (a:=416) (n:=96) (m:=96) (z:=(-627311)) (w:=(-65680)) p823x13_16 p823x16_19
private theorem p823x19_20 : Sum (page 823) 608 32 590253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x20_21 : Sum (page 823) 640 32 51604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x21_22 : Sum (page 823) 672 32 (-73642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x20_22 : Sum (page 823) 640 64 (-22038) := join (a:=640) (n:=32) (m:=32) (z:=51604) (w:=(-73642)) p823x20_21 p823x21_22
private theorem p823x19_22 : Sum (page 823) 608 96 568215 := join (a:=608) (n:=32) (m:=64) (z:=590253) (w:=(-22038)) p823x19_20 p823x20_22
private theorem p823x22_23 : Sum (page 823) 704 32 (-39693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x23_24 : Sum (page 823) 736 32 (-121260) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x22_24 : Sum (page 823) 704 64 (-160953) := join (a:=704) (n:=32) (m:=32) (z:=(-39693)) (w:=(-121260)) p823x22_23 p823x23_24
private theorem p823x24_25 : Sum (page 823) 768 32 (-172017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x25_26 : Sum (page 823) 800 17 (-127667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p823x24_26 : Sum (page 823) 768 49 (-299684) := join (a:=768) (n:=32) (m:=17) (z:=(-172017)) (w:=(-127667)) p823x24_25 p823x25_26
private theorem p823x22_26 : Sum (page 823) 704 113 (-460637) := join (a:=704) (n:=64) (m:=49) (z:=(-160953)) (w:=(-299684)) p823x22_24 p823x24_26
private theorem p823x19_26 : Sum (page 823) 608 209 107578 := join (a:=608) (n:=96) (m:=113) (z:=568215) (w:=(-460637)) p823x19_22 p823x22_26
private theorem p823x13_26 : Sum (page 823) 416 401 (-585413) := join (a:=416) (n:=192) (m:=209) (z:=(-692991)) (w:=107578) p823x13_19 p823x19_26
private theorem p823x0_26 : Sum (page 823) 0 817 (-231952) := join (a:=0) (n:=416) (m:=401) (z:=353461) (w:=(-585413)) p823x0_13 p823x13_26
private theorem r823 : Mixed 823 824 := rect_one (certify (K:=1452) (blocks:=817) (s:=(-13435)) (t:=(-231952)) (by decide +kernel) s823x0_8 p823x0_26 (by decide +kernel))
private theorem g823 : Mixed 824 827 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s827x0_1 : Sum (candidate 827) 1 192 2875 := checked (by decide +kernel)
private theorem s827x1_2 : Sum (candidate 827) 193 192 (-11970) := checked (by decide +kernel)
private theorem s827x0_2 : Sum (candidate 827) 1 384 (-9095) := join (a:=1) (n:=192) (m:=192) (z:=2875) (w:=(-11970)) s827x0_1 s827x1_2
private theorem s827x2_3 : Sum (candidate 827) 385 192 5912 := checked (by decide +kernel)
private theorem s827x3_4 : Sum (candidate 827) 577 192 14783 := checked (by decide +kernel)
private theorem s827x2_4 : Sum (candidate 827) 385 384 20695 := join (a:=385) (n:=192) (m:=192) (z:=5912) (w:=14783) s827x2_3 s827x3_4
private theorem s827x0_4 : Sum (candidate 827) 1 768 11600 := join (a:=1) (n:=384) (m:=384) (z:=(-9095)) (w:=20695) s827x0_2 s827x2_4
private theorem s827x4_5 : Sum (candidate 827) 769 192 (-21490) := checked (by decide +kernel)
private theorem s827x5_6 : Sum (candidate 827) 961 192 14576 := checked (by decide +kernel)
private theorem s827x4_6 : Sum (candidate 827) 769 384 (-6914) := join (a:=769) (n:=192) (m:=192) (z:=(-21490)) (w:=14576) s827x4_5 s827x5_6
private theorem s827x6_7 : Sum (candidate 827) 1153 192 (-2707) := checked (by decide +kernel)
private theorem s827x7_8 : Sum (candidate 827) 1345 104 (-15907) := checked (by decide +kernel)
private theorem s827x6_8 : Sum (candidate 827) 1153 296 (-18614) := join (a:=1153) (n:=192) (m:=104) (z:=(-2707)) (w:=(-15907)) s827x6_7 s827x7_8
private theorem s827x4_8 : Sum (candidate 827) 769 680 (-25528) := join (a:=769) (n:=384) (m:=296) (z:=(-6914)) (w:=(-18614)) s827x4_6 s827x6_8
private theorem s827x0_8 : Sum (candidate 827) 1 1448 (-13928) := join (a:=1) (n:=768) (m:=680) (z:=11600) (w:=(-25528)) s827x0_4 s827x4_8
private theorem p827x0_1 : Sum (page 827) 0 32 1113950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x1_2 : Sum (page 827) 32 32 (-897664) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x2_3 : Sum (page 827) 64 32 (-1147016) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x1_3 : Sum (page 827) 32 64 (-2044680) := join (a:=32) (n:=32) (m:=32) (z:=(-897664)) (w:=(-1147016)) p827x1_2 p827x2_3
private theorem p827x0_3 : Sum (page 827) 0 96 (-930730) := join (a:=0) (n:=32) (m:=64) (z:=1113950) (w:=(-2044680)) p827x0_1 p827x1_3
private theorem p827x3_4 : Sum (page 827) 96 32 813526 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x4_5 : Sum (page 827) 128 32 120912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x5_6 : Sum (page 827) 160 32 39062 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x4_6 : Sum (page 827) 128 64 159974 := join (a:=128) (n:=32) (m:=32) (z:=120912) (w:=39062) p827x4_5 p827x5_6
private theorem p827x3_6 : Sum (page 827) 96 96 973500 := join (a:=96) (n:=32) (m:=64) (z:=813526) (w:=159974) p827x3_4 p827x4_6
private theorem p827x0_6 : Sum (page 827) 0 192 42770 := join (a:=0) (n:=96) (m:=96) (z:=(-930730)) (w:=973500) p827x0_3 p827x3_6
private theorem p827x6_7 : Sum (page 827) 192 32 (-529920) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x7_8 : Sum (page 827) 224 32 584919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x8_9 : Sum (page 827) 256 32 474641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x7_9 : Sum (page 827) 224 64 1059560 := join (a:=224) (n:=32) (m:=32) (z:=584919) (w:=474641) p827x7_8 p827x8_9
private theorem p827x6_9 : Sum (page 827) 192 96 529640 := join (a:=192) (n:=32) (m:=64) (z:=(-529920)) (w:=1059560) p827x6_7 p827x7_9
private theorem p827x9_10 : Sum (page 827) 288 32 (-842677) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x10_11 : Sum (page 827) 320 32 (-271848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x9_11 : Sum (page 827) 288 64 (-1114525) := join (a:=288) (n:=32) (m:=32) (z:=(-842677)) (w:=(-271848)) p827x9_10 p827x10_11
private theorem p827x11_12 : Sum (page 827) 352 32 506444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x12_13 : Sum (page 827) 384 32 387197 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x11_13 : Sum (page 827) 352 64 893641 := join (a:=352) (n:=32) (m:=32) (z:=506444) (w:=387197) p827x11_12 p827x12_13
private theorem p827x9_13 : Sum (page 827) 288 128 (-220884) := join (a:=288) (n:=64) (m:=64) (z:=(-1114525)) (w:=893641) p827x9_11 p827x11_13
private theorem p827x6_13 : Sum (page 827) 192 224 308756 := join (a:=192) (n:=96) (m:=128) (z:=529640) (w:=(-220884)) p827x6_9 p827x9_13
private theorem p827x0_13 : Sum (page 827) 0 416 351526 := join (a:=0) (n:=192) (m:=224) (z:=42770) (w:=308756) p827x0_6 p827x6_13
private theorem p827x13_14 : Sum (page 827) 416 32 (-11988) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x14_15 : Sum (page 827) 448 32 (-269279) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x15_16 : Sum (page 827) 480 32 (-342959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x14_16 : Sum (page 827) 448 64 (-612238) := join (a:=448) (n:=32) (m:=32) (z:=(-269279)) (w:=(-342959)) p827x14_15 p827x15_16
private theorem p827x13_16 : Sum (page 827) 416 96 (-624226) := join (a:=416) (n:=32) (m:=64) (z:=(-11988)) (w:=(-612238)) p827x13_14 p827x14_16
private theorem p827x16_17 : Sum (page 827) 512 32 293161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x17_18 : Sum (page 827) 544 32 (-351604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x18_19 : Sum (page 827) 576 32 (-6873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x17_19 : Sum (page 827) 544 64 (-358477) := join (a:=544) (n:=32) (m:=32) (z:=(-351604)) (w:=(-6873)) p827x17_18 p827x18_19
private theorem p827x16_19 : Sum (page 827) 512 96 (-65316) := join (a:=512) (n:=32) (m:=64) (z:=293161) (w:=(-358477)) p827x16_17 p827x17_19
private theorem p827x13_19 : Sum (page 827) 416 192 (-689542) := join (a:=416) (n:=96) (m:=96) (z:=(-624226)) (w:=(-65316)) p827x13_16 p827x16_19
private theorem p827x19_20 : Sum (page 827) 608 32 587493 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x20_21 : Sum (page 827) 640 32 51294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x21_22 : Sum (page 827) 672 32 (-73270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x20_22 : Sum (page 827) 640 64 (-21976) := join (a:=640) (n:=32) (m:=32) (z:=51294) (w:=(-73270)) p827x20_21 p827x21_22
private theorem p827x19_22 : Sum (page 827) 608 96 565517 := join (a:=608) (n:=32) (m:=64) (z:=587493) (w:=(-21976)) p827x19_20 p827x20_22
private theorem p827x22_23 : Sum (page 827) 704 32 (-39522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x23_24 : Sum (page 827) 736 32 (-120513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x22_24 : Sum (page 827) 704 64 (-160035) := join (a:=704) (n:=32) (m:=32) (z:=(-39522)) (w:=(-120513)) p827x22_23 p827x23_24
private theorem p827x24_25 : Sum (page 827) 768 32 (-171175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x25_26 : Sum (page 827) 800 15 (-147346) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p827x24_26 : Sum (page 827) 768 47 (-318521) := join (a:=768) (n:=32) (m:=15) (z:=(-171175)) (w:=(-147346)) p827x24_25 p827x25_26
private theorem p827x22_26 : Sum (page 827) 704 111 (-478556) := join (a:=704) (n:=64) (m:=47) (z:=(-160035)) (w:=(-318521)) p827x22_24 p827x24_26
private theorem p827x19_26 : Sum (page 827) 608 207 86961 := join (a:=608) (n:=96) (m:=111) (z:=565517) (w:=(-478556)) p827x19_22 p827x22_26
private theorem p827x13_26 : Sum (page 827) 416 399 (-602581) := join (a:=416) (n:=192) (m:=207) (z:=(-689542)) (w:=86961) p827x13_19 p827x19_26
private theorem p827x0_26 : Sum (page 827) 0 815 (-251055) := join (a:=0) (n:=416) (m:=399) (z:=351526) (w:=(-602581)) p827x0_13 p827x13_26
private theorem r827 : Mixed 827 828 := rect_one (certify (K:=1448) (blocks:=815) (s:=(-13928)) (t:=(-251055)) (by decide +kernel) s827x0_8 p827x0_26 (by decide +kernel))
private theorem g827 : Mixed 828 829 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s829x0_1 : Sum (candidate 829) 1 192 2340 := checked (by decide +kernel)
private theorem s829x1_2 : Sum (candidate 829) 193 192 (-11588) := checked (by decide +kernel)
private theorem s829x0_2 : Sum (candidate 829) 1 384 (-9248) := join (a:=1) (n:=192) (m:=192) (z:=2340) (w:=(-11588)) s829x0_1 s829x1_2
private theorem s829x2_3 : Sum (candidate 829) 385 192 5667 := checked (by decide +kernel)
private theorem s829x3_4 : Sum (candidate 829) 577 192 14964 := checked (by decide +kernel)
private theorem s829x2_4 : Sum (candidate 829) 385 384 20631 := join (a:=385) (n:=192) (m:=192) (z:=5667) (w:=14964) s829x2_3 s829x3_4
private theorem s829x0_4 : Sum (candidate 829) 1 768 11383 := join (a:=1) (n:=384) (m:=384) (z:=(-9248)) (w:=20631) s829x0_2 s829x2_4
private theorem s829x4_5 : Sum (candidate 829) 769 192 (-21505) := checked (by decide +kernel)
private theorem s829x5_6 : Sum (candidate 829) 961 192 15571 := checked (by decide +kernel)
private theorem s829x4_6 : Sum (candidate 829) 769 384 (-5934) := join (a:=769) (n:=192) (m:=192) (z:=(-21505)) (w:=15571) s829x4_5 s829x5_6
private theorem s829x6_7 : Sum (candidate 829) 1153 192 (-4255) := checked (by decide +kernel)
private theorem s829x7_8 : Sum (candidate 829) 1345 101 (-14954) := checked (by decide +kernel)
private theorem s829x6_8 : Sum (candidate 829) 1153 293 (-19209) := join (a:=1153) (n:=192) (m:=101) (z:=(-4255)) (w:=(-14954)) s829x6_7 s829x7_8
private theorem s829x4_8 : Sum (candidate 829) 769 677 (-25143) := join (a:=769) (n:=384) (m:=293) (z:=(-5934)) (w:=(-19209)) s829x4_6 s829x6_8
private theorem s829x0_8 : Sum (candidate 829) 1 1445 (-13760) := join (a:=1) (n:=768) (m:=677) (z:=11383) (w:=(-25143)) s829x0_4 s829x4_8
private theorem p829x0_1 : Sum (page 829) 0 32 1111246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x1_2 : Sum (page 829) 32 32 (-895547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x2_3 : Sum (page 829) 64 32 (-1144265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x1_3 : Sum (page 829) 32 64 (-2039812) := join (a:=32) (n:=32) (m:=32) (z:=(-895547)) (w:=(-1144265)) p829x1_2 p829x2_3
private theorem p829x0_3 : Sum (page 829) 0 96 (-928566) := join (a:=0) (n:=32) (m:=64) (z:=1111246) (w:=(-2039812)) p829x0_1 p829x1_3
private theorem p829x3_4 : Sum (page 829) 96 32 811548 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x4_5 : Sum (page 829) 128 32 120588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x5_6 : Sum (page 829) 160 32 39155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x4_6 : Sum (page 829) 128 64 159743 := join (a:=128) (n:=32) (m:=32) (z:=120588) (w:=39155) p829x4_5 p829x5_6
private theorem p829x3_6 : Sum (page 829) 96 96 971291 := join (a:=96) (n:=32) (m:=64) (z:=811548) (w:=159743) p829x3_4 p829x4_6
private theorem p829x0_6 : Sum (page 829) 0 192 42725 := join (a:=0) (n:=96) (m:=96) (z:=(-928566)) (w:=971291) p829x0_3 p829x3_6
private theorem p829x6_7 : Sum (page 829) 192 32 (-528700) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x7_8 : Sum (page 829) 224 32 583519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x8_9 : Sum (page 829) 256 32 473483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x7_9 : Sum (page 829) 224 64 1057002 := join (a:=224) (n:=32) (m:=32) (z:=583519) (w:=473483) p829x7_8 p829x8_9
private theorem p829x6_9 : Sum (page 829) 192 96 528302 := join (a:=192) (n:=32) (m:=64) (z:=(-528700)) (w:=1057002) p829x6_7 p829x7_9
private theorem p829x9_10 : Sum (page 829) 288 32 (-840664) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x10_11 : Sum (page 829) 320 32 (-271194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x9_11 : Sum (page 829) 288 64 (-1111858) := join (a:=288) (n:=32) (m:=32) (z:=(-840664)) (w:=(-271194)) p829x9_10 p829x10_11
private theorem p829x11_12 : Sum (page 829) 352 32 505207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x12_13 : Sum (page 829) 384 32 386258 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x11_13 : Sum (page 829) 352 64 891465 := join (a:=352) (n:=32) (m:=32) (z:=505207) (w:=386258) p829x11_12 p829x12_13
private theorem p829x9_13 : Sum (page 829) 288 128 (-220393) := join (a:=288) (n:=64) (m:=64) (z:=(-1111858)) (w:=891465) p829x9_11 p829x11_13
private theorem p829x6_13 : Sum (page 829) 192 224 307909 := join (a:=192) (n:=96) (m:=128) (z:=528302) (w:=(-220393)) p829x6_9 p829x9_13
private theorem p829x0_13 : Sum (page 829) 0 416 350634 := join (a:=0) (n:=192) (m:=224) (z:=42725) (w:=307909) p829x0_6 p829x6_13
private theorem p829x13_14 : Sum (page 829) 416 32 (-12036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x14_15 : Sum (page 829) 448 32 (-268621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x15_16 : Sum (page 829) 480 32 (-342150) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x14_16 : Sum (page 829) 448 64 (-610771) := join (a:=448) (n:=32) (m:=32) (z:=(-268621)) (w:=(-342150)) p829x14_15 p829x15_16
private theorem p829x13_16 : Sum (page 829) 416 96 (-622807) := join (a:=416) (n:=32) (m:=64) (z:=(-12036)) (w:=(-610771)) p829x13_14 p829x14_16
private theorem p829x16_17 : Sum (page 829) 512 32 292435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x17_18 : Sum (page 829) 544 32 (-350740) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x18_19 : Sum (page 829) 576 32 (-6908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x17_19 : Sum (page 829) 544 64 (-357648) := join (a:=544) (n:=32) (m:=32) (z:=(-350740)) (w:=(-6908)) p829x17_18 p829x18_19
private theorem p829x16_19 : Sum (page 829) 512 96 (-65213) := join (a:=512) (n:=32) (m:=64) (z:=292435) (w:=(-357648)) p829x16_17 p829x17_19
private theorem p829x13_19 : Sum (page 829) 416 192 (-688020) := join (a:=416) (n:=96) (m:=96) (z:=(-622807)) (w:=(-65213)) p829x13_16 p829x16_19
private theorem p829x19_20 : Sum (page 829) 608 32 586056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x20_21 : Sum (page 829) 640 32 51211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x21_22 : Sum (page 829) 672 32 (-73006) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x20_22 : Sum (page 829) 640 64 (-21795) := join (a:=640) (n:=32) (m:=32) (z:=51211) (w:=(-73006)) p829x20_21 p829x21_22
private theorem p829x19_22 : Sum (page 829) 608 96 564261 := join (a:=608) (n:=32) (m:=64) (z:=586056) (w:=(-21795)) p829x19_20 p829x20_22
private theorem p829x22_23 : Sum (page 829) 704 32 (-39378) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x23_24 : Sum (page 829) 736 32 (-120420) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x22_24 : Sum (page 829) 704 64 (-159798) := join (a:=704) (n:=32) (m:=32) (z:=(-39378)) (w:=(-120420)) p829x22_23 p829x23_24
private theorem p829x24_25 : Sum (page 829) 768 32 (-170800) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x25_26 : Sum (page 829) 800 15 (-146951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p829x24_26 : Sum (page 829) 768 47 (-317751) := join (a:=768) (n:=32) (m:=15) (z:=(-170800)) (w:=(-146951)) p829x24_25 p829x25_26
private theorem p829x22_26 : Sum (page 829) 704 111 (-477549) := join (a:=704) (n:=64) (m:=47) (z:=(-159798)) (w:=(-317751)) p829x22_24 p829x24_26
private theorem p829x19_26 : Sum (page 829) 608 207 86712 := join (a:=608) (n:=96) (m:=111) (z:=564261) (w:=(-477549)) p829x19_22 p829x22_26
private theorem p829x13_26 : Sum (page 829) 416 399 (-601308) := join (a:=416) (n:=192) (m:=207) (z:=(-688020)) (w:=86712) p829x13_19 p829x19_26
private theorem p829x0_26 : Sum (page 829) 0 815 (-250674) := join (a:=0) (n:=416) (m:=399) (z:=350634) (w:=(-601308)) p829x0_13 p829x13_26
private theorem r829 : Mixed 829 830 := rect_one (certify (K:=1445) (blocks:=815) (s:=(-13760)) (t:=(-250674)) (by decide +kernel) s829x0_8 p829x0_26 (by decide +kernel))
private theorem g829 : Mixed 830 839 := from_sparse (skip_interval (n:=9) (w:=0x20d8100a02088340602) (by decide +kernel))
private theorem s839x0_1 : Sum (candidate 839) 1 192 3321 := checked (by decide +kernel)
private theorem s839x1_2 : Sum (candidate 839) 193 192 (-12047) := checked (by decide +kernel)
private theorem s839x0_2 : Sum (candidate 839) 1 384 (-8726) := join (a:=1) (n:=192) (m:=192) (z:=3321) (w:=(-12047)) s839x0_1 s839x1_2
private theorem s839x2_3 : Sum (candidate 839) 385 192 3432 := checked (by decide +kernel)
private theorem s839x3_4 : Sum (candidate 839) 577 192 16836 := checked (by decide +kernel)
private theorem s839x2_4 : Sum (candidate 839) 385 384 20268 := join (a:=385) (n:=192) (m:=192) (z:=3432) (w:=16836) s839x2_3 s839x3_4
private theorem s839x0_4 : Sum (candidate 839) 1 768 11542 := join (a:=1) (n:=384) (m:=384) (z:=(-8726)) (w:=20268) s839x0_2 s839x2_4
private theorem s839x4_5 : Sum (candidate 839) 769 192 (-21000) := checked (by decide +kernel)
private theorem s839x5_6 : Sum (candidate 839) 961 192 18185 := checked (by decide +kernel)
private theorem s839x4_6 : Sum (candidate 839) 769 384 (-2815) := join (a:=769) (n:=192) (m:=192) (z:=(-21000)) (w:=18185) s839x4_5 s839x5_6
private theorem s839x6_7 : Sum (candidate 839) 1153 192 (-10268) := checked (by decide +kernel)
private theorem s839x7_8 : Sum (candidate 839) 1345 92 (-13531) := checked (by decide +kernel)
private theorem s839x6_8 : Sum (candidate 839) 1153 284 (-23799) := join (a:=1153) (n:=192) (m:=92) (z:=(-10268)) (w:=(-13531)) s839x6_7 s839x7_8
private theorem s839x4_8 : Sum (candidate 839) 769 668 (-26614) := join (a:=769) (n:=384) (m:=284) (z:=(-2815)) (w:=(-23799)) s839x4_6 s839x6_8
private theorem s839x0_8 : Sum (candidate 839) 1 1436 (-15072) := join (a:=1) (n:=768) (m:=668) (z:=11542) (w:=(-26614)) s839x0_4 s839x4_8
private theorem p839x0_1 : Sum (page 839) 0 32 1098017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x1_2 : Sum (page 839) 32 32 (-884831) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x2_3 : Sum (page 839) 64 32 (-1130583) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x1_3 : Sum (page 839) 32 64 (-2015414) := join (a:=32) (n:=32) (m:=32) (z:=(-884831)) (w:=(-1130583)) p839x1_2 p839x2_3
private theorem p839x0_3 : Sum (page 839) 0 96 (-917397) := join (a:=0) (n:=32) (m:=64) (z:=1098017) (w:=(-2015414)) p839x0_1 p839x1_3
private theorem p839x3_4 : Sum (page 839) 96 32 801888 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x4_5 : Sum (page 839) 128 32 119114 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x5_6 : Sum (page 839) 160 32 38652 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x4_6 : Sum (page 839) 128 64 157766 := join (a:=128) (n:=32) (m:=32) (z:=119114) (w:=38652) p839x4_5 p839x5_6
private theorem p839x3_6 : Sum (page 839) 96 96 959654 := join (a:=96) (n:=32) (m:=64) (z:=801888) (w:=157766) p839x3_4 p839x4_6
private theorem p839x0_6 : Sum (page 839) 0 192 42257 := join (a:=0) (n:=96) (m:=96) (z:=(-917397)) (w:=959654) p839x0_3 p839x3_6
private theorem p839x6_7 : Sum (page 839) 192 32 (-522318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x7_8 : Sum (page 839) 224 32 576512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x8_9 : Sum (page 839) 256 32 467879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x7_9 : Sum (page 839) 224 64 1044391 := join (a:=224) (n:=32) (m:=32) (z:=576512) (w:=467879) p839x7_8 p839x8_9
private theorem p839x6_9 : Sum (page 839) 192 96 522073 := join (a:=192) (n:=32) (m:=64) (z:=(-522318)) (w:=1044391) p839x6_7 p839x7_9
private theorem p839x9_10 : Sum (page 839) 288 32 (-830604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x10_11 : Sum (page 839) 320 32 (-267947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x9_11 : Sum (page 839) 288 64 (-1098551) := join (a:=288) (n:=32) (m:=32) (z:=(-830604)) (w:=(-267947)) p839x9_10 p839x10_11
private theorem p839x11_12 : Sum (page 839) 352 32 499207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x12_13 : Sum (page 839) 384 32 381586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x11_13 : Sum (page 839) 352 64 880793 := join (a:=352) (n:=32) (m:=32) (z:=499207) (w:=381586) p839x11_12 p839x12_13
private theorem p839x9_13 : Sum (page 839) 288 128 (-217758) := join (a:=288) (n:=64) (m:=64) (z:=(-1098551)) (w:=880793) p839x9_11 p839x11_13
private theorem p839x6_13 : Sum (page 839) 192 224 304315 := join (a:=192) (n:=96) (m:=128) (z:=522073) (w:=(-217758)) p839x6_9 p839x9_13
private theorem p839x0_13 : Sum (page 839) 0 416 346572 := join (a:=0) (n:=192) (m:=224) (z:=42257) (w:=304315) p839x0_6 p839x6_13
private theorem p839x13_14 : Sum (page 839) 416 32 (-11865) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x14_15 : Sum (page 839) 448 32 (-265419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x15_16 : Sum (page 839) 480 32 (-338098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x14_16 : Sum (page 839) 448 64 (-603517) := join (a:=448) (n:=32) (m:=32) (z:=(-265419)) (w:=(-338098)) p839x14_15 p839x15_16
private theorem p839x13_16 : Sum (page 839) 416 96 (-615382) := join (a:=416) (n:=32) (m:=64) (z:=(-11865)) (w:=(-603517)) p839x13_14 p839x14_16
private theorem p839x16_17 : Sum (page 839) 512 32 288916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x17_18 : Sum (page 839) 544 32 (-346487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x18_19 : Sum (page 839) 576 32 (-6818) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x17_19 : Sum (page 839) 544 64 (-353305) := join (a:=544) (n:=32) (m:=32) (z:=(-346487)) (w:=(-6818)) p839x17_18 p839x18_19
private theorem p839x16_19 : Sum (page 839) 512 96 (-64389) := join (a:=512) (n:=32) (m:=64) (z:=288916) (w:=(-353305)) p839x16_17 p839x17_19
private theorem p839x13_19 : Sum (page 839) 416 192 (-679771) := join (a:=416) (n:=96) (m:=96) (z:=(-615382)) (w:=(-64389)) p839x13_16 p839x16_19
private theorem p839x19_20 : Sum (page 839) 608 32 578940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x20_21 : Sum (page 839) 640 32 50644 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x21_22 : Sum (page 839) 672 32 (-72195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x20_22 : Sum (page 839) 640 64 (-21551) := join (a:=640) (n:=32) (m:=32) (z:=50644) (w:=(-72195)) p839x20_21 p839x21_22
private theorem p839x19_22 : Sum (page 839) 608 96 557389 := join (a:=608) (n:=32) (m:=64) (z:=578940) (w:=(-21551)) p839x19_20 p839x20_22
private theorem p839x22_23 : Sum (page 839) 704 32 (-39012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x23_24 : Sum (page 839) 736 32 (-118885) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x22_24 : Sum (page 839) 704 64 (-157897) := join (a:=704) (n:=32) (m:=32) (z:=(-39012)) (w:=(-118885)) p839x22_23 p839x23_24
private theorem p839x24_25 : Sum (page 839) 768 32 (-168781) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x25_26 : Sum (page 839) 800 10 (-113635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p839x24_26 : Sum (page 839) 768 42 (-282416) := join (a:=768) (n:=32) (m:=10) (z:=(-168781)) (w:=(-113635)) p839x24_25 p839x25_26
private theorem p839x22_26 : Sum (page 839) 704 106 (-440313) := join (a:=704) (n:=64) (m:=42) (z:=(-157897)) (w:=(-282416)) p839x22_24 p839x24_26
private theorem p839x19_26 : Sum (page 839) 608 202 117076 := join (a:=608) (n:=96) (m:=106) (z:=557389) (w:=(-440313)) p839x19_22 p839x22_26
private theorem p839x13_26 : Sum (page 839) 416 394 (-562695) := join (a:=416) (n:=192) (m:=202) (z:=(-679771)) (w:=117076) p839x13_19 p839x19_26
private theorem p839x0_26 : Sum (page 839) 0 810 (-216123) := join (a:=0) (n:=416) (m:=394) (z:=346572) (w:=(-562695)) p839x0_13 p839x13_26
private theorem r839 : Mixed 839 840 := rect_one (certify (K:=1436) (blocks:=810) (s:=(-15072)) (t:=(-216123)) (by decide +kernel) s839x0_8 p839x0_26 (by decide +kernel))
private theorem g839 : Mixed 840 841 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s841x0_1 : Sum (candidate 841) 1 192 2554 := checked (by decide +kernel)
private theorem s841x1_2 : Sum (candidate 841) 193 192 (-11205) := checked (by decide +kernel)
private theorem s841x0_2 : Sum (candidate 841) 1 384 (-8651) := join (a:=1) (n:=192) (m:=192) (z:=2554) (w:=(-11205)) s841x0_1 s841x1_2
private theorem s841x2_3 : Sum (candidate 841) 385 192 2438 := checked (by decide +kernel)
private theorem s841x3_4 : Sum (candidate 841) 577 192 16930 := checked (by decide +kernel)
private theorem s841x2_4 : Sum (candidate 841) 385 384 19368 := join (a:=385) (n:=192) (m:=192) (z:=2438) (w:=16930) s841x2_3 s841x3_4
private theorem s841x0_4 : Sum (candidate 841) 1 768 10717 := join (a:=1) (n:=384) (m:=384) (z:=(-8651)) (w:=19368) s841x0_2 s841x2_4
private theorem s841x4_5 : Sum (candidate 841) 769 192 (-20821) := checked (by decide +kernel)
private theorem s841x5_6 : Sum (candidate 841) 961 192 18565 := checked (by decide +kernel)
private theorem s841x4_6 : Sum (candidate 841) 769 384 (-2256) := join (a:=769) (n:=192) (m:=192) (z:=(-20821)) (w:=18565) s841x4_5 s841x5_6
private theorem s841x6_7 : Sum (candidate 841) 1153 192 (-10944) := checked (by decide +kernel)
private theorem s841x7_8 : Sum (candidate 841) 1345 91 (-13550) := checked (by decide +kernel)
private theorem s841x6_8 : Sum (candidate 841) 1153 283 (-24494) := join (a:=1153) (n:=192) (m:=91) (z:=(-10944)) (w:=(-13550)) s841x6_7 s841x7_8
private theorem s841x4_8 : Sum (candidate 841) 769 667 (-26750) := join (a:=769) (n:=384) (m:=283) (z:=(-2256)) (w:=(-24494)) s841x4_6 s841x6_8
private theorem s841x0_8 : Sum (candidate 841) 1 1435 (-16033) := join (a:=1) (n:=768) (m:=667) (z:=10717) (w:=(-26750)) s841x0_4 s841x4_8
private theorem p841x0_1 : Sum (page 841) 0 32 1095362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x1_2 : Sum (page 841) 32 32 (-882701) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x2_3 : Sum (page 841) 64 32 (-1127933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x1_3 : Sum (page 841) 32 64 (-2010634) := join (a:=32) (n:=32) (m:=32) (z:=(-882701)) (w:=(-1127933)) p841x1_2 p841x2_3
private theorem p841x0_3 : Sum (page 841) 0 96 (-915272) := join (a:=0) (n:=32) (m:=64) (z:=1095362) (w:=(-2010634)) p841x0_1 p841x1_3
private theorem p841x3_4 : Sum (page 841) 96 32 799984 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x4_5 : Sum (page 841) 128 32 118835 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x5_6 : Sum (page 841) 160 32 38532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x4_6 : Sum (page 841) 128 64 157367 := join (a:=128) (n:=32) (m:=32) (z:=118835) (w:=38532) p841x4_5 p841x5_6
private theorem p841x3_6 : Sum (page 841) 96 96 957351 := join (a:=96) (n:=32) (m:=64) (z:=799984) (w:=157367) p841x3_4 p841x4_6
private theorem p841x0_6 : Sum (page 841) 0 192 42079 := join (a:=0) (n:=96) (m:=96) (z:=(-915272)) (w:=957351) p841x0_3 p841x3_6
private theorem p841x6_7 : Sum (page 841) 192 32 (-521110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x7_8 : Sum (page 841) 224 32 575146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x8_9 : Sum (page 841) 256 32 466840 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x7_9 : Sum (page 841) 224 64 1041986 := join (a:=224) (n:=32) (m:=32) (z:=575146) (w:=466840) p841x7_8 p841x8_9
private theorem p841x6_9 : Sum (page 841) 192 96 520876 := join (a:=192) (n:=32) (m:=64) (z:=(-521110)) (w:=1041986) p841x6_7 p841x7_9
private theorem p841x9_10 : Sum (page 841) 288 32 (-828548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x10_11 : Sum (page 841) 320 32 (-267340) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x9_11 : Sum (page 841) 288 64 (-1095888) := join (a:=288) (n:=32) (m:=32) (z:=(-828548)) (w:=(-267340)) p841x9_10 p841x10_11
private theorem p841x11_12 : Sum (page 841) 352 32 498060 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x12_13 : Sum (page 841) 384 32 380772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x11_13 : Sum (page 841) 352 64 878832 := join (a:=352) (n:=32) (m:=32) (z:=498060) (w:=380772) p841x11_12 p841x12_13
private theorem p841x9_13 : Sum (page 841) 288 128 (-217056) := join (a:=288) (n:=64) (m:=64) (z:=(-1095888)) (w:=878832) p841x9_11 p841x11_13
private theorem p841x6_13 : Sum (page 841) 192 224 303820 := join (a:=192) (n:=96) (m:=128) (z:=520876) (w:=(-217056)) p841x6_9 p841x9_13
private theorem p841x0_13 : Sum (page 841) 0 416 345899 := join (a:=0) (n:=192) (m:=224) (z:=42079) (w:=303820) p841x0_6 p841x6_13
private theorem p841x13_14 : Sum (page 841) 416 32 (-11786) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x14_15 : Sum (page 841) 448 32 (-264785) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x15_16 : Sum (page 841) 480 32 (-337270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x14_16 : Sum (page 841) 448 64 (-602055) := join (a:=448) (n:=32) (m:=32) (z:=(-264785)) (w:=(-337270)) p841x14_15 p841x15_16
private theorem p841x13_16 : Sum (page 841) 416 96 (-613841) := join (a:=416) (n:=32) (m:=64) (z:=(-11786)) (w:=(-602055)) p841x13_14 p841x14_16
private theorem p841x16_17 : Sum (page 841) 512 32 288342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x17_18 : Sum (page 841) 544 32 (-345689) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x18_19 : Sum (page 841) 576 32 (-6807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x17_19 : Sum (page 841) 544 64 (-352496) := join (a:=544) (n:=32) (m:=32) (z:=(-345689)) (w:=(-6807)) p841x17_18 p841x18_19
private theorem p841x16_19 : Sum (page 841) 512 96 (-64154) := join (a:=512) (n:=32) (m:=64) (z:=288342) (w:=(-352496)) p841x16_17 p841x17_19
private theorem p841x13_19 : Sum (page 841) 416 192 (-677995) := join (a:=416) (n:=96) (m:=96) (z:=(-613841)) (w:=(-64154)) p841x13_16 p841x16_19
private theorem p841x19_20 : Sum (page 841) 608 32 577770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x20_21 : Sum (page 841) 640 32 50473 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x21_22 : Sum (page 841) 672 32 (-71998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x20_22 : Sum (page 841) 640 64 (-21525) := join (a:=640) (n:=32) (m:=32) (z:=50473) (w:=(-71998)) p841x20_21 p841x21_22
private theorem p841x19_22 : Sum (page 841) 608 96 556245 := join (a:=608) (n:=32) (m:=64) (z:=577770) (w:=(-21525)) p841x19_20 p841x20_22
private theorem p841x22_23 : Sum (page 841) 704 32 (-38812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x23_24 : Sum (page 841) 736 32 (-118650) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x22_24 : Sum (page 841) 704 64 (-157462) := join (a:=704) (n:=32) (m:=32) (z:=(-38812)) (w:=(-118650)) p841x22_23 p841x23_24
private theorem p841x24_25 : Sum (page 841) 768 32 (-168383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x25_26 : Sum (page 841) 800 9 (-162095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p841x24_26 : Sum (page 841) 768 41 (-330478) := join (a:=768) (n:=32) (m:=9) (z:=(-168383)) (w:=(-162095)) p841x24_25 p841x25_26
private theorem p841x22_26 : Sum (page 841) 704 105 (-487940) := join (a:=704) (n:=64) (m:=41) (z:=(-157462)) (w:=(-330478)) p841x22_24 p841x24_26
private theorem p841x19_26 : Sum (page 841) 608 201 68305 := join (a:=608) (n:=96) (m:=105) (z:=556245) (w:=(-487940)) p841x19_22 p841x22_26
private theorem p841x13_26 : Sum (page 841) 416 393 (-609690) := join (a:=416) (n:=192) (m:=201) (z:=(-677995)) (w:=68305) p841x13_19 p841x19_26
private theorem p841x0_26 : Sum (page 841) 0 809 (-263791) := join (a:=0) (n:=416) (m:=393) (z:=345899) (w:=(-609690)) p841x0_13 p841x13_26
private theorem r841 : Mixed 841 842 := rect_one (certify (K:=1435) (blocks:=809) (s:=(-16033)) (t:=(-263791)) (by decide +kernel) s841x0_8 p841x0_26 (by decide +kernel))
private theorem g841 : Mixed 842 853 := from_sparse (skip_interval (n:=11) (w:=0x102e02018400e02028100602) (by decide +kernel))
private theorem s853x0_1 : Sum (candidate 853) 1 192 3413 := checked (by decide +kernel)
private theorem s853x1_2 : Sum (candidate 853) 193 192 (-10150) := checked (by decide +kernel)
private theorem s853x0_2 : Sum (candidate 853) 1 384 (-6737) := join (a:=1) (n:=192) (m:=192) (z:=3413) (w:=(-10150)) s853x0_1 s853x1_2
private theorem s853x2_3 : Sum (candidate 853) 385 192 (-1471) := checked (by decide +kernel)
private theorem s853x3_4 : Sum (candidate 853) 577 192 17153 := checked (by decide +kernel)
private theorem s853x2_4 : Sum (candidate 853) 385 384 15682 := join (a:=385) (n:=192) (m:=192) (z:=(-1471)) (w:=17153) s853x2_3 s853x3_4
private theorem s853x0_4 : Sum (candidate 853) 1 768 8945 := join (a:=1) (n:=384) (m:=384) (z:=(-6737)) (w:=15682) s853x0_2 s853x2_4
private theorem s853x4_5 : Sum (candidate 853) 769 192 (-18927) := checked (by decide +kernel)
private theorem s853x5_6 : Sum (candidate 853) 961 192 20049 := checked (by decide +kernel)
private theorem s853x4_6 : Sum (candidate 853) 769 384 1122 := join (a:=769) (n:=192) (m:=192) (z:=(-18927)) (w:=20049) s853x4_5 s853x5_6
private theorem s853x6_7 : Sum (candidate 853) 1153 192 (-14385) := checked (by decide +kernel)
private theorem s853x7_8 : Sum (candidate 853) 1345 81 (-12848) := checked (by decide +kernel)
private theorem s853x6_8 : Sum (candidate 853) 1153 273 (-27233) := join (a:=1153) (n:=192) (m:=81) (z:=(-14385)) (w:=(-12848)) s853x6_7 s853x7_8
private theorem s853x4_8 : Sum (candidate 853) 769 657 (-26111) := join (a:=769) (n:=384) (m:=273) (z:=1122) (w:=(-27233)) s853x4_6 s853x6_8
private theorem s853x0_8 : Sum (candidate 853) 1 1425 (-17166) := join (a:=1) (n:=768) (m:=657) (z:=8945) (w:=(-26111)) s853x0_4 s853x4_8
private theorem p853x0_1 : Sum (page 853) 0 32 1080003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x1_2 : Sum (page 853) 32 32 (-870295) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x2_3 : Sum (page 853) 64 32 (-1112042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x1_3 : Sum (page 853) 32 64 (-1982337) := join (a:=32) (n:=32) (m:=32) (z:=(-870295)) (w:=(-1112042)) p853x1_2 p853x2_3
private theorem p853x0_3 : Sum (page 853) 0 96 (-902334) := join (a:=0) (n:=32) (m:=64) (z:=1080003) (w:=(-1982337)) p853x0_1 p853x1_3
private theorem p853x3_4 : Sum (page 853) 96 32 788747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x4_5 : Sum (page 853) 128 32 117212 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x5_6 : Sum (page 853) 160 32 38032 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x4_6 : Sum (page 853) 128 64 155244 := join (a:=128) (n:=32) (m:=32) (z:=117212) (w:=38032) p853x4_5 p853x5_6
private theorem p853x3_6 : Sum (page 853) 96 96 943991 := join (a:=96) (n:=32) (m:=64) (z:=788747) (w:=155244) p853x3_4 p853x4_6
private theorem p853x0_6 : Sum (page 853) 0 192 41657 := join (a:=0) (n:=96) (m:=96) (z:=(-902334)) (w:=943991) p853x0_3 p853x3_6
private theorem p853x6_7 : Sum (page 853) 192 32 (-513796) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x7_8 : Sum (page 853) 224 32 567033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x8_9 : Sum (page 853) 256 32 460181 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x7_9 : Sum (page 853) 224 64 1027214 := join (a:=224) (n:=32) (m:=32) (z:=567033) (w:=460181) p853x7_8 p853x8_9
private theorem p853x6_9 : Sum (page 853) 192 96 513418 := join (a:=192) (n:=32) (m:=64) (z:=(-513796)) (w:=1027214) p853x6_7 p853x7_9
private theorem p853x9_10 : Sum (page 853) 288 32 (-816965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x10_11 : Sum (page 853) 320 32 (-263618) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x9_11 : Sum (page 853) 288 64 (-1080583) := join (a:=288) (n:=32) (m:=32) (z:=(-816965)) (w:=(-263618)) p853x9_10 p853x10_11
private theorem p853x11_12 : Sum (page 853) 352 32 491057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x12_13 : Sum (page 853) 384 32 375373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x11_13 : Sum (page 853) 352 64 866430 := join (a:=352) (n:=32) (m:=32) (z:=491057) (w:=375373) p853x11_12 p853x12_13
private theorem p853x9_13 : Sum (page 853) 288 128 (-214153) := join (a:=288) (n:=64) (m:=64) (z:=(-1080583)) (w:=866430) p853x9_11 p853x11_13
private theorem p853x6_13 : Sum (page 853) 192 224 299265 := join (a:=192) (n:=96) (m:=128) (z:=513418) (w:=(-214153)) p853x6_9 p853x9_13
private theorem p853x0_13 : Sum (page 853) 0 416 340922 := join (a:=0) (n:=192) (m:=224) (z:=41657) (w:=299265) p853x0_6 p853x6_13
private theorem p853x13_14 : Sum (page 853) 416 32 (-11643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x14_15 : Sum (page 853) 448 32 (-261053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x15_16 : Sum (page 853) 480 32 (-332564) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x14_16 : Sum (page 853) 448 64 (-593617) := join (a:=448) (n:=32) (m:=32) (z:=(-261053)) (w:=(-332564)) p853x14_15 p853x15_16
private theorem p853x13_16 : Sum (page 853) 416 96 (-605260) := join (a:=416) (n:=32) (m:=64) (z:=(-11643)) (w:=(-593617)) p853x13_14 p853x14_16
private theorem p853x16_17 : Sum (page 853) 512 32 284198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x17_18 : Sum (page 853) 544 32 (-340832) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x18_19 : Sum (page 853) 576 32 (-6730) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x17_19 : Sum (page 853) 544 64 (-347562) := join (a:=544) (n:=32) (m:=32) (z:=(-340832)) (w:=(-6730)) p853x17_18 p853x18_19
private theorem p853x16_19 : Sum (page 853) 512 96 (-63364) := join (a:=512) (n:=32) (m:=64) (z:=284198) (w:=(-347562)) p853x16_17 p853x17_19
private theorem p853x13_19 : Sum (page 853) 416 192 (-668624) := join (a:=416) (n:=96) (m:=96) (z:=(-605260)) (w:=(-63364)) p853x13_16 p853x16_19
private theorem p853x19_20 : Sum (page 853) 608 32 569557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x20_21 : Sum (page 853) 640 32 49638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x21_22 : Sum (page 853) 672 32 (-70994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x20_22 : Sum (page 853) 640 64 (-21356) := join (a:=640) (n:=32) (m:=32) (z:=49638) (w:=(-70994)) p853x20_21 p853x21_22
private theorem p853x19_22 : Sum (page 853) 608 96 548201 := join (a:=608) (n:=32) (m:=64) (z:=569557) (w:=(-21356)) p853x19_20 p853x20_22
private theorem p853x22_23 : Sum (page 853) 704 32 (-38409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x23_24 : Sum (page 853) 736 32 (-116903) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x22_24 : Sum (page 853) 704 64 (-155312) := join (a:=704) (n:=32) (m:=32) (z:=(-38409)) (w:=(-116903)) p853x22_23 p853x23_24
private theorem p853x24_25 : Sum (page 853) 768 32 (-166083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x25_26 : Sum (page 853) 800 3 (-89987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p853x24_26 : Sum (page 853) 768 35 (-256070) := join (a:=768) (n:=32) (m:=3) (z:=(-166083)) (w:=(-89987)) p853x24_25 p853x25_26
private theorem p853x22_26 : Sum (page 853) 704 99 (-411382) := join (a:=704) (n:=64) (m:=35) (z:=(-155312)) (w:=(-256070)) p853x22_24 p853x24_26
private theorem p853x19_26 : Sum (page 853) 608 195 136819 := join (a:=608) (n:=96) (m:=99) (z:=548201) (w:=(-411382)) p853x19_22 p853x22_26
private theorem p853x13_26 : Sum (page 853) 416 387 (-531805) := join (a:=416) (n:=192) (m:=195) (z:=(-668624)) (w:=136819) p853x13_19 p853x19_26
private theorem p853x0_26 : Sum (page 853) 0 803 (-190883) := join (a:=0) (n:=416) (m:=387) (z:=340922) (w:=(-531805)) p853x0_13 p853x13_26
private theorem r853 : Mixed 853 854 := rect_one (certify (K:=1425) (blocks:=803) (s:=(-17166)) (t:=(-190883)) (by decide +kernel) s853x0_8 p853x0_26 (by decide +kernel))
private theorem g853 : Mixed 854 857 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s857x0_1 : Sum (candidate 857) 1 192 4308 := checked (by decide +kernel)
private theorem s857x1_2 : Sum (candidate 857) 193 192 (-10320) := checked (by decide +kernel)
private theorem s857x0_2 : Sum (candidate 857) 1 384 (-6012) := join (a:=1) (n:=192) (m:=192) (z:=4308) (w:=(-10320)) s857x0_1 s857x1_2
private theorem s857x2_3 : Sum (candidate 857) 385 192 (-2918) := checked (by decide +kernel)
private theorem s857x3_4 : Sum (candidate 857) 577 192 17002 := checked (by decide +kernel)
private theorem s857x2_4 : Sum (candidate 857) 385 384 14084 := join (a:=385) (n:=192) (m:=192) (z:=(-2918)) (w:=17002) s857x2_3 s857x3_4
private theorem s857x0_4 : Sum (candidate 857) 1 768 8072 := join (a:=1) (n:=384) (m:=384) (z:=(-6012)) (w:=14084) s857x0_2 s857x2_4
private theorem s857x4_5 : Sum (candidate 857) 769 192 (-18361) := checked (by decide +kernel)
private theorem s857x5_6 : Sum (candidate 857) 961 192 21164 := checked (by decide +kernel)
private theorem s857x4_6 : Sum (candidate 857) 769 384 2803 := join (a:=769) (n:=192) (m:=192) (z:=(-18361)) (w:=21164) s857x4_5 s857x5_6
private theorem s857x6_7 : Sum (candidate 857) 1153 192 (-16133) := checked (by decide +kernel)
private theorem s857x7_8 : Sum (candidate 857) 1345 78 (-12558) := checked (by decide +kernel)
private theorem s857x6_8 : Sum (candidate 857) 1153 270 (-28691) := join (a:=1153) (n:=192) (m:=78) (z:=(-16133)) (w:=(-12558)) s857x6_7 s857x7_8
private theorem s857x4_8 : Sum (candidate 857) 769 654 (-25888) := join (a:=769) (n:=384) (m:=270) (z:=2803) (w:=(-28691)) s857x4_6 s857x6_8
private theorem s857x0_8 : Sum (candidate 857) 1 1422 (-17816) := join (a:=1) (n:=768) (m:=654) (z:=8072) (w:=(-25888)) s857x0_4 s857x4_8
private theorem p857x0_1 : Sum (page 857) 0 32 1074995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x1_2 : Sum (page 857) 32 32 (-866286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x2_3 : Sum (page 857) 64 32 (-1106780) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x1_3 : Sum (page 857) 32 64 (-1973066) := join (a:=32) (n:=32) (m:=32) (z:=(-866286)) (w:=(-1106780)) p857x1_2 p857x2_3
private theorem p857x0_3 : Sum (page 857) 0 96 (-898071) := join (a:=0) (n:=32) (m:=64) (z:=1074995) (w:=(-1973066)) p857x0_1 p857x1_3
private theorem p857x3_4 : Sum (page 857) 96 32 785081 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x4_5 : Sum (page 857) 128 32 116719 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x5_6 : Sum (page 857) 160 32 37804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x4_6 : Sum (page 857) 128 64 154523 := join (a:=128) (n:=32) (m:=32) (z:=116719) (w:=37804) p857x4_5 p857x5_6
private theorem p857x3_6 : Sum (page 857) 96 96 939604 := join (a:=96) (n:=32) (m:=64) (z:=785081) (w:=154523) p857x3_4 p857x4_6
private theorem p857x0_6 : Sum (page 857) 0 192 41533 := join (a:=0) (n:=96) (m:=96) (z:=(-898071)) (w:=939604) p857x0_3 p857x3_6
private theorem p857x6_7 : Sum (page 857) 192 32 (-511411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x7_8 : Sum (page 857) 224 32 564406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x8_9 : Sum (page 857) 256 32 458012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x7_9 : Sum (page 857) 224 64 1022418 := join (a:=224) (n:=32) (m:=32) (z:=564406) (w:=458012) p857x7_8 p857x8_9
private theorem p857x6_9 : Sum (page 857) 192 96 511007 := join (a:=192) (n:=32) (m:=64) (z:=(-511411)) (w:=1022418) p857x6_7 p857x7_9
private theorem p857x9_10 : Sum (page 857) 288 32 (-813197) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x10_11 : Sum (page 857) 320 32 (-262226) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x9_11 : Sum (page 857) 288 64 (-1075423) := join (a:=288) (n:=32) (m:=32) (z:=(-813197)) (w:=(-262226)) p857x9_10 p857x10_11
private theorem p857x11_12 : Sum (page 857) 352 32 488735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x12_13 : Sum (page 857) 384 32 373551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x11_13 : Sum (page 857) 352 64 862286 := join (a:=352) (n:=32) (m:=32) (z:=488735) (w:=373551) p857x11_12 p857x12_13
private theorem p857x9_13 : Sum (page 857) 288 128 (-213137) := join (a:=288) (n:=64) (m:=64) (z:=(-1075423)) (w:=862286) p857x9_11 p857x11_13
private theorem p857x6_13 : Sum (page 857) 192 224 297870 := join (a:=192) (n:=96) (m:=128) (z:=511007) (w:=(-213137)) p857x6_9 p857x9_13
private theorem p857x0_13 : Sum (page 857) 0 416 339403 := join (a:=0) (n:=192) (m:=224) (z:=41533) (w:=297870) p857x0_6 p857x6_13
private theorem p857x13_14 : Sum (page 857) 416 32 (-11597) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x14_15 : Sum (page 857) 448 32 (-259823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x15_16 : Sum (page 857) 480 32 (-330987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x14_16 : Sum (page 857) 448 64 (-590810) := join (a:=448) (n:=32) (m:=32) (z:=(-259823)) (w:=(-330987)) p857x14_15 p857x15_16
private theorem p857x13_16 : Sum (page 857) 416 96 (-602407) := join (a:=416) (n:=32) (m:=64) (z:=(-11597)) (w:=(-590810)) p857x13_14 p857x14_16
private theorem p857x16_17 : Sum (page 857) 512 32 282935 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x17_18 : Sum (page 857) 544 32 (-339248) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x18_19 : Sum (page 857) 576 32 (-6689) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x17_19 : Sum (page 857) 544 64 (-345937) := join (a:=544) (n:=32) (m:=32) (z:=(-339248)) (w:=(-6689)) p857x17_18 p857x18_19
private theorem p857x16_19 : Sum (page 857) 512 96 (-63002) := join (a:=512) (n:=32) (m:=64) (z:=282935) (w:=(-345937)) p857x16_17 p857x17_19
private theorem p857x13_19 : Sum (page 857) 416 192 (-665409) := join (a:=416) (n:=96) (m:=96) (z:=(-602407)) (w:=(-63002)) p857x13_16 p857x16_19
private theorem p857x19_20 : Sum (page 857) 608 32 566821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x20_21 : Sum (page 857) 640 32 49515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x21_22 : Sum (page 857) 672 32 (-70735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x20_22 : Sum (page 857) 640 64 (-21220) := join (a:=640) (n:=32) (m:=32) (z:=49515) (w:=(-70735)) p857x20_21 p857x21_22
private theorem p857x19_22 : Sum (page 857) 608 96 545601 := join (a:=608) (n:=32) (m:=64) (z:=566821) (w:=(-21220)) p857x19_20 p857x20_22
private theorem p857x22_23 : Sum (page 857) 704 32 (-38166) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x23_24 : Sum (page 857) 736 32 (-116387) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x22_24 : Sum (page 857) 704 64 (-154553) := join (a:=704) (n:=32) (m:=32) (z:=(-38166)) (w:=(-116387)) p857x22_23 p857x23_24
private theorem p857x24_25 : Sum (page 857) 768 32 (-165247) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x25_26 : Sum (page 857) 800 1 (-38398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p857x24_26 : Sum (page 857) 768 33 (-203645) := join (a:=768) (n:=32) (m:=1) (z:=(-165247)) (w:=(-38398)) p857x24_25 p857x25_26
private theorem p857x22_26 : Sum (page 857) 704 97 (-358198) := join (a:=704) (n:=64) (m:=33) (z:=(-154553)) (w:=(-203645)) p857x22_24 p857x24_26
private theorem p857x19_26 : Sum (page 857) 608 193 187403 := join (a:=608) (n:=96) (m:=97) (z:=545601) (w:=(-358198)) p857x19_22 p857x22_26
private theorem p857x13_26 : Sum (page 857) 416 385 (-478006) := join (a:=416) (n:=192) (m:=193) (z:=(-665409)) (w:=187403) p857x13_19 p857x19_26
private theorem p857x0_26 : Sum (page 857) 0 801 (-138603) := join (a:=0) (n:=416) (m:=385) (z:=339403) (w:=(-478006)) p857x0_13 p857x13_26
private theorem r857 : Mixed 857 858 := rect_one (certify (K:=1422) (blocks:=801) (s:=(-17816)) (t:=(-138603)) (by decide +kernel) s857x0_8 p857x0_26 (by decide +kernel))
private theorem g857 : Mixed 858 859 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s859x0_1 : Sum (candidate 859) 1 192 3020 := checked (by decide +kernel)
private theorem s859x1_2 : Sum (candidate 859) 193 192 (-9147) := checked (by decide +kernel)
private theorem s859x0_2 : Sum (candidate 859) 1 384 (-6127) := join (a:=1) (n:=192) (m:=192) (z:=3020) (w:=(-9147)) s859x0_1 s859x1_2
private theorem s859x2_3 : Sum (candidate 859) 385 192 (-3827) := checked (by decide +kernel)
private theorem s859x3_4 : Sum (candidate 859) 577 192 16921 := checked (by decide +kernel)
private theorem s859x2_4 : Sum (candidate 859) 385 384 13094 := join (a:=385) (n:=192) (m:=192) (z:=(-3827)) (w:=16921) s859x2_3 s859x3_4
private theorem s859x0_4 : Sum (candidate 859) 1 768 6967 := join (a:=1) (n:=384) (m:=384) (z:=(-6127)) (w:=13094) s859x0_2 s859x2_4
private theorem s859x4_5 : Sum (candidate 859) 769 192 (-17947) := checked (by decide +kernel)
private theorem s859x5_6 : Sum (candidate 859) 961 192 22011 := checked (by decide +kernel)
private theorem s859x4_6 : Sum (candidate 859) 769 384 4064 := join (a:=769) (n:=192) (m:=192) (z:=(-17947)) (w:=22011) s859x4_5 s859x5_6
private theorem s859x6_7 : Sum (candidate 859) 1153 192 (-16946) := checked (by decide +kernel)
private theorem s859x7_8 : Sum (candidate 859) 1345 77 (-12299) := checked (by decide +kernel)
private theorem s859x6_8 : Sum (candidate 859) 1153 269 (-29245) := join (a:=1153) (n:=192) (m:=77) (z:=(-16946)) (w:=(-12299)) s859x6_7 s859x7_8
private theorem s859x4_8 : Sum (candidate 859) 769 653 (-25181) := join (a:=769) (n:=384) (m:=269) (z:=4064) (w:=(-29245)) s859x4_6 s859x6_8
private theorem s859x0_8 : Sum (candidate 859) 1 1421 (-18214) := join (a:=1) (n:=768) (m:=653) (z:=6967) (w:=(-25181)) s859x0_4 s859x4_8
private theorem p859x0_1 : Sum (page 859) 0 32 1072441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x1_2 : Sum (page 859) 32 32 (-864201) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x2_3 : Sum (page 859) 64 32 (-1104293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x1_3 : Sum (page 859) 32 64 (-1968494) := join (a:=32) (n:=32) (m:=32) (z:=(-864201)) (w:=(-1104293)) p859x1_2 p859x2_3
private theorem p859x0_3 : Sum (page 859) 0 96 (-896053) := join (a:=0) (n:=32) (m:=64) (z:=1072441) (w:=(-1968494)) p859x0_1 p859x1_3
private theorem p859x3_4 : Sum (page 859) 96 32 783238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x4_5 : Sum (page 859) 128 32 116401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x5_6 : Sum (page 859) 160 32 37771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x4_6 : Sum (page 859) 128 64 154172 := join (a:=128) (n:=32) (m:=32) (z:=116401) (w:=37771) p859x4_5 p859x5_6
private theorem p859x3_6 : Sum (page 859) 96 96 937410 := join (a:=96) (n:=32) (m:=64) (z:=783238) (w:=154172) p859x3_4 p859x4_6
private theorem p859x0_6 : Sum (page 859) 0 192 41357 := join (a:=0) (n:=96) (m:=96) (z:=(-896053)) (w:=937410) p859x0_3 p859x3_6
private theorem p859x6_7 : Sum (page 859) 192 32 (-510184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x7_8 : Sum (page 859) 224 32 563134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x8_9 : Sum (page 859) 256 32 456955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x7_9 : Sum (page 859) 224 64 1020089 := join (a:=224) (n:=32) (m:=32) (z:=563134) (w:=456955) p859x7_8 p859x8_9
private theorem p859x6_9 : Sum (page 859) 192 96 509905 := join (a:=192) (n:=32) (m:=64) (z:=(-510184)) (w:=1020089) p859x6_7 p859x7_9
private theorem p859x9_10 : Sum (page 859) 288 32 (-811318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x10_11 : Sum (page 859) 320 32 (-261720) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x11_12 : Sum (page 859) 352 32 487561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x10_12 : Sum (page 859) 320 64 225841 := join (a:=320) (n:=32) (m:=32) (z:=(-261720)) (w:=487561) p859x10_11 p859x11_12
private theorem p859x9_12 : Sum (page 859) 288 96 (-585477) := join (a:=288) (n:=32) (m:=64) (z:=(-811318)) (w:=225841) p859x9_10 p859x10_12
private theorem p859x6_12 : Sum (page 859) 192 192 (-75572) := join (a:=192) (n:=96) (m:=96) (z:=509905) (w:=(-585477)) p859x6_9 p859x9_12
private theorem p859x0_12 : Sum (page 859) 0 384 (-34215) := join (a:=0) (n:=192) (m:=192) (z:=41357) (w:=(-75572)) p859x0_6 p859x6_12
private theorem p859x12_13 : Sum (page 859) 384 32 372757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x13_14 : Sum (page 859) 416 32 (-11541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x14_15 : Sum (page 859) 448 32 (-259254) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x13_15 : Sum (page 859) 416 64 (-270795) := join (a:=416) (n:=32) (m:=32) (z:=(-11541)) (w:=(-259254)) p859x13_14 p859x14_15
private theorem p859x12_15 : Sum (page 859) 384 96 101962 := join (a:=384) (n:=32) (m:=64) (z:=372757) (w:=(-270795)) p859x12_13 p859x13_15
private theorem p859x15_16 : Sum (page 859) 480 32 (-330181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x16_17 : Sum (page 859) 512 32 282281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x17_18 : Sum (page 859) 544 32 (-338415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x16_18 : Sum (page 859) 512 64 (-56134) := join (a:=512) (n:=32) (m:=32) (z:=282281) (w:=(-338415)) p859x16_17 p859x17_18
private theorem p859x15_18 : Sum (page 859) 480 96 (-386315) := join (a:=480) (n:=32) (m:=64) (z:=(-330181)) (w:=(-56134)) p859x15_16 p859x16_18
private theorem p859x12_18 : Sum (page 859) 384 192 (-284353) := join (a:=384) (n:=96) (m:=96) (z:=101962) (w:=(-386315)) p859x12_15 p859x15_18
private theorem p859x18_19 : Sum (page 859) 576 32 (-6675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x19_20 : Sum (page 859) 608 32 565629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x20_21 : Sum (page 859) 640 32 49419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x19_21 : Sum (page 859) 608 64 615048 := join (a:=608) (n:=32) (m:=32) (z:=565629) (w:=49419) p859x19_20 p859x20_21
private theorem p859x18_21 : Sum (page 859) 576 96 608373 := join (a:=576) (n:=32) (m:=64) (z:=(-6675)) (w:=615048) p859x18_19 p859x19_21
private theorem p859x21_22 : Sum (page 859) 672 32 (-70541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x22_23 : Sum (page 859) 704 32 (-38053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x21_23 : Sum (page 859) 672 64 (-108594) := join (a:=672) (n:=32) (m:=32) (z:=(-70541)) (w:=(-38053)) p859x21_22 p859x22_23
private theorem p859x23_24 : Sum (page 859) 736 32 (-116162) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x24_25 : Sum (page 859) 768 32 (-164777) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p859x23_25 : Sum (page 859) 736 64 (-280939) := join (a:=736) (n:=32) (m:=32) (z:=(-116162)) (w:=(-164777)) p859x23_24 p859x24_25
private theorem p859x21_25 : Sum (page 859) 672 128 (-389533) := join (a:=672) (n:=64) (m:=64) (z:=(-108594)) (w:=(-280939)) p859x21_23 p859x23_25
private theorem p859x18_25 : Sum (page 859) 576 224 218840 := join (a:=576) (n:=96) (m:=128) (z:=608373) (w:=(-389533)) p859x18_21 p859x21_25
private theorem p859x12_25 : Sum (page 859) 384 416 (-65513) := join (a:=384) (n:=192) (m:=224) (z:=(-284353)) (w:=218840) p859x12_18 p859x18_25
private theorem p859x0_25 : Sum (page 859) 0 800 (-99728) := join (a:=0) (n:=384) (m:=416) (z:=(-34215)) (w:=(-65513)) p859x0_12 p859x12_25
private theorem r859 : Mixed 859 860 := rect_one (certify (K:=1421) (blocks:=800) (s:=(-18214)) (t:=(-99728)) (by decide +kernel) s859x0_8 p859x0_25 (by decide +kernel))
private theorem g859 : Mixed 860 863 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s863x0_1 : Sum (candidate 863) 1 192 4345 := checked (by decide +kernel)
private theorem s863x1_2 : Sum (candidate 863) 193 192 (-9572) := checked (by decide +kernel)
private theorem s863x0_2 : Sum (candidate 863) 1 384 (-5227) := join (a:=1) (n:=192) (m:=192) (z:=4345) (w:=(-9572)) s863x0_1 s863x1_2
private theorem s863x2_3 : Sum (candidate 863) 385 192 (-5456) := checked (by decide +kernel)
private theorem s863x3_4 : Sum (candidate 863) 577 192 16477 := checked (by decide +kernel)
private theorem s863x2_4 : Sum (candidate 863) 385 384 11021 := join (a:=385) (n:=192) (m:=192) (z:=(-5456)) (w:=16477) s863x2_3 s863x3_4
private theorem s863x0_4 : Sum (candidate 863) 1 768 5794 := join (a:=1) (n:=384) (m:=384) (z:=(-5227)) (w:=11021) s863x0_2 s863x2_4
private theorem s863x4_5 : Sum (candidate 863) 769 192 (-16634) := checked (by decide +kernel)
private theorem s863x5_6 : Sum (candidate 863) 961 192 22822 := checked (by decide +kernel)
private theorem s863x4_6 : Sum (candidate 863) 769 384 6188 := join (a:=769) (n:=192) (m:=192) (z:=(-16634)) (w:=22822) s863x4_5 s863x5_6
private theorem s863x6_7 : Sum (candidate 863) 1153 192 (-18443) := checked (by decide +kernel)
private theorem s863x7_8 : Sum (candidate 863) 1345 74 (-11777) := checked (by decide +kernel)
private theorem s863x6_8 : Sum (candidate 863) 1153 266 (-30220) := join (a:=1153) (n:=192) (m:=74) (z:=(-18443)) (w:=(-11777)) s863x6_7 s863x7_8
private theorem s863x4_8 : Sum (candidate 863) 769 650 (-24032) := join (a:=769) (n:=384) (m:=266) (z:=6188) (w:=(-30220)) s863x4_6 s863x6_8
private theorem s863x0_8 : Sum (candidate 863) 1 1418 (-18238) := join (a:=1) (n:=768) (m:=650) (z:=5794) (w:=(-24032)) s863x0_4 s863x4_8
private theorem p863x0_1 : Sum (page 863) 0 32 1067467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x1_2 : Sum (page 863) 32 32 (-860271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x2_3 : Sum (page 863) 64 32 (-1099141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x1_3 : Sum (page 863) 32 64 (-1959412) := join (a:=32) (n:=32) (m:=32) (z:=(-860271)) (w:=(-1099141)) p863x1_2 p863x2_3
private theorem p863x0_3 : Sum (page 863) 0 96 (-891945) := join (a:=0) (n:=32) (m:=64) (z:=1067467) (w:=(-1959412)) p863x0_1 p863x1_3
private theorem p863x3_4 : Sum (page 863) 96 32 779615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x4_5 : Sum (page 863) 128 32 115798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x5_6 : Sum (page 863) 160 32 37561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x4_6 : Sum (page 863) 128 64 153359 := join (a:=128) (n:=32) (m:=32) (z:=115798) (w:=37561) p863x4_5 p863x5_6
private theorem p863x3_6 : Sum (page 863) 96 96 932974 := join (a:=96) (n:=32) (m:=64) (z:=779615) (w:=153359) p863x3_4 p863x4_6
private theorem p863x0_6 : Sum (page 863) 0 192 41029 := join (a:=0) (n:=96) (m:=96) (z:=(-891945)) (w:=932974) p863x0_3 p863x3_6
private theorem p863x6_7 : Sum (page 863) 192 32 (-507760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x7_8 : Sum (page 863) 224 32 560577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x8_9 : Sum (page 863) 256 32 454871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x7_9 : Sum (page 863) 224 64 1015448 := join (a:=224) (n:=32) (m:=32) (z:=560577) (w:=454871) p863x7_8 p863x8_9
private theorem p863x6_9 : Sum (page 863) 192 96 507688 := join (a:=192) (n:=32) (m:=64) (z:=(-507760)) (w:=1015448) p863x6_7 p863x7_9
private theorem p863x9_10 : Sum (page 863) 288 32 (-807513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x10_11 : Sum (page 863) 320 32 (-260467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x11_12 : Sum (page 863) 352 32 485356 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x10_12 : Sum (page 863) 320 64 224889 := join (a:=320) (n:=32) (m:=32) (z:=(-260467)) (w:=485356) p863x10_11 p863x11_12
private theorem p863x9_12 : Sum (page 863) 288 96 (-582624) := join (a:=288) (n:=32) (m:=64) (z:=(-807513)) (w:=224889) p863x9_10 p863x10_12
private theorem p863x6_12 : Sum (page 863) 192 192 (-74936) := join (a:=192) (n:=96) (m:=96) (z:=507688) (w:=(-582624)) p863x6_9 p863x9_12
private theorem p863x0_12 : Sum (page 863) 0 384 (-33907) := join (a:=0) (n:=192) (m:=192) (z:=41029) (w:=(-74936)) p863x0_6 p863x6_12
private theorem p863x12_13 : Sum (page 863) 384 32 370972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x13_14 : Sum (page 863) 416 32 (-11591) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x14_15 : Sum (page 863) 448 32 (-258094) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x13_15 : Sum (page 863) 416 64 (-269685) := join (a:=416) (n:=32) (m:=32) (z:=(-11591)) (w:=(-258094)) p863x13_14 p863x14_15
private theorem p863x12_15 : Sum (page 863) 384 96 101287 := join (a:=384) (n:=32) (m:=64) (z:=370972) (w:=(-269685)) p863x12_13 p863x13_15
private theorem p863x15_16 : Sum (page 863) 480 32 (-328646) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x16_17 : Sum (page 863) 512 32 280924 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x17_18 : Sum (page 863) 544 32 (-336882) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x16_18 : Sum (page 863) 512 64 (-55958) := join (a:=512) (n:=32) (m:=32) (z:=280924) (w:=(-336882)) p863x16_17 p863x17_18
private theorem p863x15_18 : Sum (page 863) 480 96 (-384604) := join (a:=480) (n:=32) (m:=64) (z:=(-328646)) (w:=(-55958)) p863x15_16 p863x16_18
private theorem p863x12_18 : Sum (page 863) 384 192 (-283317) := join (a:=384) (n:=96) (m:=96) (z:=101287) (w:=(-384604)) p863x12_15 p863x15_18
private theorem p863x18_19 : Sum (page 863) 576 32 (-6638) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x19_20 : Sum (page 863) 608 32 562985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x20_21 : Sum (page 863) 640 32 49196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x19_21 : Sum (page 863) 608 64 612181 := join (a:=608) (n:=32) (m:=32) (z:=562985) (w:=49196) p863x19_20 p863x20_21
private theorem p863x18_21 : Sum (page 863) 576 96 605543 := join (a:=576) (n:=32) (m:=64) (z:=(-6638)) (w:=612181) p863x18_19 p863x19_21
private theorem p863x21_22 : Sum (page 863) 672 32 (-70234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x22_23 : Sum (page 863) 704 32 (-37944) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x21_23 : Sum (page 863) 672 64 (-108178) := join (a:=672) (n:=32) (m:=32) (z:=(-70234)) (w:=(-37944)) p863x21_22 p863x22_23
private theorem p863x23_24 : Sum (page 863) 736 32 (-115587) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x24_25 : Sum (page 863) 768 30 (-202295) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p863x23_25 : Sum (page 863) 736 62 (-317882) := join (a:=736) (n:=32) (m:=30) (z:=(-115587)) (w:=(-202295)) p863x23_24 p863x24_25
private theorem p863x21_25 : Sum (page 863) 672 126 (-426060) := join (a:=672) (n:=64) (m:=62) (z:=(-108178)) (w:=(-317882)) p863x21_23 p863x23_25
private theorem p863x18_25 : Sum (page 863) 576 222 179483 := join (a:=576) (n:=96) (m:=126) (z:=605543) (w:=(-426060)) p863x18_21 p863x21_25
private theorem p863x12_25 : Sum (page 863) 384 414 (-103834) := join (a:=384) (n:=192) (m:=222) (z:=(-283317)) (w:=179483) p863x12_18 p863x18_25
private theorem p863x0_25 : Sum (page 863) 0 798 (-137741) := join (a:=0) (n:=384) (m:=414) (z:=(-33907)) (w:=(-103834)) p863x0_12 p863x12_25
private theorem r863 : Mixed 863 864 := rect_one (certify (K:=1418) (blocks:=798) (s:=(-18238)) (t:=(-137741)) (by decide +kernel) s863x0_8 p863x0_25 (by decide +kernel))
private theorem g863 : Mixed 864 877 := from_sparse (skip_interval (n:=13) (w:=0x4038081208068081604018080a1b) (by decide +kernel))
private theorem s877x0_1 : Sum (candidate 877) 1 192 3557 := checked (by decide +kernel)
private theorem s877x1_2 : Sum (candidate 877) 193 192 (-8790) := checked (by decide +kernel)
private theorem s877x0_2 : Sum (candidate 877) 1 384 (-5233) := join (a:=1) (n:=192) (m:=192) (z:=3557) (w:=(-8790)) s877x0_1 s877x1_2
private theorem s877x2_3 : Sum (candidate 877) 385 192 (-7566) := checked (by decide +kernel)
private theorem s877x3_4 : Sum (candidate 877) 577 192 15501 := checked (by decide +kernel)
private theorem s877x2_4 : Sum (candidate 877) 385 384 7935 := join (a:=385) (n:=192) (m:=192) (z:=(-7566)) (w:=15501) s877x2_3 s877x3_4
private theorem s877x0_4 : Sum (candidate 877) 1 768 2702 := join (a:=1) (n:=384) (m:=384) (z:=(-5233)) (w:=7935) s877x0_2 s877x2_4
private theorem s877x4_5 : Sum (candidate 877) 769 192 (-15400) := checked (by decide +kernel)
private theorem s877x5_6 : Sum (candidate 877) 961 192 28777 := checked (by decide +kernel)
private theorem s877x4_6 : Sum (candidate 877) 769 384 13377 := join (a:=769) (n:=192) (m:=192) (z:=(-15400)) (w:=28777) s877x4_5 s877x5_6
private theorem s877x6_7 : Sum (candidate 877) 1153 192 (-25389) := checked (by decide +kernel)
private theorem s877x7_8 : Sum (candidate 877) 1345 61 (-9605) := checked (by decide +kernel)
private theorem s877x6_8 : Sum (candidate 877) 1153 253 (-34994) := join (a:=1153) (n:=192) (m:=61) (z:=(-25389)) (w:=(-9605)) s877x6_7 s877x7_8
private theorem s877x4_8 : Sum (candidate 877) 769 637 (-21617) := join (a:=769) (n:=384) (m:=253) (z:=13377) (w:=(-34994)) s877x4_6 s877x6_8
private theorem s877x0_8 : Sum (candidate 877) 1 1405 (-18915) := join (a:=1) (n:=768) (m:=637) (z:=2702) (w:=(-21617)) s877x0_4 s877x4_8
private theorem p877x0_1 : Sum (page 877) 0 32 1050404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x1_2 : Sum (page 877) 32 32 (-846414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x2_3 : Sum (page 877) 64 32 (-1081539) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x1_3 : Sum (page 877) 32 64 (-1927953) := join (a:=32) (n:=32) (m:=32) (z:=(-846414)) (w:=(-1081539)) p877x1_2 p877x2_3
private theorem p877x0_3 : Sum (page 877) 0 96 (-877549) := join (a:=0) (n:=32) (m:=64) (z:=1050404) (w:=(-1927953)) p877x0_1 p877x1_3
private theorem p877x3_4 : Sum (page 877) 96 32 767166 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x4_5 : Sum (page 877) 128 32 113919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x5_6 : Sum (page 877) 160 32 36960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x4_6 : Sum (page 877) 128 64 150879 := join (a:=128) (n:=32) (m:=32) (z:=113919) (w:=36960) p877x4_5 p877x5_6
private theorem p877x3_6 : Sum (page 877) 96 96 918045 := join (a:=96) (n:=32) (m:=64) (z:=767166) (w:=150879) p877x3_4 p877x4_6
private theorem p877x0_6 : Sum (page 877) 0 192 40496 := join (a:=0) (n:=96) (m:=96) (z:=(-877549)) (w:=918045) p877x0_3 p877x3_6
private theorem p877x6_7 : Sum (page 877) 192 32 (-499666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x7_8 : Sum (page 877) 224 32 551603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x8_9 : Sum (page 877) 256 32 447643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x7_9 : Sum (page 877) 224 64 999246 := join (a:=224) (n:=32) (m:=32) (z:=551603) (w:=447643) p877x7_8 p877x8_9
private theorem p877x6_9 : Sum (page 877) 192 96 499580 := join (a:=192) (n:=32) (m:=64) (z:=(-499666)) (w:=999246) p877x6_7 p877x7_9
private theorem p877x9_10 : Sum (page 877) 288 32 (-794557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x10_11 : Sum (page 877) 320 32 (-256315) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x11_12 : Sum (page 877) 352 32 477593 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x10_12 : Sum (page 877) 320 64 221278 := join (a:=320) (n:=32) (m:=32) (z:=(-256315)) (w:=477593) p877x10_11 p877x11_12
private theorem p877x9_12 : Sum (page 877) 288 96 (-573279) := join (a:=288) (n:=32) (m:=64) (z:=(-794557)) (w:=221278) p877x9_10 p877x10_12
private theorem p877x6_12 : Sum (page 877) 192 192 (-73699) := join (a:=192) (n:=96) (m:=96) (z:=499580) (w:=(-573279)) p877x6_9 p877x9_12
private theorem p877x0_12 : Sum (page 877) 0 384 (-33203) := join (a:=0) (n:=192) (m:=192) (z:=40496) (w:=(-73699)) p877x0_6 p877x6_12
private theorem p877x12_13 : Sum (page 877) 384 32 365077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x13_14 : Sum (page 877) 416 32 (-11378) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x14_15 : Sum (page 877) 448 32 (-253908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x13_15 : Sum (page 877) 416 64 (-265286) := join (a:=416) (n:=32) (m:=32) (z:=(-11378)) (w:=(-253908)) p877x13_14 p877x14_15
private theorem p877x12_15 : Sum (page 877) 384 96 99791 := join (a:=384) (n:=32) (m:=64) (z:=365077) (w:=(-265286)) p877x12_13 p877x13_15
private theorem p877x15_16 : Sum (page 877) 480 32 (-323464) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x16_17 : Sum (page 877) 512 32 276434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x17_18 : Sum (page 877) 544 32 (-331556) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x16_18 : Sum (page 877) 512 64 (-55122) := join (a:=512) (n:=32) (m:=32) (z:=276434) (w:=(-331556)) p877x16_17 p877x17_18
private theorem p877x15_18 : Sum (page 877) 480 96 (-378586) := join (a:=480) (n:=32) (m:=64) (z:=(-323464)) (w:=(-55122)) p877x15_16 p877x16_18
private theorem p877x12_18 : Sum (page 877) 384 192 (-278795) := join (a:=384) (n:=96) (m:=96) (z:=99791) (w:=(-378586)) p877x12_15 p877x15_18
private theorem p877x18_19 : Sum (page 877) 576 32 (-6584) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x19_20 : Sum (page 877) 608 32 553951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x20_21 : Sum (page 877) 640 32 48418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x19_21 : Sum (page 877) 608 64 602369 := join (a:=608) (n:=32) (m:=32) (z:=553951) (w:=48418) p877x19_20 p877x20_21
private theorem p877x18_21 : Sum (page 877) 576 96 595785 := join (a:=576) (n:=32) (m:=64) (z:=(-6584)) (w:=602369) p877x18_19 p877x19_21
private theorem p877x21_22 : Sum (page 877) 672 32 (-69050) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x22_23 : Sum (page 877) 704 32 (-37294) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x21_23 : Sum (page 877) 672 64 (-106344) := join (a:=672) (n:=32) (m:=32) (z:=(-69050)) (w:=(-37294)) p877x21_22 p877x22_23
private theorem p877x23_24 : Sum (page 877) 736 32 (-113709) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x24_25 : Sum (page 877) 768 24 (-144573) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p877x23_25 : Sum (page 877) 736 56 (-258282) := join (a:=736) (n:=32) (m:=24) (z:=(-113709)) (w:=(-144573)) p877x23_24 p877x24_25
private theorem p877x21_25 : Sum (page 877) 672 120 (-364626) := join (a:=672) (n:=64) (m:=56) (z:=(-106344)) (w:=(-258282)) p877x21_23 p877x23_25
private theorem p877x18_25 : Sum (page 877) 576 216 231159 := join (a:=576) (n:=96) (m:=120) (z:=595785) (w:=(-364626)) p877x18_21 p877x21_25
private theorem p877x12_25 : Sum (page 877) 384 408 (-47636) := join (a:=384) (n:=192) (m:=216) (z:=(-278795)) (w:=231159) p877x12_18 p877x18_25
private theorem p877x0_25 : Sum (page 877) 0 792 (-80839) := join (a:=0) (n:=384) (m:=408) (z:=(-33203)) (w:=(-47636)) p877x0_12 p877x12_25
private theorem r877 : Mixed 877 878 := rect_one (certify (K:=1405) (blocks:=792) (s:=(-18915)) (t:=(-80839)) (by decide +kernel) s877x0_8 p877x0_25 (by decide +kernel))
private theorem g877 : Mixed 878 881 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s881x0_1 : Sum (candidate 881) 1 192 5382 := checked (by decide +kernel)
private theorem s881x1_2 : Sum (candidate 881) 193 192 (-10012) := checked (by decide +kernel)
private theorem s881x0_2 : Sum (candidate 881) 1 384 (-4630) := join (a:=1) (n:=192) (m:=192) (z:=5382) (w:=(-10012)) s881x0_1 s881x1_2
private theorem s881x2_3 : Sum (candidate 881) 385 192 (-8414) := checked (by decide +kernel)
private theorem s881x3_4 : Sum (candidate 881) 577 192 15559 := checked (by decide +kernel)
private theorem s881x2_4 : Sum (candidate 881) 385 384 7145 := join (a:=385) (n:=192) (m:=192) (z:=(-8414)) (w:=15559) s881x2_3 s881x3_4
private theorem s881x0_4 : Sum (candidate 881) 1 768 2515 := join (a:=1) (n:=384) (m:=384) (z:=(-4630)) (w:=7145) s881x0_2 s881x2_4
private theorem s881x4_5 : Sum (candidate 881) 769 192 (-15462) := checked (by decide +kernel)
private theorem s881x5_6 : Sum (candidate 881) 961 192 30148 := checked (by decide +kernel)
private theorem s881x4_6 : Sum (candidate 881) 769 384 14686 := join (a:=769) (n:=192) (m:=192) (z:=(-15462)) (w:=30148) s881x4_5 s881x5_6
private theorem s881x6_7 : Sum (candidate 881) 1153 192 (-27357) := checked (by decide +kernel)
private theorem s881x7_8 : Sum (candidate 881) 1345 59 (-8539) := checked (by decide +kernel)
private theorem s881x6_8 : Sum (candidate 881) 1153 251 (-35896) := join (a:=1153) (n:=192) (m:=59) (z:=(-27357)) (w:=(-8539)) s881x6_7 s881x7_8
private theorem s881x4_8 : Sum (candidate 881) 769 635 (-21210) := join (a:=769) (n:=384) (m:=251) (z:=14686) (w:=(-35896)) s881x4_6 s881x6_8
private theorem s881x0_8 : Sum (candidate 881) 1 1403 (-18695) := join (a:=1) (n:=768) (m:=635) (z:=2515) (w:=(-21210)) s881x0_4 s881x4_8
private theorem p881x0_1 : Sum (page 881) 0 32 1045665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x1_2 : Sum (page 881) 32 32 (-842665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x2_3 : Sum (page 881) 64 32 (-1076717) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x1_3 : Sum (page 881) 32 64 (-1919382) := join (a:=32) (n:=32) (m:=32) (z:=(-842665)) (w:=(-1076717)) p881x1_2 p881x2_3
private theorem p881x0_3 : Sum (page 881) 0 96 (-873717) := join (a:=0) (n:=32) (m:=64) (z:=1045665) (w:=(-1919382)) p881x0_1 p881x1_3
private theorem p881x3_4 : Sum (page 881) 96 32 763663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x4_5 : Sum (page 881) 128 32 113509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x5_6 : Sum (page 881) 160 32 36684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x4_6 : Sum (page 881) 128 64 150193 := join (a:=128) (n:=32) (m:=32) (z:=113509) (w:=36684) p881x4_5 p881x5_6
private theorem p881x3_6 : Sum (page 881) 96 96 913856 := join (a:=96) (n:=32) (m:=64) (z:=763663) (w:=150193) p881x3_4 p881x4_6
private theorem p881x0_6 : Sum (page 881) 0 192 40139 := join (a:=0) (n:=96) (m:=96) (z:=(-873717)) (w:=913856) p881x0_3 p881x3_6
private theorem p881x6_7 : Sum (page 881) 192 32 (-497378) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x7_8 : Sum (page 881) 224 32 549021 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x8_9 : Sum (page 881) 256 32 445558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x7_9 : Sum (page 881) 224 64 994579 := join (a:=224) (n:=32) (m:=32) (z:=549021) (w:=445558) p881x7_8 p881x8_9
private theorem p881x6_9 : Sum (page 881) 192 96 497201 := join (a:=192) (n:=32) (m:=64) (z:=(-497378)) (w:=994579) p881x6_7 p881x7_9
private theorem p881x9_10 : Sum (page 881) 288 32 (-790989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x10_11 : Sum (page 881) 320 32 (-255211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x11_12 : Sum (page 881) 352 32 475455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x10_12 : Sum (page 881) 320 64 220244 := join (a:=320) (n:=32) (m:=32) (z:=(-255211)) (w:=475455) p881x10_11 p881x11_12
private theorem p881x9_12 : Sum (page 881) 288 96 (-570745) := join (a:=288) (n:=32) (m:=64) (z:=(-790989)) (w:=220244) p881x9_10 p881x10_12
private theorem p881x6_12 : Sum (page 881) 192 192 (-73544) := join (a:=192) (n:=96) (m:=96) (z:=497201) (w:=(-570745)) p881x6_9 p881x9_12
private theorem p881x0_12 : Sum (page 881) 0 384 (-33405) := join (a:=0) (n:=192) (m:=192) (z:=40139) (w:=(-73544)) p881x0_6 p881x6_12
private theorem p881x12_13 : Sum (page 881) 384 32 363363 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x13_14 : Sum (page 881) 416 32 (-11199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x14_15 : Sum (page 881) 448 32 (-252791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x13_15 : Sum (page 881) 416 64 (-263990) := join (a:=416) (n:=32) (m:=32) (z:=(-11199)) (w:=(-252791)) p881x13_14 p881x14_15
private theorem p881x12_15 : Sum (page 881) 384 96 99373 := join (a:=384) (n:=32) (m:=64) (z:=363363) (w:=(-263990)) p881x12_13 p881x13_15
private theorem p881x15_16 : Sum (page 881) 480 32 (-321927) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x16_17 : Sum (page 881) 512 32 275146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x17_18 : Sum (page 881) 544 32 (-330015) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x16_18 : Sum (page 881) 512 64 (-54869) := join (a:=512) (n:=32) (m:=32) (z:=275146) (w:=(-330015)) p881x16_17 p881x17_18
private theorem p881x15_18 : Sum (page 881) 480 96 (-376796) := join (a:=480) (n:=32) (m:=64) (z:=(-321927)) (w:=(-54869)) p881x15_16 p881x16_18
private theorem p881x12_18 : Sum (page 881) 384 192 (-277423) := join (a:=384) (n:=96) (m:=96) (z:=99373) (w:=(-376796)) p881x12_15 p881x15_18
private theorem p881x18_19 : Sum (page 881) 576 32 (-6521) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x19_20 : Sum (page 881) 608 32 551399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x20_21 : Sum (page 881) 640 32 48167 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x19_21 : Sum (page 881) 608 64 599566 := join (a:=608) (n:=32) (m:=32) (z:=551399) (w:=48167) p881x19_20 p881x20_21
private theorem p881x18_21 : Sum (page 881) 576 96 593045 := join (a:=576) (n:=32) (m:=64) (z:=(-6521)) (w:=599566) p881x18_19 p881x19_21
private theorem p881x21_22 : Sum (page 881) 672 32 (-68816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x22_23 : Sum (page 881) 704 32 (-37145) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x21_23 : Sum (page 881) 672 64 (-105961) := join (a:=672) (n:=32) (m:=32) (z:=(-68816)) (w:=(-37145)) p881x21_22 p881x22_23
private theorem p881x23_24 : Sum (page 881) 736 32 (-113228) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x24_25 : Sum (page 881) 768 22 (-63974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p881x23_25 : Sum (page 881) 736 54 (-177202) := join (a:=736) (n:=32) (m:=22) (z:=(-113228)) (w:=(-63974)) p881x23_24 p881x24_25
private theorem p881x21_25 : Sum (page 881) 672 118 (-283163) := join (a:=672) (n:=64) (m:=54) (z:=(-105961)) (w:=(-177202)) p881x21_23 p881x23_25
private theorem p881x18_25 : Sum (page 881) 576 214 309882 := join (a:=576) (n:=96) (m:=118) (z:=593045) (w:=(-283163)) p881x18_21 p881x21_25
private theorem p881x12_25 : Sum (page 881) 384 406 32459 := join (a:=384) (n:=192) (m:=214) (z:=(-277423)) (w:=309882) p881x12_18 p881x18_25
private theorem p881x0_25 : Sum (page 881) 0 790 (-946) := join (a:=0) (n:=384) (m:=406) (z:=(-33405)) (w:=32459) p881x0_12 p881x12_25
private theorem r881 : Mixed 881 882 := rect_one (certify (K:=1403) (blocks:=790) (s:=(-18695)) (t:=(-946)) (by decide +kernel) s881x0_8 p881x0_25 (by decide +kernel))
private theorem g881 : Mixed 882 883 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s883x0_1 : Sum (candidate 883) 1 192 4533 := checked (by decide +kernel)
private theorem s883x1_2 : Sum (candidate 883) 193 192 (-9055) := checked (by decide +kernel)
private theorem s883x0_2 : Sum (candidate 883) 1 384 (-4522) := join (a:=1) (n:=192) (m:=192) (z:=4533) (w:=(-9055)) s883x0_1 s883x1_2
private theorem s883x2_3 : Sum (candidate 883) 385 192 (-9139) := checked (by decide +kernel)
private theorem s883x3_4 : Sum (candidate 883) 577 192 15855 := checked (by decide +kernel)
private theorem s883x2_4 : Sum (candidate 883) 385 384 6716 := join (a:=385) (n:=192) (m:=192) (z:=(-9139)) (w:=15855) s883x2_3 s883x3_4
private theorem s883x0_4 : Sum (candidate 883) 1 768 2194 := join (a:=1) (n:=384) (m:=384) (z:=(-4522)) (w:=6716) s883x0_2 s883x2_4
private theorem s883x4_5 : Sum (candidate 883) 769 192 (-15596) := checked (by decide +kernel)
private theorem s883x5_6 : Sum (candidate 883) 961 192 30935 := checked (by decide +kernel)
private theorem s883x4_6 : Sum (candidate 883) 769 384 15339 := join (a:=769) (n:=192) (m:=192) (z:=(-15596)) (w:=30935) s883x4_5 s883x5_6
private theorem s883x6_7 : Sum (candidate 883) 1153 192 (-28429) := checked (by decide +kernel)
private theorem s883x7_8 : Sum (candidate 883) 1345 57 (-7934) := checked (by decide +kernel)
private theorem s883x6_8 : Sum (candidate 883) 1153 249 (-36363) := join (a:=1153) (n:=192) (m:=57) (z:=(-28429)) (w:=(-7934)) s883x6_7 s883x7_8
private theorem s883x4_8 : Sum (candidate 883) 769 633 (-21024) := join (a:=769) (n:=384) (m:=249) (z:=15339) (w:=(-36363)) s883x4_6 s883x6_8
private theorem s883x0_8 : Sum (candidate 883) 1 1401 (-18830) := join (a:=1) (n:=768) (m:=633) (z:=2194) (w:=(-21024)) s883x0_4 s883x4_8
private theorem p883x0_1 : Sum (page 883) 0 32 1043307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x1_2 : Sum (page 883) 32 32 (-840719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x2_3 : Sum (page 883) 64 32 (-1074243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x1_3 : Sum (page 883) 32 64 (-1914962) := join (a:=32) (n:=32) (m:=32) (z:=(-840719)) (w:=(-1074243)) p883x1_2 p883x2_3
private theorem p883x0_3 : Sum (page 883) 0 96 (-871655) := join (a:=0) (n:=32) (m:=64) (z:=1043307) (w:=(-1914962)) p883x0_1 p883x1_3
private theorem p883x3_4 : Sum (page 883) 96 32 761940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x4_5 : Sum (page 883) 128 32 113177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x5_6 : Sum (page 883) 160 32 36706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x4_6 : Sum (page 883) 128 64 149883 := join (a:=128) (n:=32) (m:=32) (z:=113177) (w:=36706) p883x4_5 p883x5_6
private theorem p883x3_6 : Sum (page 883) 96 96 911823 := join (a:=96) (n:=32) (m:=64) (z:=761940) (w:=149883) p883x3_4 p883x4_6
private theorem p883x0_6 : Sum (page 883) 0 192 40168 := join (a:=0) (n:=96) (m:=96) (z:=(-871655)) (w:=911823) p883x0_3 p883x3_6
private theorem p883x6_7 : Sum (page 883) 192 32 (-496285) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x7_8 : Sum (page 883) 224 32 547831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x8_9 : Sum (page 883) 256 32 444602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x7_9 : Sum (page 883) 224 64 992433 := join (a:=224) (n:=32) (m:=32) (z:=547831) (w:=444602) p883x7_8 p883x8_9
private theorem p883x6_9 : Sum (page 883) 192 96 496148 := join (a:=192) (n:=32) (m:=64) (z:=(-496285)) (w:=992433) p883x6_7 p883x7_9
private theorem p883x9_10 : Sum (page 883) 288 32 (-789164) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x10_11 : Sum (page 883) 320 32 (-254631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x11_12 : Sum (page 883) 352 32 474342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x10_12 : Sum (page 883) 320 64 219711 := join (a:=320) (n:=32) (m:=32) (z:=(-254631)) (w:=474342) p883x10_11 p883x11_12
private theorem p883x9_12 : Sum (page 883) 288 96 (-569453) := join (a:=288) (n:=32) (m:=64) (z:=(-789164)) (w:=219711) p883x9_10 p883x10_12
private theorem p883x6_12 : Sum (page 883) 192 192 (-73305) := join (a:=192) (n:=96) (m:=96) (z:=496148) (w:=(-569453)) p883x6_9 p883x9_12
private theorem p883x0_12 : Sum (page 883) 0 384 (-33137) := join (a:=0) (n:=192) (m:=192) (z:=40168) (w:=(-73305)) p883x0_6 p883x6_12
private theorem p883x12_13 : Sum (page 883) 384 32 362544 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x13_14 : Sum (page 883) 416 32 (-11300) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x14_15 : Sum (page 883) 448 32 (-252177) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x13_15 : Sum (page 883) 416 64 (-263477) := join (a:=416) (n:=32) (m:=32) (z:=(-11300)) (w:=(-252177)) p883x13_14 p883x14_15
private theorem p883x12_15 : Sum (page 883) 384 96 99067 := join (a:=384) (n:=32) (m:=64) (z:=362544) (w:=(-263477)) p883x12_13 p883x13_15
private theorem p883x15_16 : Sum (page 883) 480 32 (-321251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x16_17 : Sum (page 883) 512 32 274586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x17_18 : Sum (page 883) 544 32 (-329293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x16_18 : Sum (page 883) 512 64 (-54707) := join (a:=512) (n:=32) (m:=32) (z:=274586) (w:=(-329293)) p883x16_17 p883x17_18
private theorem p883x15_18 : Sum (page 883) 480 96 (-375958) := join (a:=480) (n:=32) (m:=64) (z:=(-321251)) (w:=(-54707)) p883x15_16 p883x16_18
private theorem p883x12_18 : Sum (page 883) 384 192 (-276891) := join (a:=384) (n:=96) (m:=96) (z:=99067) (w:=(-375958)) p883x12_15 p883x15_18
private theorem p883x18_19 : Sum (page 883) 576 32 (-6508) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x19_20 : Sum (page 883) 608 32 550153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x20_21 : Sum (page 883) 640 32 48051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x19_21 : Sum (page 883) 608 64 598204 := join (a:=608) (n:=32) (m:=32) (z:=550153) (w:=48051) p883x19_20 p883x20_21
private theorem p883x18_21 : Sum (page 883) 576 96 591696 := join (a:=576) (n:=32) (m:=64) (z:=(-6508)) (w:=598204) p883x18_19 p883x19_21
private theorem p883x21_22 : Sum (page 883) 672 32 (-68562) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x22_23 : Sum (page 883) 704 32 (-37036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x21_23 : Sum (page 883) 672 64 (-105598) := join (a:=672) (n:=32) (m:=32) (z:=(-68562)) (w:=(-37036)) p883x21_22 p883x22_23
private theorem p883x23_24 : Sum (page 883) 736 32 (-113031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x24_25 : Sum (page 883) 768 21 (-107253) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p883x23_25 : Sum (page 883) 736 53 (-220284) := join (a:=736) (n:=32) (m:=21) (z:=(-113031)) (w:=(-107253)) p883x23_24 p883x24_25
private theorem p883x21_25 : Sum (page 883) 672 117 (-325882) := join (a:=672) (n:=64) (m:=53) (z:=(-105598)) (w:=(-220284)) p883x21_23 p883x23_25
private theorem p883x18_25 : Sum (page 883) 576 213 265814 := join (a:=576) (n:=96) (m:=117) (z:=591696) (w:=(-325882)) p883x18_21 p883x21_25
private theorem p883x12_25 : Sum (page 883) 384 405 (-11077) := join (a:=384) (n:=192) (m:=213) (z:=(-276891)) (w:=265814) p883x12_18 p883x18_25
private theorem p883x0_25 : Sum (page 883) 0 789 (-44214) := join (a:=0) (n:=384) (m:=405) (z:=(-33137)) (w:=(-11077)) p883x0_12 p883x12_25
private theorem r883 : Mixed 883 884 := rect_one (certify (K:=1401) (blocks:=789) (s:=(-18830)) (t:=(-44214)) (by decide +kernel) s883x0_8 p883x0_25 (by decide +kernel))
private theorem g883 : Mixed 884 887 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s887x0_1 : Sum (candidate 887) 1 192 5041 := checked (by decide +kernel)
private theorem s887x1_2 : Sum (candidate 887) 193 192 (-9701) := checked (by decide +kernel)
private theorem s887x0_2 : Sum (candidate 887) 1 384 (-4660) := join (a:=1) (n:=192) (m:=192) (z:=5041) (w:=(-9701)) s887x0_1 s887x1_2
private theorem s887x2_3 : Sum (candidate 887) 385 192 (-9538) := checked (by decide +kernel)
private theorem s887x3_4 : Sum (candidate 887) 577 192 16165 := checked (by decide +kernel)
private theorem s887x2_4 : Sum (candidate 887) 385 384 6627 := join (a:=385) (n:=192) (m:=192) (z:=(-9538)) (w:=16165) s887x2_3 s887x3_4
private theorem s887x0_4 : Sum (candidate 887) 1 768 1967 := join (a:=1) (n:=384) (m:=384) (z:=(-4660)) (w:=6627) s887x0_2 s887x2_4
private theorem s887x4_5 : Sum (candidate 887) 769 192 (-15574) := checked (by decide +kernel)
private theorem s887x5_6 : Sum (candidate 887) 961 192 31036 := checked (by decide +kernel)
private theorem s887x4_6 : Sum (candidate 887) 769 384 15462 := join (a:=769) (n:=192) (m:=192) (z:=(-15574)) (w:=31036) s887x4_5 s887x5_6
private theorem s887x6_7 : Sum (candidate 887) 1153 192 (-29621) := checked (by decide +kernel)
private theorem s887x7_8 : Sum (candidate 887) 1345 54 (-7099) := checked (by decide +kernel)
private theorem s887x6_8 : Sum (candidate 887) 1153 246 (-36720) := join (a:=1153) (n:=192) (m:=54) (z:=(-29621)) (w:=(-7099)) s887x6_7 s887x7_8
private theorem s887x4_8 : Sum (candidate 887) 769 630 (-21258) := join (a:=769) (n:=384) (m:=246) (z:=15462) (w:=(-36720)) s887x4_6 s887x6_8
private theorem s887x0_8 : Sum (candidate 887) 1 1398 (-19291) := join (a:=1) (n:=768) (m:=630) (z:=1967) (w:=(-21258)) s887x0_4 s887x4_8
private theorem p887x0_1 : Sum (page 887) 0 32 1038548 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x1_2 : Sum (page 887) 32 32 (-836904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x2_3 : Sum (page 887) 64 32 (-1069323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x1_3 : Sum (page 887) 32 64 (-1906227) := join (a:=32) (n:=32) (m:=32) (z:=(-836904)) (w:=(-1069323)) p887x1_2 p887x2_3
private theorem p887x0_3 : Sum (page 887) 0 96 (-867679) := join (a:=0) (n:=32) (m:=64) (z:=1038548) (w:=(-1906227)) p887x0_1 p887x1_3
private theorem p887x3_4 : Sum (page 887) 96 32 758503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x4_5 : Sum (page 887) 128 32 112720 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x5_6 : Sum (page 887) 160 32 36533 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x4_6 : Sum (page 887) 128 64 149253 := join (a:=128) (n:=32) (m:=32) (z:=112720) (w:=36533) p887x4_5 p887x5_6
private theorem p887x3_6 : Sum (page 887) 96 96 907756 := join (a:=96) (n:=32) (m:=64) (z:=758503) (w:=149253) p887x3_4 p887x4_6
private theorem p887x0_6 : Sum (page 887) 0 192 40077 := join (a:=0) (n:=96) (m:=96) (z:=(-867679)) (w:=907756) p887x0_3 p887x3_6
private theorem p887x6_7 : Sum (page 887) 192 32 (-494013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x7_8 : Sum (page 887) 224 32 545235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x8_9 : Sum (page 887) 256 32 442523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x7_9 : Sum (page 887) 224 64 987758 := join (a:=224) (n:=32) (m:=32) (z:=545235) (w:=442523) p887x7_8 p887x8_9
private theorem p887x6_9 : Sum (page 887) 192 96 493745 := join (a:=192) (n:=32) (m:=64) (z:=(-494013)) (w:=987758) p887x6_7 p887x7_9
private theorem p887x9_10 : Sum (page 887) 288 32 (-785658) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x10_11 : Sum (page 887) 320 32 (-253465) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x11_12 : Sum (page 887) 352 32 472193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x10_12 : Sum (page 887) 320 64 218728 := join (a:=320) (n:=32) (m:=32) (z:=(-253465)) (w:=472193) p887x10_11 p887x11_12
private theorem p887x9_12 : Sum (page 887) 288 96 (-566930) := join (a:=288) (n:=32) (m:=64) (z:=(-785658)) (w:=218728) p887x9_10 p887x10_12
private theorem p887x6_12 : Sum (page 887) 192 192 (-73185) := join (a:=192) (n:=96) (m:=96) (z:=493745) (w:=(-566930)) p887x6_9 p887x9_12
private theorem p887x0_12 : Sum (page 887) 0 384 (-33108) := join (a:=0) (n:=192) (m:=192) (z:=40077) (w:=(-73185)) p887x0_6 p887x6_12
private theorem p887x12_13 : Sum (page 887) 384 32 361017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x13_14 : Sum (page 887) 416 32 (-11266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x14_15 : Sum (page 887) 448 32 (-251007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x13_15 : Sum (page 887) 416 64 (-262273) := join (a:=416) (n:=32) (m:=32) (z:=(-11266)) (w:=(-251007)) p887x13_14 p887x14_15
private theorem p887x12_15 : Sum (page 887) 384 96 98744 := join (a:=384) (n:=32) (m:=64) (z:=361017) (w:=(-262273)) p887x12_13 p887x13_15
private theorem p887x15_16 : Sum (page 887) 480 32 (-319757) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x16_17 : Sum (page 887) 512 32 273350 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x17_18 : Sum (page 887) 544 32 (-327749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x16_18 : Sum (page 887) 512 64 (-54399) := join (a:=512) (n:=32) (m:=32) (z:=273350) (w:=(-327749)) p887x16_17 p887x17_18
private theorem p887x15_18 : Sum (page 887) 480 96 (-374156) := join (a:=480) (n:=32) (m:=64) (z:=(-319757)) (w:=(-54399)) p887x15_16 p887x16_18
private theorem p887x12_18 : Sum (page 887) 384 192 (-275412) := join (a:=384) (n:=96) (m:=96) (z:=98744) (w:=(-374156)) p887x12_15 p887x15_18
private theorem p887x18_19 : Sum (page 887) 576 32 (-6449) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x19_20 : Sum (page 887) 608 32 547781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x20_21 : Sum (page 887) 640 32 47860 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x19_21 : Sum (page 887) 608 64 595641 := join (a:=608) (n:=32) (m:=32) (z:=547781) (w:=47860) p887x19_20 p887x20_21
private theorem p887x18_21 : Sum (page 887) 576 96 589192 := join (a:=576) (n:=32) (m:=64) (z:=(-6449)) (w:=595641) p887x18_19 p887x19_21
private theorem p887x21_22 : Sum (page 887) 672 32 (-68370) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x22_23 : Sum (page 887) 704 32 (-36824) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x21_23 : Sum (page 887) 672 64 (-105194) := join (a:=672) (n:=32) (m:=32) (z:=(-68370)) (w:=(-36824)) p887x21_22 p887x22_23
private theorem p887x23_24 : Sum (page 887) 736 32 (-112429) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x24_25 : Sum (page 887) 768 19 (-154199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p887x23_25 : Sum (page 887) 736 51 (-266628) := join (a:=736) (n:=32) (m:=19) (z:=(-112429)) (w:=(-154199)) p887x23_24 p887x24_25
private theorem p887x21_25 : Sum (page 887) 672 115 (-371822) := join (a:=672) (n:=64) (m:=51) (z:=(-105194)) (w:=(-266628)) p887x21_23 p887x23_25
private theorem p887x18_25 : Sum (page 887) 576 211 217370 := join (a:=576) (n:=96) (m:=115) (z:=589192) (w:=(-371822)) p887x18_21 p887x21_25
private theorem p887x12_25 : Sum (page 887) 384 403 (-58042) := join (a:=384) (n:=192) (m:=211) (z:=(-275412)) (w:=217370) p887x12_18 p887x18_25
private theorem p887x0_25 : Sum (page 887) 0 787 (-91150) := join (a:=0) (n:=384) (m:=403) (z:=(-33108)) (w:=(-58042)) p887x0_12 p887x12_25
private theorem r887 : Mixed 887 888 := rect_one (certify (K:=1398) (blocks:=787) (s:=(-19291)) (t:=(-91150)) (by decide +kernel) s887x0_8 p887x0_25 (by decide +kernel))
private theorem g887 : Mixed 888 907 := from_sparse (skip_interval (n:=19) (w:=0x80a080180822040e8080607028082604058080e08) (by decide +kernel))
private theorem s907x0_1 : Sum (candidate 907) 1 192 7293 := checked (by decide +kernel)
private theorem s907x1_2 : Sum (candidate 907) 193 192 (-12320) := checked (by decide +kernel)
private theorem s907x0_2 : Sum (candidate 907) 1 384 (-5027) := join (a:=1) (n:=192) (m:=192) (z:=7293) (w:=(-12320)) s907x0_1 s907x1_2
private theorem s907x2_3 : Sum (candidate 907) 385 192 (-11250) := checked (by decide +kernel)
private theorem s907x3_4 : Sum (candidate 907) 577 192 17342 := checked (by decide +kernel)
private theorem s907x2_4 : Sum (candidate 907) 385 384 6092 := join (a:=385) (n:=192) (m:=192) (z:=(-11250)) (w:=17342) s907x2_3 s907x3_4
private theorem s907x0_4 : Sum (candidate 907) 1 768 1065 := join (a:=1) (n:=384) (m:=384) (z:=(-5027)) (w:=6092) s907x0_2 s907x2_4
private theorem s907x4_5 : Sum (candidate 907) 769 192 (-13938) := checked (by decide +kernel)
private theorem s907x5_6 : Sum (candidate 907) 961 192 30484 := checked (by decide +kernel)
private theorem s907x4_6 : Sum (candidate 907) 769 384 16546 := join (a:=769) (n:=192) (m:=192) (z:=(-13938)) (w:=30484) s907x4_5 s907x5_6
private theorem s907x6_7 : Sum (candidate 907) 1153 192 (-34659) := checked (by decide +kernel)
private theorem s907x7_8 : Sum (candidate 907) 1345 38 (-2514) := checked (by decide +kernel)
private theorem s907x6_8 : Sum (candidate 907) 1153 230 (-37173) := join (a:=1153) (n:=192) (m:=38) (z:=(-34659)) (w:=(-2514)) s907x6_7 s907x7_8
private theorem s907x4_8 : Sum (candidate 907) 769 614 (-20627) := join (a:=769) (n:=384) (m:=230) (z:=16546) (w:=(-37173)) s907x4_6 s907x6_8
private theorem s907x0_8 : Sum (candidate 907) 1 1382 (-19562) := join (a:=1) (n:=768) (m:=614) (z:=1065) (w:=(-20627)) s907x0_4 s907x4_8
private theorem p907x0_1 : Sum (page 907) 0 32 1015660 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x1_2 : Sum (page 907) 32 32 (-818467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x2_3 : Sum (page 907) 64 32 (-1045800) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x1_3 : Sum (page 907) 32 64 (-1864267) := join (a:=32) (n:=32) (m:=32) (z:=(-818467)) (w:=(-1045800)) p907x1_2 p907x2_3
private theorem p907x0_3 : Sum (page 907) 0 96 (-848607) := join (a:=0) (n:=32) (m:=64) (z:=1015660) (w:=(-1864267)) p907x0_1 p907x1_3
private theorem p907x3_4 : Sum (page 907) 96 32 741751 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x4_5 : Sum (page 907) 128 32 110197 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x5_6 : Sum (page 907) 160 32 35796 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x4_6 : Sum (page 907) 128 64 145993 := join (a:=128) (n:=32) (m:=32) (z:=110197) (w:=35796) p907x4_5 p907x5_6
private theorem p907x3_6 : Sum (page 907) 96 96 887744 := join (a:=96) (n:=32) (m:=64) (z:=741751) (w:=145993) p907x3_4 p907x4_6
private theorem p907x0_6 : Sum (page 907) 0 192 39137 := join (a:=0) (n:=96) (m:=96) (z:=(-848607)) (w:=887744) p907x0_3 p907x3_6
private theorem p907x6_7 : Sum (page 907) 192 32 (-483130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x7_8 : Sum (page 907) 224 32 533324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x8_9 : Sum (page 907) 256 32 432915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x7_9 : Sum (page 907) 224 64 966239 := join (a:=224) (n:=32) (m:=32) (z:=533324) (w:=432915) p907x7_8 p907x8_9
private theorem p907x6_9 : Sum (page 907) 192 96 483109 := join (a:=192) (n:=32) (m:=64) (z:=(-483130)) (w:=966239) p907x6_7 p907x7_9
private theorem p907x9_10 : Sum (page 907) 288 32 (-768391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x10_11 : Sum (page 907) 320 32 (-247857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x11_12 : Sum (page 907) 352 32 461823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x10_12 : Sum (page 907) 320 64 213966 := join (a:=320) (n:=32) (m:=32) (z:=(-247857)) (w:=461823) p907x10_11 p907x11_12
private theorem p907x9_12 : Sum (page 907) 288 96 (-554425) := join (a:=288) (n:=32) (m:=64) (z:=(-768391)) (w:=213966) p907x9_10 p907x10_12
private theorem p907x6_12 : Sum (page 907) 192 192 (-71316) := join (a:=192) (n:=96) (m:=96) (z:=483109) (w:=(-554425)) p907x6_9 p907x9_12
private theorem p907x0_12 : Sum (page 907) 0 384 (-32179) := join (a:=0) (n:=192) (m:=192) (z:=39137) (w:=(-71316)) p907x0_6 p907x6_12
private theorem p907x12_13 : Sum (page 907) 384 32 353059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x13_14 : Sum (page 907) 416 32 (-10943) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x14_15 : Sum (page 907) 448 32 (-245539) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x13_15 : Sum (page 907) 416 64 (-256482) := join (a:=416) (n:=32) (m:=32) (z:=(-10943)) (w:=(-245539)) p907x13_14 p907x14_15
private theorem p907x12_15 : Sum (page 907) 384 96 96577 := join (a:=384) (n:=32) (m:=64) (z:=353059) (w:=(-256482)) p907x12_13 p907x13_15
private theorem p907x15_16 : Sum (page 907) 480 32 (-312684) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x16_17 : Sum (page 907) 512 32 267207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x17_18 : Sum (page 907) 544 32 (-320599) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x16_18 : Sum (page 907) 512 64 (-53392) := join (a:=512) (n:=32) (m:=32) (z:=267207) (w:=(-320599)) p907x16_17 p907x17_18
private theorem p907x15_18 : Sum (page 907) 480 96 (-366076) := join (a:=480) (n:=32) (m:=64) (z:=(-312684)) (w:=(-53392)) p907x15_16 p907x16_18
private theorem p907x12_18 : Sum (page 907) 384 192 (-269499) := join (a:=384) (n:=96) (m:=96) (z:=96577) (w:=(-366076)) p907x12_15 p907x15_18
private theorem p907x18_19 : Sum (page 907) 576 32 (-6305) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x19_20 : Sum (page 907) 608 32 535663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x20_21 : Sum (page 907) 640 32 46819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x19_21 : Sum (page 907) 608 64 582482 := join (a:=608) (n:=32) (m:=32) (z:=535663) (w:=46819) p907x19_20 p907x20_21
private theorem p907x18_21 : Sum (page 907) 576 96 576177 := join (a:=576) (n:=32) (m:=64) (z:=(-6305)) (w:=582482) p907x18_19 p907x19_21
private theorem p907x21_22 : Sum (page 907) 672 32 (-66804) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x22_23 : Sum (page 907) 704 32 (-36043) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x21_23 : Sum (page 907) 672 64 (-102847) := join (a:=672) (n:=32) (m:=32) (z:=(-66804)) (w:=(-36043)) p907x21_22 p907x22_23
private theorem p907x23_24 : Sum (page 907) 736 32 (-109995) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x24_25 : Sum (page 907) 768 11 (-142980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p907x23_25 : Sum (page 907) 736 43 (-252975) := join (a:=736) (n:=32) (m:=11) (z:=(-109995)) (w:=(-142980)) p907x23_24 p907x24_25
private theorem p907x21_25 : Sum (page 907) 672 107 (-355822) := join (a:=672) (n:=64) (m:=43) (z:=(-102847)) (w:=(-252975)) p907x21_23 p907x23_25
private theorem p907x18_25 : Sum (page 907) 576 203 220355 := join (a:=576) (n:=96) (m:=107) (z:=576177) (w:=(-355822)) p907x18_21 p907x21_25
private theorem p907x12_25 : Sum (page 907) 384 395 (-49144) := join (a:=384) (n:=192) (m:=203) (z:=(-269499)) (w:=220355) p907x12_18 p907x18_25
private theorem p907x0_25 : Sum (page 907) 0 779 (-81323) := join (a:=0) (n:=384) (m:=395) (z:=(-32179)) (w:=(-49144)) p907x0_12 p907x12_25
private theorem r907 : Mixed 907 908 := rect_one (certify (K:=1382) (blocks:=779) (s:=(-19562)) (t:=(-81323)) (by decide +kernel) s907x0_8 p907x0_25 (by decide +kernel))
private theorem g907 : Mixed 908 911 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s911x0_1 : Sum (candidate 911) 1 192 7057 := checked (by decide +kernel)
private theorem s911x1_2 : Sum (candidate 911) 193 192 (-12523) := checked (by decide +kernel)
private theorem s911x0_2 : Sum (candidate 911) 1 384 (-5466) := join (a:=1) (n:=192) (m:=192) (z:=7057) (w:=(-12523)) s911x0_1 s911x1_2
private theorem s911x2_3 : Sum (candidate 911) 385 192 (-10626) := checked (by decide +kernel)
private theorem s911x3_4 : Sum (candidate 911) 577 192 17209 := checked (by decide +kernel)
private theorem s911x2_4 : Sum (candidate 911) 385 384 6583 := join (a:=385) (n:=192) (m:=192) (z:=(-10626)) (w:=17209) s911x2_3 s911x3_4
private theorem s911x0_4 : Sum (candidate 911) 1 768 1117 := join (a:=1) (n:=384) (m:=384) (z:=(-5466)) (w:=6583) s911x0_2 s911x2_4
private theorem s911x4_5 : Sum (candidate 911) 769 192 (-13644) := checked (by decide +kernel)
private theorem s911x5_6 : Sum (candidate 911) 961 192 29855 := checked (by decide +kernel)
private theorem s911x4_6 : Sum (candidate 911) 769 384 16211 := join (a:=769) (n:=192) (m:=192) (z:=(-13644)) (w:=29855) s911x4_5 s911x5_6
private theorem s911x6_7 : Sum (candidate 911) 1153 192 (-34626) := checked (by decide +kernel)
private theorem s911x7_8 : Sum (candidate 911) 1345 35 (-2035) := checked (by decide +kernel)
private theorem s911x6_8 : Sum (candidate 911) 1153 227 (-36661) := join (a:=1153) (n:=192) (m:=35) (z:=(-34626)) (w:=(-2035)) s911x6_7 s911x7_8
private theorem s911x4_8 : Sum (candidate 911) 769 611 (-20450) := join (a:=769) (n:=384) (m:=227) (z:=16211) (w:=(-36661)) s911x4_6 s911x6_8
private theorem s911x0_8 : Sum (candidate 911) 1 1379 (-19333) := join (a:=1) (n:=768) (m:=611) (z:=1117) (w:=(-20450)) s911x0_4 s911x4_8
private theorem p911x0_1 : Sum (page 911) 0 32 1011198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x1_2 : Sum (page 911) 32 32 (-814853) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x2_3 : Sum (page 911) 64 32 (-1041147) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x1_3 : Sum (page 911) 32 64 (-1856000) := join (a:=32) (n:=32) (m:=32) (z:=(-814853)) (w:=(-1041147)) p911x1_2 p911x2_3
private theorem p911x0_3 : Sum (page 911) 0 96 (-844802) := join (a:=0) (n:=32) (m:=64) (z:=1011198) (w:=(-1856000)) p911x0_1 p911x1_3
private theorem p911x3_4 : Sum (page 911) 96 32 738457 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x4_5 : Sum (page 911) 128 32 109706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x5_6 : Sum (page 911) 160 32 35570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x4_6 : Sum (page 911) 128 64 145276 := join (a:=128) (n:=32) (m:=32) (z:=109706) (w:=35570) p911x4_5 p911x5_6
private theorem p911x3_6 : Sum (page 911) 96 96 883733 := join (a:=96) (n:=32) (m:=64) (z:=738457) (w:=145276) p911x3_4 p911x4_6
private theorem p911x0_6 : Sum (page 911) 0 192 38931 := join (a:=0) (n:=96) (m:=96) (z:=(-844802)) (w:=883733) p911x0_3 p911x3_6
private theorem p911x6_7 : Sum (page 911) 192 32 (-481031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x7_8 : Sum (page 911) 224 32 530945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x8_9 : Sum (page 911) 256 32 430893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x7_9 : Sum (page 911) 224 64 961838 := join (a:=224) (n:=32) (m:=32) (z:=530945) (w:=430893) p911x7_8 p911x8_9
private theorem p911x6_9 : Sum (page 911) 192 96 480807 := join (a:=192) (n:=32) (m:=64) (z:=(-481031)) (w:=961838) p911x6_7 p911x7_9
private theorem p911x9_10 : Sum (page 911) 288 32 (-765020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x10_11 : Sum (page 911) 320 32 (-246771) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x11_12 : Sum (page 911) 352 32 459722 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x10_12 : Sum (page 911) 320 64 212951 := join (a:=320) (n:=32) (m:=32) (z:=(-246771)) (w:=459722) p911x10_11 p911x11_12
private theorem p911x9_12 : Sum (page 911) 288 96 (-552069) := join (a:=288) (n:=32) (m:=64) (z:=(-765020)) (w:=212951) p911x9_10 p911x10_12
private theorem p911x6_12 : Sum (page 911) 192 192 (-71262) := join (a:=192) (n:=96) (m:=96) (z:=480807) (w:=(-552069)) p911x6_9 p911x9_12
private theorem p911x0_12 : Sum (page 911) 0 384 (-32331) := join (a:=0) (n:=192) (m:=192) (z:=38931) (w:=(-71262)) p911x0_6 p911x6_12
private theorem p911x12_13 : Sum (page 911) 384 32 351431 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x13_14 : Sum (page 911) 416 32 (-10924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x14_15 : Sum (page 911) 448 32 (-244517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x13_15 : Sum (page 911) 416 64 (-255441) := join (a:=416) (n:=32) (m:=32) (z:=(-10924)) (w:=(-244517)) p911x13_14 p911x14_15
private theorem p911x12_15 : Sum (page 911) 384 96 95990 := join (a:=384) (n:=32) (m:=64) (z:=351431) (w:=(-255441)) p911x12_13 p911x13_15
private theorem p911x15_16 : Sum (page 911) 480 32 (-311303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x16_17 : Sum (page 911) 512 32 266030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x17_18 : Sum (page 911) 544 32 (-319151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x16_18 : Sum (page 911) 512 64 (-53121) := join (a:=512) (n:=32) (m:=32) (z:=266030) (w:=(-319151)) p911x16_17 p911x17_18
private theorem p911x15_18 : Sum (page 911) 480 96 (-364424) := join (a:=480) (n:=32) (m:=64) (z:=(-311303)) (w:=(-53121)) p911x15_16 p911x16_18
private theorem p911x12_18 : Sum (page 911) 384 192 (-268434) := join (a:=384) (n:=96) (m:=96) (z:=95990) (w:=(-364424)) p911x12_15 p911x15_18
private theorem p911x18_19 : Sum (page 911) 576 32 (-6212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x19_20 : Sum (page 911) 608 32 533267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x20_21 : Sum (page 911) 640 32 46650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x19_21 : Sum (page 911) 608 64 579917 := join (a:=608) (n:=32) (m:=32) (z:=533267) (w:=46650) p911x19_20 p911x20_21
private theorem p911x18_21 : Sum (page 911) 576 96 573705 := join (a:=576) (n:=32) (m:=64) (z:=(-6212)) (w:=579917) p911x18_19 p911x19_21
private theorem p911x21_22 : Sum (page 911) 672 32 (-66504) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x22_23 : Sum (page 911) 704 32 (-35891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x21_23 : Sum (page 911) 672 64 (-102395) := join (a:=672) (n:=32) (m:=32) (z:=(-66504)) (w:=(-35891)) p911x21_22 p911x22_23
private theorem p911x23_24 : Sum (page 911) 736 32 (-109454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x24_25 : Sum (page 911) 768 9 (-94159) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p911x23_25 : Sum (page 911) 736 41 (-203613) := join (a:=736) (n:=32) (m:=9) (z:=(-109454)) (w:=(-94159)) p911x23_24 p911x24_25
private theorem p911x21_25 : Sum (page 911) 672 105 (-306008) := join (a:=672) (n:=64) (m:=41) (z:=(-102395)) (w:=(-203613)) p911x21_23 p911x23_25
private theorem p911x18_25 : Sum (page 911) 576 201 267697 := join (a:=576) (n:=96) (m:=105) (z:=573705) (w:=(-306008)) p911x18_21 p911x21_25
private theorem p911x12_25 : Sum (page 911) 384 393 (-737) := join (a:=384) (n:=192) (m:=201) (z:=(-268434)) (w:=267697) p911x12_18 p911x18_25
private theorem p911x0_25 : Sum (page 911) 0 777 (-33068) := join (a:=0) (n:=384) (m:=393) (z:=(-32331)) (w:=(-737)) p911x0_12 p911x12_25
private theorem r911 : Mixed 911 912 := rect_one (certify (K:=1379) (blocks:=777) (s:=(-19333)) (t:=(-33068)) (by decide +kernel) s911x0_8 p911x0_25 (by decide +kernel))
private theorem g911 : Mixed 912 919 := from_sparse (skip_interval (n:=7) (w:=0x80e04018081610) (by decide +kernel))
private theorem s919x0_1 : Sum (candidate 919) 1 192 7117 := checked (by decide +kernel)
private theorem s919x1_2 : Sum (candidate 919) 193 192 (-13191) := checked (by decide +kernel)
private theorem s919x0_2 : Sum (candidate 919) 1 384 (-6074) := join (a:=1) (n:=192) (m:=192) (z:=7117) (w:=(-13191)) s919x0_1 s919x1_2
private theorem s919x2_3 : Sum (candidate 919) 385 192 (-9885) := checked (by decide +kernel)
private theorem s919x3_4 : Sum (candidate 919) 577 192 16956 := checked (by decide +kernel)
private theorem s919x2_4 : Sum (candidate 919) 385 384 7071 := join (a:=385) (n:=192) (m:=192) (z:=(-9885)) (w:=16956) s919x2_3 s919x3_4
private theorem s919x0_4 : Sum (candidate 919) 1 768 997 := join (a:=1) (n:=384) (m:=384) (z:=(-6074)) (w:=7071) s919x0_2 s919x2_4
private theorem s919x4_5 : Sum (candidate 919) 769 192 (-13933) := checked (by decide +kernel)
private theorem s919x5_6 : Sum (candidate 919) 961 192 28066 := checked (by decide +kernel)
private theorem s919x4_6 : Sum (candidate 919) 769 384 14133 := join (a:=769) (n:=192) (m:=192) (z:=(-13933)) (w:=28066) s919x4_5 s919x5_6
private theorem s919x6_7 : Sum (candidate 919) 1153 192 (-33278) := checked (by decide +kernel)
private theorem s919x7_8 : Sum (candidate 919) 1345 28 (-1229) := checked (by decide +kernel)
private theorem s919x6_8 : Sum (candidate 919) 1153 220 (-34507) := join (a:=1153) (n:=192) (m:=28) (z:=(-33278)) (w:=(-1229)) s919x6_7 s919x7_8
private theorem s919x4_8 : Sum (candidate 919) 769 604 (-20374) := join (a:=769) (n:=384) (m:=220) (z:=14133) (w:=(-34507)) s919x4_6 s919x6_8
private theorem s919x0_8 : Sum (candidate 919) 1 1372 (-19377) := join (a:=1) (n:=768) (m:=604) (z:=997) (w:=(-20374)) s919x0_4 s919x4_8
private theorem p919x0_1 : Sum (page 919) 0 32 1002364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x1_2 : Sum (page 919) 32 32 (-807758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x2_3 : Sum (page 919) 64 32 (-1032153) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x1_3 : Sum (page 919) 32 64 (-1839911) := join (a:=32) (n:=32) (m:=32) (z:=(-807758)) (w:=(-1032153)) p919x1_2 p919x2_3
private theorem p919x0_3 : Sum (page 919) 0 96 (-837547) := join (a:=0) (n:=32) (m:=64) (z:=1002364) (w:=(-1839911)) p919x0_1 p919x1_3
private theorem p919x3_4 : Sum (page 919) 96 32 732092 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x4_5 : Sum (page 919) 128 32 108796 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x5_6 : Sum (page 919) 160 32 35243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x4_6 : Sum (page 919) 128 64 144039 := join (a:=128) (n:=32) (m:=32) (z:=108796) (w:=35243) p919x4_5 p919x5_6
private theorem p919x3_6 : Sum (page 919) 96 96 876131 := join (a:=96) (n:=32) (m:=64) (z:=732092) (w:=144039) p919x3_4 p919x4_6
private theorem p919x0_6 : Sum (page 919) 0 192 38584 := join (a:=0) (n:=96) (m:=96) (z:=(-837547)) (w:=876131) p919x0_3 p919x3_6
private theorem p919x6_7 : Sum (page 919) 192 32 (-476881) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x7_8 : Sum (page 919) 224 32 526296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x8_9 : Sum (page 919) 256 32 427215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x7_9 : Sum (page 919) 224 64 953511 := join (a:=224) (n:=32) (m:=32) (z:=526296) (w:=427215) p919x7_8 p919x8_9
private theorem p919x6_9 : Sum (page 919) 192 96 476630 := join (a:=192) (n:=32) (m:=64) (z:=(-476881)) (w:=953511) p919x6_7 p919x7_9
private theorem p919x9_10 : Sum (page 919) 288 32 (-758337) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x10_11 : Sum (page 919) 320 32 (-244581) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x11_12 : Sum (page 919) 352 32 455750 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x10_12 : Sum (page 919) 320 64 211169 := join (a:=320) (n:=32) (m:=32) (z:=(-244581)) (w:=455750) p919x10_11 p919x11_12
private theorem p919x9_12 : Sum (page 919) 288 96 (-547168) := join (a:=288) (n:=32) (m:=64) (z:=(-758337)) (w:=211169) p919x9_10 p919x10_12
private theorem p919x6_12 : Sum (page 919) 192 192 (-70538) := join (a:=192) (n:=96) (m:=96) (z:=476630) (w:=(-547168)) p919x6_9 p919x9_12
private theorem p919x0_12 : Sum (page 919) 0 384 (-31954) := join (a:=0) (n:=192) (m:=192) (z:=38584) (w:=(-70538)) p919x0_6 p919x6_12
private theorem p919x12_13 : Sum (page 919) 384 32 348428 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x13_14 : Sum (page 919) 416 32 (-10857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x14_15 : Sum (page 919) 448 32 (-242307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x13_15 : Sum (page 919) 416 64 (-253164) := join (a:=416) (n:=32) (m:=32) (z:=(-10857)) (w:=(-242307)) p919x13_14 p919x14_15
private theorem p919x12_15 : Sum (page 919) 384 96 95264 := join (a:=384) (n:=32) (m:=64) (z:=348428) (w:=(-253164)) p919x12_13 p919x13_15
private theorem p919x15_16 : Sum (page 919) 480 32 (-308598) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x16_17 : Sum (page 919) 512 32 263722 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x17_18 : Sum (page 919) 544 32 (-316354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x16_18 : Sum (page 919) 512 64 (-52632) := join (a:=512) (n:=32) (m:=32) (z:=263722) (w:=(-316354)) p919x16_17 p919x17_18
private theorem p919x15_18 : Sum (page 919) 480 96 (-361230) := join (a:=480) (n:=32) (m:=64) (z:=(-308598)) (w:=(-52632)) p919x15_16 p919x16_18
private theorem p919x12_18 : Sum (page 919) 384 192 (-265966) := join (a:=384) (n:=96) (m:=96) (z:=95264) (w:=(-361230)) p919x12_15 p919x15_18
private theorem p919x18_19 : Sum (page 919) 576 32 (-6175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x19_20 : Sum (page 919) 608 32 528659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x20_21 : Sum (page 919) 640 32 46184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x19_21 : Sum (page 919) 608 64 574843 := join (a:=608) (n:=32) (m:=32) (z:=528659) (w:=46184) p919x19_20 p919x20_21
private theorem p919x18_21 : Sum (page 919) 576 96 568668 := join (a:=576) (n:=32) (m:=64) (z:=(-6175)) (w:=574843) p919x18_19 p919x19_21
private theorem p919x21_22 : Sum (page 919) 672 32 (-65934) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x22_23 : Sum (page 919) 704 32 (-35602) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x21_23 : Sum (page 919) 672 64 (-101536) := join (a:=672) (n:=32) (m:=32) (z:=(-65934)) (w:=(-35602)) p919x21_22 p919x22_23
private theorem p919x23_24 : Sum (page 919) 736 32 (-108524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x24_25 : Sum (page 919) 768 6 (-17986) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p919x23_25 : Sum (page 919) 736 38 (-126510) := join (a:=736) (n:=32) (m:=6) (z:=(-108524)) (w:=(-17986)) p919x23_24 p919x24_25
private theorem p919x21_25 : Sum (page 919) 672 102 (-228046) := join (a:=672) (n:=64) (m:=38) (z:=(-101536)) (w:=(-126510)) p919x21_23 p919x23_25
private theorem p919x18_25 : Sum (page 919) 576 198 340622 := join (a:=576) (n:=96) (m:=102) (z:=568668) (w:=(-228046)) p919x18_21 p919x21_25
private theorem p919x12_25 : Sum (page 919) 384 390 74656 := join (a:=384) (n:=192) (m:=198) (z:=(-265966)) (w:=340622) p919x12_18 p919x18_25
private theorem p919x0_25 : Sum (page 919) 0 774 42702 := join (a:=0) (n:=384) (m:=390) (z:=(-31954)) (w:=74656) p919x0_12 p919x12_25
private theorem r919 : Mixed 919 920 := rect_one (certify (K:=1372) (blocks:=774) (s:=(-19377)) (t:=42702) (by decide +kernel) s919x0_8 p919x0_25 (by decide +kernel))
private theorem g919 : Mixed 920 929 := from_sparse (skip_interval (n:=9) (w:=0x1d048083204068080608) (by decide +kernel))
private theorem s929x0_1 : Sum (candidate 929) 1 192 7870 := checked (by decide +kernel)
private theorem s929x1_2 : Sum (candidate 929) 193 192 (-13073) := checked (by decide +kernel)
private theorem s929x0_2 : Sum (candidate 929) 1 384 (-5203) := join (a:=1) (n:=192) (m:=192) (z:=7870) (w:=(-13073)) s929x0_1 s929x1_2
private theorem s929x2_3 : Sum (candidate 929) 385 192 (-9541) := checked (by decide +kernel)
private theorem s929x3_4 : Sum (candidate 929) 577 192 14598 := checked (by decide +kernel)
private theorem s929x2_4 : Sum (candidate 929) 385 384 5057 := join (a:=385) (n:=192) (m:=192) (z:=(-9541)) (w:=14598) s929x2_3 s929x3_4
private theorem s929x0_4 : Sum (candidate 929) 1 768 (-146) := join (a:=1) (n:=384) (m:=384) (z:=(-5203)) (w:=5057) s929x0_2 s929x2_4
private theorem s929x4_5 : Sum (candidate 929) 769 192 (-12107) := checked (by decide +kernel)
private theorem s929x5_6 : Sum (candidate 929) 961 192 24377 := checked (by decide +kernel)
private theorem s929x4_6 : Sum (candidate 929) 769 384 12270 := join (a:=769) (n:=192) (m:=192) (z:=(-12107)) (w:=24377) s929x4_5 s929x5_6
private theorem s929x6_7 : Sum (candidate 929) 1153 192 (-30803) := checked (by decide +kernel)
private theorem s929x7_8 : Sum (candidate 929) 1345 22 (-351) := checked (by decide +kernel)
private theorem s929x6_8 : Sum (candidate 929) 1153 214 (-31154) := join (a:=1153) (n:=192) (m:=22) (z:=(-30803)) (w:=(-351)) s929x6_7 s929x7_8
private theorem s929x4_8 : Sum (candidate 929) 769 598 (-18884) := join (a:=769) (n:=384) (m:=214) (z:=12270) (w:=(-31154)) s929x4_6 s929x6_8
private theorem s929x0_8 : Sum (candidate 929) 1 1366 (-19030) := join (a:=1) (n:=768) (m:=598) (z:=(-146)) (w:=(-18884)) s929x0_4 s929x4_8
private theorem p929x0_1 : Sum (page 929) 0 32 991595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x1_2 : Sum (page 929) 32 32 (-799057) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x2_3 : Sum (page 929) 64 32 (-1021063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x1_3 : Sum (page 929) 32 64 (-1820120) := join (a:=32) (n:=32) (m:=32) (z:=(-799057)) (w:=(-1021063)) p929x1_2 p929x2_3
private theorem p929x0_3 : Sum (page 929) 0 96 (-828525) := join (a:=0) (n:=32) (m:=64) (z:=991595) (w:=(-1820120)) p929x0_1 p929x1_3
private theorem p929x3_4 : Sum (page 929) 96 32 724152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x4_5 : Sum (page 929) 128 32 107642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x5_6 : Sum (page 929) 160 32 34814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x4_6 : Sum (page 929) 128 64 142456 := join (a:=128) (n:=32) (m:=32) (z:=107642) (w:=34814) p929x4_5 p929x5_6
private theorem p929x3_6 : Sum (page 929) 96 96 866608 := join (a:=96) (n:=32) (m:=64) (z:=724152) (w:=142456) p929x3_4 p929x4_6
private theorem p929x0_6 : Sum (page 929) 0 192 38083 := join (a:=0) (n:=96) (m:=96) (z:=(-828525)) (w:=866608) p929x0_3 p929x3_6
private theorem p929x6_7 : Sum (page 929) 192 32 (-471687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x7_8 : Sum (page 929) 224 32 520690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x8_9 : Sum (page 929) 256 32 422607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x7_9 : Sum (page 929) 224 64 943297 := join (a:=224) (n:=32) (m:=32) (z:=520690) (w:=422607) p929x7_8 p929x8_9
private theorem p929x6_9 : Sum (page 929) 192 96 471610 := join (a:=192) (n:=32) (m:=64) (z:=(-471687)) (w:=943297) p929x6_7 p929x7_9
private theorem p929x9_10 : Sum (page 929) 288 32 (-750102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x10_11 : Sum (page 929) 320 32 (-241976) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x11_12 : Sum (page 929) 352 32 450872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x10_12 : Sum (page 929) 320 64 208896 := join (a:=320) (n:=32) (m:=32) (z:=(-241976)) (w:=450872) p929x10_11 p929x11_12
private theorem p929x9_12 : Sum (page 929) 288 96 (-541206) := join (a:=288) (n:=32) (m:=64) (z:=(-750102)) (w:=208896) p929x9_10 p929x10_12
private theorem p929x6_12 : Sum (page 929) 192 192 (-69596) := join (a:=192) (n:=96) (m:=96) (z:=471610) (w:=(-541206)) p929x6_9 p929x9_12
private theorem p929x0_12 : Sum (page 929) 0 384 (-31513) := join (a:=0) (n:=192) (m:=192) (z:=38083) (w:=(-69596)) p929x0_6 p929x6_12
private theorem p929x12_13 : Sum (page 929) 384 32 344634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x13_14 : Sum (page 929) 416 32 (-10699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x14_15 : Sum (page 929) 448 32 (-239732) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x13_15 : Sum (page 929) 416 64 (-250431) := join (a:=416) (n:=32) (m:=32) (z:=(-10699)) (w:=(-239732)) p929x13_14 p929x14_15
private theorem p929x12_15 : Sum (page 929) 384 96 94203 := join (a:=384) (n:=32) (m:=64) (z:=344634) (w:=(-250431)) p929x12_13 p929x13_15
private theorem p929x15_16 : Sum (page 929) 480 32 (-305301) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x16_17 : Sum (page 929) 512 32 260941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x17_18 : Sum (page 929) 544 32 (-312967) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x16_18 : Sum (page 929) 512 64 (-52026) := join (a:=512) (n:=32) (m:=32) (z:=260941) (w:=(-312967)) p929x16_17 p929x17_18
private theorem p929x15_18 : Sum (page 929) 480 96 (-357327) := join (a:=480) (n:=32) (m:=64) (z:=(-305301)) (w:=(-52026)) p929x15_16 p929x16_18
private theorem p929x12_18 : Sum (page 929) 384 192 (-263124) := join (a:=384) (n:=96) (m:=96) (z:=94203) (w:=(-357327)) p929x12_15 p929x15_18
private theorem p929x18_19 : Sum (page 929) 576 32 (-6168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x19_20 : Sum (page 929) 608 32 522921 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x20_21 : Sum (page 929) 640 32 45699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x19_21 : Sum (page 929) 608 64 568620 := join (a:=608) (n:=32) (m:=32) (z:=522921) (w:=45699) p929x19_20 p929x20_21
private theorem p929x18_21 : Sum (page 929) 576 96 562452 := join (a:=576) (n:=32) (m:=64) (z:=(-6168)) (w:=568620) p929x18_19 p929x19_21
private theorem p929x21_22 : Sum (page 929) 672 32 (-65257) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x22_23 : Sum (page 929) 704 32 (-35130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x21_23 : Sum (page 929) 672 64 (-100387) := join (a:=672) (n:=32) (m:=32) (z:=(-65257)) (w:=(-35130)) p929x21_22 p929x22_23
private theorem p929x23_24 : Sum (page 929) 736 32 (-107430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x24_25 : Sum (page 929) 768 1 23235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p929x23_25 : Sum (page 929) 736 33 (-84195) := join (a:=736) (n:=32) (m:=1) (z:=(-107430)) (w:=23235) p929x23_24 p929x24_25
private theorem p929x21_25 : Sum (page 929) 672 97 (-184582) := join (a:=672) (n:=64) (m:=33) (z:=(-100387)) (w:=(-84195)) p929x21_23 p929x23_25
private theorem p929x18_25 : Sum (page 929) 576 193 377870 := join (a:=576) (n:=96) (m:=97) (z:=562452) (w:=(-184582)) p929x18_21 p929x21_25
private theorem p929x12_25 : Sum (page 929) 384 385 114746 := join (a:=384) (n:=192) (m:=193) (z:=(-263124)) (w:=377870) p929x12_18 p929x18_25
private theorem p929x0_25 : Sum (page 929) 0 769 83233 := join (a:=0) (n:=384) (m:=385) (z:=(-31513)) (w:=114746) p929x0_12 p929x12_25
private theorem r929 : Mixed 929 930 := rect_one (certify (K:=1366) (blocks:=769) (s:=(-19030)) (t:=83233) (by decide +kernel) s929x0_8 p929x0_25 (by decide +kernel))
private theorem g929 : Mixed 930 937 := from_sparse (skip_interval (n:=7) (w:=0x200a02018102602) (by decide +kernel))
private theorem s937x0_1 : Sum (candidate 937) 1 192 7755 := checked (by decide +kernel)
private theorem s937x1_2 : Sum (candidate 937) 193 192 (-12737) := checked (by decide +kernel)
private theorem s937x0_2 : Sum (candidate 937) 1 384 (-4982) := join (a:=1) (n:=192) (m:=192) (z:=7755) (w:=(-12737)) s937x0_1 s937x1_2
private theorem s937x2_3 : Sum (candidate 937) 385 192 (-8521) := checked (by decide +kernel)
private theorem s937x3_4 : Sum (candidate 937) 577 192 12274 := checked (by decide +kernel)
private theorem s937x2_4 : Sum (candidate 937) 385 384 3753 := join (a:=385) (n:=192) (m:=192) (z:=(-8521)) (w:=12274) s937x2_3 s937x3_4
private theorem s937x0_4 : Sum (candidate 937) 1 768 (-1229) := join (a:=1) (n:=384) (m:=384) (z:=(-4982)) (w:=3753) s937x0_2 s937x2_4
private theorem s937x4_5 : Sum (candidate 937) 769 192 (-10668) := checked (by decide +kernel)
private theorem s937x5_6 : Sum (candidate 937) 961 192 21170 := checked (by decide +kernel)
private theorem s937x4_6 : Sum (candidate 937) 769 384 10502 := join (a:=769) (n:=192) (m:=192) (z:=(-10668)) (w:=21170) s937x4_5 s937x5_6
private theorem s937x6_7 : Sum (candidate 937) 1153 192 (-28335) := checked (by decide +kernel)
private theorem s937x7_8 : Sum (candidate 937) 1345 16 172 := checked (by decide +kernel)
private theorem s937x6_8 : Sum (candidate 937) 1153 208 (-28163) := join (a:=1153) (n:=192) (m:=16) (z:=(-28335)) (w:=172) s937x6_7 s937x7_8
private theorem s937x4_8 : Sum (candidate 937) 769 592 (-17661) := join (a:=769) (n:=384) (m:=208) (z:=10502) (w:=(-28163)) s937x4_6 s937x6_8
private theorem s937x0_8 : Sum (candidate 937) 1 1360 (-18890) := join (a:=1) (n:=768) (m:=592) (z:=(-1229)) (w:=(-17661)) s937x0_4 s937x4_8
private theorem p937x0_1 : Sum (page 937) 0 32 983154 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x1_2 : Sum (page 937) 32 32 (-792284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x2_3 : Sum (page 937) 64 32 (-1012304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x1_3 : Sum (page 937) 32 64 (-1804588) := join (a:=32) (n:=32) (m:=32) (z:=(-792284)) (w:=(-1012304)) p937x1_2 p937x2_3
private theorem p937x0_3 : Sum (page 937) 0 96 (-821434) := join (a:=0) (n:=32) (m:=64) (z:=983154) (w:=(-1804588)) p937x0_1 p937x1_3
private theorem p937x3_4 : Sum (page 937) 96 32 718069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x4_5 : Sum (page 937) 128 32 106677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x5_6 : Sum (page 937) 160 32 34577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x4_6 : Sum (page 937) 128 64 141254 := join (a:=128) (n:=32) (m:=32) (z:=106677) (w:=34577) p937x4_5 p937x5_6
private theorem p937x3_6 : Sum (page 937) 96 96 859323 := join (a:=96) (n:=32) (m:=64) (z:=718069) (w:=141254) p937x3_4 p937x4_6
private theorem p937x0_6 : Sum (page 937) 0 192 37889 := join (a:=0) (n:=96) (m:=96) (z:=(-821434)) (w:=859323) p937x0_3 p937x3_6
private theorem p937x6_7 : Sum (page 937) 192 32 (-467661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x7_8 : Sum (page 937) 224 32 516208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x8_9 : Sum (page 937) 256 32 419026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x7_9 : Sum (page 937) 224 64 935234 := join (a:=224) (n:=32) (m:=32) (z:=516208) (w:=419026) p937x7_8 p937x8_9
private theorem p937x6_9 : Sum (page 937) 192 96 467573 := join (a:=192) (n:=32) (m:=64) (z:=(-467661)) (w:=935234) p937x6_7 p937x7_9
private theorem p937x9_10 : Sum (page 937) 288 32 (-743736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x10_11 : Sum (page 937) 320 32 (-239874) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x11_12 : Sum (page 937) 352 32 447028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x10_12 : Sum (page 937) 320 64 207154 := join (a:=320) (n:=32) (m:=32) (z:=(-239874)) (w:=447028) p937x10_11 p937x11_12
private theorem p937x9_12 : Sum (page 937) 288 96 (-536582) := join (a:=288) (n:=32) (m:=64) (z:=(-743736)) (w:=207154) p937x9_10 p937x10_12
private theorem p937x6_12 : Sum (page 937) 192 192 (-69009) := join (a:=192) (n:=96) (m:=96) (z:=467573) (w:=(-536582)) p937x6_9 p937x9_12
private theorem p937x0_12 : Sum (page 937) 0 384 (-31120) := join (a:=0) (n:=192) (m:=192) (z:=37889) (w:=(-69009)) p937x0_6 p937x6_12
private theorem p937x12_13 : Sum (page 937) 384 32 341731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x13_14 : Sum (page 937) 416 32 (-10642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x14_15 : Sum (page 937) 448 32 (-237600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x13_15 : Sum (page 937) 416 64 (-248242) := join (a:=416) (n:=32) (m:=32) (z:=(-10642)) (w:=(-237600)) p937x13_14 p937x14_15
private theorem p937x12_15 : Sum (page 937) 384 96 93489 := join (a:=384) (n:=32) (m:=64) (z:=341731) (w:=(-248242)) p937x12_13 p937x13_15
private theorem p937x15_16 : Sum (page 937) 480 32 (-302714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x16_17 : Sum (page 937) 512 32 258668 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x17_18 : Sum (page 937) 544 32 (-310310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x16_18 : Sum (page 937) 512 64 (-51642) := join (a:=512) (n:=32) (m:=32) (z:=258668) (w:=(-310310)) p937x16_17 p937x17_18
private theorem p937x15_18 : Sum (page 937) 480 96 (-354356) := join (a:=480) (n:=32) (m:=64) (z:=(-302714)) (w:=(-51642)) p937x15_16 p937x16_18
private theorem p937x12_18 : Sum (page 937) 384 192 (-260867) := join (a:=384) (n:=96) (m:=96) (z:=93489) (w:=(-354356)) p937x12_15 p937x15_18
private theorem p937x18_19 : Sum (page 937) 576 32 (-6131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x19_20 : Sum (page 937) 608 32 518495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x20_21 : Sum (page 937) 640 32 45271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x19_21 : Sum (page 937) 608 64 563766 := join (a:=608) (n:=32) (m:=32) (z:=518495) (w:=45271) p937x19_20 p937x20_21
private theorem p937x18_21 : Sum (page 937) 576 96 557635 := join (a:=576) (n:=32) (m:=64) (z:=(-6131)) (w:=563766) p937x18_19 p937x19_21
private theorem p937x21_22 : Sum (page 937) 672 32 (-64683) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x22_23 : Sum (page 937) 704 32 (-34924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x23_24 : Sum (page 937) 736 30 (-198830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p937x22_24 : Sum (page 937) 704 62 (-233754) := join (a:=704) (n:=32) (m:=30) (z:=(-34924)) (w:=(-198830)) p937x22_23 p937x23_24
private theorem p937x21_24 : Sum (page 937) 672 94 (-298437) := join (a:=672) (n:=32) (m:=62) (z:=(-64683)) (w:=(-233754)) p937x21_22 p937x22_24
private theorem p937x18_24 : Sum (page 937) 576 190 259198 := join (a:=576) (n:=96) (m:=94) (z:=557635) (w:=(-298437)) p937x18_21 p937x21_24
private theorem p937x12_24 : Sum (page 937) 384 382 (-1669) := join (a:=384) (n:=192) (m:=190) (z:=(-260867)) (w:=259198) p937x12_18 p937x18_24
private theorem p937x0_24 : Sum (page 937) 0 766 (-32789) := join (a:=0) (n:=384) (m:=382) (z:=(-31120)) (w:=(-1669)) p937x0_12 p937x12_24
private theorem r937 : Mixed 937 938 := rect_one (certify (K:=1360) (blocks:=766) (s:=(-18890)) (t:=(-32789)) (by decide +kernel) s937x0_8 p937x0_24 (by decide +kernel))
private theorem g937 : Mixed 938 941 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s941x0_1 : Sum (candidate 941) 1 192 5918 := checked (by decide +kernel)
private theorem s941x1_2 : Sum (candidate 941) 193 192 (-11056) := checked (by decide +kernel)
private theorem s941x0_2 : Sum (candidate 941) 1 384 (-5138) := join (a:=1) (n:=192) (m:=192) (z:=5918) (w:=(-11056)) s941x0_1 s941x1_2
private theorem s941x2_3 : Sum (candidate 941) 385 192 (-7876) := checked (by decide +kernel)
private theorem s941x3_4 : Sum (candidate 941) 577 192 11480 := checked (by decide +kernel)
private theorem s941x2_4 : Sum (candidate 941) 385 384 3604 := join (a:=385) (n:=192) (m:=192) (z:=(-7876)) (w:=11480) s941x2_3 s941x3_4
private theorem s941x0_4 : Sum (candidate 941) 1 768 (-1534) := join (a:=1) (n:=384) (m:=384) (z:=(-5138)) (w:=3604) s941x0_2 s941x2_4
private theorem s941x4_5 : Sum (candidate 941) 769 192 (-9934) := checked (by decide +kernel)
private theorem s941x5_6 : Sum (candidate 941) 961 192 19363 := checked (by decide +kernel)
private theorem s941x4_6 : Sum (candidate 941) 769 384 9429 := join (a:=769) (n:=192) (m:=192) (z:=(-9934)) (w:=19363) s941x4_5 s941x5_6
private theorem s941x6_7 : Sum (candidate 941) 1153 192 (-26679) := checked (by decide +kernel)
private theorem s941x7_8 : Sum (candidate 941) 1345 12 70 := checked (by decide +kernel)
private theorem s941x6_8 : Sum (candidate 941) 1153 204 (-26609) := join (a:=1153) (n:=192) (m:=12) (z:=(-26679)) (w:=70) s941x6_7 s941x7_8
private theorem s941x4_8 : Sum (candidate 941) 769 588 (-17180) := join (a:=769) (n:=384) (m:=204) (z:=9429) (w:=(-26609)) s941x4_6 s941x6_8
private theorem s941x0_8 : Sum (candidate 941) 1 1356 (-18714) := join (a:=1) (n:=768) (m:=588) (z:=(-1534)) (w:=(-17180)) s941x0_4 s941x4_8
private theorem p941x0_1 : Sum (page 941) 0 32 978969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x1_2 : Sum (page 941) 32 32 (-788906) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x2_3 : Sum (page 941) 64 32 (-1008043) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x1_3 : Sum (page 941) 32 64 (-1796949) := join (a:=32) (n:=32) (m:=32) (z:=(-788906)) (w:=(-1008043)) p941x1_2 p941x2_3
private theorem p941x0_3 : Sum (page 941) 0 96 (-817980) := join (a:=0) (n:=32) (m:=64) (z:=978969) (w:=(-1796949)) p941x0_1 p941x1_3
private theorem p941x3_4 : Sum (page 941) 96 32 714980 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x4_5 : Sum (page 941) 128 32 106186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x5_6 : Sum (page 941) 160 32 34408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x4_6 : Sum (page 941) 128 64 140594 := join (a:=128) (n:=32) (m:=32) (z:=106186) (w:=34408) p941x4_5 p941x5_6
private theorem p941x3_6 : Sum (page 941) 96 96 855574 := join (a:=96) (n:=32) (m:=64) (z:=714980) (w:=140594) p941x3_4 p941x4_6
private theorem p941x0_6 : Sum (page 941) 0 192 37594 := join (a:=0) (n:=96) (m:=96) (z:=(-817980)) (w:=855574) p941x0_3 p941x3_6
private theorem p941x6_7 : Sum (page 941) 192 32 (-465681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x7_8 : Sum (page 941) 224 32 514065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x8_9 : Sum (page 941) 256 32 417178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x7_9 : Sum (page 941) 224 64 931243 := join (a:=224) (n:=32) (m:=32) (z:=514065) (w:=417178) p941x7_8 p941x8_9
private theorem p941x6_9 : Sum (page 941) 192 96 465562 := join (a:=192) (n:=32) (m:=64) (z:=(-465681)) (w:=931243) p941x6_7 p941x7_9
private theorem p941x9_10 : Sum (page 941) 288 32 (-740442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x10_11 : Sum (page 941) 320 32 (-238908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x11_12 : Sum (page 941) 352 32 445052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x10_12 : Sum (page 941) 320 64 206144 := join (a:=320) (n:=32) (m:=32) (z:=(-238908)) (w:=445052) p941x10_11 p941x11_12
private theorem p941x9_12 : Sum (page 941) 288 96 (-534298) := join (a:=288) (n:=32) (m:=64) (z:=(-740442)) (w:=206144) p941x9_10 p941x10_12
private theorem p941x6_12 : Sum (page 941) 192 192 (-68736) := join (a:=192) (n:=96) (m:=96) (z:=465562) (w:=(-534298)) p941x6_9 p941x9_12
private theorem p941x0_12 : Sum (page 941) 0 384 (-31142) := join (a:=0) (n:=192) (m:=192) (z:=37594) (w:=(-68736)) p941x0_6 p941x6_12
private theorem p941x12_13 : Sum (page 941) 384 32 340266 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x13_14 : Sum (page 941) 416 32 (-10582) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x14_15 : Sum (page 941) 448 32 (-236641) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x13_15 : Sum (page 941) 416 64 (-247223) := join (a:=416) (n:=32) (m:=32) (z:=(-10582)) (w:=(-236641)) p941x13_14 p941x14_15
private theorem p941x12_15 : Sum (page 941) 384 96 93043 := join (a:=384) (n:=32) (m:=64) (z:=340266) (w:=(-247223)) p941x12_13 p941x13_15
private theorem p941x15_16 : Sum (page 941) 480 32 (-301434) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x16_17 : Sum (page 941) 512 32 257694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x17_18 : Sum (page 941) 544 32 (-308979) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x16_18 : Sum (page 941) 512 64 (-51285) := join (a:=512) (n:=32) (m:=32) (z:=257694) (w:=(-308979)) p941x16_17 p941x17_18
private theorem p941x15_18 : Sum (page 941) 480 96 (-352719) := join (a:=480) (n:=32) (m:=64) (z:=(-301434)) (w:=(-51285)) p941x15_16 p941x16_18
private theorem p941x12_18 : Sum (page 941) 384 192 (-259676) := join (a:=384) (n:=96) (m:=96) (z:=93043) (w:=(-352719)) p941x12_15 p941x15_18
private theorem p941x18_19 : Sum (page 941) 576 32 (-6107) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x19_20 : Sum (page 941) 608 32 516236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x20_21 : Sum (page 941) 640 32 45024 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x19_21 : Sum (page 941) 608 64 561260 := join (a:=608) (n:=32) (m:=32) (z:=516236) (w:=45024) p941x19_20 p941x20_21
private theorem p941x18_21 : Sum (page 941) 576 96 555153 := join (a:=576) (n:=32) (m:=64) (z:=(-6107)) (w:=561260) p941x18_19 p941x19_21
private theorem p941x21_22 : Sum (page 941) 672 32 (-64391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x22_23 : Sum (page 941) 704 32 (-34798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x23_24 : Sum (page 941) 736 29 (-200671) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p941x22_24 : Sum (page 941) 704 61 (-235469) := join (a:=704) (n:=32) (m:=29) (z:=(-34798)) (w:=(-200671)) p941x22_23 p941x23_24
private theorem p941x21_24 : Sum (page 941) 672 93 (-299860) := join (a:=672) (n:=32) (m:=61) (z:=(-64391)) (w:=(-235469)) p941x21_22 p941x22_24
private theorem p941x18_24 : Sum (page 941) 576 189 255293 := join (a:=576) (n:=96) (m:=93) (z:=555153) (w:=(-299860)) p941x18_21 p941x21_24
private theorem p941x12_24 : Sum (page 941) 384 381 (-4383) := join (a:=384) (n:=192) (m:=189) (z:=(-259676)) (w:=255293) p941x12_18 p941x18_24
private theorem p941x0_24 : Sum (page 941) 0 765 (-35525) := join (a:=0) (n:=384) (m:=381) (z:=(-31142)) (w:=(-4383)) p941x0_12 p941x12_24
private theorem r941 : Mixed 941 942 := rect_one (certify (K:=1356) (blocks:=765) (s:=(-18714)) (t:=(-35525)) (by decide +kernel) s941x0_8 p941x0_24 (by decide +kernel))
private theorem g941 : Mixed 942 947 := from_sparse (skip_interval (n:=5) (w:=0x20d8402e02) (by decide +kernel))
private theorem s947x0_1 : Sum (candidate 947) 1 192 6268 := checked (by decide +kernel)
private theorem s947x1_2 : Sum (candidate 947) 193 192 (-10451) := checked (by decide +kernel)
private theorem s947x0_2 : Sum (candidate 947) 1 384 (-4183) := join (a:=1) (n:=192) (m:=192) (z:=6268) (w:=(-10451)) s947x0_1 s947x1_2
private theorem s947x2_3 : Sum (candidate 947) 385 192 (-7321) := checked (by decide +kernel)
private theorem s947x3_4 : Sum (candidate 947) 577 192 9860 := checked (by decide +kernel)
private theorem s947x2_4 : Sum (candidate 947) 385 384 2539 := join (a:=385) (n:=192) (m:=192) (z:=(-7321)) (w:=9860) s947x2_3 s947x3_4
private theorem s947x0_4 : Sum (candidate 947) 1 768 (-1644) := join (a:=1) (n:=384) (m:=384) (z:=(-4183)) (w:=2539) s947x0_2 s947x2_4
private theorem s947x4_5 : Sum (candidate 947) 769 192 (-8370) := checked (by decide +kernel)
private theorem s947x5_6 : Sum (candidate 947) 961 192 16346 := checked (by decide +kernel)
private theorem s947x4_6 : Sum (candidate 947) 769 384 7976 := join (a:=769) (n:=192) (m:=192) (z:=(-8370)) (w:=16346) s947x4_5 s947x5_6
private theorem s947x6_7 : Sum (candidate 947) 1153 192 (-24814) := checked (by decide +kernel)
private theorem s947x7_8 : Sum (candidate 947) 1345 9 (-137) := checked (by decide +kernel)
private theorem s947x6_8 : Sum (candidate 947) 1153 201 (-24951) := join (a:=1153) (n:=192) (m:=9) (z:=(-24814)) (w:=(-137)) s947x6_7 s947x7_8
private theorem s947x4_8 : Sum (candidate 947) 769 585 (-16975) := join (a:=769) (n:=384) (m:=201) (z:=7976) (w:=(-24951)) s947x4_6 s947x6_8
private theorem s947x0_8 : Sum (candidate 947) 1 1353 (-18619) := join (a:=1) (n:=768) (m:=585) (z:=(-1644)) (w:=(-16975)) s947x0_4 s947x4_8
private theorem p947x0_1 : Sum (page 947) 0 32 972760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x1_2 : Sum (page 947) 32 32 (-783873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x2_3 : Sum (page 947) 64 32 (-1001667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x1_3 : Sum (page 947) 32 64 (-1785540) := join (a:=32) (n:=32) (m:=32) (z:=(-783873)) (w:=(-1001667)) p947x1_2 p947x2_3
private theorem p947x0_3 : Sum (page 947) 0 96 (-812780) := join (a:=0) (n:=32) (m:=64) (z:=972760) (w:=(-1785540)) p947x0_1 p947x1_3
private theorem p947x3_4 : Sum (page 947) 96 32 710384 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x4_5 : Sum (page 947) 128 32 105595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x5_6 : Sum (page 947) 160 32 34273 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x4_6 : Sum (page 947) 128 64 139868 := join (a:=128) (n:=32) (m:=32) (z:=105595) (w:=34273) p947x4_5 p947x5_6
private theorem p947x3_6 : Sum (page 947) 96 96 850252 := join (a:=96) (n:=32) (m:=64) (z:=710384) (w:=139868) p947x3_4 p947x4_6
private theorem p947x0_6 : Sum (page 947) 0 192 37472 := join (a:=0) (n:=96) (m:=96) (z:=(-812780)) (w:=850252) p947x0_3 p947x3_6
private theorem p947x6_7 : Sum (page 947) 192 32 (-462801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x7_8 : Sum (page 947) 224 32 510856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x8_9 : Sum (page 947) 256 32 414528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x7_9 : Sum (page 947) 224 64 925384 := join (a:=224) (n:=32) (m:=32) (z:=510856) (w:=414528) p947x7_8 p947x8_9
private theorem p947x6_9 : Sum (page 947) 192 96 462583 := join (a:=192) (n:=32) (m:=64) (z:=(-462801)) (w:=925384) p947x6_7 p947x7_9
private theorem p947x9_10 : Sum (page 947) 288 32 (-735954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x10_11 : Sum (page 947) 320 32 (-237340) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x11_12 : Sum (page 947) 352 32 442266 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x10_12 : Sum (page 947) 320 64 204926 := join (a:=320) (n:=32) (m:=32) (z:=(-237340)) (w:=442266) p947x10_11 p947x11_12
private theorem p947x9_12 : Sum (page 947) 288 96 (-531028) := join (a:=288) (n:=32) (m:=64) (z:=(-735954)) (w:=204926) p947x9_10 p947x10_12
private theorem p947x6_12 : Sum (page 947) 192 192 (-68445) := join (a:=192) (n:=96) (m:=96) (z:=462583) (w:=(-531028)) p947x6_9 p947x9_12
private theorem p947x0_12 : Sum (page 947) 0 384 (-30973) := join (a:=0) (n:=192) (m:=192) (z:=37472) (w:=(-68445)) p947x0_6 p947x6_12
private theorem p947x12_13 : Sum (page 947) 384 32 338090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x13_14 : Sum (page 947) 416 32 (-10415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x14_15 : Sum (page 947) 448 32 (-235170) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x13_15 : Sum (page 947) 416 64 (-245585) := join (a:=416) (n:=32) (m:=32) (z:=(-10415)) (w:=(-235170)) p947x13_14 p947x14_15
private theorem p947x12_15 : Sum (page 947) 384 96 92505 := join (a:=384) (n:=32) (m:=64) (z:=338090) (w:=(-245585)) p947x12_13 p947x13_15
private theorem p947x15_16 : Sum (page 947) 480 32 (-299534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x16_17 : Sum (page 947) 512 32 256009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x17_18 : Sum (page 947) 544 32 (-306986) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x16_18 : Sum (page 947) 512 64 (-50977) := join (a:=512) (n:=32) (m:=32) (z:=256009) (w:=(-306986)) p947x16_17 p947x17_18
private theorem p947x15_18 : Sum (page 947) 480 96 (-350511) := join (a:=480) (n:=32) (m:=64) (z:=(-299534)) (w:=(-50977)) p947x15_16 p947x16_18
private theorem p947x12_18 : Sum (page 947) 384 192 (-258006) := join (a:=384) (n:=96) (m:=96) (z:=92505) (w:=(-350511)) p947x12_15 p947x15_18
private theorem p947x18_19 : Sum (page 947) 576 32 (-6060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x19_20 : Sum (page 947) 608 32 513003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x20_21 : Sum (page 947) 640 32 44760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x19_21 : Sum (page 947) 608 64 557763 := join (a:=608) (n:=32) (m:=32) (z:=513003) (w:=44760) p947x19_20 p947x20_21
private theorem p947x18_21 : Sum (page 947) 576 96 551703 := join (a:=576) (n:=32) (m:=64) (z:=(-6060)) (w:=557763) p947x18_19 p947x19_21
private theorem p947x21_22 : Sum (page 947) 672 32 (-64018) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x22_23 : Sum (page 947) 704 32 (-34528) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x23_24 : Sum (page 947) 736 26 (-148264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p947x22_24 : Sum (page 947) 704 58 (-182792) := join (a:=704) (n:=32) (m:=26) (z:=(-34528)) (w:=(-148264)) p947x22_23 p947x23_24
private theorem p947x21_24 : Sum (page 947) 672 90 (-246810) := join (a:=672) (n:=32) (m:=58) (z:=(-64018)) (w:=(-182792)) p947x21_22 p947x22_24
private theorem p947x18_24 : Sum (page 947) 576 186 304893 := join (a:=576) (n:=96) (m:=90) (z:=551703) (w:=(-246810)) p947x18_21 p947x21_24
private theorem p947x12_24 : Sum (page 947) 384 378 46887 := join (a:=384) (n:=192) (m:=186) (z:=(-258006)) (w:=304893) p947x12_18 p947x18_24
private theorem p947x0_24 : Sum (page 947) 0 762 15914 := join (a:=0) (n:=384) (m:=378) (z:=(-30973)) (w:=46887) p947x0_12 p947x12_24
private theorem r947 : Mixed 947 948 := rect_one (certify (K:=1353) (blocks:=762) (s:=(-18619)) (t:=15914) (by decide +kernel) s947x0_8 p947x0_24 (by decide +kernel))
private theorem g947 : Mixed 948 953 := from_sparse (skip_interval (n:=5) (w:=0x8018081a04) (by decide +kernel))
private theorem s953x0_1 : Sum (candidate 953) 1 192 5430 := checked (by decide +kernel)
private theorem s953x1_2 : Sum (candidate 953) 193 192 (-9936) := checked (by decide +kernel)
private theorem s953x0_2 : Sum (candidate 953) 1 384 (-4506) := join (a:=1) (n:=192) (m:=192) (z:=5430) (w:=(-9936)) s953x0_1 s953x1_2
private theorem s953x2_3 : Sum (candidate 953) 385 192 (-5976) := checked (by decide +kernel)
private theorem s953x3_4 : Sum (candidate 953) 577 192 8553 := checked (by decide +kernel)
private theorem s953x2_4 : Sum (candidate 953) 385 384 2577 := join (a:=385) (n:=192) (m:=192) (z:=(-5976)) (w:=8553) s953x2_3 s953x3_4
private theorem s953x0_4 : Sum (candidate 953) 1 768 (-1929) := join (a:=1) (n:=384) (m:=384) (z:=(-4506)) (w:=2577) s953x0_2 s953x2_4
private theorem s953x4_5 : Sum (candidate 953) 769 192 (-7256) := checked (by decide +kernel)
private theorem s953x5_6 : Sum (candidate 953) 961 192 13658 := checked (by decide +kernel)
private theorem s953x4_6 : Sum (candidate 953) 769 384 6402 := join (a:=769) (n:=192) (m:=192) (z:=(-7256)) (w:=13658) s953x4_5 s953x5_6
private theorem s953x6_7 : Sum (candidate 953) 1153 192 (-23111) := checked (by decide +kernel)
private theorem s953x7_8 : Sum (candidate 953) 1345 4 11 := checked (by decide +kernel)
private theorem s953x6_8 : Sum (candidate 953) 1153 196 (-23100) := join (a:=1153) (n:=192) (m:=4) (z:=(-23111)) (w:=11) s953x6_7 s953x7_8
private theorem s953x4_8 : Sum (candidate 953) 769 580 (-16698) := join (a:=769) (n:=384) (m:=196) (z:=6402) (w:=(-23100)) s953x4_6 s953x6_8
private theorem s953x0_8 : Sum (candidate 953) 1 1348 (-18627) := join (a:=1) (n:=768) (m:=580) (z:=(-1929)) (w:=(-16698)) s953x0_4 s953x4_8
private theorem p953x0_1 : Sum (page 953) 0 32 966666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x1_2 : Sum (page 953) 32 32 (-778934) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x2_3 : Sum (page 953) 64 32 (-995266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x1_3 : Sum (page 953) 32 64 (-1774200) := join (a:=32) (n:=32) (m:=32) (z:=(-778934)) (w:=(-995266)) p953x1_2 p953x2_3
private theorem p953x0_3 : Sum (page 953) 0 96 (-807534) := join (a:=0) (n:=32) (m:=64) (z:=966666) (w:=(-1774200)) p953x0_1 p953x1_3
private theorem p953x3_4 : Sum (page 953) 96 32 705968 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x4_5 : Sum (page 953) 128 32 104815 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x5_6 : Sum (page 953) 160 32 34034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x4_6 : Sum (page 953) 128 64 138849 := join (a:=128) (n:=32) (m:=32) (z:=104815) (w:=34034) p953x4_5 p953x5_6
private theorem p953x3_6 : Sum (page 953) 96 96 844817 := join (a:=96) (n:=32) (m:=64) (z:=705968) (w:=138849) p953x3_4 p953x4_6
private theorem p953x0_6 : Sum (page 953) 0 192 37283 := join (a:=0) (n:=96) (m:=96) (z:=(-807534)) (w:=844817) p953x0_3 p953x3_6
private theorem p953x6_7 : Sum (page 953) 192 32 (-459864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x7_8 : Sum (page 953) 224 32 507506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x8_9 : Sum (page 953) 256 32 411909 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x7_9 : Sum (page 953) 224 64 919415 := join (a:=224) (n:=32) (m:=32) (z:=507506) (w:=411909) p953x7_8 p953x8_9
private theorem p953x6_9 : Sum (page 953) 192 96 459551 := join (a:=192) (n:=32) (m:=64) (z:=(-459864)) (w:=919415) p953x6_7 p953x7_9
private theorem p953x9_10 : Sum (page 953) 288 32 (-731157) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x10_11 : Sum (page 953) 320 32 (-235892) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x11_12 : Sum (page 953) 352 32 439519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x10_12 : Sum (page 953) 320 64 203627 := join (a:=320) (n:=32) (m:=32) (z:=(-235892)) (w:=439519) p953x10_11 p953x11_12
private theorem p953x9_12 : Sum (page 953) 288 96 (-527530) := join (a:=288) (n:=32) (m:=64) (z:=(-731157)) (w:=203627) p953x9_10 p953x10_12
private theorem p953x6_12 : Sum (page 953) 192 192 (-67979) := join (a:=192) (n:=96) (m:=96) (z:=459551) (w:=(-527530)) p953x6_9 p953x9_12
private theorem p953x0_12 : Sum (page 953) 0 384 (-30696) := join (a:=0) (n:=192) (m:=192) (z:=37283) (w:=(-67979)) p953x0_6 p953x6_12
private theorem p953x12_13 : Sum (page 953) 384 32 335911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x13_14 : Sum (page 953) 416 32 (-10469) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x14_15 : Sum (page 953) 448 32 (-233616) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x13_15 : Sum (page 953) 416 64 (-244085) := join (a:=416) (n:=32) (m:=32) (z:=(-10469)) (w:=(-233616)) p953x13_14 p953x14_15
private theorem p953x12_15 : Sum (page 953) 384 96 91826 := join (a:=384) (n:=32) (m:=64) (z:=335911) (w:=(-244085)) p953x12_13 p953x13_15
private theorem p953x15_16 : Sum (page 953) 480 32 (-297583) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x16_17 : Sum (page 953) 512 32 254325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x17_18 : Sum (page 953) 544 32 (-305083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x16_18 : Sum (page 953) 512 64 (-50758) := join (a:=512) (n:=32) (m:=32) (z:=254325) (w:=(-305083)) p953x16_17 p953x17_18
private theorem p953x15_18 : Sum (page 953) 480 96 (-348341) := join (a:=480) (n:=32) (m:=64) (z:=(-297583)) (w:=(-50758)) p953x15_16 p953x16_18
private theorem p953x12_18 : Sum (page 953) 384 192 (-256515) := join (a:=384) (n:=96) (m:=96) (z:=91826) (w:=(-348341)) p953x12_15 p953x15_18
private theorem p953x18_19 : Sum (page 953) 576 32 (-5993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x19_20 : Sum (page 953) 608 32 509791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x20_21 : Sum (page 953) 640 32 44525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x19_21 : Sum (page 953) 608 64 554316 := join (a:=608) (n:=32) (m:=32) (z:=509791) (w:=44525) p953x19_20 p953x20_21
private theorem p953x18_21 : Sum (page 953) 576 96 548323 := join (a:=576) (n:=32) (m:=64) (z:=(-5993)) (w:=554316) p953x18_19 p953x19_21
private theorem p953x21_22 : Sum (page 953) 672 32 (-63536) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x22_23 : Sum (page 953) 704 32 (-34311) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x23_24 : Sum (page 953) 736 24 (-114981) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p953x22_24 : Sum (page 953) 704 56 (-149292) := join (a:=704) (n:=32) (m:=24) (z:=(-34311)) (w:=(-114981)) p953x22_23 p953x23_24
private theorem p953x21_24 : Sum (page 953) 672 88 (-212828) := join (a:=672) (n:=32) (m:=56) (z:=(-63536)) (w:=(-149292)) p953x21_22 p953x22_24
private theorem p953x18_24 : Sum (page 953) 576 184 335495 := join (a:=576) (n:=96) (m:=88) (z:=548323) (w:=(-212828)) p953x18_21 p953x21_24
private theorem p953x12_24 : Sum (page 953) 384 376 78980 := join (a:=384) (n:=192) (m:=184) (z:=(-256515)) (w:=335495) p953x12_18 p953x18_24
private theorem p953x0_24 : Sum (page 953) 0 760 48284 := join (a:=0) (n:=384) (m:=376) (z:=(-30696)) (w:=78980) p953x0_12 p953x12_24
private theorem r953 : Mixed 953 954 := rect_one (certify (K:=1348) (blocks:=760) (s:=(-18627)) (t:=48284) (by decide +kernel) s953x0_8 p953x0_24 (by decide +kernel))
private theorem g953 : Mixed 954 961 := from_sparse (skip_interval (n:=7) (w:=0x3c0e02018100a02) (by decide +kernel))
private theorem s961x0_1 : Sum (candidate 961) 1 192 4736 := checked (by decide +kernel)
private theorem s961x1_2 : Sum (candidate 961) 193 192 (-8865) := checked (by decide +kernel)
private theorem s961x2_3 : Sum (candidate 961) 385 192 (-4183) := checked (by decide +kernel)
private theorem s961x1_3 : Sum (candidate 961) 193 384 (-13048) := join (a:=193) (n:=192) (m:=192) (z:=(-8865)) (w:=(-4183)) s961x1_2 s961x2_3
private theorem s961x0_3 : Sum (candidate 961) 1 576 (-8312) := join (a:=1) (n:=192) (m:=384) (z:=4736) (w:=(-13048)) s961x0_1 s961x1_3
private theorem s961x3_4 : Sum (candidate 961) 577 192 6467 := checked (by decide +kernel)
private theorem s961x4_5 : Sum (candidate 961) 769 192 (-5038) := checked (by decide +kernel)
private theorem s961x3_5 : Sum (candidate 961) 577 384 1429 := join (a:=577) (n:=192) (m:=192) (z:=6467) (w:=(-5038)) s961x3_4 s961x4_5
private theorem s961x5_6 : Sum (candidate 961) 961 192 9544 := checked (by decide +kernel)
private theorem s961x6_7 : Sum (candidate 961) 1153 190 (-20976) := checked (by decide +kernel)
private theorem s961x5_7 : Sum (candidate 961) 961 382 (-11432) := join (a:=961) (n:=192) (m:=190) (z:=9544) (w:=(-20976)) s961x5_6 s961x6_7
private theorem s961x3_7 : Sum (candidate 961) 577 766 (-10003) := join (a:=577) (n:=384) (m:=382) (z:=1429) (w:=(-11432)) s961x3_5 s961x5_7
private theorem s961x0_7 : Sum (candidate 961) 1 1342 (-18315) := join (a:=1) (n:=576) (m:=766) (z:=(-8312)) (w:=(-10003)) s961x0_3 s961x3_7
private theorem p961x0_1 : Sum (page 961) 0 32 958650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x1_2 : Sum (page 961) 32 32 (-772494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x2_3 : Sum (page 961) 64 32 (-987073) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x1_3 : Sum (page 961) 32 64 (-1759567) := join (a:=32) (n:=32) (m:=32) (z:=(-772494)) (w:=(-987073)) p961x1_2 p961x2_3
private theorem p961x0_3 : Sum (page 961) 0 96 (-800917) := join (a:=0) (n:=32) (m:=64) (z:=958650) (w:=(-1759567)) p961x0_1 p961x1_3
private theorem p961x3_4 : Sum (page 961) 96 32 700142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x4_5 : Sum (page 961) 128 32 103976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x5_6 : Sum (page 961) 160 32 33753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x4_6 : Sum (page 961) 128 64 137729 := join (a:=128) (n:=32) (m:=32) (z:=103976) (w:=33753) p961x4_5 p961x5_6
private theorem p961x3_6 : Sum (page 961) 96 96 837871 := join (a:=96) (n:=32) (m:=64) (z:=700142) (w:=137729) p961x3_4 p961x4_6
private theorem p961x0_6 : Sum (page 961) 0 192 36954 := join (a:=0) (n:=96) (m:=96) (z:=(-800917)) (w:=837871) p961x0_3 p961x3_6
private theorem p961x6_7 : Sum (page 961) 192 32 (-455947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x7_8 : Sum (page 961) 224 32 503374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x8_9 : Sum (page 961) 256 32 408577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x7_9 : Sum (page 961) 224 64 911951 := join (a:=224) (n:=32) (m:=32) (z:=503374) (w:=408577) p961x7_8 p961x8_9
private theorem p961x6_9 : Sum (page 961) 192 96 456004 := join (a:=192) (n:=32) (m:=64) (z:=(-455947)) (w:=911951) p961x6_7 p961x7_9
private theorem p961x9_10 : Sum (page 961) 288 32 (-725169) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x10_11 : Sum (page 961) 320 32 (-233916) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x11_12 : Sum (page 961) 352 32 435801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x10_12 : Sum (page 961) 320 64 201885 := join (a:=320) (n:=32) (m:=32) (z:=(-233916)) (w:=435801) p961x10_11 p961x11_12
private theorem p961x9_12 : Sum (page 961) 288 96 (-523284) := join (a:=288) (n:=32) (m:=64) (z:=(-725169)) (w:=201885) p961x9_10 p961x10_12
private theorem p961x6_12 : Sum (page 961) 192 192 (-67280) := join (a:=192) (n:=96) (m:=96) (z:=456004) (w:=(-523284)) p961x6_9 p961x9_12
private theorem p961x0_12 : Sum (page 961) 0 384 (-30326) := join (a:=0) (n:=192) (m:=192) (z:=36954) (w:=(-67280)) p961x0_6 p961x6_12
private theorem p961x12_13 : Sum (page 961) 384 32 333182 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x13_14 : Sum (page 961) 416 32 (-10392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x14_15 : Sum (page 961) 448 32 (-231713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x13_15 : Sum (page 961) 416 64 (-242105) := join (a:=416) (n:=32) (m:=32) (z:=(-10392)) (w:=(-231713)) p961x13_14 p961x14_15
private theorem p961x12_15 : Sum (page 961) 384 96 91077 := join (a:=384) (n:=32) (m:=64) (z:=333182) (w:=(-242105)) p961x12_13 p961x13_15
private theorem p961x15_16 : Sum (page 961) 480 32 (-295170) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x16_17 : Sum (page 961) 512 32 252194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x17_18 : Sum (page 961) 544 32 (-302514) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x16_18 : Sum (page 961) 512 64 (-50320) := join (a:=512) (n:=32) (m:=32) (z:=252194) (w:=(-302514)) p961x16_17 p961x17_18
private theorem p961x15_18 : Sum (page 961) 480 96 (-345490) := join (a:=480) (n:=32) (m:=64) (z:=(-295170)) (w:=(-50320)) p961x15_16 p961x16_18
private theorem p961x12_18 : Sum (page 961) 384 192 (-254413) := join (a:=384) (n:=96) (m:=96) (z:=91077) (w:=(-345490)) p961x12_15 p961x15_18
private theorem p961x18_19 : Sum (page 961) 576 32 (-6012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x19_20 : Sum (page 961) 608 32 505577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x20_21 : Sum (page 961) 640 32 44193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x19_21 : Sum (page 961) 608 64 549770 := join (a:=608) (n:=32) (m:=32) (z:=505577) (w:=44193) p961x19_20 p961x20_21
private theorem p961x18_21 : Sum (page 961) 576 96 543758 := join (a:=576) (n:=32) (m:=64) (z:=(-6012)) (w:=549770) p961x18_19 p961x19_21
private theorem p961x21_22 : Sum (page 961) 672 32 (-63065) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x22_23 : Sum (page 961) 704 32 (-34059) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x23_24 : Sum (page 961) 736 21 (-114055) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p961x22_24 : Sum (page 961) 704 53 (-148114) := join (a:=704) (n:=32) (m:=21) (z:=(-34059)) (w:=(-114055)) p961x22_23 p961x23_24
private theorem p961x21_24 : Sum (page 961) 672 85 (-211179) := join (a:=672) (n:=32) (m:=53) (z:=(-63065)) (w:=(-148114)) p961x21_22 p961x22_24
private theorem p961x18_24 : Sum (page 961) 576 181 332579 := join (a:=576) (n:=96) (m:=85) (z:=543758) (w:=(-211179)) p961x18_21 p961x21_24
private theorem p961x12_24 : Sum (page 961) 384 373 78166 := join (a:=384) (n:=192) (m:=181) (z:=(-254413)) (w:=332579) p961x12_18 p961x18_24
private theorem p961x0_24 : Sum (page 961) 0 757 47840 := join (a:=0) (n:=384) (m:=373) (z:=(-30326)) (w:=78166) p961x0_12 p961x12_24
private theorem r961 : Mixed 961 962 := rect_one (certify (K:=1342) (blocks:=757) (s:=(-18315)) (t:=47840) (by decide +kernel) s961x0_7 p961x0_24 (by decide +kernel))
private theorem g961 : Mixed 962 967 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s967x0_1 : Sum (candidate 967) 1 192 4331 := checked (by decide +kernel)
private theorem s967x1_2 : Sum (candidate 967) 193 192 (-8342) := checked (by decide +kernel)
private theorem s967x2_3 : Sum (candidate 967) 385 192 (-2756) := checked (by decide +kernel)
private theorem s967x1_3 : Sum (candidate 967) 193 384 (-11098) := join (a:=193) (n:=192) (m:=192) (z:=(-8342)) (w:=(-2756)) s967x1_2 s967x2_3
private theorem s967x0_3 : Sum (candidate 967) 1 576 (-6767) := join (a:=1) (n:=192) (m:=384) (z:=4331) (w:=(-11098)) s967x0_1 s967x1_3
private theorem s967x3_4 : Sum (candidate 967) 577 192 4935 := checked (by decide +kernel)
private theorem s967x4_5 : Sum (candidate 967) 769 192 (-2927) := checked (by decide +kernel)
private theorem s967x3_5 : Sum (candidate 967) 577 384 2008 := join (a:=577) (n:=192) (m:=192) (z:=4935) (w:=(-2927)) s967x3_4 s967x4_5
private theorem s967x5_6 : Sum (candidate 967) 961 192 5927 := checked (by decide +kernel)
private theorem s967x6_7 : Sum (candidate 967) 1153 187 (-18854) := checked (by decide +kernel)
private theorem s967x5_7 : Sum (candidate 967) 961 379 (-12927) := join (a:=961) (n:=192) (m:=187) (z:=5927) (w:=(-18854)) s967x5_6 s967x6_7
private theorem s967x3_7 : Sum (candidate 967) 577 763 (-10919) := join (a:=577) (n:=384) (m:=379) (z:=2008) (w:=(-12927)) s967x3_5 s967x5_7
private theorem s967x0_7 : Sum (candidate 967) 1 1339 (-17686) := join (a:=1) (n:=576) (m:=763) (z:=(-6767)) (w:=(-10919)) s967x0_3 s967x3_7
private theorem p967x0_1 : Sum (page 967) 0 32 952744 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x1_2 : Sum (page 967) 32 32 (-767683) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x2_3 : Sum (page 967) 64 32 (-980979) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x1_3 : Sum (page 967) 32 64 (-1748662) := join (a:=32) (n:=32) (m:=32) (z:=(-767683)) (w:=(-980979)) p967x1_2 p967x2_3
private theorem p967x0_3 : Sum (page 967) 0 96 (-795918) := join (a:=0) (n:=32) (m:=64) (z:=952744) (w:=(-1748662)) p967x0_1 p967x1_3
private theorem p967x3_4 : Sum (page 967) 96 32 695712 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x4_5 : Sum (page 967) 128 32 103274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x5_6 : Sum (page 967) 160 32 33484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x4_6 : Sum (page 967) 128 64 136758 := join (a:=128) (n:=32) (m:=32) (z:=103274) (w:=33484) p967x4_5 p967x5_6
private theorem p967x3_6 : Sum (page 967) 96 96 832470 := join (a:=96) (n:=32) (m:=64) (z:=695712) (w:=136758) p967x3_4 p967x4_6
private theorem p967x0_6 : Sum (page 967) 0 192 36552 := join (a:=0) (n:=96) (m:=96) (z:=(-795918)) (w:=832470) p967x0_3 p967x3_6
private theorem p967x6_7 : Sum (page 967) 192 32 (-453176) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x7_8 : Sum (page 967) 224 32 500163 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x8_9 : Sum (page 967) 256 32 405970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x7_9 : Sum (page 967) 224 64 906133 := join (a:=224) (n:=32) (m:=32) (z:=500163) (w:=405970) p967x7_8 p967x8_9
private theorem p967x6_9 : Sum (page 967) 192 96 452957 := join (a:=192) (n:=32) (m:=64) (z:=(-453176)) (w:=906133) p967x6_7 p967x7_9
private theorem p967x9_10 : Sum (page 967) 288 32 (-720693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x10_11 : Sum (page 967) 320 32 (-232406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x11_12 : Sum (page 967) 352 32 433091 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x10_12 : Sum (page 967) 320 64 200685 := join (a:=320) (n:=32) (m:=32) (z:=(-232406)) (w:=433091) p967x10_11 p967x11_12
private theorem p967x9_12 : Sum (page 967) 288 96 (-520008) := join (a:=288) (n:=32) (m:=64) (z:=(-720693)) (w:=200685) p967x9_10 p967x10_12
private theorem p967x6_12 : Sum (page 967) 192 192 (-67051) := join (a:=192) (n:=96) (m:=96) (z:=452957) (w:=(-520008)) p967x6_9 p967x9_12
private theorem p967x0_12 : Sum (page 967) 0 384 (-30499) := join (a:=0) (n:=192) (m:=192) (z:=36552) (w:=(-67051)) p967x0_6 p967x6_12
private theorem p967x12_13 : Sum (page 967) 384 32 331136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x13_14 : Sum (page 967) 416 32 (-10306) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x14_15 : Sum (page 967) 448 32 (-230297) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x13_15 : Sum (page 967) 416 64 (-240603) := join (a:=416) (n:=32) (m:=32) (z:=(-10306)) (w:=(-230297)) p967x13_14 p967x14_15
private theorem p967x12_15 : Sum (page 967) 384 96 90533 := join (a:=384) (n:=32) (m:=64) (z:=331136) (w:=(-240603)) p967x12_13 p967x13_15
private theorem p967x15_16 : Sum (page 967) 480 32 (-293262) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x16_17 : Sum (page 967) 512 32 250689 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x17_18 : Sum (page 967) 544 32 (-300702) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x16_18 : Sum (page 967) 512 64 (-50013) := join (a:=512) (n:=32) (m:=32) (z:=250689) (w:=(-300702)) p967x16_17 p967x17_18
private theorem p967x15_18 : Sum (page 967) 480 96 (-343275) := join (a:=480) (n:=32) (m:=64) (z:=(-293262)) (w:=(-50013)) p967x15_16 p967x16_18
private theorem p967x12_18 : Sum (page 967) 384 192 (-252742) := join (a:=384) (n:=96) (m:=96) (z:=90533) (w:=(-343275)) p967x12_15 p967x15_18
private theorem p967x18_19 : Sum (page 967) 576 32 (-5903) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x19_20 : Sum (page 967) 608 32 502431 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x20_21 : Sum (page 967) 640 32 43794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x19_21 : Sum (page 967) 608 64 546225 := join (a:=608) (n:=32) (m:=32) (z:=502431) (w:=43794) p967x19_20 p967x20_21
private theorem p967x18_21 : Sum (page 967) 576 96 540322 := join (a:=576) (n:=32) (m:=64) (z:=(-5903)) (w:=546225) p967x18_19 p967x19_21
private theorem p967x21_22 : Sum (page 967) 672 32 (-62627) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x22_23 : Sum (page 967) 704 32 (-33821) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x23_24 : Sum (page 967) 736 18 (-81352) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p967x22_24 : Sum (page 967) 704 50 (-115173) := join (a:=704) (n:=32) (m:=18) (z:=(-33821)) (w:=(-81352)) p967x22_23 p967x23_24
private theorem p967x21_24 : Sum (page 967) 672 82 (-177800) := join (a:=672) (n:=32) (m:=50) (z:=(-62627)) (w:=(-115173)) p967x21_22 p967x22_24
private theorem p967x18_24 : Sum (page 967) 576 178 362522 := join (a:=576) (n:=96) (m:=82) (z:=540322) (w:=(-177800)) p967x18_21 p967x21_24
private theorem p967x12_24 : Sum (page 967) 384 370 109780 := join (a:=384) (n:=192) (m:=178) (z:=(-252742)) (w:=362522) p967x12_18 p967x18_24
private theorem p967x0_24 : Sum (page 967) 0 754 79281 := join (a:=0) (n:=384) (m:=370) (z:=(-30499)) (w:=109780) p967x0_12 p967x12_24
private theorem r967 : Mixed 967 968 := rect_one (certify (K:=1339) (blocks:=754) (s:=(-17686)) (t:=79281) (by decide +kernel) s967x0_7 p967x0_24 (by decide +kernel))
private theorem g967 : Mixed 968 971 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s971x0_1 : Sum (candidate 971) 1 192 2960 := checked (by decide +kernel)
private theorem s971x1_2 : Sum (candidate 971) 193 192 (-7014) := checked (by decide +kernel)
private theorem s971x2_3 : Sum (candidate 971) 385 192 (-1503) := checked (by decide +kernel)
private theorem s971x1_3 : Sum (candidate 971) 193 384 (-8517) := join (a:=193) (n:=192) (m:=192) (z:=(-7014)) (w:=(-1503)) s971x1_2 s971x2_3
private theorem s971x0_3 : Sum (candidate 971) 1 576 (-5557) := join (a:=1) (n:=192) (m:=384) (z:=2960) (w:=(-8517)) s971x0_1 s971x1_3
private theorem s971x3_4 : Sum (candidate 971) 577 192 3284 := checked (by decide +kernel)
private theorem s971x4_5 : Sum (candidate 971) 769 192 (-1421) := checked (by decide +kernel)
private theorem s971x3_5 : Sum (candidate 971) 577 384 1863 := join (a:=577) (n:=192) (m:=192) (z:=3284) (w:=(-1421)) s971x3_4 s971x4_5
private theorem s971x5_6 : Sum (candidate 971) 961 192 3526 := checked (by decide +kernel)
private theorem s971x6_7 : Sum (candidate 971) 1153 183 (-17735) := checked (by decide +kernel)
private theorem s971x5_7 : Sum (candidate 971) 961 375 (-14209) := join (a:=961) (n:=192) (m:=183) (z:=3526) (w:=(-17735)) s971x5_6 s971x6_7
private theorem s971x3_7 : Sum (candidate 971) 577 759 (-12346) := join (a:=577) (n:=384) (m:=375) (z:=1863) (w:=(-14209)) s971x3_5 s971x5_7
private theorem s971x0_7 : Sum (candidate 971) 1 1335 (-17903) := join (a:=1) (n:=576) (m:=759) (z:=(-5557)) (w:=(-12346)) s971x0_3 s971x3_7
private theorem p971x0_1 : Sum (page 971) 0 32 948708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x1_2 : Sum (page 971) 32 32 (-764519) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x2_3 : Sum (page 971) 64 32 (-976943) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x1_3 : Sum (page 971) 32 64 (-1741462) := join (a:=32) (n:=32) (m:=32) (z:=(-764519)) (w:=(-976943)) p971x1_2 p971x2_3
private theorem p971x0_3 : Sum (page 971) 0 96 (-792754) := join (a:=0) (n:=32) (m:=64) (z:=948708) (w:=(-1741462)) p971x0_1 p971x1_3
private theorem p971x3_4 : Sum (page 971) 96 32 692941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x4_5 : Sum (page 971) 128 32 102988 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x5_6 : Sum (page 971) 160 32 33426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x4_6 : Sum (page 971) 128 64 136414 := join (a:=128) (n:=32) (m:=32) (z:=102988) (w:=33426) p971x4_5 p971x5_6
private theorem p971x3_6 : Sum (page 971) 96 96 829355 := join (a:=96) (n:=32) (m:=64) (z:=692941) (w:=136414) p971x3_4 p971x4_6
private theorem p971x0_6 : Sum (page 971) 0 192 36601 := join (a:=0) (n:=96) (m:=96) (z:=(-792754)) (w:=829355) p971x0_3 p971x3_6
private theorem p971x6_7 : Sum (page 971) 192 32 (-451303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x7_8 : Sum (page 971) 224 32 498189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x8_9 : Sum (page 971) 256 32 404328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x7_9 : Sum (page 971) 224 64 902517 := join (a:=224) (n:=32) (m:=32) (z:=498189) (w:=404328) p971x7_8 p971x8_9
private theorem p971x6_9 : Sum (page 971) 192 96 451214 := join (a:=192) (n:=32) (m:=64) (z:=(-451303)) (w:=902517) p971x6_7 p971x7_9
private theorem p971x9_10 : Sum (page 971) 288 32 (-717652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x10_11 : Sum (page 971) 320 32 (-231481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x11_12 : Sum (page 971) 352 32 431292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x10_12 : Sum (page 971) 320 64 199811 := join (a:=320) (n:=32) (m:=32) (z:=(-231481)) (w:=431292) p971x10_11 p971x11_12
private theorem p971x9_12 : Sum (page 971) 288 96 (-517841) := join (a:=288) (n:=32) (m:=64) (z:=(-717652)) (w:=199811) p971x9_10 p971x10_12
private theorem p971x6_12 : Sum (page 971) 192 192 (-66627) := join (a:=192) (n:=96) (m:=96) (z:=451214) (w:=(-517841)) p971x6_9 p971x9_12
private theorem p971x0_12 : Sum (page 971) 0 384 (-30026) := join (a:=0) (n:=192) (m:=192) (z:=36601) (w:=(-66627)) p971x0_6 p971x6_12
private theorem p971x12_13 : Sum (page 971) 384 32 329671 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x13_14 : Sum (page 971) 416 32 (-10209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x14_15 : Sum (page 971) 448 32 (-229281) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x13_15 : Sum (page 971) 416 64 (-239490) := join (a:=416) (n:=32) (m:=32) (z:=(-10209)) (w:=(-229281)) p971x13_14 p971x14_15
private theorem p971x12_15 : Sum (page 971) 384 96 90181 := join (a:=384) (n:=32) (m:=64) (z:=329671) (w:=(-239490)) p971x12_13 p971x13_15
private theorem p971x15_16 : Sum (page 971) 480 32 (-292081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x16_17 : Sum (page 971) 512 32 249589 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x17_18 : Sum (page 971) 544 32 (-299433) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x16_18 : Sum (page 971) 512 64 (-49844) := join (a:=512) (n:=32) (m:=32) (z:=249589) (w:=(-299433)) p971x16_17 p971x17_18
private theorem p971x15_18 : Sum (page 971) 480 96 (-341925) := join (a:=480) (n:=32) (m:=64) (z:=(-292081)) (w:=(-49844)) p971x15_16 p971x16_18
private theorem p971x12_18 : Sum (page 971) 384 192 (-251744) := join (a:=384) (n:=96) (m:=96) (z:=90181) (w:=(-341925)) p971x12_15 p971x15_18
private theorem p971x18_19 : Sum (page 971) 576 32 (-5960) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x19_20 : Sum (page 971) 608 32 500362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x20_21 : Sum (page 971) 640 32 43746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x19_21 : Sum (page 971) 608 64 544108 := join (a:=608) (n:=32) (m:=32) (z:=500362) (w:=43746) p971x19_20 p971x20_21
private theorem p971x18_21 : Sum (page 971) 576 96 538148 := join (a:=576) (n:=32) (m:=64) (z:=(-5960)) (w:=544108) p971x18_19 p971x19_21
private theorem p971x21_22 : Sum (page 971) 672 32 (-62386) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x22_23 : Sum (page 971) 704 32 (-33704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x23_24 : Sum (page 971) 736 17 (-100999) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p971x22_24 : Sum (page 971) 704 49 (-134703) := join (a:=704) (n:=32) (m:=17) (z:=(-33704)) (w:=(-100999)) p971x22_23 p971x23_24
private theorem p971x21_24 : Sum (page 971) 672 81 (-197089) := join (a:=672) (n:=32) (m:=49) (z:=(-62386)) (w:=(-134703)) p971x21_22 p971x22_24
private theorem p971x18_24 : Sum (page 971) 576 177 341059 := join (a:=576) (n:=96) (m:=81) (z:=538148) (w:=(-197089)) p971x18_21 p971x21_24
private theorem p971x12_24 : Sum (page 971) 384 369 89315 := join (a:=384) (n:=192) (m:=177) (z:=(-251744)) (w:=341059) p971x12_18 p971x18_24
private theorem p971x0_24 : Sum (page 971) 0 753 59289 := join (a:=0) (n:=384) (m:=369) (z:=(-30026)) (w:=89315) p971x0_12 p971x12_24
private theorem r971 : Mixed 971 972 := rect_one (certify (K:=1335) (blocks:=753) (s:=(-17903)) (t:=59289) (by decide +kernel) s971x0_7 p971x0_24 (by decide +kernel))
private theorem g971 : Mixed 972 977 := from_sparse (skip_interval (n:=5) (w:=0x10018080e04) (by decide +kernel))
private theorem s977x0_1 : Sum (candidate 977) 1 192 2582 := checked (by decide +kernel)
private theorem s977x1_2 : Sum (candidate 977) 193 192 (-6515) := checked (by decide +kernel)
private theorem s977x2_3 : Sum (candidate 977) 385 192 343 := checked (by decide +kernel)
private theorem s977x1_3 : Sum (candidate 977) 193 384 (-6172) := join (a:=193) (n:=192) (m:=192) (z:=(-6515)) (w:=343) s977x1_2 s977x2_3
private theorem s977x0_3 : Sum (candidate 977) 1 576 (-3590) := join (a:=1) (n:=192) (m:=384) (z:=2582) (w:=(-6172)) s977x0_1 s977x1_3
private theorem s977x3_4 : Sum (candidate 977) 577 192 1447 := checked (by decide +kernel)
private theorem s977x4_5 : Sum (candidate 977) 769 192 931 := checked (by decide +kernel)
private theorem s977x3_5 : Sum (candidate 977) 577 384 2378 := join (a:=577) (n:=192) (m:=192) (z:=1447) (w:=931) s977x3_4 s977x4_5
private theorem s977x5_6 : Sum (candidate 977) 961 192 174 := checked (by decide +kernel)
private theorem s977x6_7 : Sum (candidate 977) 1153 180 (-16141) := checked (by decide +kernel)
private theorem s977x5_7 : Sum (candidate 977) 961 372 (-15967) := join (a:=961) (n:=192) (m:=180) (z:=174) (w:=(-16141)) s977x5_6 s977x6_7
private theorem s977x3_7 : Sum (candidate 977) 577 756 (-13589) := join (a:=577) (n:=384) (m:=372) (z:=2378) (w:=(-15967)) s977x3_5 s977x5_7
private theorem s977x0_7 : Sum (candidate 977) 1 1332 (-17179) := join (a:=1) (n:=576) (m:=756) (z:=(-3590)) (w:=(-13589)) s977x0_3 s977x3_7
private theorem p977x0_1 : Sum (page 977) 0 32 942864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x1_2 : Sum (page 977) 32 32 (-759801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x2_3 : Sum (page 977) 64 32 (-970925) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x1_3 : Sum (page 977) 32 64 (-1730726) := join (a:=32) (n:=32) (m:=32) (z:=(-759801)) (w:=(-970925)) p977x1_2 p977x2_3
private theorem p977x0_3 : Sum (page 977) 0 96 (-787862) := join (a:=0) (n:=32) (m:=64) (z:=942864) (w:=(-1730726)) p977x0_1 p977x1_3
private theorem p977x3_4 : Sum (page 977) 96 32 688572 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x4_5 : Sum (page 977) 128 32 102406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x5_6 : Sum (page 977) 160 32 33237 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x4_6 : Sum (page 977) 128 64 135643 := join (a:=128) (n:=32) (m:=32) (z:=102406) (w:=33237) p977x4_5 p977x5_6
private theorem p977x3_6 : Sum (page 977) 96 96 824215 := join (a:=96) (n:=32) (m:=64) (z:=688572) (w:=135643) p977x3_4 p977x4_6
private theorem p977x0_6 : Sum (page 977) 0 192 36353 := join (a:=0) (n:=96) (m:=96) (z:=(-787862)) (w:=824215) p977x0_3 p977x3_6
private theorem p977x6_7 : Sum (page 977) 192 32 (-448503) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x7_8 : Sum (page 977) 224 32 495038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x8_9 : Sum (page 977) 256 32 401794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x7_9 : Sum (page 977) 224 64 896832 := join (a:=224) (n:=32) (m:=32) (z:=495038) (w:=401794) p977x7_8 p977x8_9
private theorem p977x6_9 : Sum (page 977) 192 96 448329 := join (a:=192) (n:=32) (m:=64) (z:=(-448503)) (w:=896832) p977x6_7 p977x7_9
private theorem p977x9_10 : Sum (page 977) 288 32 (-713263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x10_11 : Sum (page 977) 320 32 (-230105) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x11_12 : Sum (page 977) 352 32 428614 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x10_12 : Sum (page 977) 320 64 198509 := join (a:=320) (n:=32) (m:=32) (z:=(-230105)) (w:=428614) p977x10_11 p977x11_12
private theorem p977x9_12 : Sum (page 977) 288 96 (-514754) := join (a:=288) (n:=32) (m:=64) (z:=(-713263)) (w:=198509) p977x9_10 p977x10_12
private theorem p977x6_12 : Sum (page 977) 192 192 (-66425) := join (a:=192) (n:=96) (m:=96) (z:=448329) (w:=(-514754)) p977x6_9 p977x9_12
private theorem p977x0_12 : Sum (page 977) 0 384 (-30072) := join (a:=0) (n:=192) (m:=192) (z:=36353) (w:=(-66425)) p977x0_6 p977x6_12
private theorem p977x12_13 : Sum (page 977) 384 32 327679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x13_14 : Sum (page 977) 416 32 (-10161) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x14_15 : Sum (page 977) 448 32 (-227894) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x13_15 : Sum (page 977) 416 64 (-238055) := join (a:=416) (n:=32) (m:=32) (z:=(-10161)) (w:=(-227894)) p977x13_14 p977x14_15
private theorem p977x12_15 : Sum (page 977) 384 96 89624 := join (a:=384) (n:=32) (m:=64) (z:=327679) (w:=(-238055)) p977x12_13 p977x13_15
private theorem p977x15_16 : Sum (page 977) 480 32 (-290352) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x16_17 : Sum (page 977) 512 32 248130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x17_18 : Sum (page 977) 544 32 (-297583) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x16_18 : Sum (page 977) 512 64 (-49453) := join (a:=512) (n:=32) (m:=32) (z:=248130) (w:=(-297583)) p977x16_17 p977x17_18
private theorem p977x15_18 : Sum (page 977) 480 96 (-339805) := join (a:=480) (n:=32) (m:=64) (z:=(-290352)) (w:=(-49453)) p977x15_16 p977x16_18
private theorem p977x12_18 : Sum (page 977) 384 192 (-250181) := join (a:=384) (n:=96) (m:=96) (z:=89624) (w:=(-339805)) p977x12_15 p977x15_18
private theorem p977x18_19 : Sum (page 977) 576 32 (-5883) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x19_20 : Sum (page 977) 608 32 497248 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x20_21 : Sum (page 977) 640 32 43372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x19_21 : Sum (page 977) 608 64 540620 := join (a:=608) (n:=32) (m:=32) (z:=497248) (w:=43372) p977x19_20 p977x20_21
private theorem p977x18_21 : Sum (page 977) 576 96 534737 := join (a:=576) (n:=32) (m:=64) (z:=(-5883)) (w:=540620) p977x18_19 p977x19_21
private theorem p977x21_22 : Sum (page 977) 672 32 (-62034) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x22_23 : Sum (page 977) 704 32 (-33417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x23_24 : Sum (page 977) 736 14 (-28633) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p977x22_24 : Sum (page 977) 704 46 (-62050) := join (a:=704) (n:=32) (m:=14) (z:=(-33417)) (w:=(-28633)) p977x22_23 p977x23_24
private theorem p977x21_24 : Sum (page 977) 672 78 (-124084) := join (a:=672) (n:=32) (m:=46) (z:=(-62034)) (w:=(-62050)) p977x21_22 p977x22_24
private theorem p977x18_24 : Sum (page 977) 576 174 410653 := join (a:=576) (n:=96) (m:=78) (z:=534737) (w:=(-124084)) p977x18_21 p977x21_24
private theorem p977x12_24 : Sum (page 977) 384 366 160472 := join (a:=384) (n:=192) (m:=174) (z:=(-250181)) (w:=410653) p977x12_18 p977x18_24
private theorem p977x0_24 : Sum (page 977) 0 750 130400 := join (a:=0) (n:=384) (m:=366) (z:=(-30072)) (w:=160472) p977x0_12 p977x12_24
private theorem r977 : Mixed 977 978 := rect_one (certify (K:=1332) (blocks:=750) (s:=(-17179)) (t:=130400) (by decide +kernel) s977x0_7 p977x0_24 (by decide +kernel))
private theorem g977 : Mixed 978 983 := from_sparse (skip_interval (n:=5) (w:=0x2048101602) (by decide +kernel))
private theorem s983x0_1 : Sum (candidate 983) 1 192 1871 := checked (by decide +kernel)
private theorem s983x1_2 : Sum (candidate 983) 193 192 (-5254) := checked (by decide +kernel)
private theorem s983x2_3 : Sum (candidate 983) 385 192 1317 := checked (by decide +kernel)
private theorem s983x1_3 : Sum (candidate 983) 193 384 (-3937) := join (a:=193) (n:=192) (m:=192) (z:=(-5254)) (w:=1317) s983x1_2 s983x2_3
private theorem s983x0_3 : Sum (candidate 983) 1 576 (-2066) := join (a:=1) (n:=192) (m:=384) (z:=1871) (w:=(-3937)) s983x0_1 s983x1_3
private theorem s983x3_4 : Sum (candidate 983) 577 192 (-309) := checked (by decide +kernel)
private theorem s983x4_5 : Sum (candidate 983) 769 192 3524 := checked (by decide +kernel)
private theorem s983x3_5 : Sum (candidate 983) 577 384 3215 := join (a:=577) (n:=192) (m:=192) (z:=(-309)) (w:=3524) s983x3_4 s983x4_5
private theorem s983x5_6 : Sum (candidate 983) 961 192 (-3038) := checked (by decide +kernel)
private theorem s983x6_7 : Sum (candidate 983) 1153 176 (-14994) := checked (by decide +kernel)
private theorem s983x5_7 : Sum (candidate 983) 961 368 (-18032) := join (a:=961) (n:=192) (m:=176) (z:=(-3038)) (w:=(-14994)) s983x5_6 s983x6_7
private theorem s983x3_7 : Sum (candidate 983) 577 752 (-14817) := join (a:=577) (n:=384) (m:=368) (z:=3215) (w:=(-18032)) s983x3_5 s983x5_7
private theorem s983x0_7 : Sum (candidate 983) 1 1328 (-16883) := join (a:=1) (n:=576) (m:=752) (z:=(-2066)) (w:=(-14817)) s983x0_3 s983x3_7
private theorem p983x0_1 : Sum (page 983) 0 32 937201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x1_2 : Sum (page 983) 32 32 (-755157) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x2_3 : Sum (page 983) 64 32 (-964987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x1_3 : Sum (page 983) 32 64 (-1720144) := join (a:=32) (n:=32) (m:=32) (z:=(-755157)) (w:=(-964987)) p983x1_2 p983x2_3
private theorem p983x0_3 : Sum (page 983) 0 96 (-782943) := join (a:=0) (n:=32) (m:=64) (z:=937201) (w:=(-1720144)) p983x0_1 p983x1_3
private theorem p983x3_4 : Sum (page 983) 96 32 684353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x4_5 : Sum (page 983) 128 32 101641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x5_6 : Sum (page 983) 160 32 32932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x4_6 : Sum (page 983) 128 64 134573 := join (a:=128) (n:=32) (m:=32) (z:=101641) (w:=32932) p983x4_5 p983x5_6
private theorem p983x3_6 : Sum (page 983) 96 96 818926 := join (a:=96) (n:=32) (m:=64) (z:=684353) (w:=134573) p983x3_4 p983x4_6
private theorem p983x0_6 : Sum (page 983) 0 192 35983 := join (a:=0) (n:=96) (m:=96) (z:=(-782943)) (w:=818926) p983x0_3 p983x3_6
private theorem p983x6_7 : Sum (page 983) 192 32 (-445806) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x7_8 : Sum (page 983) 224 32 492115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x8_9 : Sum (page 983) 256 32 399351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x7_9 : Sum (page 983) 224 64 891466 := join (a:=224) (n:=32) (m:=32) (z:=492115) (w:=399351) p983x7_8 p983x8_9
private theorem p983x6_9 : Sum (page 983) 192 96 445660 := join (a:=192) (n:=32) (m:=64) (z:=(-445806)) (w:=891466) p983x6_7 p983x7_9
private theorem p983x9_10 : Sum (page 983) 288 32 (-708881) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x10_11 : Sum (page 983) 320 32 (-228682) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x11_12 : Sum (page 983) 352 32 426116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x10_12 : Sum (page 983) 320 64 197434 := join (a:=320) (n:=32) (m:=32) (z:=(-228682)) (w:=426116) p983x10_11 p983x11_12
private theorem p983x9_12 : Sum (page 983) 288 96 (-511447) := join (a:=288) (n:=32) (m:=64) (z:=(-708881)) (w:=197434) p983x9_10 p983x10_12
private theorem p983x6_12 : Sum (page 983) 192 192 (-65787) := join (a:=192) (n:=96) (m:=96) (z:=445660) (w:=(-511447)) p983x6_9 p983x9_12
private theorem p983x0_12 : Sum (page 983) 0 384 (-29804) := join (a:=0) (n:=192) (m:=192) (z:=35983) (w:=(-65787)) p983x0_6 p983x6_12
private theorem p983x12_13 : Sum (page 983) 384 32 325748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x13_14 : Sum (page 983) 416 32 (-10141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x14_15 : Sum (page 983) 448 32 (-226520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x13_15 : Sum (page 983) 416 64 (-236661) := join (a:=416) (n:=32) (m:=32) (z:=(-10141)) (w:=(-226520)) p983x13_14 p983x14_15
private theorem p983x12_15 : Sum (page 983) 384 96 89087 := join (a:=384) (n:=32) (m:=64) (z:=325748) (w:=(-236661)) p983x12_13 p983x13_15
private theorem p983x15_16 : Sum (page 983) 480 32 (-288522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x16_17 : Sum (page 983) 512 32 246638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x17_18 : Sum (page 983) 544 32 (-295741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x16_18 : Sum (page 983) 512 64 (-49103) := join (a:=512) (n:=32) (m:=32) (z:=246638) (w:=(-295741)) p983x16_17 p983x17_18
private theorem p983x15_18 : Sum (page 983) 480 96 (-337625) := join (a:=480) (n:=32) (m:=64) (z:=(-288522)) (w:=(-49103)) p983x15_16 p983x16_18
private theorem p983x12_18 : Sum (page 983) 384 192 (-248538) := join (a:=384) (n:=96) (m:=96) (z:=89087) (w:=(-337625)) p983x12_15 p983x15_18
private theorem p983x18_19 : Sum (page 983) 576 32 (-5834) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x19_20 : Sum (page 983) 608 32 494168 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x20_21 : Sum (page 983) 640 32 43188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x19_21 : Sum (page 983) 608 64 537356 := join (a:=608) (n:=32) (m:=32) (z:=494168) (w:=43188) p983x19_20 p983x20_21
private theorem p983x18_21 : Sum (page 983) 576 96 531522 := join (a:=576) (n:=32) (m:=64) (z:=(-5834)) (w:=537356) p983x18_19 p983x19_21
private theorem p983x21_22 : Sum (page 983) 672 32 (-61677) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x22_23 : Sum (page 983) 704 32 (-33321) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x23_24 : Sum (page 983) 736 12 (-85522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p983x22_24 : Sum (page 983) 704 44 (-118843) := join (a:=704) (n:=32) (m:=12) (z:=(-33321)) (w:=(-85522)) p983x22_23 p983x23_24
private theorem p983x21_24 : Sum (page 983) 672 76 (-180520) := join (a:=672) (n:=32) (m:=44) (z:=(-61677)) (w:=(-118843)) p983x21_22 p983x22_24
private theorem p983x18_24 : Sum (page 983) 576 172 351002 := join (a:=576) (n:=96) (m:=76) (z:=531522) (w:=(-180520)) p983x18_21 p983x21_24
private theorem p983x12_24 : Sum (page 983) 384 364 102464 := join (a:=384) (n:=192) (m:=172) (z:=(-248538)) (w:=351002) p983x12_18 p983x18_24
private theorem p983x0_24 : Sum (page 983) 0 748 72660 := join (a:=0) (n:=384) (m:=364) (z:=(-29804)) (w:=102464) p983x0_12 p983x12_24
private theorem r983 : Mixed 983 984 := rect_one (certify (K:=1328) (blocks:=748) (s:=(-16883)) (t:=72660) (by decide +kernel) s983x0_7 p983x0_24 (by decide +kernel))
private theorem g983 : Mixed 984 991 := from_sparse (skip_interval (n:=7) (w:=0x82e04018080a08) (by decide +kernel))
private theorem s991x0_1 : Sum (candidate 991) 1 192 701 := checked (by decide +kernel)
private theorem s991x1_2 : Sum (candidate 991) 193 192 (-3784) := checked (by decide +kernel)
private theorem s991x2_3 : Sum (candidate 991) 385 192 2108 := checked (by decide +kernel)
private theorem s991x1_3 : Sum (candidate 991) 193 384 (-1676) := join (a:=193) (n:=192) (m:=192) (z:=(-3784)) (w:=2108) s991x1_2 s991x2_3
private theorem s991x0_3 : Sum (candidate 991) 1 576 (-975) := join (a:=1) (n:=192) (m:=384) (z:=701) (w:=(-1676)) s991x0_1 s991x1_3
private theorem s991x3_4 : Sum (candidate 991) 577 192 (-2586) := checked (by decide +kernel)
private theorem s991x4_5 : Sum (candidate 991) 769 192 7109 := checked (by decide +kernel)
private theorem s991x3_5 : Sum (candidate 991) 577 384 4523 := join (a:=577) (n:=192) (m:=192) (z:=(-2586)) (w:=7109) s991x3_4 s991x4_5
private theorem s991x5_6 : Sum (candidate 991) 961 192 (-7090) := checked (by decide +kernel)
private theorem s991x6_7 : Sum (candidate 991) 1153 170 (-13025) := checked (by decide +kernel)
private theorem s991x5_7 : Sum (candidate 991) 961 362 (-20115) := join (a:=961) (n:=192) (m:=170) (z:=(-7090)) (w:=(-13025)) s991x5_6 s991x6_7
private theorem s991x3_7 : Sum (candidate 991) 577 746 (-15592) := join (a:=577) (n:=384) (m:=362) (z:=4523) (w:=(-20115)) s991x3_5 s991x5_7
private theorem s991x0_7 : Sum (candidate 991) 1 1322 (-16567) := join (a:=1) (n:=576) (m:=746) (z:=(-975)) (w:=(-15592)) s991x0_3 s991x3_7
private theorem p991x0_1 : Sum (page 991) 0 32 929607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x1_2 : Sum (page 991) 32 32 (-749132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x2_3 : Sum (page 991) 64 32 (-957145) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x1_3 : Sum (page 991) 32 64 (-1706277) := join (a:=32) (n:=32) (m:=32) (z:=(-749132)) (w:=(-957145)) p991x1_2 p991x2_3
private theorem p991x0_3 : Sum (page 991) 0 96 (-776670) := join (a:=0) (n:=32) (m:=64) (z:=929607) (w:=(-1706277)) p991x0_1 p991x1_3
private theorem p991x3_4 : Sum (page 991) 96 32 678841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x4_5 : Sum (page 991) 128 32 100882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x5_6 : Sum (page 991) 160 32 32644 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x4_6 : Sum (page 991) 128 64 133526 := join (a:=128) (n:=32) (m:=32) (z:=100882) (w:=32644) p991x4_5 p991x5_6
private theorem p991x3_6 : Sum (page 991) 96 96 812367 := join (a:=96) (n:=32) (m:=64) (z:=678841) (w:=133526) p991x3_4 p991x4_6
private theorem p991x0_6 : Sum (page 991) 0 192 35697 := join (a:=0) (n:=96) (m:=96) (z:=(-776670)) (w:=812367) p991x0_3 p991x3_6
private theorem p991x6_7 : Sum (page 991) 192 32 (-442216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x7_8 : Sum (page 991) 224 32 488153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x8_9 : Sum (page 991) 256 32 396149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x7_9 : Sum (page 991) 224 64 884302 := join (a:=224) (n:=32) (m:=32) (z:=488153) (w:=396149) p991x7_8 p991x8_9
private theorem p991x6_9 : Sum (page 991) 192 96 442086 := join (a:=192) (n:=32) (m:=64) (z:=(-442216)) (w:=884302) p991x6_7 p991x7_9
private theorem p991x9_10 : Sum (page 991) 288 32 (-703182) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x10_11 : Sum (page 991) 320 32 (-226834) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x11_12 : Sum (page 991) 352 32 422575 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x10_12 : Sum (page 991) 320 64 195741 := join (a:=320) (n:=32) (m:=32) (z:=(-226834)) (w:=422575) p991x10_11 p991x11_12
private theorem p991x9_12 : Sum (page 991) 288 96 (-507441) := join (a:=288) (n:=32) (m:=64) (z:=(-703182)) (w:=195741) p991x9_10 p991x10_12
private theorem p991x6_12 : Sum (page 991) 192 192 (-65355) := join (a:=192) (n:=96) (m:=96) (z:=442086) (w:=(-507441)) p991x6_9 p991x9_12
private theorem p991x0_12 : Sum (page 991) 0 384 (-29658) := join (a:=0) (n:=192) (m:=192) (z:=35697) (w:=(-65355)) p991x0_6 p991x6_12
private theorem p991x12_13 : Sum (page 991) 384 32 323133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x13_14 : Sum (page 991) 416 32 (-10019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x14_15 : Sum (page 991) 448 32 (-224729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x13_15 : Sum (page 991) 416 64 (-234748) := join (a:=416) (n:=32) (m:=32) (z:=(-10019)) (w:=(-224729)) p991x13_14 p991x14_15
private theorem p991x12_15 : Sum (page 991) 384 96 88385 := join (a:=384) (n:=32) (m:=64) (z:=323133) (w:=(-234748)) p991x12_13 p991x13_15
private theorem p991x15_16 : Sum (page 991) 480 32 (-286199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x16_17 : Sum (page 991) 512 32 244670 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x17_18 : Sum (page 991) 544 32 (-293412) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x16_18 : Sum (page 991) 512 64 (-48742) := join (a:=512) (n:=32) (m:=32) (z:=244670) (w:=(-293412)) p991x16_17 p991x17_18
private theorem p991x15_18 : Sum (page 991) 480 96 (-334941) := join (a:=480) (n:=32) (m:=64) (z:=(-286199)) (w:=(-48742)) p991x15_16 p991x16_18
private theorem p991x12_18 : Sum (page 991) 384 192 (-246556) := join (a:=384) (n:=96) (m:=96) (z:=88385) (w:=(-334941)) p991x12_15 p991x15_18
private theorem p991x18_19 : Sum (page 991) 576 32 (-5704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x19_20 : Sum (page 991) 608 32 490215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x20_21 : Sum (page 991) 640 32 42784 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x19_21 : Sum (page 991) 608 64 532999 := join (a:=608) (n:=32) (m:=32) (z:=490215) (w:=42784) p991x19_20 p991x20_21
private theorem p991x18_21 : Sum (page 991) 576 96 527295 := join (a:=576) (n:=32) (m:=64) (z:=(-5704)) (w:=532999) p991x18_19 p991x19_21
private theorem p991x21_22 : Sum (page 991) 672 32 (-61120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x22_23 : Sum (page 991) 704 32 (-32988) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x23_24 : Sum (page 991) 736 9 (-16137) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p991x22_24 : Sum (page 991) 704 41 (-49125) := join (a:=704) (n:=32) (m:=9) (z:=(-32988)) (w:=(-16137)) p991x22_23 p991x23_24
private theorem p991x21_24 : Sum (page 991) 672 73 (-110245) := join (a:=672) (n:=32) (m:=41) (z:=(-61120)) (w:=(-49125)) p991x21_22 p991x22_24
private theorem p991x18_24 : Sum (page 991) 576 169 417050 := join (a:=576) (n:=96) (m:=73) (z:=527295) (w:=(-110245)) p991x18_21 p991x21_24
private theorem p991x12_24 : Sum (page 991) 384 361 170494 := join (a:=384) (n:=192) (m:=169) (z:=(-246556)) (w:=417050) p991x12_18 p991x18_24
private theorem p991x0_24 : Sum (page 991) 0 745 140836 := join (a:=0) (n:=384) (m:=361) (z:=(-29658)) (w:=170494) p991x0_12 p991x12_24
private theorem r991 : Mixed 991 992 := rect_one (certify (K:=1322) (blocks:=745) (s:=(-16567)) (t:=140836) (by decide +kernel) s991x0_7 p991x0_24 (by decide +kernel))
private theorem g991 : Mixed 992 997 := from_sparse (skip_interval (n:=5) (w:=0x402808061f) (by decide +kernel))
private theorem h0_1 : Mixed 677 678 := r677
private theorem h1_2 : Mixed 678 683 := g677
private theorem h2_3 : Mixed 683 684 := r683
private theorem h1_3 : Mixed 678 684 := mixed_join (b:=683) h1_2 h2_3
private theorem h0_3 : Mixed 677 684 := mixed_join (b:=678) h0_1 h1_3
private theorem h3_4 : Mixed 684 691 := g683
private theorem h4_5 : Mixed 691 692 := r691
private theorem h5_6 : Mixed 692 701 := g691
private theorem h4_6 : Mixed 691 701 := mixed_join (b:=692) h4_5 h5_6
private theorem h3_6 : Mixed 684 701 := mixed_join (b:=691) h3_4 h4_6
private theorem h0_6 : Mixed 677 701 := mixed_join (b:=684) h0_3 h3_6
private theorem h6_7 : Mixed 701 702 := r701
private theorem h7_8 : Mixed 702 709 := g701
private theorem h8_9 : Mixed 709 710 := r709
private theorem h7_9 : Mixed 702 710 := mixed_join (b:=709) h7_8 h8_9
private theorem h6_9 : Mixed 701 710 := mixed_join (b:=702) h6_7 h7_9
private theorem h9_10 : Mixed 710 719 := g709
private theorem h10_11 : Mixed 719 720 := r719
private theorem h11_12 : Mixed 720 727 := g719
private theorem h10_12 : Mixed 719 727 := mixed_join (b:=720) h10_11 h11_12
private theorem h9_12 : Mixed 710 727 := mixed_join (b:=719) h9_10 h10_12
private theorem h6_12 : Mixed 701 727 := mixed_join (b:=710) h6_9 h9_12
private theorem h0_12 : Mixed 677 727 := mixed_join (b:=701) h0_6 h6_12
private theorem h12_13 : Mixed 727 728 := r727
private theorem h13_14 : Mixed 728 729 := g727
private theorem h14_15 : Mixed 729 730 := r729
private theorem h13_15 : Mixed 728 730 := mixed_join (b:=729) h13_14 h14_15
private theorem h12_15 : Mixed 727 730 := mixed_join (b:=728) h12_13 h13_15
private theorem h15_16 : Mixed 730 733 := g729
private theorem h16_17 : Mixed 733 734 := r733
private theorem h17_18 : Mixed 734 739 := g733
private theorem h16_18 : Mixed 733 739 := mixed_join (b:=734) h16_17 h17_18
private theorem h15_18 : Mixed 730 739 := mixed_join (b:=733) h15_16 h16_18
private theorem h12_18 : Mixed 727 739 := mixed_join (b:=730) h12_15 h15_18
private theorem h18_19 : Mixed 739 740 := r739
private theorem h19_20 : Mixed 740 743 := g739
private theorem h20_21 : Mixed 743 744 := r743
private theorem h19_21 : Mixed 740 744 := mixed_join (b:=743) h19_20 h20_21
private theorem h18_21 : Mixed 739 744 := mixed_join (b:=740) h18_19 h19_21
private theorem h21_22 : Mixed 744 751 := g743
private theorem h22_23 : Mixed 751 752 := r751
private theorem h23_24 : Mixed 752 757 := g751
private theorem h22_24 : Mixed 751 757 := mixed_join (b:=752) h22_23 h23_24
private theorem h21_24 : Mixed 744 757 := mixed_join (b:=751) h21_22 h22_24
private theorem h18_24 : Mixed 739 757 := mixed_join (b:=744) h18_21 h21_24
private theorem h12_24 : Mixed 727 757 := mixed_join (b:=739) h12_18 h18_24
private theorem h0_24 : Mixed 677 757 := mixed_join (b:=727) h0_12 h12_24
private theorem h24_25 : Mixed 757 758 := r757
private theorem h25_26 : Mixed 758 761 := g757
private theorem h26_27 : Mixed 761 762 := r761
private theorem h25_27 : Mixed 758 762 := mixed_join (b:=761) h25_26 h26_27
private theorem h24_27 : Mixed 757 762 := mixed_join (b:=758) h24_25 h25_27
private theorem h27_28 : Mixed 762 769 := g761
private theorem h28_29 : Mixed 769 770 := r769
private theorem h29_30 : Mixed 770 773 := g769
private theorem h28_30 : Mixed 769 773 := mixed_join (b:=770) h28_29 h29_30
private theorem h27_30 : Mixed 762 773 := mixed_join (b:=769) h27_28 h28_30
private theorem h24_30 : Mixed 757 773 := mixed_join (b:=762) h24_27 h27_30
private theorem h30_31 : Mixed 773 774 := r773
private theorem h31_32 : Mixed 774 787 := g773
private theorem h32_33 : Mixed 787 788 := r787
private theorem h31_33 : Mixed 774 788 := mixed_join (b:=787) h31_32 h32_33
private theorem h30_33 : Mixed 773 788 := mixed_join (b:=774) h30_31 h31_33
private theorem h33_34 : Mixed 788 797 := g787
private theorem h34_35 : Mixed 797 798 := r797
private theorem h35_36 : Mixed 798 809 := g797
private theorem h34_36 : Mixed 797 809 := mixed_join (b:=798) h34_35 h35_36
private theorem h33_36 : Mixed 788 809 := mixed_join (b:=797) h33_34 h34_36
private theorem h30_36 : Mixed 773 809 := mixed_join (b:=788) h30_33 h33_36
private theorem h24_36 : Mixed 757 809 := mixed_join (b:=773) h24_30 h30_36
private theorem h36_37 : Mixed 809 810 := r809
private theorem h37_38 : Mixed 810 811 := g809
private theorem h38_39 : Mixed 811 812 := r811
private theorem h37_39 : Mixed 810 812 := mixed_join (b:=811) h37_38 h38_39
private theorem h36_39 : Mixed 809 812 := mixed_join (b:=810) h36_37 h37_39
private theorem h39_40 : Mixed 812 821 := g811
private theorem h40_41 : Mixed 821 822 := r821
private theorem h41_42 : Mixed 822 823 := g821
private theorem h40_42 : Mixed 821 823 := mixed_join (b:=822) h40_41 h41_42
private theorem h39_42 : Mixed 812 823 := mixed_join (b:=821) h39_40 h40_42
private theorem h36_42 : Mixed 809 823 := mixed_join (b:=812) h36_39 h39_42
private theorem h42_43 : Mixed 823 824 := r823
private theorem h43_44 : Mixed 824 827 := g823
private theorem h44_45 : Mixed 827 828 := r827
private theorem h43_45 : Mixed 824 828 := mixed_join (b:=827) h43_44 h44_45
private theorem h42_45 : Mixed 823 828 := mixed_join (b:=824) h42_43 h43_45
private theorem h45_46 : Mixed 828 829 := g827
private theorem h46_47 : Mixed 829 830 := r829
private theorem h47_48 : Mixed 830 839 := g829
private theorem h46_48 : Mixed 829 839 := mixed_join (b:=830) h46_47 h47_48
private theorem h45_48 : Mixed 828 839 := mixed_join (b:=829) h45_46 h46_48
private theorem h42_48 : Mixed 823 839 := mixed_join (b:=828) h42_45 h45_48
private theorem h36_48 : Mixed 809 839 := mixed_join (b:=823) h36_42 h42_48
private theorem h24_48 : Mixed 757 839 := mixed_join (b:=809) h24_36 h36_48
private theorem h0_48 : Mixed 677 839 := mixed_join (b:=757) h0_24 h24_48
private theorem h48_49 : Mixed 839 840 := r839
private theorem h49_50 : Mixed 840 841 := g839
private theorem h50_51 : Mixed 841 842 := r841
private theorem h49_51 : Mixed 840 842 := mixed_join (b:=841) h49_50 h50_51
private theorem h48_51 : Mixed 839 842 := mixed_join (b:=840) h48_49 h49_51
private theorem h51_52 : Mixed 842 853 := g841
private theorem h52_53 : Mixed 853 854 := r853
private theorem h53_54 : Mixed 854 857 := g853
private theorem h52_54 : Mixed 853 857 := mixed_join (b:=854) h52_53 h53_54
private theorem h51_54 : Mixed 842 857 := mixed_join (b:=853) h51_52 h52_54
private theorem h48_54 : Mixed 839 857 := mixed_join (b:=842) h48_51 h51_54
private theorem h54_55 : Mixed 857 858 := r857
private theorem h55_56 : Mixed 858 859 := g857
private theorem h56_57 : Mixed 859 860 := r859
private theorem h55_57 : Mixed 858 860 := mixed_join (b:=859) h55_56 h56_57
private theorem h54_57 : Mixed 857 860 := mixed_join (b:=858) h54_55 h55_57
private theorem h57_58 : Mixed 860 863 := g859
private theorem h58_59 : Mixed 863 864 := r863
private theorem h59_60 : Mixed 864 877 := g863
private theorem h58_60 : Mixed 863 877 := mixed_join (b:=864) h58_59 h59_60
private theorem h57_60 : Mixed 860 877 := mixed_join (b:=863) h57_58 h58_60
private theorem h54_60 : Mixed 857 877 := mixed_join (b:=860) h54_57 h57_60
private theorem h48_60 : Mixed 839 877 := mixed_join (b:=857) h48_54 h54_60
private theorem h60_61 : Mixed 877 878 := r877
private theorem h61_62 : Mixed 878 881 := g877
private theorem h62_63 : Mixed 881 882 := r881
private theorem h61_63 : Mixed 878 882 := mixed_join (b:=881) h61_62 h62_63
private theorem h60_63 : Mixed 877 882 := mixed_join (b:=878) h60_61 h61_63
private theorem h63_64 : Mixed 882 883 := g881
private theorem h64_65 : Mixed 883 884 := r883
private theorem h65_66 : Mixed 884 887 := g883
private theorem h64_66 : Mixed 883 887 := mixed_join (b:=884) h64_65 h65_66
private theorem h63_66 : Mixed 882 887 := mixed_join (b:=883) h63_64 h64_66
private theorem h60_66 : Mixed 877 887 := mixed_join (b:=882) h60_63 h63_66
private theorem h66_67 : Mixed 887 888 := r887
private theorem h67_68 : Mixed 888 907 := g887
private theorem h68_69 : Mixed 907 908 := r907
private theorem h67_69 : Mixed 888 908 := mixed_join (b:=907) h67_68 h68_69
private theorem h66_69 : Mixed 887 908 := mixed_join (b:=888) h66_67 h67_69
private theorem h69_70 : Mixed 908 911 := g907
private theorem h70_71 : Mixed 911 912 := r911
private theorem h71_72 : Mixed 912 919 := g911
private theorem h70_72 : Mixed 911 919 := mixed_join (b:=912) h70_71 h71_72
private theorem h69_72 : Mixed 908 919 := mixed_join (b:=911) h69_70 h70_72
private theorem h66_72 : Mixed 887 919 := mixed_join (b:=908) h66_69 h69_72
private theorem h60_72 : Mixed 877 919 := mixed_join (b:=887) h60_66 h66_72
private theorem h48_72 : Mixed 839 919 := mixed_join (b:=877) h48_60 h60_72
private theorem h72_73 : Mixed 919 920 := r919
private theorem h73_74 : Mixed 920 929 := g919
private theorem h74_75 : Mixed 929 930 := r929
private theorem h73_75 : Mixed 920 930 := mixed_join (b:=929) h73_74 h74_75
private theorem h72_75 : Mixed 919 930 := mixed_join (b:=920) h72_73 h73_75
private theorem h75_76 : Mixed 930 937 := g929
private theorem h76_77 : Mixed 937 938 := r937
private theorem h77_78 : Mixed 938 941 := g937
private theorem h76_78 : Mixed 937 941 := mixed_join (b:=938) h76_77 h77_78
private theorem h75_78 : Mixed 930 941 := mixed_join (b:=937) h75_76 h76_78
private theorem h72_78 : Mixed 919 941 := mixed_join (b:=930) h72_75 h75_78
private theorem h78_79 : Mixed 941 942 := r941
private theorem h79_80 : Mixed 942 947 := g941
private theorem h80_81 : Mixed 947 948 := r947
private theorem h79_81 : Mixed 942 948 := mixed_join (b:=947) h79_80 h80_81
private theorem h78_81 : Mixed 941 948 := mixed_join (b:=942) h78_79 h79_81
private theorem h81_82 : Mixed 948 953 := g947
private theorem h82_83 : Mixed 953 954 := r953
private theorem h83_84 : Mixed 954 961 := g953
private theorem h82_84 : Mixed 953 961 := mixed_join (b:=954) h82_83 h83_84
private theorem h81_84 : Mixed 948 961 := mixed_join (b:=953) h81_82 h82_84
private theorem h78_84 : Mixed 941 961 := mixed_join (b:=948) h78_81 h81_84
private theorem h72_84 : Mixed 919 961 := mixed_join (b:=941) h72_78 h78_84
private theorem h84_85 : Mixed 961 962 := r961
private theorem h85_86 : Mixed 962 967 := g961
private theorem h86_87 : Mixed 967 968 := r967
private theorem h85_87 : Mixed 962 968 := mixed_join (b:=967) h85_86 h86_87
private theorem h84_87 : Mixed 961 968 := mixed_join (b:=962) h84_85 h85_87
private theorem h87_88 : Mixed 968 971 := g967
private theorem h88_89 : Mixed 971 972 := r971
private theorem h89_90 : Mixed 972 977 := g971
private theorem h88_90 : Mixed 971 977 := mixed_join (b:=972) h88_89 h89_90
private theorem h87_90 : Mixed 968 977 := mixed_join (b:=971) h87_88 h88_90
private theorem h84_90 : Mixed 961 977 := mixed_join (b:=968) h84_87 h87_90
private theorem h90_91 : Mixed 977 978 := r977
private theorem h91_92 : Mixed 978 983 := g977
private theorem h92_93 : Mixed 983 984 := r983
private theorem h91_93 : Mixed 978 984 := mixed_join (b:=983) h91_92 h92_93
private theorem h90_93 : Mixed 977 984 := mixed_join (b:=978) h90_91 h91_93
private theorem h93_94 : Mixed 984 991 := g983
private theorem h94_95 : Mixed 991 992 := r991
private theorem h95_96 : Mixed 992 997 := g991
private theorem h94_96 : Mixed 991 997 := mixed_join (b:=992) h94_95 h95_96
private theorem h93_96 : Mixed 984 997 := mixed_join (b:=991) h93_94 h94_96
private theorem h90_96 : Mixed 977 997 := mixed_join (b:=984) h90_93 h93_96
private theorem h84_96 : Mixed 961 997 := mixed_join (b:=977) h84_90 h90_96
private theorem h72_96 : Mixed 919 997 := mixed_join (b:=961) h72_84 h84_96
private theorem h48_96 : Mixed 839 997 := mixed_join (b:=919) h48_72 h72_96
private theorem h0_96 : Mixed 677 997 := mixed_join (b:=839) h0_48 h48_96
public theorem rows : Mixed 677 997 := h0_96
end ButheNumeric.Rect.RectGroup003
